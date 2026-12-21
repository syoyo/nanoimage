/-
  Specification of the GIF loader core (to be `src/nanoimage_gif_core.c`).

  Only the first image descriptor is decoded (the C returns after the first
  frame). `gifHeader` mirrors the C parse: signature, logical screen
  descriptor, global colour table, then a block walk to the first image
  descriptor (tracking an optional graphic-control-extension transparency),
  the (optional) local colour table, and the LZW minimum code size. It records
  the offset of the LZW sub-block stream for the shell to collect, and the
  offsets/entry counts of the active colour table (a pointer into the input).

  Error codes mirror the `NI_GIF_ERR_*` values in src/nanoimage_core.h.
  The block-walk and sub-block loops recurse on an explicit fuel so no
  termination proofs are needed; `size` is a safe fuel bound because every
  step advances the offset by at least one byte.
-/
import NANO.Basic
import NANO.Spec

namespace NANO

/-- The fields the decoder needs, mirroring `ni_gif_info`. -/
structure GifInfo where
  width : Nat
  height : Nat
  outputSize : Nat
  colorOffset : Nat
  colorEntries : Nat
  minCodeSize : Nat
  dataOffset : Nat
  transparentIndex : Nat
  hasTransparent : Nat
  interlaced : Nat
  deriving Repr, DecidableEq

/-- Entries in a colour table given the packed flags byte (`0` if absent). -/
def gifTableEntries (packed : Nat) : Nat :=
  if packed &&& 0x80 ≠ 0 then 2 ^ ((packed &&& 0x07) + 1) else 0

/-- `GIF87a` / `GIF89a` signature. -/
def gifSigOK (d : List UInt8) : Bool :=
  byteAt d 0 = 0x47 ∧ byteAt d 1 = 0x49 ∧ byteAt d 2 = 0x46 ∧ byteAt d 3 = 0x38 ∧
    (byteAt d 4 = 0x37 ∨ byteAt d 4 = 0x39) ∧ byteAt d 5 = 0x61

/-- Skip a GIF sub-block chain starting at `off`; returns the offset just past
    the zero-length terminator, or `none` on truncation. -/
def gifSkipSubblocks : Nat → List UInt8 → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | n + 1, d, size, off =>
    if off < size then
      if byteAt d off = 0 then some (off + 1)
      else if off + 1 + byteAt d off ≤ size then
        gifSkipSubblocks n d size (off + 1 + byteAt d off)
      else none
    else none

/-- Walk GIF blocks from `off` to the first image descriptor. `fuel` bounds the
    number of block steps (pass `size`). -/
def gifFindImage :
    Nat → List UInt8 → Nat → Nat → Nat → Nat → Nat → Nat → Except Nat GifInfo
  | 0, _, _, _, _, _, _, _ => .error 20
  | n + 1, d, size, gctOff, gctEntries, tIdx, hasT, off =>
    if off < size then
      let intro := byteAt d off
      if intro = 0x3b then .error 20
      else if intro = 0x21 then
        if off + 1 < size then
          if byteAt d (off + 1) = 0xf9 then
            if off + 8 ≤ size ∧ byteAt d (off + 2) = 4 then
              if byteAt d (off + 7) = 0 then
                gifFindImage n d size gctOff gctEntries
                  (byteAt d (off + 6))
                  (if byteAt d (off + 3) &&& 1 ≠ 0 then 1 else 0) (off + 8)
              else .error 7
            else .error 7
          else
            match gifSkipSubblocks size d size (off + 2) with
            | some o => gifFindImage n d size gctOff gctEntries tIdx hasT o
            | none => .error 5
        else .error 5
      else if intro = 0x2c then
        if off + 10 ≤ size then
          let iw := rd16le d (off + 5)
          let ih := rd16le d (off + 7)
          let ipacked := byteAt d (off + 9)
          let lEntries := gifTableEntries ipacked
          let cOff := if lEntries = 0 then gctOff else off + 10
          let cEntries := if lEntries = 0 then gctEntries else lEntries
          let afterTable := if lEntries = 0 then off + 10 else off + 10 + lEntries * 3
          if iw = 0 ∨ ih = 0 then .error 8
          else if lEntries ≠ 0 ∧ off + 10 + lEntries * 3 > size then .error 9
          else if cEntries = 0 then .error 10
          else if afterTable ≥ size then .error 11
          else
            .ok { width := iw, height := ih, outputSize := iw * ih * 4,
                  colorOffset := cOff, colorEntries := cEntries,
                  minCodeSize := byteAt d afterTable, dataOffset := afterTable + 1,
                  transparentIndex := tIdx, hasTransparent := hasT,
                  interlaced := if ipacked &&& 0x40 ≠ 0 then 1 else 0 }
        else .error 8
      else .error 19
    else .error 20

/-- The header verdict: signature/LSD/GCT then the block walk. -/
def gifHeader (size : Nat) (d : List UInt8) : Except Nat GifInfo := do
  if size < 13 ∨ !gifSigOK d then throw 1
  let w := rd16le d 6
  let hgt := rd16le d 8
  let packed := byteAt d 10
  if w = 0 ∨ hgt = 0 then throw 2
  let gctEntries := gifTableEntries packed
  let gctSize := gctEntries * 3
  if gctEntries ≠ 0 ∧ !sizeMulOK gctEntries 3 then throw 3
  if gctEntries ≠ 0 ∧ 13 + gctSize > size then throw 3
  let gctOff := if gctEntries = 0 then 0 else 13
  let off := if gctEntries = 0 then 13 else 13 + gctSize
  gifFindImage size d size gctOff gctEntries 0 0 off

/-- The header verdict as a C error code (0 on success). -/
def gifHeaderCode (size : Nat) (d : List UInt8) : Nat :=
  match gifHeader size d with
  | .ok _ => 0
  | .error c => c

/-- The RGBA bytes a palette index writes (alpha 0 when it is the transparent
    index, else 255). The C reads the colour table directly from the input. -/
def gifPixel (d : List UInt8) (h : GifInfo) (idx : Nat) : List UInt8 :=
  [ (byteAt d (h.colorOffset + idx * 3)).toUInt8,
    (byteAt d (h.colorOffset + idx * 3 + 1)).toUInt8,
    (byteAt d (h.colorOffset + idx * 3 + 2)).toUInt8,
    (if h.hasTransparent = 1 ∧ idx = h.transparentIndex then (0 : Nat) else 255).toUInt8 ]

/-- Collect the image data sub-block chain at `off` into a contiguous buffer.
    Returns `(bytes, offset-after-terminator)` or error 12 on truncation. -/
def gifCollectSubblocks : Nat → List UInt8 → Nat → Nat → Except Nat (List UInt8 × Nat)
  | 0, _, _, _ => .error 12
  | n + 1, d, size, off =>
    if off < size then
      if byteAt d off = 0 then .ok ([], off + 1)
      else if off + 1 + byteAt d off ≤ size then
        match gifCollectSubblocks n d size (off + 1 + byteAt d off) with
        | .ok (rest, endoff) => .ok ((d.drop (off + 1)).take (byteAt d off) ++ rest, endoff)
        | .error e => .error e
      else .error 12
    else .error 12

/-- Rows visited by one interlace pass: `start, start+step, … < height`. -/
def gifPassRows : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | n + 1, start, step, height =>
    if start < height then start :: gifPassRows n (start + step) step height else []

/-- Interlaced row order (the four GIF passes 0/8, 4/8, 2/4, 1/2). -/
def gifInterlaceRows (h : GifInfo) : List Nat :=
  gifPassRows h.height 0 8 h.height ++ gifPassRows h.height 4 8 h.height ++
  gifPassRows h.height 2 4 h.height ++ gifPassRows h.height 1 2 h.height

private theorem gifPassRows_len8 (n H start : Nat)
    (hn : (if start < H then (H - start + 7) / 8 else 0) ≤ n) :
    (gifPassRows n start 8 H).length =
      if start < H then (H - start + 7) / 8 else 0 := by
  induction n generalizing start with
  | zero =>
      by_cases hs : start < H
      · rw [if_pos hs] at hn
        have hpos : 1 ≤ (H - start + 7) / 8 := by omega
        omega
      · rw [if_neg hs]
        simp [gifPassRows]
  | succ n ih =>
      by_cases hs : start < H
      · have hcons : gifPassRows (n + 1) start 8 H =
            start :: gifPassRows n (start + 8) 8 H := by simp [gifPassRows, hs]
        rw [hcons, List.length_cons]
        rw [if_pos hs]
        have h0 : (H - start + 7) / 8 ≤ n + 1 := by simpa [hs] using hn
        by_cases hs2 : start + 8 < H
        · have hle : (if start + 8 < H then (H - (start + 8) + 7) / 8 else 0) ≤ n := by
            rw [if_pos hs2]
            omega
          rw [ih (start + 8) hle, if_pos hs2]
          have hcount : (H - (start + 8) + 7) / 8 + 1 = (H - start + 7) / 8 := by omega
          omega
        · have htailnil : gifPassRows n (start + 8) 8 H = [] := by
            cases n with
            | zero => rfl
            | succ m => simp [gifPassRows, hs2]
          rw [htailnil, List.length_nil]
          have hcount : (H - start + 7) / 8 = 1 := by omega
          omega
      · have hnil : gifPassRows (n + 1) start 8 H = [] := by
          simp [gifPassRows, hs]
        rw [hnil, List.length_nil, if_neg hs]

private theorem gifPassRows_len4 (n H start : Nat)
    (hn : (if start < H then (H - start + 3) / 4 else 0) ≤ n) :
    (gifPassRows n start 4 H).length =
      if start < H then (H - start + 3) / 4 else 0 := by
  induction n generalizing start with
  | zero =>
      by_cases hs : start < H
      · rw [if_pos hs] at hn
        have hpos : 1 ≤ (H - start + 3) / 4 := by omega
        omega
      · rw [if_neg hs]
        simp [gifPassRows]
  | succ n ih =>
      by_cases hs : start < H
      · have hcons : gifPassRows (n + 1) start 4 H =
            start :: gifPassRows n (start + 4) 4 H := by simp [gifPassRows, hs]
        rw [hcons, List.length_cons]
        rw [if_pos hs]
        have h0 : (H - start + 3) / 4 ≤ n + 1 := by simpa [hs] using hn
        by_cases hs2 : start + 4 < H
        · have hle : (if start + 4 < H then (H - (start + 4) + 3) / 4 else 0) ≤ n := by
            rw [if_pos hs2]
            omega
          rw [ih (start + 4) hle, if_pos hs2]
          have hcount : (H - (start + 4) + 3) / 4 + 1 = (H - start + 3) / 4 := by omega
          omega
        · have htailnil : gifPassRows n (start + 4) 4 H = [] := by
            cases n with
            | zero => rfl
            | succ m => simp [gifPassRows, hs2]
          rw [htailnil, List.length_nil]
          have hcount : (H - start + 3) / 4 = 1 := by omega
          omega
      · have hnil : gifPassRows (n + 1) start 4 H = [] := by
          simp [gifPassRows, hs]
        rw [hnil, List.length_nil, if_neg hs]

private theorem gifPassRows_len2 (n H start : Nat)
    (hn : (if start < H then (H - start + 1) / 2 else 0) ≤ n) :
    (gifPassRows n start 2 H).length =
      if start < H then (H - start + 1) / 2 else 0 := by
  induction n generalizing start with
  | zero =>
      by_cases hs : start < H
      · rw [if_pos hs] at hn
        have hpos : 1 ≤ (H - start + 1) / 2 := by omega
        omega
      · rw [if_neg hs]
        simp [gifPassRows]
  | succ n ih =>
      by_cases hs : start < H
      · have hcons : gifPassRows (n + 1) start 2 H =
            start :: gifPassRows n (start + 2) 2 H := by simp [gifPassRows, hs]
        rw [hcons, List.length_cons]
        rw [if_pos hs]
        have h0 : (H - start + 1) / 2 ≤ n + 1 := by simpa [hs] using hn
        by_cases hs2 : start + 2 < H
        · have hle : (if start + 2 < H then (H - (start + 2) + 1) / 2 else 0) ≤ n := by
            rw [if_pos hs2]
            omega
          rw [ih (start + 2) hle, if_pos hs2]
          have hcount : (H - (start + 2) + 1) / 2 + 1 = (H - start + 1) / 2 := by omega
          omega
        · have htailnil : gifPassRows n (start + 2) 2 H = [] := by
            cases n with
            | zero => rfl
            | succ m => simp [gifPassRows, hs2]
          rw [htailnil, List.length_nil]
          have hcount : (H - start + 1) / 2 = 1 := by omega
          omega
      · have hnil : gifPassRows (n + 1) start 2 H = [] := by
          simp [gifPassRows, hs]
        rw [hnil, List.length_nil, if_neg hs]

theorem gifInterlaceRows_length (h : GifInfo) :
    (gifInterlaceRows h).length = h.height := by
  have h0 : (gifPassRows h.height 0 8 h.height).length = (h.height + 7) / 8 := by
    by_cases hs : 0 < h.height
    · have hle : (if 0 < h.height then (h.height - 0 + 7) / 8 else 0) ≤ h.height := by
        rw [if_pos hs]
        exact Nat.div_le_of_le_mul (m := h.height + 7) (k := 8) (n := h.height) (by omega)
      have hres := gifPassRows_len8 h.height h.height 0 hle
      rw [if_pos hs] at hres
      simpa using hres
    · have hH : h.height = 0 := by omega
      rw [hH]
      simp [gifPassRows]
  have h1 : (gifPassRows h.height 4 8 h.height).length = (h.height + 3) / 8 := by
    by_cases hs : 4 < h.height
    · have hle : (if 4 < h.height then (h.height - 4 + 7) / 8 else 0) ≤ h.height := by
        rw [if_pos hs]
        exact Nat.div_le_of_le_mul (m := h.height - 4 + 7) (k := 8) (n := h.height) (by omega)
      have hres := gifPassRows_len8 h.height h.height 4 hle
      rw [if_pos hs] at hres
      have : h.height - 4 + 7 = h.height + 3 := by omega
      rwa [this] at hres
    · have hle : (if 4 < h.height then (h.height - 4 + 7) / 8 else 0) ≤ h.height := by
        rw [if_neg hs]; omega
      have hres := gifPassRows_len8 h.height h.height 4 hle
      rw [if_neg hs] at hres
      rw [hres]
      symm
      exact Nat.div_eq_of_lt (by omega)
  have h2 : (gifPassRows h.height 2 4 h.height).length = (h.height + 1) / 4 := by
    by_cases hs : 2 < h.height
    · have hle : (if 2 < h.height then (h.height - 2 + 3) / 4 else 0) ≤ h.height := by
        rw [if_pos hs]
        exact Nat.div_le_of_le_mul (m := h.height - 2 + 3) (k := 4) (n := h.height) (by omega)
      have hres := gifPassRows_len4 h.height h.height 2 hle
      rw [if_pos hs] at hres
      have : h.height - 2 + 3 = h.height + 1 := by omega
      rwa [this] at hres
    · have hle : (if 2 < h.height then (h.height - 2 + 3) / 4 else 0) ≤ h.height := by
        rw [if_neg hs]; omega
      have hres := gifPassRows_len4 h.height h.height 2 hle
      rw [if_neg hs] at hres
      rw [hres]
      symm
      exact Nat.div_eq_of_lt (by omega)
  have h3 : (gifPassRows h.height 1 2 h.height).length = h.height / 2 := by
    by_cases hs : 1 < h.height
    · have hle : (if 1 < h.height then (h.height - 1 + 1) / 2 else 0) ≤ h.height := by
        rw [if_pos hs]
        exact Nat.div_le_of_le_mul (m := h.height - 1 + 1) (k := 2) (n := h.height) (by omega)
      have hres := gifPassRows_len2 h.height h.height 1 hle
      rw [if_pos hs] at hres
      have : h.height - 1 + 1 = h.height := by omega
      rwa [this] at hres
    · have hle : (if 1 < h.height then (h.height - 1 + 1) / 2 else 0) ≤ h.height := by
        rw [if_neg hs]; omega
      have hres := gifPassRows_len2 h.height h.height 1 hle
      rw [if_neg hs] at hres
      rw [hres]
      symm
      exact Nat.div_eq_of_lt (by omega)
  simp [gifInterlaceRows, h0, h1, h2, h3]
  omega

private theorem gifList_sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp [ih, Nat.mul_succ]
      omega

/-- Destination pixel index (`y*width + x`) for each stream position. -/
def gifScanOrder (h : GifInfo) : List Nat :=
  (if h.interlaced = 1 then gifInterlaceRows h else List.range h.height).flatMap
    (fun y => (List.range h.width).map (fun x => y * h.width + x))

theorem gifScanOrder_length (h : GifInfo) :
    (gifScanOrder h).length = h.width * h.height := by
  rw [gifScanOrder]
  have hinner : ∀ y : Nat,
      (List.map (fun x => y * h.width + x) (List.range h.width)).length = h.width := by
    intro y
    simp [List.length_map, List.length_range]
  by_cases hi : h.interlaced = 1
  · rw [if_pos hi, List.length_flatMap]
    simp only [hinner]
    rw [gifList_sum_map_const, gifInterlaceRows_length]
  · rw [if_neg hi, List.length_flatMap]
    simp only [hinner]
    rw [gifList_sum_map_const, List.length_range]

/-- Overwrite four bytes at `o`. -/
def write4 (buf : List UInt8) (o : Nat) (px : List UInt8) : List UInt8 :=
  let buf := buf.set o (px.getD 0 0)
  let buf := buf.set (o + 1) (px.getD 1 0)
  let buf := buf.set (o + 2) (px.getD 2 0)
  buf.set (o + 3) (px.getD 3 0)

theorem write4_length (buf : List UInt8) (o : Nat) (px : List UInt8) :
    (write4 buf o px).length = buf.length := by
  simp [write4, List.length_set]

/-- Interlace pass `8/8/4/2` step and start row for passes `0..3`. -/
def gifPassStep (pass : Nat) : Nat :=
  if pass ≤ 1 then 8 else if pass = 2 then 4 else 2

def gifPassStart (pass : Nat) : Nat :=
  if pass = 0 then 0 else if pass = 1 then 4 else if pass = 2 then 2 else 1

/-- The C interlace `while` loop advancing `(pass, y)` after a row. -/
def gifPassAdvanceGo (h : GifInfo) : Nat → Nat → Nat → Nat × Nat
  | 0, pass, y => (pass, y)
  | n + 1, pass, y =>
      if pass < 4 ∧ y ≥ h.height then
        let pass' := pass + 1
        if pass' ≥ 4 then (pass', y)
        else gifPassAdvanceGo h n pass' (gifPassStart pass')
      else (pass, y)

def gifPassAdvance (h : GifInfo) (pass y : Nat) : Nat × Nat :=
  gifPassAdvanceGo h 4 pass y

/-- State after a row at `y` overflows the current interlace pass. -/
def gifPassNextState (h : GifInfo) (pass y : Nat) : Nat × Nat :=
  if pass = 0 then
    if 4 < h.height then (1, 4)
    else if 2 < h.height then (2, 2)
    else if 1 < h.height then (3, 1)
    else (4, h.height)
  else if pass = 1 then
    if 2 < h.height then (2, 2)
    else if 1 < h.height then (3, 1)
    else (4, h.height)
  else if pass = 2 then
    if 1 < h.height then (3, 1)
    else (4, h.height)
  else (4, y + gifPassStep pass)

/-- Cursor advance after finishing one row (C loop-2 body). -/
def gifRowAdvance (h : GifInfo) (pass y : Nat) : Nat × Nat :=
  if h.interlaced = 1 then
    gifPassAdvance h pass (y + gifPassStep pass)
  else (pass, y + 1)

/-- Cursor state before emitting the next pixel (`x`, `y`, `pass`). -/
structure GifCursor where
  x : Nat
  y : Nat
  pass : Nat
  deriving Repr, DecidableEq

def gifCursorStart : GifCursor := ⟨0, 0, 0⟩

def gifCursorDest (h : GifInfo) (c : GifCursor) : Nat := c.y * h.width + c.x

def gifCursorStep (h : GifInfo) (c : GifCursor) : GifCursor :=
  if c.x + 1 < h.width then
    { c with x := c.x + 1 }
  else
    let r := gifRowAdvance h c.pass c.y
    { x := 0, y := r.2, pass := r.1 }

/-- Run the cursor `n` emits, returning emitted destinations and final cursor. -/
def gifCursorRunS (h : GifInfo) : Nat → GifCursor → List Nat × GifCursor
  | 0, c => ([], c)
  | n + 1, c =>
      let rest := gifCursorRunS h n (gifCursorStep h c)
      (gifCursorDest h c :: rest.1, rest.2)

theorem gifCursorRunS_add (h : GifInfo) : ∀ (n m : Nat) (c : GifCursor),
    gifCursorRunS h (n + m) c =
      let r1 := gifCursorRunS h n c
      let r2 := gifCursorRunS h m r1.2
      (r1.1 ++ r2.1, r2.2) := by
  intro n
  induction n with
  | zero =>
      intro m c
      simp [gifCursorRunS]
  | succ n ih =>
      intro m c
      simp only [Nat.succ_add, gifCursorRunS]
      rw [ih m (gifCursorStep h c)]
      simp [gifCursorRunS, List.cons_append]

private theorem gifCursorRunS_row_aux (h : GifInfo) :
    ∀ (n x y pass : Nat), h.width - x = n → x < h.width →
      gifCursorRunS h n ⟨x, y, pass⟩ =
        ((List.range n).map (fun i => y * h.width + (x + i)),
         ⟨0, (gifRowAdvance h pass y).2, (gifRowAdvance h pass y).1⟩) := by
  intro n
  induction n with
  | zero =>
      intro x y pass hrec hx
      omega
  | succ n ih =>
      intro x y pass hrec hx
      simp only [gifCursorRunS]
      by_cases hcont : x + 1 < h.width
      · have hstep : gifCursorStep h ⟨x, y, pass⟩ = ⟨x + 1, y, pass⟩ := by
          simp [gifCursorStep, hcont]
        rw [hstep]
        have hrec' : h.width - (x + 1) = n := by omega
        have hih := ih (x + 1) y pass hrec' (by omega)
        rw [hih]
        have hdest : gifCursorDest h ⟨x, y, pass⟩ = y * h.width + x := rfl
        rw [hdest]
        rw [List.range_succ_eq_map]
        simp only [List.map_cons, List.map_map, Function.comp_apply]
        congr 2
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply]
        omega
      · have heq : x + 1 = h.width := by omega
        have hn0 : n = 0 := by omega
        subst n
        have hstep : gifCursorStep h ⟨x, y, pass⟩ =
            ⟨0, (gifRowAdvance h pass y).2, (gifRowAdvance h pass y).1⟩ := by
          simp [gifCursorStep, hcont]
        rw [hstep]
        simp [gifCursorDest, heq, gifCursorRunS, List.range_succ_eq_map]

theorem gifCursorRunS_row (h : GifInfo) (x y pass : Nat)
    (hx : x < h.width) :
    gifCursorRunS h (h.width - x) ⟨x, y, pass⟩ =
      ((List.range (h.width - x)).map (fun i => y * h.width + (x + i)),
       ⟨0, (gifRowAdvance h pass y).2, (gifRowAdvance h pass y).1⟩) :=
  gifCursorRunS_row_aux h (h.width - x) x y pass rfl hx

/-- Row-start sequence visited by the cursor for `n` rows. -/
def gifCursorRows (h : GifInfo) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, pass, y =>
      y :: gifCursorRows h n (gifRowAdvance h pass y).1 (gifRowAdvance h pass y).2

/-- `(pass, y)` state after `n` cursor rows. -/
def gifCursorRowsFinal (h : GifInfo) : Nat → Nat → Nat → Nat × Nat
  | 0, pass, y => (pass, y)
  | n + 1, pass, y =>
      let r := gifRowAdvance h pass y
      gifCursorRowsFinal h n r.1 r.2

private theorem gifCursorRows_add (h : GifInfo) : ∀ (n m : Nat) (pass y : Nat),
    gifCursorRows h (n + m) pass y =
      gifCursorRows h n pass y ++
        (let st := gifCursorRowsFinal h n pass y
         gifCursorRows h m st.1 st.2) := by
  intro n
  induction n with
  | zero =>
      intro m pass y
      simp [gifCursorRows, gifCursorRowsFinal]
  | succ n ih =>
      intro m pass y
      simp only [Nat.succ_add, gifCursorRows]
      rw [ih m (gifRowAdvance h pass y).1 (gifRowAdvance h pass y).2]
      simp [gifCursorRows, gifCursorRowsFinal, List.cons_append]

private theorem gifCursorRowsFinal_add (h : GifInfo) : ∀ (n m : Nat) (pass y : Nat),
    gifCursorRowsFinal h (n + m) pass y =
      (let st := gifCursorRowsFinal h n pass y
       gifCursorRowsFinal h m st.1 st.2) := by
  intro n
  induction n with
  | zero =>
      intro m pass y
      simp [gifCursorRowsFinal]
  | succ n ih =>
      intro m pass y
      simp only [Nat.succ_add, gifCursorRowsFinal]
      rw [ih m (gifRowAdvance h pass y).1 (gifRowAdvance h pass y).2]

private theorem gifCursorRows_succ (h : GifInfo) (n pass y : Nat) :
    gifCursorRows h (n + 1) pass y =
      gifCursorRows h n pass y ++ [(gifCursorRowsFinal h n pass y).2] := by
  rw [gifCursorRows_add]
  have hrows1 : gifCursorRows h 1
      (gifCursorRowsFinal h n pass y).1 (gifCursorRowsFinal h n pass y).2 =
      [(gifCursorRowsFinal h n pass y).2] := rfl
  rw [hrows1]

private theorem gifCursorRowsFinal_succ (h : GifInfo) (n pass y : Nat) :
    gifCursorRowsFinal h (n + 1) pass y =
      gifRowAdvance h
        (gifCursorRowsFinal h n pass y).1
        (gifCursorRowsFinal h n pass y).2 := by
  rw [gifCursorRowsFinal_add]
  simp [gifCursorRowsFinal]

private theorem gifRowAdvance_noninterlaced (h : GifInfo) (pass y : Nat)
    (hint : ¬ h.interlaced = 1) :
    gifRowAdvance h pass y = (pass, y + 1) := by
  simp [gifRowAdvance, hint]

private theorem gifPassStep_pos (pass : Nat) : 0 < gifPassStep pass := by
  unfold gifPassStep
  by_cases h : pass ≤ 1
  · rw [if_pos h]; omega
  · rw [if_neg h]
    by_cases h2 : pass = 2
    · rw [if_pos h2]; omega
    · rw [if_neg h2]; omega

private theorem gifRowAdvance_continue (h : GifInfo) (pass y : Nat)
    (hint : h.interlaced = 1)
    (hlt : y + gifPassStep pass < h.height) :
    gifRowAdvance h pass y = (pass, y + gifPassStep pass) := by
  unfold gifRowAdvance gifPassAdvance
  rw [if_pos hint]
  have hnot : ¬ (pass < 4 ∧ y + gifPassStep pass ≥ h.height) := by omega
  simp [gifPassAdvanceGo, hnot]

private theorem gifRowAdvance_overflow (h : GifInfo) (pass y : Nat)
    (hp : pass < 4) (hy : y < h.height) (hint : h.interlaced = 1)
    (hge : h.height ≤ y + gifPassStep pass) :
    gifRowAdvance h pass y = gifPassNextState h pass y := by
  have hcond : pass < 4 ∧ y + gifPassStep pass ≥ h.height := by omega
  unfold gifRowAdvance gifPassAdvance
  rw [if_pos hint]
  have hp4 : pass = 0 ∨ pass = 1 ∨ pass = 2 ∨ pass = 3 := by omega
  rcases hp4 with rfl | rfl | rfl | rfl
  · have hstep : gifPassStep 0 = 8 := rfl
    have hps1 : gifPassStart 1 = 4 := rfl
    have hps2 : gifPassStart 2 = 2 := rfl
    have hps3 : gifPassStart 3 = 1 := rfl
    rw [hstep] at hcond hge
    simp only [gifPassNextState, gifPassStart]
    by_cases h4 : 4 < h.height
    · have h4' : ¬ h.height ≤ 4 := by omega
      simp [gifPassAdvanceGo, hcond, hge, hstep, h4, h4', hps1, hps2, hps3]
    · by_cases h2 : 2 < h.height
      · have h4' : h.height ≤ 4 := by omega
        have h2' : ¬ h.height ≤ 2 := by omega
        simp [gifPassAdvanceGo, hcond, hge, hstep, h4, h4', h2, h2', hps1, hps2, hps3]
      · by_cases h1 : 1 < h.height
        · have h4' : h.height ≤ 4 := by omega
          have h2' : h.height ≤ 2 := by omega
          have h1' : ¬ h.height ≤ 1 := by omega
          simp [gifPassAdvanceGo, hcond, hge, hstep, h4, h4', h2, h2', h1, h1', hps1, hps2, hps3]
        · have h4' : h.height ≤ 4 := by omega
          have h2' : h.height ≤ 2 := by omega
          have h1' : h.height ≤ 1 := by omega
          have hH : h.height = 1 := by omega
          simp [gifPassAdvanceGo, hcond, hge, hstep, h4, h4', h2, h2', h1, h1', hps1, hps2, hps3, hH]
  · have hstep : gifPassStep 1 = 8 := rfl
    have hps2 : gifPassStart 2 = 2 := rfl
    have hps3 : gifPassStart 3 = 1 := rfl
    rw [hstep] at hcond hge
    simp only [gifPassNextState, gifPassStart]
    by_cases h2 : 2 < h.height
    · have h2' : ¬ h.height ≤ 2 := by omega
      simp [gifPassAdvanceGo, hcond, hge, hstep, h2, h2', hps2, hps3]
    · by_cases h1 : 1 < h.height
      · have h2' : h.height ≤ 2 := by omega
        have h1' : ¬ h.height ≤ 1 := by omega
        simp [gifPassAdvanceGo, hcond, hge, hstep, h2, h2', h1, h1', hps2, hps3]
      · have h2' : h.height ≤ 2 := by omega
        have h1' : h.height ≤ 1 := by omega
        have hH : h.height = 1 := by omega
        simp [gifPassAdvanceGo, hcond, hge, hstep, h2, h2', h1, h1', hps2, hps3, hH]
  · have hstep : gifPassStep 2 = 4 := rfl
    have hps3 : gifPassStart 3 = 1 := rfl
    rw [hstep] at hcond hge
    simp only [gifPassNextState, gifPassStart]
    by_cases h1 : 1 < h.height
    · have h1' : ¬ h.height ≤ 1 := by omega
      simp [gifPassAdvanceGo, hcond, hge, hstep, h1, h1', hps3]
    · have h1' : h.height ≤ 1 := by omega
      have hH : h.height = 1 := by omega
      simp [gifPassAdvanceGo, hcond, hge, hstep, h1, h1', hps3, hH]
  · have hstep : gifPassStep 3 = 2 := rfl
    rw [hstep] at hcond hge
    simp only [gifPassNextState, gifPassStart]
    simp [gifPassAdvanceGo, hcond, hge, hstep]

private theorem gifPassRows_nil_of_ge (n start step H : Nat)
    (hge : H ≤ start) :
    gifPassRows n start step H = [] := by
  cases n with
  | zero => rfl
  | succ m =>
      have hnot : ¬ start < H := by omega
      simp [gifPassRows, hnot]

private theorem gifCursorRows_pass_aux (h : GifInfo)
    (hint : h.interlaced = 1) (pass : Nat) (hp : pass < 4) :
    ∀ (n y m : Nat), y < h.height → h.height - y ≤ n →
      (pass < 3 ∨ m = 0) →
      gifCursorRows h
        ((gifPassRows n y (gifPassStep pass) h.height).length + m) pass y =
      gifPassRows n y (gifPassStep pass) h.height ++
        gifCursorRows h m
          (gifPassNextState h pass y).1 (gifPassNextState h pass y).2 := by
  intro n
  induction n with
  | zero =>
      intro y m hy hle hpm
      omega
  | succ n ih =>
      intro y m hy hle hpm
      have hcons : gifPassRows (n + 1) y (gifPassStep pass) h.height =
          y :: gifPassRows n (y + gifPassStep pass) (gifPassStep pass) h.height := by
        simp [gifPassRows, hy]
      have hlen : (gifPassRows (n + 1) y (gifPassStep pass) h.height).length =
          1 + (gifPassRows n (y + gifPassStep pass) (gifPassStep pass) h.height).length := by
        rw [hcons, List.length_cons]
        omega
      rw [hlen]
      have hfuel : 1 + (gifPassRows n (y + gifPassStep pass)
            (gifPassStep pass) h.height).length + m =
          ((gifPassRows n (y + gifPassStep pass)
            (gifPassStep pass) h.height).length + m) + 1 := by omega
      rw [hfuel]
      rw [gifCursorRows]
      rw [hcons]
      have htail : gifCursorRows h m
          (gifPassNextState h pass y).1 (gifPassNextState h pass y).2 =
          gifCursorRows h m
            (gifPassNextState h pass y).1 (gifPassNextState h pass y).2 := rfl
      by_cases hlt : y + gifPassStep pass < h.height
      · have hrow := gifRowAdvance_continue h pass y hint hlt
        rw [hrow]
        have hspos : 0 < gifPassStep pass := gifPassStep_pos pass
        have hle' : h.height - (y + gifPassStep pass) ≤ n := by omega
        have hih := ih (y + gifPassStep pass) m hlt hle' hpm
        rw [hih]
        by_cases hm0 : m = 0
        · subst m
          simp [gifCursorRows, List.cons_append]
        · have hp3 : pass < 3 := by
            rcases hpm with h | h
            · exact h
            · contradiction
          have hnextEq : gifPassNextState h pass (y + gifPassStep pass) =
              gifPassNextState h pass y := by
            rcases (show pass = 0 ∨ pass = 1 ∨ pass = 2 by omega)
              with rfl | rfl | rfl
            · simp [gifPassNextState]
            · simp [gifPassNextState]
            · simp [gifPassNextState]
          rw [hnextEq]
          simp [List.cons_append]
      · have hge : h.height ≤ y + gifPassStep pass := by omega
        have hrow := gifRowAdvance_overflow h pass y hp hy hint hge
        rw [hrow]
        have htailnil : gifPassRows n (y + gifPassStep pass)
            (gifPassStep pass) h.height = [] :=
          gifPassRows_nil_of_ge n (y + gifPassStep pass) (gifPassStep pass) h.height hge
        rw [htailnil]
        simp [List.cons_append]

private theorem gifCursorRows_noninterlaced (h : GifInfo)
    (hint : ¬ h.interlaced = 1) :
    ∀ (n pass y : Nat),
      gifCursorRows h n pass y = (List.range n).map (fun i => y + i) := by
  intro n
  induction n with
  | zero =>
      intro pass y
      simp [gifCursorRows]
  | succ n ih =>
      intro pass y
      rw [gifCursorRows]
      rw [gifRowAdvance_noninterlaced h pass y hint]
      rw [ih pass (y + 1)]
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      omega

private theorem gifCursorRows_interlaced (h : GifInfo) (hint : h.interlaced = 1) :
    gifCursorRows h h.height 0 0 = gifInterlaceRows h := by
  let P0 := gifPassRows h.height 0 8 h.height
  let P1 := gifPassRows h.height 4 8 h.height
  let P2 := gifPassRows h.height 2 4 h.height
  let P3 := gifPassRows h.height 1 2 h.height
  by_cases h4 : 4 < h.height
  · have h2 : 2 < h.height := by omega
    have h1 : 1 < h.height := by omega
    have hsum : P0.length + (P1.length + (P2.length + P3.length)) = h.height := by
      rw [← gifInterlaceRows_length h]
      simp [gifInterlaceRows, P0, P1, P2, P3, List.length_append]
    rw [← hsum]
    dsimp only [P0, P1, P2, P3]
    have hP0 := gifCursorRows_pass_aux h hint 0 (by omega) h.height 0
      ((gifPassRows h.height 4 8 h.height).length +
        ((gifPassRows h.height 2 4 h.height).length +
          (gifPassRows h.height 1 2 h.height).length))
      (by omega) (by omega) (by omega)
    have hstep0 : gifPassStep 0 = 8 := rfl
    rw [hstep0] at hP0
    rw [hP0]
    have hst0 : gifPassNextState h 0 0 = (1, 4) := by
      simp [gifPassNextState, h4]
    rw [hst0]
    have hP1 := gifCursorRows_pass_aux h hint 1 (by omega) h.height 4
      ((gifPassRows h.height 2 4 h.height).length +
        (gifPassRows h.height 1 2 h.height).length)
      (by omega) (by omega) (by omega)
    have hstep1 : gifPassStep 1 = 8 := rfl
    rw [hstep1] at hP1
    rw [hP1]
    have hst1 : gifPassNextState h 1 4 = (2, 2) := by
      simp [gifPassNextState, h2]
    rw [hst1]
    have hP2 := gifCursorRows_pass_aux h hint 2 (by omega) h.height 2
      (gifPassRows h.height 1 2 h.height).length (by omega) (by omega) (by omega)
    have hstep2 : gifPassStep 2 = 4 := rfl
    rw [hstep2] at hP2
    rw [hP2]
    have hst2 : gifPassNextState h 2 2 = (3, 1) := by
      simp [gifPassNextState, h1]
    rw [hst2]
    have hP3 := gifCursorRows_pass_aux h hint 3 (by omega) h.height 1
      0 (by omega) (by omega) (by omega)
    have hstep3 : gifPassStep 3 = 2 := rfl
    rw [hstep3] at hP3
    simp only [Prod.fst, Prod.snd, Nat.add_zero] at hP3 ⊢
    rw [hP3]
    simp [gifCursorRows]
    simp [gifInterlaceRows, P0, P1, P2, P3, gifPassStep, List.append_assoc]
  · have hle4 : h.height ≤ 4 := by omega
    have hcases : h.height = 0 ∨ h.height = 1 ∨ h.height = 2 ∨ h.height = 3 ∨
        h.height = 4 := by omega
    rcases hcases with hH | hH | hH | hH | hH
    · simp [gifCursorRows, gifInterlaceRows, gifPassRows, hH]
    · simp [gifCursorRows, gifInterlaceRows, gifPassRows, gifRowAdvance,
        gifPassAdvance, gifPassAdvanceGo, gifPassStep, gifPassStart, hint, hH]
    · simp [gifCursorRows, gifInterlaceRows, gifPassRows, gifRowAdvance,
        gifPassAdvance, gifPassAdvanceGo, gifPassStep, gifPassStart, hint, hH]
    · simp [gifCursorRows, gifInterlaceRows, gifPassRows, gifRowAdvance,
        gifPassAdvance, gifPassAdvanceGo, gifPassStep, gifPassStart, hint, hH]
    · simp [gifCursorRows, gifInterlaceRows, gifPassRows, gifRowAdvance,
        gifPassAdvance, gifPassAdvanceGo, gifPassStep, gifPassStart, hint, hH]

private theorem gifCursorRunS_rows_aux (h : GifInfo) (hw : 0 < h.width) :
    ∀ (n y pass : Nat),
      gifCursorRunS h (n * h.width) ⟨0, y, pass⟩ =
        ((gifCursorRows h n pass y).flatMap
            (fun yy => (List.range h.width).map (fun x => yy * h.width + x)),
         ⟨0, (gifCursorRowsFinal h n pass y).2,
            (gifCursorRowsFinal h n pass y).1⟩) := by
  intro n
  induction n with
  | zero =>
      intro y pass
      simp [gifCursorRunS, gifCursorRows, gifCursorRowsFinal]
  | succ n ih =>
      intro y pass
      have hf : (n + 1) * h.width = n * h.width + h.width := by
        rw [Nat.succ_mul]
      rw [hf, gifCursorRunS_add, ih y pass]
      dsimp only
      have hrow := gifCursorRunS_row h 0
        (gifCursorRowsFinal h n pass y).2
        (gifCursorRowsFinal h n pass y).1 hw
      have hw0 : h.width - 0 = h.width := Nat.sub_zero h.width
      rw [hw0] at hrow
      rw [hrow]
      have hrows := gifCursorRows_succ h n pass y
      rw [hrows]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_assoc, List.append_nil, List.singleton_append]
      rw [gifCursorRowsFinal_succ]
      simp

private theorem gifCursorRows_scanOrder (h : GifInfo) :
    gifCursorRows h h.height 0 0 =
      if h.interlaced = 1 then gifInterlaceRows h else List.range h.height := by
  by_cases hi : h.interlaced = 1
  · simp [hi, gifCursorRows_interlaced h hi]
  · simp only [hi, Bool.false_eq_true, ite_false]
    simpa using gifCursorRows_noninterlaced h hi h.height 0 0

private theorem gifCursorRows_flatMap (h : GifInfo) :
    (gifCursorRows h h.height 0 0).flatMap
        (fun yy => (List.range h.width).map (fun x => yy * h.width + x)) =
      gifScanOrder h := by
  unfold gifScanOrder
  rw [gifCursorRows_scanOrder h]

theorem gifCursorRunS_scanOrder (h : GifInfo) (hw : 0 < h.width) :
    gifCursorRunS h (h.width * h.height) ⟨0, 0, 0⟩ =
      (gifScanOrder h,
        ⟨0, (gifCursorRowsFinal h h.height 0 0).2,
          (gifCursorRowsFinal h h.height 0 0).1⟩) := by
  rw [Nat.mul_comm h.width h.height]
  rw [gifCursorRunS_rows_aux h hw h.height 0 0]
  rw [gifCursorRows_flatMap h]

theorem gifCursorRunS_length (h : GifInfo) : ∀ (n : Nat) (c : GifCursor),
    (gifCursorRunS h n c).1.length = n
  | 0, c => rfl
  | n + 1, c => by
      simp [gifCursorRunS, gifCursorRunS_length h n]

theorem gifCursorRunS_prefix (h : GifInfo) (hw : 0 < h.width) (k : Nat)
    (hk : k ≤ h.width * h.height) :
    (gifCursorRunS h k ⟨0, 0, 0⟩).1 = (gifScanOrder h).take k := by
  let N := h.width * h.height
  let r1 := gifCursorRunS h k ⟨0, 0, 0⟩
  let r2 := gifCursorRunS h (N - k) r1.2
  have hsum : k + (N - k) = N := by omega
  have hadd := gifCursorRunS_add h k (N - k) ⟨0, 0, 0⟩
  rw [hsum, gifCursorRunS_scanOrder h hw] at hadd
  have hlist : gifScanOrder h = r1.1 ++ r2.1 := by
    have h := hadd
    simp only [r1, r2] at h
    exact congrArg Prod.fst h
  have hlen : r1.1.length = k := gifCursorRunS_length h k _
  calc (gifCursorRunS h k ⟨0, 0, 0⟩).1 = r1.1 := rfl
    _ = (gifScanOrder h).take k := by
        rw [hlist, ← hlen, List.take_left]

theorem gifScanOrder_getD_cursor (h : GifInfo) (hw : 0 < h.width) (k : Nat)
    (hk : k < h.width * h.height) :
    (gifScanOrder h).getD k 0 =
      gifCursorDest h (gifCursorRunS h k ⟨0, 0, 0⟩).2 := by
  let N := h.width * h.height
  let r1 := gifCursorRunS h k ⟨0, 0, 0⟩
  let r2 := gifCursorRunS h (N - k) r1.2
  have hsum : k + (N - k) = N := by omega
  have hadd := gifCursorRunS_add h k (N - k) ⟨0, 0, 0⟩
  rw [hsum, gifCursorRunS_scanOrder h hw] at hadd
  have hlist : gifScanOrder h = r1.1 ++ r2.1 := by
    have h := hadd
    simp only [r1, r2] at h
    exact congrArg Prod.fst h
  have hlen : r1.1.length = k := gifCursorRunS_length h k _
  have hget : (gifScanOrder h).getD k 0 = r2.1.getD 0 0 := by
    rw [hlist]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, hlen]
  obtain ⟨m, hm⟩ : ∃ m, N - k = m + 1 := ⟨N - k - 1, by omega⟩
  have hr2 : r2 = gifCursorRunS h (m + 1) r1.2 := by
    simp [r2, hm]
  rw [hget, hr2]
  change (gifCursorRunS h (m + 1) r1.2).1.getD 0 0 = gifCursorDest h r1.2
  rfl

private theorem gifPassRows_mem_lt (n start step H y : Nat)
    (hy : y ∈ gifPassRows n start step H) : y < H := by
  induction n generalizing start with
  | zero => cases hy
  | succ n ih =>
      by_cases hs : start < H
      · simp [gifPassRows, hs] at hy
        rcases hy with h | h
        · omega
        · exact ih (start + step) h
      · simp [gifPassRows, hs] at hy

private theorem gifInterlaceRows_mem_lt (h : GifInfo) (y : Nat)
    (hy : y ∈ gifInterlaceRows h) : y < h.height := by
  simp only [gifInterlaceRows, List.mem_append] at hy
  rcases hy with (((h₁ | h₂) | h₃) | h₄)
  · exact gifPassRows_mem_lt h.height 0 8 h.height y h₁
  · exact gifPassRows_mem_lt h.height 4 8 h.height y h₂
  · exact gifPassRows_mem_lt h.height 2 4 h.height y h₃
  · exact gifPassRows_mem_lt h.height 1 2 h.height y h₄

private theorem gifScanOrder_mem_lt (h : GifInfo) (d : Nat)
    (hd : d ∈ gifScanOrder h) : d < h.width * h.height := by
  rw [gifScanOrder] at hd
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hd
  rcases hd with ⟨y, hy, x, hx, rfl⟩
  have hyLt : y < h.height := by
    by_cases hi : h.interlaced = 1
    · simp [hi] at hy
      exact gifInterlaceRows_mem_lt h y hy
    · simp [hi] at hy
      exact hy
  have h1 : y * h.width + x < (y + 1) * h.width := by
    rw [Nat.succ_mul]
    omega
  have h2 : (y + 1) * h.width ≤ h.height * h.width :=
    Nat.mul_le_mul_right h.width (by omega)
  have hcomm : h.height * h.width = h.width * h.height := Nat.mul_comm _ _
  omega

private theorem getD_eq_getElem_of_lt {α : Type} (l : List α) (d : α) {i : Nat}
    (hi : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD]
  have hs : l[i]? = some l[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  rw [hs]
  rfl

theorem gifScanOrder_getD_lt (h : GifInfo) (k : Nat)
    (hk : k < h.width * h.height) :
    (gifScanOrder h).getD k 0 < h.width * h.height := by
  have hi : k < (gifScanOrder h).length := by
    rw [gifScanOrder_length]
    exact hk
  have hget := getD_eq_getElem_of_lt (gifScanOrder h) 0 hi
  rw [hget]
  exact gifScanOrder_mem_lt h _ (List.mem_of_getElem rfl)

theorem gifCursorRunS_x_lt_any (h : GifInfo) (hw : 0 < h.width) :
    ∀ (k : Nat) (c : GifCursor), c.x < h.width →
      (gifCursorRunS h k c).2.x < h.width
  | 0, c, hc => by simpa [gifCursorRunS] using hc
  | k + 1, c, hc => by
      have hstep : (gifCursorStep h c).x < h.width := by
        unfold gifCursorStep
        by_cases hcont : c.x + 1 < h.width
        · simp [hcont]
        · simp [hcont]; exact hw
      exact gifCursorRunS_x_lt_any h hw k (gifCursorStep h c) hstep

theorem gifCursorRunS_x_lt (h : GifInfo) (hw : 0 < h.width) (k : Nat) :
    (gifCursorRunS h k ⟨0, 0, 0⟩).2.x < h.width :=
  gifCursorRunS_x_lt_any h hw k ⟨0, 0, 0⟩ hw

theorem gifCursorRunS_final_succ (h : GifInfo) :
    ∀ (k : Nat) (c : GifCursor),
      (gifCursorRunS h (k + 1) c).2 = gifCursorStep h (gifCursorRunS h k c).2
  | 0, c => rfl
  | k + 1, c => by
      have ih := gifCursorRunS_final_succ h k (gifCursorStep h c)
      change (gifCursorRunS h (k + 1) (gifCursorStep h c)).2 =
        gifCursorStep h (gifCursorRunS h (k + 1) c).2
      rw [ih]
      rfl

theorem gifCursorRunS_bounds (h : GifInfo) (hw : 0 < h.width) (k : Nat)
    (hk : k < h.width * h.height) :
    let c := (gifCursorRunS h k ⟨0, 0, 0⟩).2
    c.x < h.width ∧ c.y < h.height := by
  refine ⟨gifCursorRunS_x_lt h hw k, ?_⟩
  have hd := gifScanOrder_getD_cursor h hw k hk
  have hlt := gifScanOrder_getD_lt h k hk
  rw [hd, gifCursorDest] at hlt
  apply Nat.lt_of_not_ge
  intro hyge
  have hle : h.height * h.width ≤ (gifCursorRunS h k ⟨0, 0, 0⟩).2.y * h.width :=
    Nat.mul_le_mul_right h.width hyge
  have hcomm : h.width * h.height = h.height * h.width := Nat.mul_comm _ _
  omega

/-- The RGBA output of size `outputSize`, placing each stream index at its
    scan destination. -/
def gifPixels (d : List UInt8) (h : GifInfo) (idxs : List Nat) : List UInt8 :=
  (gifScanOrder h).zip idxs |>.foldl
    (fun buf (di, idx) => write4 buf (di * 4) (gifPixel d h idx))
    (List.replicate h.outputSize 0)

/-- Prefix fold used to state the emitter invariant: starting from `buf`,
    write the pixel pair `(dest, idx)` for each zipped entry. -/
def gifPixelsFold (d : List UInt8) (h : GifInfo) (buf : List UInt8)
    (pairs : List (Nat × Nat)) : List UInt8 :=
  pairs.foldl (fun buf (di, idx) => write4 buf (di * 4) (gifPixel d h idx)) buf

theorem gifPixels_eq_fold (d : List UInt8) (h : GifInfo) (idxs : List Nat) :
    gifPixels d h idxs =
      gifPixelsFold d h (List.replicate h.outputSize 0) ((gifScanOrder h).zip idxs) := rfl

private theorem gifPixelsFold_length (d : List UInt8) (h : GifInfo) (buf : List UInt8)
    (pairs : List (Nat × Nat)) :
    (gifPixelsFold d h buf pairs).length = buf.length := by
  induction pairs generalizing buf with
  | nil => rfl
  | cons p ps ih =>
      rw [gifPixelsFold, List.foldl_cons]
      change (gifPixelsFold d h (write4 buf (p.1 * 4) (gifPixel d h p.2)) ps).length =
        buf.length
      rw [ih, write4_length]

theorem gifPixels_length (d : List UInt8) (h : GifInfo) (idxs : List Nat) :
    (gifPixels d h idxs).length = h.outputSize := by
  rw [gifPixels_eq_fold, gifPixelsFold_length]
  simp

private theorem zip_take_length_eq {α β : Type} (a : List α) (b : List β)
    (h : b.length ≤ a.length) :
    a.zip b = (a.take b.length).zip b := by
  induction b generalizing a with
  | nil => simp
  | cons x xs ih =>
      cases a with
      | nil => simp at h
      | cons y ys =>
          simp only [List.zip_cons_cons, List.length_cons, List.take_succ_cons]
          congr 1
          exact ih ys (by simp at h; omega)

theorem gifPixels_snoc (d : List UInt8) (h : GifInfo) (idxs : List Nat) (idx : Nat)
    (hk : idxs.length < (gifScanOrder h).length) :
    gifPixels d h (idxs ++ [idx]) =
      write4 (gifPixels d h idxs)
        ((gifScanOrder h).getD idxs.length 0 * 4) (gifPixel d h idx) := by
  let k := idxs.length
  have hkL : k < (gifScanOrder h).length := hk
  have hlenTake : ((gifScanOrder h).take k).length = idxs.length := by
    simp [k]; omega
  have hsplit : (gifScanOrder h).zip (idxs ++ [idx]) =
      ((gifScanOrder h).take k).zip idxs ++ ((gifScanOrder h).drop k).zip [idx] := by
    have hL : gifScanOrder h =
        (gifScanOrder h).take k ++ (gifScanOrder h).drop k :=
      (List.take_append_drop k (gifScanOrder h)).symm
    calc (gifScanOrder h).zip (idxs ++ [idx])
        = ((gifScanOrder h).take k ++ (gifScanOrder h).drop k).zip (idxs ++ [idx]) :=
            congrArg (fun X => X.zip (idxs ++ [idx])) hL
      _ = ((gifScanOrder h).take k).zip idxs ++
            ((gifScanOrder h).drop k).zip [idx] := List.zip_append hlenTake
  have hzip1 : ((gifScanOrder h).take k).zip idxs = (gifScanOrder h).zip idxs := by
    rw [← zip_take_length_eq (gifScanOrder h) idxs (Nat.le_of_lt hk)]
  have hdrop : (gifScanOrder h).drop k =
      (gifScanOrder h).getD k 0 :: (gifScanOrder h).drop (k + 1) := by
    have hnon : (gifScanOrder h).drop k ≠ [] := by
      intro h0
      exact Nat.not_lt_of_ge (List.drop_eq_nil_iff.mp h0) hkL
    cases hd : (gifScanOrder h).drop k with
    | nil => exact absurd hd hnon
    | cons y ys =>
        have hget : (gifScanOrder h).getD k 0 = y := by
          have hthis : ((gifScanOrder h).drop k).getD 0 0 = y := by simp [hd]
          have hLk : ((gifScanOrder h).drop k).getD 0 0 =
              (gifScanOrder h).getD k 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
            simp
          exact hLk.symm.trans hthis
        have ht : (gifScanOrder h).drop (k + 1) = ys := by
          have h2 := congrArg (fun l => l.drop 1) hd
          rw [List.drop_drop] at h2
          simpa using h2
        rw [hget, ht]
  have hzip2 : ((gifScanOrder h).drop k).zip [idx] =
      [((gifScanOrder h).getD k 0, idx)] := by
    rw [hdrop]
    simp
  unfold gifPixels
  rw [hsplit, List.foldl_append, hzip1, hzip2]
  simp [k]

/-- A buffer shorter than the 13-byte header is a signature error. -/
theorem gifHeader_short (size : Nat) (d : List UInt8) (h : size < 13) :
    gifHeader size d = .error 1 := by
  unfold gifHeader
  have hc : (size < 13 ∨ !gifSigOK d) = true := by simp [h]
  simp only [hc, ite_true]
  rfl

/-- Its C code. -/
theorem gifHeaderCode_short (size : Nat) (d : List UInt8) (h : size < 13) :
    gifHeaderCode size d = 1 := by
  unfold gifHeaderCode
  rw [gifHeader_short size d h]

/-- A non-`GIF87a`/`GIF89a` signature is error 1 (for a full header length). -/
theorem gifHeader_sig (size : Nat) (d : List UInt8) (h : 13 ≤ size) (hsig : gifSigOK d = false) :
    gifHeader size d = .error 1 := by
  unfold gifHeader
  have hlt : ¬ size < 13 := by omega
  have hc : (size < 13 ∨ !gifSigOK d) = true := by simp [hlt, hsig]
  simp only [hc, ite_true]
  rfl

/-- Full signature accepted but a zero logical-screen dimension is error 2. -/
theorem gifHeader_dims (size : Nat) (d : List UInt8) (h13 : 13 ≤ size)
    (hsig : gifSigOK d = true) (hzero : rd16le d 6 = 0 ∨ rd16le d 8 = 0) :
    gifHeader size d = .error 2 := by
  unfold gifHeader
  have hlt : ¬ size < 13 := by omega
  simp only [hlt, hsig, Bool.not_true, or_false, if_false, hzero, if_true]
  rfl

/-- Its C code. -/
theorem gifHeaderCode_dims (size : Nat) (d : List UInt8) (h13 : 13 ≤ size)
    (hsig : gifSigOK d = true) (hzero : rd16le d 6 = 0 ∨ rd16le d 8 = 0) :
    gifHeaderCode size d = 2 := by
  unfold gifHeaderCode
  rw [gifHeader_dims size d h13 hsig hzero]

/-- No global colour table (MSB clear) => zero entries. -/
theorem gifTableEntries_zero (p : Nat) (h : p &&& 0x80 = 0) : gifTableEntries p = 0 := by
  simp [gifTableEntries, h]

/-- MSB set => `2 ^ ((p &&& 7) + 1)` entries. -/
theorem gifTableEntries_val (p : Nat) (h : p &&& 0x80 ≠ 0) :
    gifTableEntries p = 2 ^ ((p &&& 0x07) + 1) := by
  simp [gifTableEntries, h]

/-- MSB set => a non-zero entry count. -/
theorem gifTableEntries_pos (p : Nat) (h : p &&& 0x80 ≠ 0) : 0 < gifTableEntries p := by
  rw [gifTableEntries_val p h]
  exact Nat.pow_pos (by decide)

/-- With `size = 13`, a valid header with no global colour table has no room
    to walk any block, so `gifHeader` reports no image (20). -/
theorem gifHeader_noimage (d : List UInt8) (hsig : gifSigOK d = true)
    (hw : rd16le d 6 ≠ 0) (hh : rd16le d 8 ≠ 0)
    (hlo : gifTableEntries (byteAt d 10) = 0) :
    gifHeader 13 d = .error 20 := by
  have h13 : ¬ (13 : Nat) < 13 := by decide
  have hw0 : ¬ (rd16le d 6 = 0) := hw
  have hh0 : ¬ (rd16le d 8 = 0) := hh
  simp [gifHeader, h13, hsig, hw0, hh0, hlo, gifFindImage]

/-- Its C code. -/
theorem gifHeaderCode_noimage (d : List UInt8) (hsig : gifSigOK d = true)
    (hw : rd16le d 6 ≠ 0) (hh : rd16le d 8 ≠ 0)
    (hlo : gifTableEntries (byteAt d 10) = 0) :
    gifHeaderCode 13 d = 20 := by
  unfold gifHeaderCode
  rw [gifHeader_noimage d hsig hw hh hlo]

/-- Signature projections: a `gifSigOK` hypothesis yields each byte fact. -/
theorem gifSigOK_b0 (d : List UInt8) (h : gifSigOK d = true) : byteAt d 0 = 0x47 := by
  simp only [gifSigOK, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.1
theorem gifSigOK_b1 (d : List UInt8) (h : gifSigOK d = true) : byteAt d 1 = 0x49 := by
  simp only [gifSigOK, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.2.1
theorem gifSigOK_b2 (d : List UInt8) (h : gifSigOK d = true) : byteAt d 2 = 0x46 := by
  simp only [gifSigOK, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.2.2.1
theorem gifSigOK_b3 (d : List UInt8) (h : gifSigOK d = true) : byteAt d 3 = 0x38 := by
  simp only [gifSigOK, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.2.2.2.1
theorem gifSigOK_b4 (d : List UInt8) (h : gifSigOK d = true) :
    byteAt d 4 = 0x37 ∨ byteAt d 4 = 0x39 := by
  simp only [gifSigOK, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.2.2.2.2.1
theorem gifSigOK_b5 (d : List UInt8) (h : gifSigOK d = true) : byteAt d 5 = 0x61 := by
  simp only [gifSigOK, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.2.2.2.2.2

/-- Global-colour-table overflow is error 3. -/
theorem gifHeader_gct (size : Nat) (d : List UInt8) (h13 : 13 ≤ size)
    (hsig : gifSigOK d = true) (hw : rd16le d 6 ≠ 0) (hh : rd16le d 8 ≠ 0)
    (hmsb : byteAt d 10 &&& 0x80 ≠ 0)
    (hsm : sizeMulOK (gifTableEntries (byteAt d 10)) 3 = true)
    (hover : 13 + gifTableEntries (byteAt d 10) * 3 > size) :
    gifHeader size d = .error 3 := by
  have hlt : ¬ size < 13 := by omega
  have hw0 : ¬ (rd16le d 6 = 0) := hw
  have hh0 : ¬ (rd16le d 8 = 0) := hh
  have hne : gifTableEntries (byteAt d 10) ≠ 0 := Nat.pos_iff_ne_zero.mp (gifTableEntries_pos _ hmsb)
  simp [gifHeader, hlt, hsig, hw0, hh0, hne, hsm, hover] <;> rfl

/-- Its C code. -/
theorem gifHeaderCode_gct (size : Nat) (d : List UInt8) (h13 : 13 ≤ size)
    (hsig : gifSigOK d = true) (hw : rd16le d 6 ≠ 0) (hh : rd16le d 8 ≠ 0)
    (hmsb : byteAt d 10 &&& 0x80 ≠ 0)
    (hsm : sizeMulOK (gifTableEntries (byteAt d 10)) 3 = true)
    (hover : 13 + gifTableEntries (byteAt d 10) * 3 > size) :
    gifHeaderCode size d = 3 := by
  unfold gifHeaderCode
  rw [gifHeader_gct size d h13 hsig hw hh hmsb hsm hover]

/-- A one-step terminal image-descriptor success for `gifFindImage`. -/
theorem gifFindImage_desc_ok (n : Nat) (d : List UInt8) (size gctOff gctEntries tIdx hasT off iw ih ipacked
    lEntries cOff cEntries afterTable : Nat)
    (hlt : off < size) (h2c : byteAt d off = 0x2c) (hdesc : off + 10 ≤ size)
    (hiw : rd16le d (off + 5) = iw) (hih : rd16le d (off + 7) = ih)
    (hip : byteAt d (off + 9) = ipacked)
    (hle : lEntries = gifTableEntries ipacked)
    (hcoff : cOff = if lEntries = 0 then gctOff else off + 10)
    (hcent : cEntries = if lEntries = 0 then gctEntries else lEntries)
    (hafter : afterTable = if lEntries = 0 then off + 10 else off + 10 + lEntries * 3)
    (hdims : ¬ (iw = 0 ∨ ih = 0))
    (hltbl : ¬ (gifTableEntries ipacked ≠ 0 ∧ off + 10 + gifTableEntries ipacked * 3 > size))
    (hcent0 : (if gifTableEntries ipacked = 0 then gctEntries else gifTableEntries ipacked) ≠ 0)
    (hafterLt : (if gifTableEntries ipacked = 0 then off + 10
      else off + 10 + gifTableEntries ipacked * 3) < size) :
    gifFindImage (n + 1) d size gctOff gctEntries tIdx hasT off =
      .ok { width := iw, height := ih, outputSize := iw * ih * 4,
            colorOffset := cOff, colorEntries := cEntries,
            minCodeSize := byteAt d afterTable, dataOffset := afterTable + 1,
            transparentIndex := tIdx, hasTransparent := hasT,
            interlaced := if ipacked &&& 0x40 ≠ 0 then 1 else 0 } := by
  simp [gifFindImage, hlt, h2c, hdesc, hiw, hih, hip, hle, hcoff, hcent, hafter,
    hdims, hltbl, hcent0, hafterLt]

/-- The descriptor fields computed by `gifFindImage` are exactly
    `gifHeader`'s stored layout. -/
theorem gifFindImage_desc_fields (n : Nat) (d : List UInt8) (size gctOff gctEntries tIdx hasT off iw ih ipacked
    lEntries cOff cEntries afterTable : Nat)
    (hlt : off < size) (h2c : byteAt d off = 0x2c) (hdesc : off + 10 ≤ size)
    (hiw : rd16le d (off + 5) = iw) (hih : rd16le d (off + 7) = ih)
    (hip : byteAt d (off + 9) = ipacked)
    (hle : lEntries = gifTableEntries ipacked)
    (hcoff : cOff = if lEntries = 0 then gctOff else off + 10)
    (hcent : cEntries = if lEntries = 0 then gctEntries else lEntries)
    (hafter : afterTable = if lEntries = 0 then off + 10 else off + 10 + lEntries * 3)
    (hdims : ¬ (iw = 0 ∨ ih = 0))
    (hltbl : ¬ (gifTableEntries ipacked ≠ 0 ∧ off + 10 + gifTableEntries ipacked * 3 > size))
    (hcent0 : (if gifTableEntries ipacked = 0 then gctEntries else gifTableEntries ipacked) ≠ 0)
    (hafterLt : (if gifTableEntries ipacked = 0 then off + 10
      else off + 10 + gifTableEntries ipacked * 3) < size) :
    ∃ g : GifInfo, gifFindImage (n + 1) d size gctOff gctEntries tIdx hasT off = .ok g ∧
      g.width = iw ∧ g.height = ih ∧ g.outputSize = iw * ih * 4 ∧
      g.colorOffset = cOff ∧ g.colorEntries = cEntries ∧
      g.dataOffset = afterTable + 1 ∧ g.minCodeSize = byteAt d afterTable ∧
      g.transparentIndex = tIdx ∧ g.hasTransparent = hasT ∧
      g.interlaced = (if ipacked &&& 0x40 ≠ 0 then 1 else 0) := by
  refine ⟨_, gifFindImage_desc_ok n d size gctOff gctEntries tIdx hasT off iw ih ipacked
    lEntries cOff cEntries afterTable hlt h2c hdesc hiw hih hip hle hcoff hcent hafter
    hdims hltbl hcent0 hafterLt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


end NANO
