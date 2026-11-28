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
            if off + 7 ≤ size ∧ byteAt d (off + 2) = 4 then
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

/-- Destination pixel index (`y*width + x`) for each stream position. -/
def gifScanOrder (h : GifInfo) : List Nat :=
  (if h.interlaced = 1 then gifInterlaceRows h else List.range h.height).flatMap
    (fun y => (List.range h.width).map (fun x => y * h.width + x))

/-- Overwrite four bytes at `o`. -/
def write4 (buf : List UInt8) (o : Nat) (px : List UInt8) : List UInt8 :=
  let buf := buf.set o (px.getD 0 0)
  let buf := buf.set (o + 1) (px.getD 1 0)
  let buf := buf.set (o + 2) (px.getD 2 0)
  buf.set (o + 3) (px.getD 3 0)

/-- The RGBA output of size `outputSize`, placing each stream index at its
    scan destination. -/
def gifPixels (d : List UInt8) (h : GifInfo) (idxs : List Nat) : List UInt8 :=
  (gifScanOrder h).zip idxs |>.foldl
    (fun buf (di, idx) => write4 buf (di * 4) (gifPixel d h idx))
    (List.replicate h.outputSize 0)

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
