/-
  Specification of the JPEG loader core (to be `src/nanoimage_jpeg_core.c`).

  This first slice: the `ni_jpeg_info`-bound data, the zigzag order, JPEG
  sign-extension (`ni_extend`), and marker constants. The integer IDCT (a C
  refactor replacing the float `ni_idct_block`), Huffman decode, MCU/upsample
  and YCbCr->RGB compose are added in later slices.
-/
import NANO.Basic
import NANO.Spec

namespace NANO

/-- Decoder geometry carried by `ni_jpeg_info`. -/
structure JpegInfo where
  width : Nat
  height : Nat
  channels : Nat
  precision : Nat
  deriving Repr, DecidableEq

/-- Zigzag coefficient order (`k_zigzag`). -/
def jpegZigzag : List Nat :=
  [0, 1, 8, 16, 9, 2, 3, 10, 17, 24, 32, 25, 18, 11, 4, 5,
   12, 19, 26, 33, 40, 48, 41, 34, 27, 20, 13, 6, 7, 14, 21, 28,
   35, 42, 49, 56, 57, 50, 43, 36, 29, 22, 15, 23, 30, 37, 44, 51,
   58, 59, 52, 45, 38, 31, 39, 46, 53, 60, 61, 54, 47, 55, 62, 63]

def jpegZigzagAt (i : Nat) : Nat := jpegZigzag.getD i 0

/-- JPEG sign extension of a `bits`-wide value (matches `ni_extend`). -/
def jpegExtend (v bits : Nat) : Int :=
  if bits = 0 ∨ bits ≥ 31 then (v : Int)
  else if v < 2 ^ (bits - 1) then (v : Int) - (2 ^ bits - 1) else (v : Int)

/-- JPEG marker bytes. -/
def JpegSOI : Nat := 0xd8
def JpegDQT : Nat := 0xdb
def JpegSOF0 : Nat := 0xc0
def JpegDHT : Nat := 0xc4
def JpegDRI : Nat := 0xdd
def JpegSOS : Nat := 0xda
def JpegEOI : Nat := 0xd9


/-- Header fields the spec exposes for the differential harness. -/
structure JpegHdr where
  width : Nat
  height : Nat
  channels : Nat
  maxH : Nat
  maxV : Nat
  scanOffset : Nat
  deriving Repr, DecidableEq

/-- Accumulated header state while walking markers. -/
structure JpegSt where
  width : Nat := 0
  height : Nat := 0
  channels : Nat := 0
  precision : Nat := 0
  maxH : Nat := 1
  maxV : Nat := 1
  haveQuant : List Bool := List.replicate 4 false
  quant : List (List Nat) := List.replicate 4 (List.replicate 64 0)
  haveHuff : List Bool := List.replicate 8 false
  huffBits : List (List Nat) := List.replicate 8 (List.replicate 16 0)
  huffVals : List (List Nat) := List.replicate 8 (List.replicate 256 0)
  restart : Nat := 0
  haveRestart : Bool := false
  sofIds : List Nat := []
  sofH : List Nat := []
  sofV : List Nat := []
  sofQ : List Nat := []
  nscan : Nat := 0
  scanComp : List Nat := []
  scanDc : List Nat := []
  scanAc : List Nat := []
  scanOffset : Nat := 0
  deriving Repr

/-- Skip a run of `0xFF` fill bytes (fuel = size). -/
def jpegSkipFF : Nat → List UInt8 → Nat → Nat → Nat
  | 0, _, _, off => off
  | n + 1, d, size, off =>
    if off < size ∧ byteAt d off = 0xFF then jpegSkipFF n d size (off + 1) else off

/-- Parse one DQT segment into the state (quant values + have flags). -/
def jpegDQT (d : List UInt8) (sdl off : Nat) (st : JpegSt) : Except Nat JpegSt :=
  let rec go : Nat → Nat → JpegSt → Except Nat JpegSt
    | 0, _, st => .ok st
    | n + 1, p, st =>
      if p < sdl then
        if p + 1 > sdl then .error 18
        else
          let info := byteAt d (off + p)
          let prec := info / 16
          let tid := info % 16
          if tid > 3 ∨ prec ≠ 0 then .error 19
          else if p + 1 + 64 > sdl then .error 20
          else
            let vals := (List.range 64).map (fun i => byteAt d (off + p + 1 + i))
            let st := { st with quant := st.quant.set tid vals }
            let st := { st with haveQuant := st.haveQuant.set tid true }
            go n (p + 1 + 64) st
      else .ok st
  go (sdl + 1) 0 st

/-- Parse one DHT segment into the state (bits/values + have flags). -/
def jpegDHT (d : List UInt8) (sdl off : Nat) (st : JpegSt) : Except Nat JpegSt :=
  let rec go : Nat → Nat → JpegSt → Except Nat JpegSt
    | 0, _, st => .ok st
    | n + 1, p, st =>
      if p < sdl then
        if p + 17 > sdl then .error 25
        else
          let info := byteAt d (off + p)
          let cls := info / 16
          let id := info % 16
          if id > 3 ∨ cls > 1 then .error 26
          else
            let bits := (List.range 16).map (fun i => byteAt d (off + p + 1 + i))
            let count := bits.foldl (fun a b => a + b) 0
            if count = 0 ∨ count > 256 then .error 27
            else if p + 17 + count > sdl then .error 28
            else
              let vals := (List.range count).map (fun i => byteAt d (off + p + 17 + i))
              let idx := cls * 4 + id
              let st := { st with huffBits := st.huffBits.set idx bits }
              let st := { st with huffVals := st.huffVals.set idx vals }
              let st := { st with haveHuff := st.haveHuff.set idx true }
              go n (p + 17 + count) st
      else .ok st
  go (sdl + 1) 0 st

/-- Parse the SOS header; on success fills scan fields and scanOffset, then the
    caller returns OK. -/
def jpegSOS (d : List UInt8) (size off : Nat) (st : JpegSt) : Except Nat JpegSt := do
  if off + 2 > size then throw 2
  let segLen := rd16be d off
  let off2 := off + 2
  if segLen < 6 ∨ off2 + segLen - 2 > size then throw 3
  if st.width = 0 ∨ st.height = 0 ∨ (st.channels ≠ 1 ∧ st.channels ≠ 3) then throw 4
  let nscan := byteAt d off2
  if nscan ≠ st.channels ∨ (nscan ≠ 1 ∧ nscan ≠ 3) then throw 5
  if 1 + nscan * 2 + 3 > segLen - 2 then throw 7
  let rec goC : Nat → Nat → JpegSt → Except Nat JpegSt
    | 0, _, st => .ok st
    | n + 1, c, st =>
      let compId := byteAt d (off2 + 1 + c * 2)
      let sel := byteAt d (off2 + 2 + c * 2)
      let td := sel / 16
      let ta := sel % 16
      let idx? := (st.sofIds.findIdx? (fun x => x = compId))
      match idx? with
      | none => .error 8
      | some sofIdx =>
        if td > 3 ∨ ta > 3 ∨ st.haveHuff.getD td false = false ∨
           st.haveHuff.getD (4 + ta) false = false ∨
           st.haveQuant.getD (st.sofQ.getD sofIdx 0) false = false then .error 8
        else goC n (c + 1) st
  let sp := off2 + 1 + nscan * 2
  if byteAt d sp ≠ 0 ∨ byteAt d (sp + 1) ≠ 63 ∨ byteAt d (sp + 2) ≠ 0 then throw 9
  if st.haveRestart = true ∧ st.restart ≠ 0 then throw 10
  let _st' ← goC nscan 0 st
  let scanComp := (List.range nscan).map (fun c =>
    match st.sofIds.findIdx? (fun x => x = byteAt d (off2 + 1 + c * 2)) with
    | some i => i | none => 255)
  let scanDc := (List.range nscan).map (fun c => byteAt d (off2 + 2 + c * 2) / 16)
  let scanAc := (List.range nscan).map (fun c => byteAt d (off2 + 2 + c * 2) % 16)
  let st := { st with nscan := nscan }
  let st := { st with channels := nscan }
  let st := { st with scanOffset := off2 + (segLen - 2) }
  let st := { st with scanComp := scanComp }
  let st := { st with scanDc := scanDc }
  let st := { st with scanAc := scanAc }
  pure st

/-- Parse one non-SOS segment; returns (new state, next offset). -/
def jpegSeg (d : List UInt8) (size marker off : Nat) (st : JpegSt) :
    Except Nat (JpegSt × Nat) := do
  if off + 2 > size then throw 2
  let segLen := rd16be d off
  let dstart := off + 2
  if segLen < 2 ∨ dstart + segLen - 2 > size then throw 3
  let sdl := segLen - 2
  if marker = 0xDB then
    let st ← jpegDQT d sdl dstart st
    pure (st, dstart + sdl)
  else if marker = 0xC0 then
    if sdl < 6 then throw 21
    let prec := byteAt d dstart
    let hgt := rd16be d (dstart + 1)
    let wid := rd16be d (dstart + 3)
    let ncomp := byteAt d (dstart + 5)
    if prec ≠ 8 ∨ wid = 0 ∨ hgt = 0 then throw 22
    if ncomp ≠ 1 ∧ ncomp ≠ 3 then throw 6
    if sdl < 6 + 3 * ncomp then throw 23
    let ids := (List.range ncomp).map (fun i => byteAt d (dstart + 6 + i * 3))
    let hs := (List.range ncomp).map (fun i => byteAt d (dstart + 7 + i * 3) / 16)
    let vs := (List.range ncomp).map (fun i => byteAt d (dstart + 7 + i * 3) % 16)
    let qs := (List.range ncomp).map (fun i => byteAt d (dstart + 8 + i * 3))
    if (List.range ncomp).any (fun i => qs.getD i 0 > 3 ∨ hs.getD i 0 = 0 ∨ vs.getD i 0 = 0 ∨
          hs.getD i 0 > 2 ∨ vs.getD i 0 > 2) then throw 24
    let mh := hs.foldl max 1
    let mv := vs.foldl max 1
    let st := { st with width := wid }
    let st := { st with height := hgt }
    let st := { st with precision := prec }
    let st := { st with channels := (if st.channels = 0 then ncomp else st.channels) }
    let st := { st with sofIds := ids }
    let st := { st with sofH := hs }
    let st := { st with sofV := vs }
    let st := { st with sofQ := qs }
    let st := { st with maxH := mh }
    let st := { st with maxV := mv }
    pure (st, dstart + sdl)
  else if marker = 0xC4 then
    let st ← jpegDHT d sdl dstart st
    pure (st, dstart + sdl)
  else if marker = 0xDD then
    if sdl ≠ 2 then throw 30
    pure ({ st with restart := rd16be d dstart, haveRestart := true }, dstart + sdl)
  else if (marker ≥ 0xC1 ∧ marker ≤ 0xCF ∧ marker ≠ 0xC4 ∧ marker ≠ 0xC8 ∧
           marker ≠ 0xCC) ∨ marker = 0xC2 then throw 31
  else pure (st, dstart + sdl)

def jpegHeaderLoop : Nat → List UInt8 → Nat → Nat → JpegSt → Except Nat JpegSt
  | 0, _, _, _, _ => .error 32
  | n + 1, d, size, off, st =>
    if off + 1 < size then
      let off1 := jpegSkipFF (size + 1) d size off
      if off1 < size then
        let marker := byteAt d off1
        let off2 := off1 + 1
        if marker = 0xD9 then .error 32
        else if marker = 0xDA then jpegSOS d size off2 st
        else
          match jpegSeg d size marker off2 st with
          | .error e => .error e
          | .ok (st', noff) => jpegHeaderLoop n d size noff st'
      else .error 32
    else .error 32

/-- The header verdict (spec). Errors mirror `NI_JPEG_ERR_*`. -/
def jpegHeaderSt (size : Nat) (d : List UInt8) : Except Nat JpegSt := do
  if size < 4 ∨ byteAt d 0 ≠ 0xFF ∨ byteAt d 1 ≠ 0xD8 then throw 1
  jpegHeaderLoop (size + 1) d size 2 {}

def jpegHeader (size : Nat) (d : List UInt8) : Except Nat JpegHdr := do
  let st ← jpegHeaderSt size d
  pure { width := st.width, height := st.height, channels := st.channels,
         maxH := st.maxH, maxV := st.maxV, scanOffset := st.scanOffset }


/-- Fixed-point cos table (scale 2^12), index `f*8+p`. -/
def jpegCosTab : List Int :=
  [4096, 4096, 4096, 4096, 4096, 4096, 4096, 4096,
  4017, 3406, 2276, 799, -799, -2276, -3406, -4017,
  3784, 1567, -1567, -3784, -3784, -1567, 1567, 3784,
  3406, -799, -4017, -2276, 2276, 4017, 799, -3406,
  2896, -2896, -2896, 2896, 2896, -2896, -2896, 2896,
  2276, -4017, 799, 3406, -3406, -799, 4017, -2276,
  1567, -3784, 3784, -1567, -1567, 3784, -3784, 1567,
  799, -2276, 3406, -4017, 4017, -3406, 2276, -799]

def jpegCos (f p : Nat) : Int := jpegCosTab.getD (f * 8 + p) 0

def jpegC (f : Nat) : Int := if f = 0 then 2896 else 4096

/-- Arithmetic right shift on Int (floor division by 2^n), matching C `>>`. -/
def jpegAshr (x : Int) (n : Nat) : Int := x / (2 : Int) ^ n

def jpegClamp (x : Int) : UInt8 :=
  (clampU8 x).toUInt8

theorem jpegClamp_toNat (x : Int) : (jpegClamp x).toNat = clampU8 x := by
  unfold jpegClamp clampU8
  simp [Nat.toUInt8, Nat.mod_eq_of_lt (by omega : (min 255 (max 0 x)).toNat < 256)]

/-- First-pass dot product for one temporary coefficient. -/
def jpegIdctAccIn (inp : List Int) (u y : Nat) : Int :=
  (List.range 8).foldl
    (fun acc v => acc + jpegC v * inp.getD (v * 8 + u) 0 * jpegCos v y) 0

/-- Second-pass dot product for one output sample. -/
def jpegIdctAccTmp (tmp : List Int) (y x : Nat) : Int :=
  (List.range 8).foldl
    (fun acc u => acc + jpegC u * tmp.getD (u * 8 + y) 0 * jpegCos u x) 0

/-- The 64 fixed-point intermediate coefficients, in `u*8+y` order. -/
def jpegIdctTmpList (inp : List Int) : List Int :=
  (List.range 64).map (fun uy =>
    let u := uy / 8
    let y := uy % 8
    jpegAshr (jpegIdctAccIn inp u y) 12)

/-- Rounding, level shift, and clamping for one second-pass result. -/
def jpegIdctFinish (s : Int) : UInt8 :=
  jpegClamp (jpegAshr (s + (2 : Int) ^ 37) 38 + 128)

/-- Integer 8x8 IDCT mirroring `ni_jpeg_idct_block` (separable, two-pass). -/
def jpegIdct (inp : List Int) : List UInt8 :=
  let tmp := jpegIdctTmpList inp
  (List.range 64).map (fun yx =>
    let y := yx / 8
    let x := yx % 8
    jpegIdctFinish (jpegIdctAccTmp tmp y x))

theorem jpegIdctTmpList_length (inp : List Int) : (jpegIdctTmpList inp).length = 64 := by
  simp [jpegIdctTmpList]

theorem jpegIdct_length (inp : List Int) : (jpegIdct inp).length = 64 := by
  simp [jpegIdct]


/-- Bit-reader state over the scan payload. -/
structure JBr where
  bytePos : Nat := 0
  bitbuf : Nat := 0
  bitcount : Nat := 0

/-- Fill the bit buffer to at least `need` bits (mirrors `ni_jpeg_br_fill`). -/
def jpegBrFill (ent : List UInt8) (esize : Nat) (need : Nat) (br : JBr) : Option JBr :=
  let rec go : Nat → JBr → Option JBr
    | 0, _ => none
    | n + 1, br =>
      if br.bitcount ≥ need then some br
      else if br.bytePos ≥ esize then none
      else
        let b := byteAt ent br.bytePos
        let br1 := { br with bytePos := br.bytePos + 1 }
        if b = 0xFF then
          if br1.bytePos ≥ esize then none
          else if byteAt ent br1.bytePos = 0 then
            let br2 := { br1 with bytePos := br1.bytePos + 1 }
            go n { br2 with bitbuf := br2.bitbuf * 256 + b, bitcount := br2.bitcount + 8 }
          else none
        else
          go n { br1 with bitbuf := br1.bitbuf * 256 + b, bitcount := br1.bitcount + 8 }
  go (esize + 2) br

/-- Read `bits` bits (mirrors `ni_jpeg_br_get_bits`). -/
def jpegGetBits (ent : List UInt8) (esize : Nat) (bits : Nat) (br : JBr) :
    Option (Nat × JBr) :=
  if bits = 0 ∨ bits > 16 then none
  else
    match jpegBrFill ent esize bits br with
    | none => none
    | some br =>
      let bc := br.bitcount - bits
      let val := (br.bitbuf / 2 ^ bc) % 2 ^ bits
      let bitbuf := if bc = 0 then 0 else br.bitbuf % 2 ^ bc
      some (val, { br with bitcount := bc, bitbuf := bitbuf })

/-- Explicit tail-recursive core of the canonical Huffman table build. -/
def jpegBuildHuffGo (bits : List Nat) :
    Nat → Nat → Int → Int → List Int → List Int → List Int →
      List Int × List Int × List Int
  | 0, _, _, _, mn, mx, ptr => (mn, mx, ptr)
  | n + 1, i, code, k, mn, mx, ptr =>
      let bb := (bits.getD (i - 1) 0 : Int)
      if bb = 0 then
        jpegBuildHuffGo bits n (i + 1) (code * 2) k (mn.set i 0) (mx.set i 0xFFFF)
          (ptr.set i (-1))
      else
        jpegBuildHuffGo bits n (i + 1) ((code + bb) * 2) (k + bb)
          (mn.set i code) (mx.set i (code + bb - 1)) (ptr.set i k)

/-- Canonical Huffman min/max/ptr built from counts/values (mirrors the header build). -/
def jpegBuildHuff (bits vals : List Nat) :
    List Int × List Int × List Int :=
  jpegBuildHuffGo bits 16 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
    (List.replicate 17 0)

/-- Decode one Huffman symbol (mirrors `ni_jpeg_decode_huffman`). -/
def jpegHuffDecode (ent : List UInt8) (esize : Nat) (st : JpegSt)
    (tbl : Nat) (br : JBr) : Option (Nat × JBr) :=
  if tbl > 7 ∨ st.haveHuff.getD tbl false = false then none
  else
    let bits := st.huffBits.getD tbl []
    let vals := st.huffVals.getD tbl []
    let (mn, mx, ptr) := jpegBuildHuff bits vals
    let rec go : Nat → Nat → Int → JBr → Option (Nat × JBr)
      | 0, _, _, _ => none
      | n + 1, i, code, br =>
        match jpegGetBits ent esize 1 br with
        | none => none
        | some (bit, br) =>
          let code := code * 2 + (bit : Int)
          let p := ptr.getD i (-1)
          if p < 0 then go n (i + 1) code br
          else if code ≥ mn.getD i 0 ∧ code ≤ mx.getD i 0 then
            some (vals.getD ((p + (code - mn.getD i 0)).toNat) 0, br)
          else go n (i + 1) code br
    go 16 1 0 br

/-- Floor division for a positive divisor (matches C `>>`). -/
def jpegFloorDiv (a : Int) (b : Int) : Int :=
  if b = 0 then 0 else if 0 ≤ a then a / b else -(((-a) + b - 1) / b)

/-- Wrap to int16 like a C `(int16_t)` cast. -/
def jpegWrapI16 (x : Int) : Int :=
  let m := x - jpegFloorDiv x 65536 * 65536
  if m > 32767 then m - 65536 else m

/-- Decoder state threaded through MCU processing. -/
structure DJ where
  br : JBr := {}
  pd0 : Int := 0
  pd1 : Int := 0
  pd2 : Int := 0
  blocks : List Int
  dec : List UInt8

/-- The AC coefficient scan of one block (`ni_jpeg_decode_into_loop1`).
    Fuel `0` is the impossible exhausted-loop case and reports the invalid
    coefficient error `16`; EOB returns `.ok`, ZRL advances `k` by 16, and a
    normal run/size either fails with `15`/`16`/`17` or stores the dequantized
    coefficient and recurses with `k + 1`. -/
def jpegAcLoop (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (qtbl base acTbl : Nat) : Nat → Nat → DJ → Except Nat DJ
  | 0, _, _ => throw 16
  | n + 1, k, dj =>
    if k ≥ 64 then .ok dj
    else
      match jpegHuffDecode ent esize st acTbl dj.br with
      | none => throw 15
      | some (sym, br) =>
        let dj := { dj with br := br }
        if sym = 0 then .ok dj
        else if sym = 0xF0 then jpegAcLoop st ent esize qtbl base acTbl n (k + 16) dj
        else
          let run := sym / 16
          let sz := sym % 16
          let k := k + run
          if k ≥ 64 ∨ sz = 0 ∨ sz > 10 then throw 16
          else
            match jpegGetBits ent esize sz dj.br with
            | none => throw 17
            | some (bval, br) =>
              let ext := jpegExtend bval sz
              let dj := { dj with br := br }
              let qk := ((st.quant.getD qtbl []).getD k 0 : Int)
              let dj := { dj with blocks := dj.blocks.set (base + jpegZigzagAt k) (jpegWrapI16 (ext * qk)) }
              jpegAcLoop st ent esize qtbl base acTbl n (k + 1) dj

/-- Decode one 8x8 block (DC + AC + dequant + IDCT). -/
def jpegDecodeBlock (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (dj : DJ) (c base qtbl dcTbl acTbl : Nat) : Except Nat DJ := do
  let blk := (List.range 64).foldl (fun b k => b.set (base + k) 0) dj.blocks
  let dj := { dj with blocks := blk }
  let r ← match jpegHuffDecode ent esize st dcTbl dj.br with
    | some r => pure r
    | none => throw 12
  let sym := r.1
  let dj := { dj with br := r.2 }
  if sym > 11 then throw 13
  let dj ← if sym = 0 then pure dj
    else
      match jpegGetBits ent esize sym dj.br with
      | none => throw 14
      | some (bval, br) =>
        let ext := jpegExtend bval sym
        let dj := { dj with br := br }
        let dj := if c = 0 then { dj with pd0 := dj.pd0 + ext }
                  else if c = 1 then { dj with pd1 := dj.pd1 + ext }
                  else { dj with pd2 := dj.pd2 + ext }
        pure dj
  let pdc := if c = 0 then dj.pd0 else if c = 1 then dj.pd1 else dj.pd2
  if pdc < -32768 ∨ pdc > 32767 then throw 13
  let q0 := ((st.quant.getD qtbl []).getD 0 0 : Int)
  let dj := { dj with blocks := dj.blocks.set base (jpegWrapI16 (pdc * q0)) }
  let dj ← jpegAcLoop st ent esize qtbl base acTbl 128 1 dj
  let inp := (List.range 64).map (fun i => dj.blocks.getD (base + i) 0)
  let out := jpegIdct inp
  let dec := (List.range 64).foldl (fun b i => b.set (base + i) (out.getD i 0)) dj.dec
  pure { dj with dec := dec }

/-- Definitional equality witnessing that `jpegDecodeBlock` uses the extracted
    top-level `jpegAcLoop` (so the refactor preserves the old behaviour). -/
theorem jpegDecodeBlock_acLoop_eq (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (dj : DJ) (c base qtbl dcTbl acTbl : Nat) :
    jpegDecodeBlock st ent esize dj c base qtbl dcTbl acTbl =
      (do
        let blk := (List.range 64).foldl (fun b k => b.set (base + k) 0) dj.blocks
        let dj := { dj with blocks := blk }
        let r ← match jpegHuffDecode ent esize st dcTbl dj.br with
          | some r => pure r
          | none => throw 12
        let sym := r.1
        let dj := { dj with br := r.2 }
        if sym > 11 then throw 13
        let dj ← if sym = 0 then pure dj
          else
            match jpegGetBits ent esize sym dj.br with
            | none => throw 14
            | some (bval, br) =>
              let ext := jpegExtend bval sym
              let dj := { dj with br := br }
              let dj := if c = 0 then { dj with pd0 := dj.pd0 + ext }
                        else if c = 1 then { dj with pd1 := dj.pd1 + ext }
                        else { dj with pd2 := dj.pd2 + ext }
              pure dj
        let pdc := if c = 0 then dj.pd0 else if c = 1 then dj.pd1 else dj.pd2
        if pdc < -32768 ∨ pdc > 32767 then throw 13
        let q0 := ((st.quant.getD qtbl []).getD 0 0 : Int)
        let dj := { dj with blocks := dj.blocks.set base (jpegWrapI16 (pdc * q0)) }
        let dj ← jpegAcLoop st ent esize qtbl base acTbl 128 1 dj
        let inp := (List.range 64).map (fun i => dj.blocks.getD (base + i) 0)
        let out := jpegIdct inp
        let dec := (List.range 64).foldl (fun b i => b.set (base + i) (out.getD i 0)) dj.dec
        pure { dj with dec := dec }) := by
  rfl

/-- Process one MCU (decode its blocks, then upsample into `out`). -/
def jpegMCU (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (dj : DJ) (out : List UInt8) (mcuRow mcuCol : Nat) : Except Nat (DJ × List UInt8) := do
  let rec cs : Nat → Nat → DJ → Except Nat DJ
    | 0, _, dj => .ok dj
    | n + 1, c, dj =>
      if c ≥ st.nscan then .ok dj
      else do
        let sofIdx := st.scanComp.getD c 0
        let qtbl := st.sofQ.getD sofIdx 0
        let compH := st.sofH.getD sofIdx 1
        let compV := st.sofV.getD sofIdx 1
        let bc := compH * compV
        let dcTbl := st.scanDc.getD c 0
        let acTbl := 4 + st.scanAc.getD c 0
        let rec bs : Nat → Nat → DJ → Except Nat DJ
          | 0, _, dj => .ok dj
          | m + 1, bi, dj =>
            if bi ≥ bc then .ok dj
            else do
              let dj ← jpegDecodeBlock st ent esize dj c ((c * 4 + bi) * 64) qtbl dcTbl acTbl
              bs m (bi + 1) dj
        let dj ← bs (bc + 1) 0 dj
        cs n (c + 1) dj
  let dj ← cs (st.nscan + 1) 0 dj
  let mcuW := st.maxH * 8
  let mcuH := st.maxV * 8
  let stride := st.width * st.channels
  let rec ys : Nat → Nat → List UInt8 → List UInt8
    | 0, _, out => out
    | n + 1, yy, out =>
      let py := mcuRow * mcuH + yy
      if py ≥ st.height then out
      else
        let rec xs : Nat → Nat → List UInt8 → List UInt8
          | 0, _, out => out
          | m + 1, xx, out =>
            let px := mcuCol * mcuW + xx
            if px ≥ st.width then out
            else
              let sample := fun sc =>
                let sofIdx := st.scanComp.getD sc 0
                let compH := st.sofH.getD sofIdx 1
                let compV := st.sofV.getD sofIdx 1
                let sx := (xx * compH) / st.maxH
                let sy := (yy * compV) / st.maxV
                let blockI := (sy / 8) * compH + (sx / 8)
                let inX := sx % 8
                let inY := sy % 8
                dj.dec.getD ((sc * 4 + blockI) * 64 + inY * 8 + inX) 0
              let s0 := sample 0
              let out :=
                if st.channels = 1 then out.set (py * stride + px) s0
                else
                  let s1 := sample 1
                  let s2 := sample 2
                  let yv := (s0.toNat : Int)
                  let cb := (s1.toNat : Int) - 128
                  let cr := (s2.toNat : Int) - 128
                  let rr := yv + jpegAshr (91881 * cr) 16
                  let gg := yv - jpegAshr (22554 * cb + 46802 * cr) 16
                  let bb := yv + jpegAshr (116130 * cb) 16
                  let out := out.set (py * stride + px * 3) (jpegClamp rr)
                  let out := out.set (py * stride + px * 3 + 1) (jpegClamp gg)
                  let out := out.set (py * stride + px * 3 + 2) (jpegClamp bb)
                  out
              xs m (xx + 1) out
        let out := xs (mcuW + 1) 0 out
        ys n (yy + 1) out
  let out := ys (mcuH + 1) 0 out
  pure (dj, out)

/-- Decode after a successful header (mirrors `ni_jpeg_decode_into`). -/
def jpegDecodeInto (st : JpegSt) (size : Nat) (d : List UInt8)
    (outCap : Nat) : Except Nat (List UInt8) := do
  let pixelStride := st.width * st.channels
  if pixelStride = 0 then throw 11
  if outCap < pixelStride * st.height then throw 11
  if st.haveRestart = true ∧ st.restart ≠ 0 then throw 10
  let mcuW := st.maxH * 8
  let mcuH := st.maxV * 8
  let mcuX := (st.width + mcuW - 1) / mcuW
  let mcuY := (st.height + mcuH - 1) / mcuH
  let ent := d.drop st.scanOffset
  let esize := size - st.scanOffset
  let nblk := st.nscan * 4 * 64
  let dj0 : DJ := { blocks := List.replicate nblk 0, dec := List.replicate nblk (0 : UInt8) }
  let initOut := List.replicate (pixelStride * st.height) (0 : UInt8)
  let mcus := (List.range mcuY).flatMap (fun rw => (List.range mcuX).map (fun cl => (rw, cl)))
  let rec go : Nat → List (Nat × Nat) → DJ → List UInt8 → Except Nat (List UInt8)
    | 0, _, _, _ => throw 11
    | n + 1, [], _, out => pure out
    | n + 1, (rw, cl) :: rest, dj, out => do
      let r ← jpegMCU st ent esize dj out rw cl
      go n rest r.1 r.2
  go (mcus.length + 1) mcus dj0 initOut

/-- Full JPEG decode: header + pixels. -/
def jpegDecode (size : Nat) (d : List UInt8) (outCap : Nat) :
    Except Nat (List UInt8) := do
  let st ← jpegHeaderSt size d
  jpegDecodeInto st size d outCap

end NANO
