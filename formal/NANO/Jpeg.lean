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
  pure { st with nscan := nscan, channels := nscan, scanOffset := off2 + (segLen - 2) }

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
def jpegHeader (size : Nat) (d : List UInt8) : Except Nat JpegHdr := do
  if size < 4 ∨ byteAt d 0 ≠ 0xFF ∨ byteAt d 1 ≠ 0xD8 then throw 1
  let st ← jpegHeaderLoop (size + 1) d size 2 {}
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
def jpegAshr (x : Int) (n : Nat) : Int :=
  let d : Int := (2 : Int) ^ n
  if 0 ≤ x then x / d else -(((-x) + d - 1) / d)

/-- Integer 8x8 IDCT mirroring `ni_jpeg_idct_block` (separable, two-pass). -/
def jpegIdct (inp : List Int) : List UInt8 :=
  let tmp : List Int :=
    (List.range 64).map (fun uy =>
      let u := uy / 8
      let y := uy % 8
      jpegAshr ((List.range 8).foldl
        (fun acc v => acc + jpegC v * inp.getD (v * 8 + u) 0 * jpegCos v y) 0) 12)
  (List.range 64).map (fun yx =>
    let y := yx / 8
    let x := yx % 8
    let s := (List.range 8).foldl
      (fun acc u => acc + jpegC u * tmp.getD (u * 8 + y) 0 * jpegCos u x) 0
    let smp := jpegAshr (s + (2 : Int) ^ 37) 38
    let sample := smp + 128
    (Int.toNat (min 255 (max 0 sample))).toUInt8)

end NANO
