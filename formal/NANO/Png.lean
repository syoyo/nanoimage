/-
  Specification of the PNG loader core (to be `src/nanoimage_png_core.c`).

  This first slice: the `ni_png_info` fields, the CRC-32 (matching
  `ni_crc32`), the 8-byte signature test, and the Adam7 pass geometry. The
  chunk walk that fills `PngInfo`, the unfilter/sample conversion, and the
  `inflate`-as-hypothesis decode compose are added in later slices.

  `pngCrc32` is a literal Nat transliteration of the C bitwise CRC; every
  intermediate stays below `2^32`, so unbounded Nat arithmetic is exact.
-/
import NANO.Basic
import NANO.Spec

namespace NANO

/-- The PNG CRC-32 (polynomial `0xedb88320`, init/final xor `0xffffffff`),
    matching `ni_crc32`. -/
def pngCrc32 (data : List UInt8) : Nat :=
  let round8 (c : Nat) : Nat :=
    (List.range 8).foldl
      (fun c _ =>
        let mask := if Nat.land c 1 = 1 then 0xedb88320 else 0
        Nat.xor (Nat.shiftRight c 1) mask) c
  let step (c : Nat) (b : UInt8) : Nat := round8 (Nat.xor c b.toNat)
  Nat.xor (data.foldl step 0xffffffff) 0xffffffff

/-- PNG 8-byte signature. -/
def pngSigOK (d : List UInt8) : Bool :=
  byteAt d 0 = 0x89 ∧ byteAt d 1 = 0x50 ∧ byteAt d 2 = 0x4e ∧ byteAt d 3 = 0x47 ∧
    byteAt d 4 = 0x0d ∧ byteAt d 5 = 0x0a ∧ byteAt d 6 = 0x1a ∧ byteAt d 7 = 0x0a

/-- The fields the decoder needs, mirroring `ni_png_info`. -/
structure PngInfo where
  width : Nat
  height : Nat
  bitDepth : Nat
  colorType : Nat
  interlace : Nat
  paletteOffset : Nat
  paletteEntries : Nat
  trnsOffset : Nat
  trnsEntries : Nat
  cgbi : Nat
  outChannels : Nat
  outSampleBytes : Nat
  outputSize : Nat
  bytesPerPixel : Nat
  rowBytes : Nat
  rawSize : Nat
  deriving Repr, DecidableEq

/-- Adam7 pass tables (start/step for x and y), as in the C. -/
def pngAdam7XStart : List Nat := [0, 4, 0, 2, 0, 1, 0]
def pngAdam7YStart : List Nat := [0, 0, 4, 0, 2, 0, 1]
def pngAdam7XStep : List Nat := [8, 8, 4, 4, 2, 2, 1]
def pngAdam7YStep : List Nat := [8, 8, 8, 4, 4, 2, 2]

/-- Rows visited by one Adam7 pass: `start, start+step, … < height`. -/
def pngPassRows : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | n + 1, start, step, height =>
    if start < height then start :: pngPassRows n (start + step) step height else []

/-- Columns visited by one Adam7 pass. -/
def pngPassCols (start step width : Nat) : List Nat := pngPassRows width start step width

/-- A PNG chunk: its 4-byte type, data offset (`off+8`) and data length. -/
structure PngChunk where
  kind : List UInt8
  dataOff : Nat
  clen : Nat
  deriving Repr, DecidableEq

/-- Walk and CRC-validate PNG chunks from `off` (stop after IEND). Returns the
    chunks in order; error 2 on a truncated chunk, 3 on a CRC mismatch. -/
def pngWalkChunks : Nat → List UInt8 → Nat → Nat → Except Nat (List PngChunk)
  | 0, _, _, _ => .error 99
  | n + 1, d, size, off =>
    if off + 12 ≤ size then
      let len := rd32be d off
      let total := 8 + len + 4
      if off + total > size then .error 2
      else
        if pngCrc32 ((d.drop (off + 4)).take (len + 4)) != rd32be d (off + 8 + len) then .error 3
        else
          let chunk := { kind := (d.drop (off + 4)).take 4, dataOff := off + 8, clen := len }
          if chunk.kind = ([0x49, 0x45, 0x4e, 0x44] : List UInt8) then .ok [chunk]
          else
            match pngWalkChunks n d size (off + total) with
            | .ok rest => .ok (chunk :: rest)
            | .error e => .error e
    else .ok []

/-- Positions of one Adam7 pass along an axis (matches `ni_pass_size`). -/
def pngPassSize (dim start step : Nat) : Nat :=
  if start < dim then (dim - start + step - 1) / step else 0

/-- `baseChannels * bitDepth`. -/
def pngBitsPerPixel (baseChannels bitDepth : Nat) : Nat := baseChannels * bitDepth

/-- Filter bytes-per-pixel: `ceil(bpp/8)`, at least 1. -/
def pngBytesPerFilter (bpp : Nat) : Nat :=
  let b := (bpp + 7) / 8
  if b = 0 then 1 else b

/-- Bytes in one (unfiltered) row for `width` pixels at `bpp` bits each. -/
def pngRowBytes (width bpp : Nat) : Nat := (width * bpp + 7) / 8

/-- Output sample bytes per channel (16-bit kept as two bytes). -/
def pngOutSampleBytes (bitDepth : Nat) : Nat := if bitDepth = 16 then 2 else 1

/-- Output channel count (indexed expands to 3 or 4). -/
def pngOutChannels (colorType baseChannels hasAlpha : Nat) : Nat :=
  if colorType = 3 then (if hasAlpha = 1 then 4 else 3) else baseChannels

/-- Output buffer size `width*height*outChannels*sampleBytes`. -/
def pngOutputSize (width height outChannels sampleBytes : Nat) : Nat :=
  width * outChannels * sampleBytes * height

/-- Raw (inflated, filter-byte-prefixed) stream size, including Adam7 passes. -/
def pngRawSize (width height bpp interlace : Nat) : Nat :=
  if interlace = 0 then (pngRowBytes width bpp + 1) * height
  else
    (List.range 7).foldl
      (fun acc pass =>
        let pw := pngPassSize width (pngAdam7XStart.getD pass 0) (pngAdam7XStep.getD pass 0)
        let ph := pngPassSize height (pngAdam7YStart.getD pass 0) (pngAdam7YStep.getD pass 0)
        if pw = 0 ∨ ph = 0 then acc else acc + (pngRowBytes pw bpp + 1) * ph) 0

/-- Chunk-type literals. -/
def cIHDR : List UInt8 := [0x49, 0x48, 0x44, 0x52]
def cPLTE : List UInt8 := [0x50, 0x4c, 0x54, 0x45]
def cCgBI : List UInt8 := [0x43, 0x67, 0x42, 0x49]
def ctRNS : List UInt8 := [0x74, 0x52, 0x4e, 0x53]
def cIDAT : List UInt8 := [0x49, 0x44, 0x41, 0x54]
def cIEND : List UInt8 := [0x49, 0x45, 0x4e, 0x44]

/-- Accumulated header state while folding the chunk list. -/
structure PngSt where
  sawIhdr : Bool := false
  sawPlte : Bool := false
  sawTrns : Bool := false
  sawIdat : Bool := false
  sawIend : Bool := false
  cgbi : Bool := false
  width : Nat := 0
  height : Nat := 0
  bitDepth : Nat := 0
  colorType : Nat := 0
  interlace : Nat := 0
  palOff : Nat := 0
  palEntries : Nat := 0
  trnsOff : Nat := 0
  trnsCount : Nat := 0
  idatSize : Nat := 0
  deriving Repr

def pngStInit : PngSt := {}

/-- Process one chunk into the header state (mirrors the C chunk dispatch). -/
def pngStep (d : List UInt8) (c : PngChunk) (st : PngSt) : Except Nat PngSt := do
  if c.kind = cIHDR then do
    if st.sawIhdr = true ∨ c.clen ≠ 13 then throw 4
    let w := rd32be d c.dataOff
    let ht := rd32be d (c.dataOff + 4)
    let bd := byteAt d (c.dataOff + 8)
    let ct := byteAt d (c.dataOff + 9)
    if w = 0 ∨ ht = 0 ∨ w > 2147483647 ∨ ht > 2147483647 then throw 5
    if byteAt d (c.dataOff + 10) ≠ 0 ∨ byteAt d (c.dataOff + 11) ≠ 0 then throw 6
    if byteAt d (c.dataOff + 12) ≠ 0 ∧ byteAt d (c.dataOff + 12) ≠ 1 then throw 7
    let st := { st with sawIhdr := true }
    let st := { st with width := w }
    let st := { st with height := ht }
    let st := { st with bitDepth := bd }
    let st := { st with colorType := ct }
    let st := { st with interlace := byteAt d (c.dataOff + 12) }
    return st
  else if c.kind = cPLTE then do
    if st.sawIhdr = false ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ c.clen = 0 ∨ c.clen % 3 ≠ 0
      then throw 8
    if st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6 then throw 9
    if c.clen / 3 > 256 then throw 10
    return { st with sawPlte := true, palOff := c.dataOff, palEntries := c.clen / 3 }
  else if c.kind = cCgBI then do
    if st.sawIhdr = true ∨ st.cgbi = true then throw 11
    return { st with cgbi := true }
  else if c.kind = ctRNS then do
    if st.sawIhdr = false ∨ st.sawTrns = true ∨ st.sawIdat = true then throw 12
    if st.colorType = 3 ∧ (st.palEntries = 0 ∨ c.clen > st.palEntries) then throw 13
    return { st with sawTrns := true, trnsOff := c.dataOff, trnsCount := c.clen }
  else if c.kind = cIDAT then do
    if st.sawIhdr = false then throw 14
    return { st with sawIdat := true, idatSize := st.idatSize + c.clen }
  else if c.kind = cIEND then do
    if c.clen ≠ 0 then throw 16
    return { st with sawIend := true }
  else return st

/-- Fold all chunks through `pngStep`. -/
def pngFold : Nat → List UInt8 → List PngChunk → PngSt → Except Nat PngSt
  | 0, _, _, _ => .error 99
  | _ + 1, _, [], st => .ok st
  | n + 1, d, c :: cs, st =>
    match pngStep d c st with
    | .ok st' => pngFold n d cs st'
    | .error e => .error e

/-- Colour-type/bit-depth matrix, yielding base pixel channels. -/
def pngBaseChannels (colorType bitDepth palEntries : Nat) : Except Nat Nat :=
  if colorType = 0 then
    (if bitDepth = 1 ∨ bitDepth = 2 ∨ bitDepth = 4 ∨ bitDepth = 8 ∨ bitDepth = 16 then .ok 1
     else .error 18)
  else if colorType = 2 then
    (if bitDepth = 8 ∨ bitDepth = 16 then .ok 3 else .error 19)
  else if colorType = 3 then
    (if bitDepth = 1 ∨ bitDepth = 2 ∨ bitDepth = 4 ∨ bitDepth = 8 then
       (if palEntries = 0 then .error 21
        else if palEntries > 2 ^ bitDepth then .error 22 else .ok 1)
     else .error 20)
  else if colorType = 4 then
    (if bitDepth = 8 ∨ bitDepth = 16 then .ok 2 else .error 23)
  else if colorType = 6 then
    (if bitDepth = 8 ∨ bitDepth = 16 then .ok 4 else .error 24)
  else .error 25

/-- Walk + dispatch one chunk at a time (matches the C's interleaved
    structural-then-semantic ordering, so error precedence agrees). -/
def pngHeaderLoop : Nat → List UInt8 → Nat → Nat → PngSt → Except Nat PngSt
  | 0, _, _, _, _ => .error 99
  | n + 1, d, size, off, st =>
    if off + 12 ≤ size then
      let len := rd32be d off
      let total := 8 + len + 4
      if off + total > size then .error 2
      else if pngCrc32 ((d.drop (off + 4)).take (len + 4)) != rd32be d (off + 8 + len) then .error 3
      else
        let chunk := { kind := (d.drop (off + 4)).take 4, dataOff := off + 8, clen := len }
        match pngStep d chunk st with
        | .error e => .error e
        | .ok st' =>
          if chunk.kind = ([0x49, 0x45, 0x4e, 0x44] : List UInt8) then .ok st'
          else pngHeaderLoop n d size (off + total) st'
    else .ok st

/-- The header verdict: signature, CRC-validated chunk fold, required chunks,
    colour-type matrix, and geometry. Mirrors the C header. -/
def pngHeader (size : Nat) (d : List UInt8) : Except Nat PngInfo := do
  if size < 8 ∨ pngSigOK d = false then throw 1
  let st ← pngHeaderLoop size d size 8 pngStInit
  if st.sawIhdr = false ∨ st.sawIend = false ∨ st.idatSize = 0 then throw 17
  let baseChannels ← pngBaseChannels st.colorType st.bitDepth st.palEntries
  if 7 * (8 * st.width + 8) * st.height ≥ 2 ^ 64 then throw 27
  let bpp := pngBitsPerPixel baseChannels st.bitDepth
  let hasAlpha := if st.trnsCount > 0 then 1 else 0
  pure { width := st.width, height := st.height, bitDepth := st.bitDepth,
         colorType := st.colorType, interlace := st.interlace,
         paletteOffset := st.palOff, paletteEntries := st.palEntries,
         trnsOffset := st.trnsOff, trnsEntries := st.trnsCount,
         cgbi := (if st.cgbi then 1 else 0),
         outChannels := pngOutChannels st.colorType baseChannels hasAlpha,
         outSampleBytes := pngOutSampleBytes st.bitDepth,
         outputSize := pngOutputSize st.width st.height
           (pngOutChannels st.colorType baseChannels hasAlpha) (pngOutSampleBytes st.bitDepth),
         bytesPerPixel := pngBytesPerFilter bpp, rowBytes := pngRowBytes st.width bpp,
         rawSize := pngRawSize st.width st.height bpp st.interlace }

/-- Reconstruct one filtered row (filters 0–4), matching `ni_unfilter_row`.
    `prev` is the previous reconstructed row (empty for the first row). -/
def pngUnfilterRow (row prev : List UInt8) (rowbytes bpp filter : Nat) : Option (List UInt8) :=
  if filter > 4 then none
  else if filter = 0 then some row
  else
    let rec go : Nat → Nat → List UInt8 → List UInt8
      | 0, _, acc => acc
      | fuel + 1, i, acc =>
          let src : Nat := (row.getD i 0).toNat
          let left : Nat := if bpp ≤ i then (acc.getD (i - bpp) 0).toNat else 0
          let up : Nat := (prev.getD i 0).toNat
          let upLeft : Nat := if bpp ≤ i then (prev.getD (i - bpp) 0).toNat else 0
          let v : UInt8 :=
            if filter = 1 then (src + left).toUInt8
            else if filter = 2 then (src + up).toUInt8
            else if filter = 3 then (src + (left + up) / 2).toUInt8
            else (src + paeth left up upLeft).toUInt8
          go fuel (i + 1) (acc ++ [v])
    some (go rowbytes 0 [])

/-- Convert one reconstructed-row pixel (`x` within the pass) to output sample
    bytes (colour types 0/2/3/4/6, 8/16-bit and sub-8-bit grey/indexed, palette
    + tRNS alpha, CgBI byte shuffles). Mirrors the C inner conversion. -/
def pngSample (d : List UInt8) (h : PngInfo) (row : List UInt8) (x : Nat) :
    Option (List UInt8) :=
  let ct := h.colorType
  let bd := h.bitDepth
  if ct = 0 then
    (if bd < 8 then
       (match scaleTo8 (packedBits row x bd) bd with
        | some g => some [g.toUInt8]
        | none => none)
     else if bd = 8 then some [row.getD x 0]
     else some [row.getD (x * 2) 0, row.getD (x * 2 + 1) 0])
  else if ct = 2 then
    (if bd = 8 then
       let s0 := row.getD (x * 3) 0
       let s1 := row.getD (x * 3 + 1) 0
       let s2 := row.getD (x * 3 + 2) 0
       if h.cgbi = 1 then some [s2, s1, s0] else some [s0, s1, s2]
     else
       let b : Nat → UInt8 := fun k => row.getD (x * 6 + k) 0
       if h.cgbi = 1 then some [b 4, b 5, b 2, b 3, b 0, b 1]
       else some [b 0, b 1, b 2, b 3, b 4, b 5])
  else if ct = 3 then
    let idx := if bd = 8 then (row.getD x 0).toNat else packedBits row x bd
    (if idx ≥ h.paletteEntries then none
     else
       let p : Nat → UInt8 := fun k => (byteAt d (h.paletteOffset + idx * 3 + k)).toUInt8
       if h.outChannels = 4 then
         some [p 0, p 1, p 2,
               (if idx < h.trnsEntries then (byteAt d (h.trnsOffset + idx)).toUInt8 else 255)]
       else some [p 0, p 1, p 2])
  else if ct = 4 then
    (if bd = 8 then some [row.getD (x * 2) 0, row.getD (x * 2 + 1) 0]
     else some [row.getD (x * 4) 0, row.getD (x * 4 + 1) 0, row.getD (x * 4 + 2) 0,
                row.getD (x * 4 + 3) 0])
  else
    (if bd = 8 then
       let b : Nat → UInt8 := fun k => row.getD (x * 4 + k) 0
       if h.cgbi = 1 then some [b 2, b 1, b 0, b 3] else some [b 0, b 1, b 2, b 3]
     else
       let b : Nat → UInt8 := fun k => row.getD (x * 8 + k) 0
       if h.cgbi = 1 then some [b 4, b 5, b 2, b 3, b 0, b 1, b 6, b 7]
       else some [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7])

/-- Set bytes starting at `o`. -/
def pngSetBytes : List UInt8 → Nat → List UInt8 → List UInt8
  | buf, _, [] => buf
  | buf, o, b :: bs => pngSetBytes (buf.set o b) (o + 1) bs

/-- Decode the inflated raw stream into the output pixel buffer, threading the
    in-place unfiltered raw buffer and the output buffer through Adam7 passes /
    rows / columns (mirrors the C decode loop). `inflate` itself is the oracle;
    this takes `raw` as given. -/
def pngDecodeRaw (d : List UInt8) (h : PngInfo) (raw : List UInt8) : Except Nat (List UInt8) :=
  let inter := h.interlace
  let passCount := if inter = 0 then 1 else 7
  let baseCh := if h.colorType = 3 then 1 else h.outChannels
  let bitsPerPixel := baseCh * h.bitDepth
  let bppFilter := h.bytesPerPixel
  let rowStride := h.outChannels * h.outSampleBytes
  let lw := h.width
  let lh := h.height
  let rec colLoop (fuel pw x xStart xStep dstY : Nat) (curRow : List UInt8)
      (ob : List UInt8) : Except Nat (List UInt8) :=
    if fuel = 0 then .ok ob
    else if x ≥ pw then .ok ob
    else
      let dstX := xStart + x * xStep
      if dstX ≥ lw ∨ dstY ≥ lh then colLoop (fuel - 1) pw (x + 1) xStart xStep dstY curRow ob
      else
        match pngSample d h curRow x with
        | none => .error 29
        | some smp =>
          let o := dstY * (lw * rowStride) + dstX * rowStride
          colLoop (fuel - 1) pw (x + 1) xStart xStep dstY curRow (pngSetBytes ob o smp)
  let rec rowLoop (fuel ph y rawOff rowbytes pw xStart yStart xStep yStep : Nat)
      (rb ob : List UInt8) : Except Nat (List UInt8 × Nat × List UInt8) :=
    if fuel = 0 then .ok (ob, rawOff, rb)
    else if y ≥ ph then .ok (ob, rawOff, rb)
    else
      let filter := (rb.getD rawOff 0).toNat
      let filtered := (rb.drop (rawOff + 1)).take rowbytes
      let prev := if y = 0 then [] else (rb.drop (rawOff - rowbytes)).take rowbytes
      match pngUnfilterRow filtered prev rowbytes bppFilter filter with
      | none => .error 28
      | some recon =>
        let rb' := pngSetBytes rb (rawOff + 1) recon
        match colLoop (pw + 1) pw 0 xStart xStep (yStart + y * yStep) recon ob with
        | .error e => .error e
        | .ok ob' =>
          rowLoop (fuel - 1) ph (y + 1) (rawOff + 1 + rowbytes) rowbytes pw xStart yStart
            xStep yStep rb' ob'
  let rec passLoop (fuel p rawOff : Nat) (rb ob : List UInt8) : Except Nat (List UInt8) :=
    if fuel = 0 then .ok ob
    else if p ≥ passCount then .ok ob
    else
      let xStart := if inter = 0 then 0 else pngAdam7XStart.getD p 0
      let yStart := if inter = 0 then 0 else pngAdam7YStart.getD p 0
      let xStep := if inter = 0 then 1 else pngAdam7XStep.getD p 0
      let yStep := if inter = 0 then 1 else pngAdam7YStep.getD p 0
      let pw := if inter = 0 then lw else pngPassSize lw xStart xStep
      let ph := if inter = 0 then lh else pngPassSize lh yStart yStep
      if pw = 0 ∨ ph = 0 then passLoop (fuel - 1) (p + 1) rawOff rb ob
      else
        let rowbytes := pngRowBytes pw bitsPerPixel
        match rowLoop (ph + 1) ph 0 rawOff rowbytes pw xStart yStart xStep yStep rb ob with
        | .error e => .error e
        | .ok (ob', rawOff', rb') => passLoop (fuel - 1) (p + 1) rawOff' rb' ob'
  passLoop (passCount + 1) 0 0 raw (List.replicate h.outputSize 0)

/-- End-to-end spec decode given the inflated raw stream (inflate as premise):
    header, then the raw→pixels decode. Returns `(pixels, outputSize)`. -/
def pngDecode (size : Nat) (d : List UInt8) (raw : List UInt8) : Except Nat (List UInt8 × Nat) := do
  let h ← pngHeader size d
  let px ← pngDecodeRaw d h raw
  pure (px, h.outputSize)

end NANO
