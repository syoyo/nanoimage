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

end NANO
