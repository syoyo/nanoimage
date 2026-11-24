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

end NANO
