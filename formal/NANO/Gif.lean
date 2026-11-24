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
  | 0, _, _, _, _, _, _, _ => .error 16
  | n + 1, d, size, gctOff, gctEntries, tIdx, hasT, off =>
    if off < size then
      let intro := byteAt d off
      if intro = 0x3b then .error 16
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
      else .error 15
    else .error 16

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

end NANO
