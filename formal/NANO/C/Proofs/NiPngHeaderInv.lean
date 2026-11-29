/-
  Shared invariant layer for the `ni_png_header` refinement (M4).

  This file is the analogue of `NiJpegHeaderStateInv.lean`, but PNG needs far
  less machinery: the chunk loop in `ni_png_header` writes **no memory at all**
  (it only `set`s locals and calls the pure readers `ni_read_u32be` /
  `ni_png_crc32`), and the `ni_png_info` block is written once, in the epilogue.
  So the loop proof only needs the locals-agreement predicate `PngLocalsMatch`,
  and the epilogue needs the canonical block layout `pngInfoFields`.

  Contents:
  * `pngInfoFields` / `pngInfoBytes` — the `ni_png_info` byte layout, as the
    (offset, little-endian field) pairs the epilogue stores write.
  * `PngInfoAgrees` — "the 16 declared fields were written correctly".
  * `PngLocalsMatch` — C locals 3..19 agree with a spec `PngSt`.
  * `take4_eq_bytes` — bridges the C's raw type-byte compare to the spec's
    `(d.drop (off+4)).take 4 = [..]` chunk-kind test.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiBmpDecode
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiPngUnfilter

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 6000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### The canonical `ni_png_info` block -/

/-- The `ni_png_info` fields as `(byte offset, little-endian bytes)`, in the
    order the epilogue stores them.  Mirrors `src/nanoimage_core.h:154-171`.
    The struct is 64 bytes: 5×`size_t`, 4×`uint32_t`, 7×`uint8_t` = 63 used
    bytes plus one padding byte. -/
def pngInfoFields (h : PngInfo) : List (Nat × List UInt8) :=
  [ (0, encodeLE 8 h.outputSize),
    (8, encodeLE 8 h.rowBytes),
    (16, encodeLE 8 h.rawSize),
    (24, encodeLE 8 h.paletteOffset),
    (32, encodeLE 8 h.trnsOffset),
    (40, encodeLE 4 h.width),
    (44, encodeLE 4 h.height),
    (48, encodeLE 4 h.paletteEntries),
    (52, encodeLE 4 h.trnsEntries),
    (56, encodeLE 1 h.bitDepth),
    (57, encodeLE 1 h.colorType),
    (58, encodeLE 1 h.interlace),
    (59, encodeLE 1 h.cgbi),
    (60, encodeLE 1 h.outChannels),
    (61, encodeLE 1 h.outSampleBytes),
    (62, encodeLE 1 h.bytesPerPixel) ]

/-- The 63 content bytes of a `ni_png_info` block (offset 63 is padding). -/
def pngInfoBytes (h : PngInfo) : List UInt8 := (pngInfoFields h).map Prod.snd |>.flatten

@[simp] theorem pngInfoBytes_length (h : PngInfo) : (pngInfoBytes h).length = 63 := by
  simp [pngInfoBytes, pngInfoFields, encodeLE_length]

/-- Every declared field slice of a `ni_png_info` block matches `h`.  Byte 63
    is unconstrained: the epilogue never writes it. -/
def PngInfoAgrees (blk : List UInt8) (h : PngInfo) : Prop :=
  ∀ p ∈ pngInfoFields h, (blk.drop p.1).take p.2.length = p.2

/-- Field slices are exactly what a `jbrPatch` splice produces. -/
theorem jbrPatch_slice (buf : List UInt8) (off : Nat) (bs : List UInt8)
    (h : off + bs.length ≤ buf.length) :
    ((jbrPatch buf off bs).drop off).take bs.length = bs := by
  have ho : off ≤ buf.length := by omega
  unfold jbrPatch
  rw [show (List.take off buf ++ bs ++ List.drop (off + bs.length) buf)
      = List.take off buf ++ (bs ++ List.drop (off + bs.length) buf) from List.append_assoc ..]
  rw [List.drop_append_of_le_length (by simp [ho] : off ≤ (List.take off buf).length)]
  rw [List.drop_eq_nil_of_le (by simp [ho])]
  simp

/-! ### Chunk-type bridge

The generated code compares the raw type bytes at `off+4 .. off+7`; the spec
compares the 4-byte list `(d.drop (off + 4)).take 4`.  This bridge lets a chunk
lemma be stated the spec way and used by the C way. -/

/-- The four type bytes, read positionally from the `take 4` slice. -/
theorem take4_getD (d : List UInt8) (off : Nat) :
    ((d.drop off).take 4).getD 0 0 = d.getD off 0 ∧
    ((d.drop off).take 4).getD 1 0 = d.getD (off + 1) 0 ∧
    ((d.drop off).take 4).getD 2 0 = d.getD (off + 2) 0 ∧
    ((d.drop off).take 4).getD 3 0 = d.getD (off + 3) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]; simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]; simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]; simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]; simp

/-- Comparing `(d.drop off).take 4` to a literal 4-byte list is the same as
    comparing the four bytes individually.  This is the bridge between the C's
    raw type-byte compares and the spec's chunk-kind list equality. -/
theorem take4_eq_lit (d : List UInt8) (off : Nat) (b0 b1 b2 b3 : UInt8)
    (ho : off + 4 ≤ d.length) :
    (d.drop off).take 4 = [b0, b1, b2, b3] ↔
      (byteAt d off = b0.toNat ∧ byteAt d (off + 1) = b1.toNat ∧
       byteAt d (off + 2) = b2.toNat ∧ byteAt d (off + 3) = b3.toNat) := by
  have hl : (List.take 4 (List.drop off d)).length = 4 := by
    rw [List.length_take, List.length_drop]; omega
  have q := take4_getD d off
  constructor
  · intro h
    obtain ⟨q0, q1, q2, q3⟩ := q
    have h0 := congrArg (fun l => l.getD 0 0) h
    have h1 := congrArg (fun l => l.getD 1 0) h
    have h2 := congrArg (fun l => l.getD 2 0) h
    have h3 := congrArg (fun l => l.getD 3 0) h
    simp at h0 h1 h2 h3
    simp [byteAt, ← h0, ← h1, ← h2, ← h3, q0, q1, q2, q3]
  · intro ⟨h0, h1, h2, h3⟩
    obtain ⟨q0, q1, q2, q3⟩ := q
    have e0 : off < d.length := by omega
    have e1 : off + 1 < d.length := by omega
    have e2 : off + 2 < d.length := by omega
    have e3 : off + 3 < d.length := by omega
    have k0 : d[off].toNat = b0.toNat := by
      simpa [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e0] using h0
    have k1 : d[off + 1].toNat = b1.toNat := by
      simpa [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e1] using h1
    have k2 : d[off + 2].toNat = b2.toNat := by
      simpa [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e2] using h2
    have k3 : d[off + 3].toNat = b3.toNat := by
      simpa [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e3] using h3
    have g0 : d[off] = b0 := UInt8.toNat_inj.mp k0
    have g1 : d[off + 1] = b1 := UInt8.toNat_inj.mp k1
    have g2 : d[off + 2] = b2 := UInt8.toNat_inj.mp k2
    have g3 : d[off + 3] = b3 := UInt8.toNat_inj.mp k3
    have w0 : ((d.drop off).take 4).getD 0 0 = b0 := by
      rw [q0]; simpa [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e0, g0]
    have w1 : ((d.drop off).take 4).getD 1 0 = b1 := by
      rw [q1]; simpa [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e1, g1]
    have w2 : ((d.drop off).take 4).getD 2 0 = b2 := by
      rw [q2]; simpa [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e2, g2]
    have w3 : ((d.drop off).take 4).getD 3 0 = b3 := by
      rw [q3]; simpa [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e3, g3]
    apply List.ext_getElem hl
    intro j hj hj'
    have hj4 : j < 4 := by omega
    interval_cases j
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e0] using w0
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e1] using w1
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e2] using w2
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e3] using w3

/-! ### Locals agreement with the spec `PngSt` -/

/-- The header's chunk loop keeps locals 3..19 in lockstep with a `PngSt`.
    Locals 0..2 are the parameters and are untouched; the loop counters
    (28, 29) and the epilogue scratch locals (20..27, 30..37) are not part of
    the invariant. -/
structure PngLocalsMatch (off : Nat) (st : PngSt) (s : State) : Prop where
  loff : s.locals 3 = some (.int ⟨64, false⟩ off)
  sawIhdr : s.locals 4 = some (.int ⟨32, true⟩ (if st.sawIhdr then 1 else 0))
  sawPlte : s.locals 5 = some (.int ⟨32, true⟩ (if st.sawPlte then 1 else 0))
  sawTrns : s.locals 6 = some (.int ⟨32, true⟩ (if st.sawTrns then 1 else 0))
  sawIdat : s.locals 7 = some (.int ⟨32, true⟩ (if st.sawIdat then 1 else 0))
  sawIend : s.locals 8 = some (.int ⟨32, true⟩ (if st.sawIend then 1 else 0))
  isCgbi : s.locals 9 = some (.int ⟨32, true⟩ (if st.cgbi then 1 else 0))
  width : s.locals 10 = some (.int ⟨32, false⟩ st.width)
  height : s.locals 11 = some (.int ⟨32, false⟩ st.height)
  bitDepth : s.locals 12 = some (.int ⟨32, false⟩ st.bitDepth)
  colorType : s.locals 13 = some (.int ⟨32, false⟩ st.colorType)
  interlace : s.locals 14 = some (.int ⟨32, false⟩ st.interlace)
  palOff : s.locals 15 = some (.int ⟨64, false⟩ st.palOff)
  palEntries : s.locals 16 = some (.int ⟨32, false⟩ st.palEntries)
  trnsOff : s.locals 17 = some (.int ⟨64, false⟩ st.trnsOff)
  trnsCount : s.locals 18 = some (.int ⟨32, false⟩ st.trnsCount)
  idatSize : s.locals 19 = some (.int ⟨64, false⟩ st.idatSize)

/-- Range facts the spec-side `Nat` fields need to round-trip through the C's
    u32/u64 locals.  Carried alongside `PngLocalsMatch` and preserved by the
    chunk steps (each field is either copied from a u32 read or accumulated). -/
structure PngRanges (st : PngSt) : Prop where
  width32 : st.width < 4294967296
  height32 : st.height < 4294967296
  bitDepth32 : st.bitDepth < 4294967296
  colorType32 : st.colorType < 4294967296
  interlace32 : st.interlace < 4294967296
  palOff64 : st.palOff < 18446744073709551616
  palEntries32 : st.palEntries < 4294967296
  trnsOff64 : st.trnsOff < 18446744073709551616
  trnsCount32 : st.trnsCount < 4294967296
  idatSize64 : st.idatSize < 18446744073709551616

/-- The initial spec state satisfies every range fact. -/
theorem pngRanges_init : PngRanges pngStInit := by
  refine ⟨by simp [pngStInit, PngSt.width], by simp [pngStInit, PngSt.height],
    by simp [pngStInit, PngSt.bitDepth], by simp [pngStInit, PngSt.colorType],
    by simp [pngStInit, PngSt.interlace], by simp [pngStInit, PngSt.palOff],
    by simp [pngStInit, PngSt.palEntries], by simp [pngStInit, PngSt.trnsOff],
    by simp [pngStInit, PngSt.trnsCount], by simp [pngStInit, PngSt.idatSize]⟩

end NANO.C.Proofs
