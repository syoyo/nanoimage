/-
  The info-block invariant bridging the generated JPEG header info block and
  the spec `JpegSt`.  Defined in its own module so both the invariant
  preservation layers (`NiJpegHeaderStateInv`) and the walk-trace composition
  (`NiJpegHeaderSuccessFull`) can use it without an import cycle.
-/
import Mathlib
import NANO.Jpeg
import NANO.C.Lemmas
import NANO.C.Proofs.NiJpegHuffman
import NANO.C.Proofs.NiJpegHeaderDhtTop

set_option linter.unusedVariables false

namespace NANO.C.Proofs.StateInv
open NANO

/-- Per-table Huffman min/max/pointer/values correspondence.  Unbuilt tables
    have all-zero spec tables (see `huffTables`), matching the zeroed block. -/
structure HuffTablesMatch (blk : List UInt8) (st : JpegSt) : Prop where
  minSlice : ∀ t, t < 8 → ∀ i, i ≤ 16 →
    (blk.drop (2480 + t * 34 + 2 * i)).take 2 =
      encodeLE 2 ((huffTables st t).1.getD i 0).toNat
  maxSlice : ∀ t, t < 8 → ∀ i, i ≤ 16 →
    (blk.drop (2752 + t * 36 + 2 * i)).take 2 =
      encodeLE 2 ((huffTables st t).2.1.getD i 0).toNat
  ptrSlice : ∀ t, t < 8 → ∀ i, i ≤ 16 →
    (blk.drop (3040 + t * 34 + 2 * i)).take 2 =
      encodeLE 2 (IntTy.wrap ⟨16, true⟩ ((huffTables st t).2.2.getD i (-1)))
  valsByte : ∀ t, t < 8 → ∀ j, j < (st.huffVals.getD t []).length →
    byteAt blk (431 + t * 256 + j) = (st.huffVals.getD t []).getD j 0
  valsByteLt : ∀ t, t < 8 → ∀ j, j < (st.huffVals.getD t []).length →
    (st.huffVals.getD t []).getD j 0 < 256

/-- The Huffman-table correspondence plus the build-completeness facts needed
    to inhabit `HuffInfoHyp`. -/
structure HuffStateMatch (blk : List UInt8) (st : JpegSt) : Prop where
  huff : HuffTablesMatch blk st
  haveHuffByte : ∀ t, t < 8 →
    byteAt blk (295 + t) = if st.haveHuff.getD t false then 1 else 0
  huffBitsLen : ∀ t, t < 8 → st.haveHuff.getD t false = true →
    (st.huffBits.getD t []).length = 16
  huffSumEq : ∀ t, t < 8 → st.haveHuff.getD t false = true →
    (st.huffBits.getD t []).foldl (fun a b => a + b) 0 =
      (st.huffVals.getD t []).length
  huffValsLenPos : ∀ t, t < 8 → 0 < (st.huffVals.getD t []).length
  huffValsLen256 : ∀ t, t < 8 → (st.huffVals.getD t []).length ≤ 256
  huffValid : ∀ t, t < 8 → st.haveHuff.getD t false = true →
    dhtBuildValid (st.huffBits.getD t []) 16 1 0 0

/-- The SOF/SOS-derived info fields read by the JPEG decoder. -/
structure DecodeLayoutMatch (blk : List UInt8) (st : JpegSt) : Prop where
  maxH8 : st.maxH < 256
  maxV8 : st.maxV < 256
  maxHSlice : st.width ≠ 0 → (blk.drop 20).take 1 = encodeLE 1 st.maxH
  maxVSlice : st.width ≠ 0 → (blk.drop 21).take 1 = encodeLE 1 st.maxV
  sofHLength : st.sofH.length = st.sofIds.length
  sofVLength : st.sofV.length = st.sofIds.length
  sofHBound : ∀ j, j < st.sofIds.length → st.sofH.getD j 1 < 256
  sofVBound : ∀ j, j < st.sofIds.length → st.sofV.getD j 1 < 256
  sofHSlice : ∀ j, j < st.sofIds.length →
    (blk.drop (26 + j)).take 1 = encodeLE 1 (st.sofH.getD j 1)
  sofVSlice : ∀ j, j < st.sofIds.length →
    (blk.drop (29 + j)).take 1 = encodeLE 1 (st.sofV.getD j 1)
  nscanSlice : (blk.drop 3312).take 1 = encodeLE 1 st.nscan
  nscanEq : st.nscan = st.scanComp.length ∧ st.scanComp.length ≤ 3
  scanDcLen : st.scanDc.length = st.nscan
  scanAcLen : st.scanAc.length = st.nscan
  scanCompBound : ∀ c, c < st.nscan → st.scanComp.getD c 0 < 256
  scanDcBound : ∀ c, c < st.nscan → st.scanDc.getD c 0 < 16
  scanAcBound : ∀ c, c < st.nscan → st.scanAc.getD c 0 < 16
  scanCompSlice : ∀ c, c < st.nscan →
    (blk.drop (3313 + c)).take 1 = encodeLE 1 (st.scanComp.getD c 0)
  scanDcSlice : ∀ c, c < st.nscan →
    (blk.drop (3316 + c)).take 1 = encodeLE 1 (st.scanDc.getD c 0)
  scanAcSlice : ∀ c, c < st.nscan →
    (blk.drop (3319 + c)).take 1 = encodeLE 1 (st.scanAc.getD c 0)

/-- The info-block fields read by the generated JPEG helpers, tied to a spec
    `JpegSt`.  A slice is only required once the spec state says the field has
    been parsed (e.g. `st.width ≠ 0` means a SOF segment supplied it).  This
    makes the predicate hold of the arbitrary entry block and be preserved by
    every segment step. -/
structure InfoMatches (blk : List UInt8) (st : JpegSt) : Prop where
  hlen : blk.length = 3328
  width32 : st.width < 4294967296
  height32 : st.height < 4294967296
  restart16 : st.restart < 65536
  channels8 : st.channels < 256
  ncomp8 : st.sofIds.length < 256
  comp3 : st.sofIds.length ≤ 3
  sofId8 : ∀ j, st.sofIds.getD j 0 < 256
  sofQ8 : ∀ j, st.sofQ.getD j 0 < 256
  widthSlice : st.width ≠ 0 → (blk.drop 8).take 4 = encodeLE 4 st.width
  heightSlice : st.height ≠ 0 → (blk.drop 12).take 4 = encodeLE 4 st.height
  restartSlice : (blk.drop 16).take 2 = encodeLE 2 st.restart
  channelsSlice : (blk.drop 18).take 1 = [st.channels.toUInt8]
  ncompSlice : st.sofIds.length ≠ 0 → (blk.drop 22).take 1 = [st.sofIds.length.toUInt8]
  sofIdSlice : ∀ j, j < st.sofIds.length →
    (blk.drop (23 + j)).take 1 = [(st.sofIds.getD j 0).toUInt8]
  sofQSlice : ∀ j, j < st.sofIds.length →
    (blk.drop (32 + j)).take 1 = [(st.sofQ.getD j 0).toUInt8]
  haveQuantSlice : ∀ t, t < 4 → st.haveQuant.getD t false = true →
    (blk.drop (35 + t)).take 1 = [(1 : Nat).toUInt8]
  haveHuffSlice : ∀ t, t < 8 → st.haveHuff.getD t false = true →
    (blk.drop (295 + t)).take 1 = [(1 : Nat).toUInt8]
  haveRestartSlice : (blk.drop 3322).take 1 =
    [((if st.haveRestart then 1 else 0 : Nat)).toUInt8]
  haveIff : ∀ t, t < 4 → (byteAt blk (35 + t) = 1 ↔ st.haveQuant.getD t false = true)
  quantMatch : ∀ t, t < 4 → ∀ j, j < 64 →
    byteAt blk (39 + t * 64 + j) = (st.quant.getD t []).getD j 0
  haveQuantLen : st.haveQuant.length = 4
  quantLen : st.quant.length = 4
  sofQ3 : ∀ j, j < st.sofIds.length → st.sofQ.getD j 0 ≤ 3
  layout : DecodeLayoutMatch blk st
  huff : HuffStateMatch blk st
  haveHuffLen8 : 8 ≤ st.haveHuff.length
  huffBitsLen8 : 8 ≤ st.huffBits.length
  huffValsLen8 : 8 ≤ st.huffVals.length
  scanOffset64 : st.scanOffset < 18446744073709551616
  scanOffsetSlice : (blk.drop 0).take 8 = encodeLE 8 st.scanOffset

end NANO.C.Proofs.StateInv
