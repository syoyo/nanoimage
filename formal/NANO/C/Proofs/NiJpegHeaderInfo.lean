/-
  The info-block invariant bridging the generated JPEG header info block and
  the spec `JpegSt`.  Defined in its own module so both the invariant
  preservation layers (`NiJpegHeaderStateInv`) and the walk-trace composition
  (`NiJpegHeaderSuccessFull`) can use it without an import cycle.
-/
import Mathlib
import NANO.Jpeg
import NANO.C.Lemmas

set_option linter.unusedVariables false

namespace NANO.C.Proofs.StateInv
open NANO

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

end NANO.C.Proofs.StateInv
