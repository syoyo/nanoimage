/-
  Field extraction from a successful `jpegSOS`.

  The header state is only updated with `nscan`, `channels`, the scan tables
  and `scanOffset`; every other field is unchanged.  These facts instantiate
  `sos_preserves_info` when the walk reaches the SOS marker.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 16000000

namespace NANO.C.Proofs.SosFields
open NANO NANO.C

/-- The component-check loop of `jpegSOS` never changes the state. -/
theorem jpegSOS_goC_eq (d : List UInt8) (off2 : Nat) :
    ∀ (n c : Nat) (st st' : JpegSt), jpegSOS.goC d off2 n c st = .ok st' → st' = st
  | 0, _, st, st', h => by
      rw [jpegSOS.goC] at h
      exact (Except.ok.inj h).symm
  | n + 1, c, st, st', h => by
      rw [jpegSOS.goC] at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · exact jpegSOS_goC_eq d off2 n (c + 1) st st' h

theorem jpegSOS_fields (d : List UInt8) (size off : Nat) (st stF : JpegSt)
    (h : jpegSOS d size off st = .ok stF) :
    stF.width = st.width ∧ stF.height = st.height ∧
    stF.restart = st.restart ∧ stF.haveRestart = st.haveRestart ∧
    stF.sofIds = st.sofIds ∧ stF.sofQ = st.sofQ ∧
    stF.haveQuant = st.haveQuant ∧ stF.quant = st.quant ∧
    stF.haveHuff = st.haveHuff ∧ stF.channels = stF.nscan := by
  unfold jpegSOS at h
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure,
    Except.pure] at h
  by_cases h1 : off + 2 > size
  · simp [h1] at h
  rw [if_neg h1] at h
  by_cases h2 : rd16be d off < 6 ∨ off + 2 + rd16be d off - 2 > size
  · simp [h2] at h
  rw [if_neg h2] at h
  by_cases h3 : st.width = 0 ∨ st.height = 0 ∨ (st.channels ≠ 1 ∧ st.channels ≠ 3)
  · simp [h3] at h
  rw [if_neg h3] at h
  by_cases h4 : byteAt d (off + 2) ≠ st.channels ∨ (byteAt d (off + 2) ≠ 1 ∧ byteAt d (off + 2) ≠ 3)
  · simp [h4] at h
  rw [if_neg h4] at h
  by_cases h5 : 1 + byteAt d (off + 2) * 2 + 3 > rd16be d off - 2
  · simp [h5] at h
  rw [if_neg h5] at h
  by_cases h6 : byteAt d (off + 2 + 1 + byteAt d (off + 2) * 2) ≠ 0 ∨
      byteAt d (off + 2 + 1 + byteAt d (off + 2) * 2 + 1) ≠ 63 ∨
      byteAt d (off + 2 + 1 + byteAt d (off + 2) * 2 + 2) ≠ 0
  · simp [h6] at h
  rw [if_neg h6] at h
  by_cases h7 : st.haveRestart = true ∧ st.restart ≠ 0
  · simp [h7] at h
  rw [if_neg h7] at h
  cases hg : jpegSOS.goC d (off + 2) (byteAt d (off + 2)) 0 st with
  | error e => simp [hg] at h
  | ok st' =>
      rw [hg] at h
      dsimp only at h
      have hst' := jpegSOS_goC_eq d (off + 2) (byteAt d (off + 2)) 0 st st' hg
      subst hst'
      simp only [Except.ok.injEq] at h
      subst h
      simp [JpegSt.mk.injEq]

end NANO.C.Proofs.SosFields
