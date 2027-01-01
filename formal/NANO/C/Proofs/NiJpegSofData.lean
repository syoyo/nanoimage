/-
  Pure spec-side data extraction from a successful SOF0 `jpegSeg` step.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegHeaderSofLoop2
import NANO.C.Proofs.NiJpegSegMarker

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs.SofData
open NANO NANO.C NANO.C.Proofs

/-- The component-bad predicate of the SOF0 parser. -/
abbrev sofBad (d : List UInt8) (off ncomp i : Nat) : Bool :=
  decide (((List.range ncomp).map (fun j => byteAt d (off + 10 + j * 3))).getD i 0 > 3 ∨
    ((List.range ncomp).map (fun j => byteAt d (off + 9 + j * 3) / 16)).getD i 0 = 0 ∨
    ((List.range ncomp).map (fun j => byteAt d (off + 9 + j * 3) % 16)).getD i 0 = 0 ∨
    ((List.range ncomp).map (fun j => byteAt d (off + 9 + j * 3) / 16)).getD i 0 > 2 ∨
    ((List.range ncomp).map (fun j => byteAt d (off + 9 + j * 3) % 16)).getD i 0 > 2)

/-- Component well-formedness extracted from the negated `List.any` gate of
    the SOF0 parser. -/
theorem sofGood_of_any_false (d : List UInt8) (off ncomp : Nat)
    (h5f : ((List.range ncomp).any (sofBad d off ncomp)) = false) :
    ∀ j, j < ncomp → sfGood (fun i => byteAt d (off + 9 + i * 3))
      (fun i => byteAt d (off + 10 + i * 3)) j := by
  intro j hj
  have hmem : j ∈ List.range ncomp := List.mem_range.mpr hj
  have hfalse := List.any_eq_false.mp h5f j hmem
  have hget : ∀ (f : Nat → Nat),
      ((List.range ncomp).map f).getD j 0 = f j := by
    intro f
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hj]
  have hnot : ¬ (((List.range ncomp).map (fun j => byteAt d (off + 10 + j * 3))).getD j 0 > 3 ∨
      ((List.range ncomp).map (fun j => byteAt d (off + 9 + j * 3) / 16)).getD j 0 = 0 ∨
      ((List.range ncomp).map (fun j => byteAt d (off + 9 + j * 3) % 16)).getD j 0 = 0 ∨
      ((List.range ncomp).map (fun j => byteAt d (off + 9 + j * 3) / 16)).getD j 0 > 2 ∨
      ((List.range ncomp).map (fun j => byteAt d (off + 9 + j * 3) % 16)).getD j 0 > 2) := by
    intro hp
    have hb : sofBad d off ncomp j = true := by
      simp only [sofBad, decide_eq_true_eq]
      simpa only [hget] using hp
    exact hfalse hb
  rw [hget (fun j => byteAt d (off + 10 + j * 3)),
    hget (fun j => byteAt d (off + 9 + j * 3) / 16),
    hget (fun j => byteAt d (off + 9 + j * 3) % 16)] at hnot
  simp only [not_or] at hnot
  obtain ⟨hq, hraw, hraw', hraw2, hraw2'⟩ := hnot
  unfold sfGood
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- All data-level consequences of a successful SOF0 segment. -/
theorem jpegSeg_sof_data (d : List UInt8) (size off : Nat) (st st' : JpegSt) (noff : Nat)
    (hseg : jpegSeg d size 192 off st = .ok (st', noff)) :
    let ncomp := byteAt d (off + 7);
    6 ≤ rd16be d off - 2 ∧
    byteAt d (off + 2) = 8 ∧
    rd16be d (off + 3) ≠ 0 ∧ rd16be d (off + 5) ≠ 0 ∧
    (ncomp = 1 ∨ ncomp = 3) ∧
    6 + 3 * ncomp ≤ rd16be d off - 2 ∧
    (∀ j, j < ncomp → sfGood (fun i => byteAt d (off + 9 + i * 3))
      (fun i => byteAt d (off + 10 + i * 3)) j) := by
  obtain ⟨h0, h2, hb⟩ := SegMarker.jpegSeg_gates d size 192 off st st' noff hseg
  unfold jpegSeg at hseg
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure,
    Except.pure] at hseg
  rw [if_neg (by omega), if_neg (by omega)] at hseg
  rw [if_neg (by omega : (192 : Nat) ≠ 219)] at hseg
  rw [if_neg (by omega : (192 : Nat) ≠ 196)] at hseg
  rw [if_neg (by omega : (192 : Nat) ≠ 221)] at hseg
  simp only [if_true] at hseg
  by_cases h1 : rd16be d off - 2 < 6
  · rw [if_pos h1] at hseg
    exact absurd hseg (by simp)
  rw [if_neg h1] at hseg
  by_cases h2' : byteAt d (off + 2) ≠ 8 ∨ rd16be d (off + 5) = 0 ∨ rd16be d (off + 3) = 0
  · rw [if_pos h2'] at hseg
    exact absurd hseg (by simp)
  rw [if_neg h2'] at hseg
  by_cases h3 : byteAt d (off + 7) ≠ 1 ∧ byteAt d (off + 7) ≠ 3
  · rw [if_pos h3] at hseg
    exact absurd hseg (by simp)
  rw [if_neg h3] at hseg
  by_cases h4 : rd16be d off - 2 < 6 + 3 * byteAt d (off + 7)
  · rw [if_pos h4] at hseg
    exact absurd hseg (by simp)
  rw [if_neg h4] at hseg
  by_cases h5 : ((List.range (byteAt d (off + 7))).any (sofBad d off (byteAt d (off + 7)))) = true
  · rw [if_pos h5] at hseg
    exact absurd hseg (by simp)
  rw [if_neg h5] at hseg
  have hprec8 : byteAt d (off + 2) = 8 := by
    by_contra hc; exact h2' (Or.inl hc)
  have hwidNe : rd16be d (off + 5) ≠ 0 := by
    by_contra hc; exact h2' (Or.inr (Or.inl hc))
  have hhgtNe : rd16be d (off + 3) ≠ 0 := by
    by_contra hc; exact h2' (Or.inr (Or.inr hc))
  have hncomp : byteAt d (off + 7) = 1 ∨ byteAt d (off + 7) = 3 := by
    by_contra hc
    push_neg at hc
    exact h3 hc
  have hgood := sofGood_of_any_false d off (byteAt d (off + 7))
    (Bool.eq_false_iff.mpr h5)
  refine ⟨by omega, hprec8, hhgtNe, hwidNe, hncomp, by omega, hgood⟩

end NANO.C.Proofs.SofData
