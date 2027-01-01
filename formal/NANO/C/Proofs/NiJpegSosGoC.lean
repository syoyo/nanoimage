/-
  Per-component facts from the successful component-check loop of `jpegSOS`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegSosFields

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs.SosGoC
open NANO NANO.C NANO.C.Proofs

/-- Every component accepted by the SOS component loop has in-range selectors
    and present DC/AC Huffman and quantisation tables. -/
theorem jpegSOS_goC_component_good (d : List UInt8) (off2 : Nat) :
    ∀ (n c : Nat) (st st' : JpegSt), jpegSOS.goC d off2 n c st = .ok st' →
      ∀ j, j < n →
        byteAt d (off2 + 2 + (c + j) * 2) / 16 ≤ 3 ∧
        byteAt d (off2 + 2 + (c + j) * 2) % 16 ≤ 3 ∧
        st.haveHuff.getD (byteAt d (off2 + 2 + (c + j) * 2) / 16) false = true ∧
        st.haveHuff.getD (4 + byteAt d (off2 + 2 + (c + j) * 2) % 16) false = true ∧
        ∃ i, st.sofIds.findIdx?
            (fun x => x = byteAt d (off2 + 1 + (c + j) * 2)) = some i ∧
          st.haveQuant.getD (st.sofQ.getD i 0) false = true := by
  intro n
  induction n with
  | zero => intro c st st' h j hj; omega
  | succ n ih =>
      intro c st st' h j hj
      rw [jpegSOS.goC] at h
      split at h
      · simp at h
      · rename_i sofIdx hidx
        split at h
        · rename_i hcheck
          simp at h
        · rename_i hcheck
          by_cases hj0 : j = 0
          · subst j
            simp only [Nat.add_zero]
            set sel := byteAt d (off2 + 2 + c * 2)
            set td := sel / 16
            set ta := sel % 16
            have htd : ¬ td > 3 := fun hh => hcheck (Or.inl hh)
            have hta : ¬ ta > 3 := fun hh => hcheck (Or.inr (Or.inl hh))
            have hhd : st.haveHuff.getD td false = true := by
              cases hb : st.haveHuff.getD td false with
              | false => exact absurd (Or.inr (Or.inr (Or.inl hb))) hcheck
              | true => rfl
            have hha : st.haveHuff.getD (4 + ta) false = true := by
              cases hb : st.haveHuff.getD (4 + ta) false with
              | false =>
                  exact absurd (Or.inr (Or.inr (Or.inr (Or.inl hb)))) hcheck
              | true => rfl
            have hhq : st.haveQuant.getD (st.sofQ.getD sofIdx 0) false = true := by
              cases hb : st.haveQuant.getD (st.sofQ.getD sofIdx 0) false with
              | false =>
                  exact absurd (Or.inr (Or.inr (Or.inr (Or.inr hb)))) hcheck
              | true => rfl
            exact ⟨by omega, by omega, by simpa [td, sel] using hhd,
              by simpa [ta, sel] using hha, ⟨sofIdx, hidx, hhq⟩⟩
          · have hj' : j - 1 < n := by omega
            obtain ⟨h1, h2, h3, h4, h5⟩ := ih (c + 1) st st' h (j - 1) hj'
            have heq : c + 1 + (j - 1) = c + j := by omega
            rw [heq] at h1 h2 h3 h4 h5
            exact ⟨h1, h2, h3, h4, h5⟩

/-- A successful `findIdx?` returns an in-range index. -/
theorem findIdx?_some_lt {l : List Nat} {p : Nat → Bool} {i : Nat}
    (h : l.findIdx? p = some i) : i < l.length := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
      rw [List.findIdx?_cons] at h
      split at h
      · injection h with hi
        subst hi
        simp
      · rename_i hx
        cases hmap : xs.findIdx? p with
        | none => rw [hmap] at h; simp at h
        | some j =>
            rw [hmap] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            have hj := ih hmap
            simp
            omega

end NANO.C.Proofs.SosGoC
