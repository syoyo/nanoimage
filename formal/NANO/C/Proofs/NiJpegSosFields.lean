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

/-- A non-empty component-check run implies the SOF component list is
    non-empty (the first lookup must succeed). -/
theorem jpegSOS_goC_sofIds_ne (d : List UInt8) (off2 : Nat) :
    ∀ (n : Nat), 0 < n → ∀ (c : Nat) (st st' : JpegSt),
      jpegSOS.goC d off2 n c st = .ok st' → st.sofIds ≠ [] := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
      intro hn c st st' h
      rw [jpegSOS.goC] at h
      split at h
      · simp at h
      · rename_i sofIdx hidx
        split at h
        · simp at h
        · by_cases hn0 : n = 0
          · subst hn0
            simp only [jpegSOS.goC] at h
            intro hempty
            rw [hempty] at hidx
            simp at hidx
          · exact ih (by omega) (c + 1) st st' h

/-- Every component processed by the check loop has a successful SOF lookup. -/
theorem jpegSOS_goC_findIdx_some (d : List UInt8) (off2 : Nat) :
    ∀ (n c : Nat) (st st' : JpegSt), jpegSOS.goC d off2 n c st = .ok st' →
      ∀ j, j < n →
        ∃ i, st.sofIds.findIdx? (fun x => x = byteAt d (off2 + 1 + (c + j) * 2)) = some i := by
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
        · simp at h
        · by_cases hj0 : j = 0
          · subst hj0
            exact ⟨sofIdx, by simpa using hidx⟩
          · have hj' : j - 1 < n := by omega
            obtain ⟨i, hi⟩ := ih (c + 1) st st' h (j - 1) hj'
            exact ⟨i, by simpa [show c + 1 + (j - 1) = c + j by omega] using hi⟩

/-- Index properties of `List.findIdx?`: the found element satisfies the
    predicate and every earlier element does not. -/
theorem findIdx?_some_spec {l : List Nat} {p : Nat → Bool} {i : Nat}
    (h : l.findIdx? p = some i) :
    p (l.getD i 0) = true ∧ ∀ j, j < i → p (l.getD j 0) = false := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
      rw [List.findIdx?_cons] at h
      split at h
      · rename_i hx
        injection h with hi
        subst hi
        refine ⟨by simpa using hx, ?_⟩
        intro j hj
        omega
      · rename_i hx
        cases hmap : xs.findIdx? p with
        | none => rw [hmap] at h; simp at h
        | some j =>
            rw [hmap] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨h1, h2⟩ := ih hmap
            refine ⟨?_, ?_⟩
            · simpa using h1
            · intro k hk
              by_cases hk0 : k = 0
              · subst hk0
                cases hpx : p x <;> simp_all
              · have hk' : k - 1 < j := by omega
                have hkEq : k = (k - 1) + 1 := by omega
                rw [hkEq]
                exact h2 (k - 1) hk' 

/-- The SOF index of every SOS component, with its value and minimality
    properties (the callee's `hFindAt`/`hFindBefore`). -/
theorem jpegSOS_findIdx_spec (d : List UInt8) (off2 : Nat) :
    ∀ (n c : Nat) (st st' : JpegSt), 0 < n → jpegSOS.goC d off2 n c st = .ok st' →
      ∀ j, j < n → ∃ i,
        st.sofIds.findIdx? (fun x => x = byteAt d (off2 + 1 + (c + j) * 2)) = some i ∧
        st.sofIds.getD i 0 = byteAt d (off2 + 1 + (c + j) * 2) ∧
        ∀ t, t < i → st.sofIds.getD t 0 ≠ byteAt d (off2 + 1 + (c + j) * 2) := by
  intro n c st st' hn h j hj
  obtain ⟨i, hi⟩ := jpegSOS_goC_findIdx_some d off2 n c st st' h j hj
  obtain ⟨h1, h2⟩ := findIdx?_some_spec hi
  refine ⟨i, hi, ?_, ?_⟩
  · exact of_decide_eq_true h1
  · intro t ht
    have := h2 t ht
    intro heq
    rw [heq, decide_eq_true rfl] at this
    exact absurd this (by simp)

/-- Selector-table bounds for every component processed by the check loop. -/
theorem jpegSOS_goC_sel_bounds (d : List UInt8) (off2 : Nat) :
    ∀ (n c : Nat) (st st' : JpegSt), jpegSOS.goC d off2 n c st = .ok st' →
      ∀ j, j < n →
        byteAt d (off2 + 2 + (c + j) * 2) / 16 ≤ 3 ∧
        byteAt d (off2 + 2 + (c + j) * 2) % 16 ≤ 3 := by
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
          · subst hj0
            simp only [Nat.add_zero]
            have htd : ¬ byteAt d (off2 + 2 + c * 2) / 16 > 3 :=
              fun hh => hcheck (Or.inl hh)
            have hta : ¬ byteAt d (off2 + 2 + c * 2) % 16 > 3 :=
              fun hh => hcheck (Or.inr (Or.inl hh))
            exact ⟨by omega, by omega⟩
          · have hj' : j - 1 < n := by omega
            obtain ⟨h1, h2⟩ := ih (c + 1) st st' h (j - 1) hj'
            rw [show c + 1 + (j - 1) = c + j by omega] at h1 h2
            exact ⟨h1, h2⟩

theorem jpegSOS_fields (d : List UInt8) (size off : Nat) (st stF : JpegSt)
    (hsize : size < 18446744073709551616)
    (h : jpegSOS d size off st = .ok stF) :
    stF.width = st.width ∧ stF.height = st.height ∧
    stF.restart = st.restart ∧ stF.haveRestart = st.haveRestart ∧
    stF.sofIds = st.sofIds ∧ stF.sofQ = st.sofQ ∧
    stF.haveQuant = st.haveQuant ∧ stF.quant = st.quant ∧
    stF.haveHuff = st.haveHuff ∧ stF.channels = stF.nscan ∧
    stF.nscan = byteAt d (off + 2) ∧
    (byteAt d (off + 2) = 1 ∨ byteAt d (off + 2) = 3) ∧
    (st.channels = 1 ∨ st.channels = 3) ∧
    stF.scanOffset = off + 2 + (rd16be d off - 2) ∧
    off + 2 ≤ size ∧ 6 ≤ rd16be d off ∧ off + 2 + rd16be d off - 2 ≤ size ∧
    stF.scanOffset < 18446744073709551616 ∧
    (st.haveRestart = false ∨ st.restart = 0) ∧
    (byteAt d (off + 2 + 1 + byteAt d (off + 2) * 2) = 0 ∧
     byteAt d (off + 2 + 1 + byteAt d (off + 2) * 2 + 1) = 63 ∧
     byteAt d (off + 2 + 1 + byteAt d (off + 2) * 2 + 2) = 0) ∧
    byteAt d (off + 2) ≤ 3 ∧
    1 + byteAt d (off + 2) * 2 + 3 ≤ rd16be d off - 2 ∧
    jpegSOS.goC d (off + 2) (byteAt d (off + 2)) 0 st = .ok st ∧
    st.width ≠ 0 ∧ st.height ≠ 0 ∧ byteAt d (off + 2) = st.channels := by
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
      subst st'
      simp only [Except.ok.injEq] at h
      have hn : byteAt d (off + 2) = st.channels := by
        by_cases hb : byteAt d (off + 2) = st.channels
        · exact hb
        · exact absurd (Or.inl hb) h4
      have hn13 : byteAt d (off + 2) = 1 ∨ byteAt d (off + 2) = 3 := by
        by_cases hb1 : byteAt d (off + 2) = 1
        · exact Or.inl hb1
        by_cases hb3 : byteAt d (off + 2) = 3
        · exact Or.inr hb3
        · exact absurd (Or.inr ⟨hb1, hb3⟩) h4
      have hch13 : st.channels = 1 ∨ st.channels = 3 := by
        by_cases hc1 : st.channels = 1
        · exact Or.inl hc1
        by_cases hc3 : st.channels = 3
        · exact Or.inr hc3
        · exfalso
          apply h3
          by_cases hw : st.width = 0
          · exact Or.inl hw
          by_cases hh : st.height = 0
          · exact Or.inr (Or.inl hh)
          · exact Or.inr (Or.inr ⟨hc1, hc3⟩)
      subst h
      have g1 : off + 2 ≤ size := by omega
      have g2 : 6 ≤ rd16be d off := by
        by_contra hc
        exact h2 (Or.inl (by omega))
      have g3 : off + 2 + rd16be d off - 2 ≤ size := by
        by_contra hc
        exact h2 (Or.inr (by omega))
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, rfl, hn13, hch13, rfl,
        g1, g2, g3, by
          show off + 2 + (rd16be d off - 2) < 18446744073709551616
          have h2 : 2 ≤ rd16be d off := by omega
          have hEq : off + 2 + (rd16be d off - 2) = off + 2 + rd16be d off - 2 := by omega
          exact lt_of_le_of_lt (by rw [hEq]; exact g3) hsize,
        by
          by_cases hh : st.haveRestart = true
          · right
            by_contra hc
            exact h7 ⟨hh, hc⟩
          · left
            simpa using hh,
        by
          by_cases b0 : byteAt d (off + 2 + 1 + byteAt d (off + 2) * 2) = 0
          · by_cases b1 : byteAt d (off + 2 + 1 + byteAt d (off + 2) * 2 + 1) = 63
            · by_cases b2 : byteAt d (off + 2 + 1 + byteAt d (off + 2) * 2 + 2) = 0
              · exact ⟨b0, b1, b2⟩
              · exfalso; exact h6 (by simp [b2])
            · exfalso; exact h6 (by simp [b1])
          · exfalso; exact h6 (by simp [b0]),
        by omega,
        by omega,
        by simpa [hg],
        by intro hw; exact h3 (Or.inl hw),
        by intro hh; exact h3 (Or.inr (Or.inl hh)),
        by simpa using hn⟩

/-- Extra field equalities for a successful SOS parse (the scan table state). -/
theorem jpegSOS_fields_extra (d : List UInt8) (size off : Nat) (st stF : JpegSt)
    (hsize : size < 18446744073709551616)
    (h : jpegSOS d size off st = .ok stF) :
    stF.maxH = st.maxH ∧ stF.maxV = st.maxV ∧
    stF.sofH = st.sofH ∧ stF.sofV = st.sofV ∧
    stF.huffBits = st.huffBits ∧ stF.huffVals = st.huffVals ∧
    stF.nscan = byteAt d (off + 2) ∧
    stF.scanComp = (List.range (byteAt d (off + 2))).map (fun c =>
      match st.sofIds.findIdx? (fun x => x = byteAt d (off + 2 + 1 + c * 2)) with
      | some i => i | none => 255) ∧
    stF.scanDc = (List.range (byteAt d (off + 2))).map
      (fun c => byteAt d (off + 2 + 2 + c * 2) / 16) ∧
    stF.scanAc = (List.range (byteAt d (off + 2))).map
      (fun c => byteAt d (off + 2 + 2 + c * 2) % 16) := by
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
      subst st'
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end NANO.C.Proofs.SosFields
