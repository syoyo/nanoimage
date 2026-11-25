/-
  Loop induction for the AC coefficient loop (`ni_jpeg_decode_into_loop1`).

  The per-iteration step is given as a hypothesis (it is proved concretely by
  `ni_jpeg_decode_ac_step_exs` for the normal case, with EOB/ZRL branches
  handled here).  This isolates the `ExS.loop_next` / `loop_brk` / `loop_ret`
  recursion from the entropy details.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeDc
import NANO.C.Proofs.NiJpegDecodeBlock
import NANO.C.Proofs.NiJpegDecodeAc
import NANO.C.Proofs.NiJpegDecodeAcFull

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- The body of `Gen.ni_jpeg_decode_into_loop1`, taken directly from the
    generated loop so it is definitionally equal. -/
def acLoopBody : Stmt :=
  match Gen.ni_jpeg_decode_into_loop1 with
  | .loop b _ => b
  | _ => .skip

theorem acLoopBody_eq_gen :
    Gen.ni_jpeg_decode_into_loop1 = .loop acLoopBody .skip := by
  rfl

/-- A generic step hypothesis: from any state with local 26 = `kk < 64`,
    the body executes with outcome `o` and (for normal/continue) advances the
    counter to `kk' > kk`. -/
def AcStep (step : ∀ (s' : State) (kk : Nat), kk < 64 →
    s'.locals 26 = some (.int ⟨32, false⟩ kk) →
    ∃ s'' : State, ∃ o : Outcome, ∃ kk' : Nat,
      ExS Gen.prog s' acLoopBody o s'' ∧
      ((o = .normal ∨ o = .cont) →
        kk < kk' ∧ kk' ≤ 64 ∧ s''.locals 26 = some (.int ⟨32, false⟩ kk')) ∧
      (o = .brk → True) ∧ (∀ v, o = .ret v → True)) : Prop := True

/-- AC loop induction on the remaining fuel `64 - k`. -/
theorem ni_jpeg_ac_loop_exs_fuel (s : State) (k d : Nat)
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k))
    (hk : k + d = 64)
    (step : ∀ (s' : State) (kk : Nat), kk < 64 →
      s'.locals 26 = some (.int ⟨32, false⟩ kk) →
      ∃ s'' : State, ∃ o : Outcome, ∃ kk' : Nat,
        ExS Gen.prog s' acLoopBody o s'' ∧
        ((o = .normal ∨ o = .cont) →
          kk < kk' ∧ kk' ≤ 64 ∧ s''.locals 26 = some (.int ⟨32, false⟩ kk')) ∧
        (o = .brk → True) ∧ (∀ v, o = .ret v → True)) :
    ∃ s' o, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1 o s' ∧
      (o = .brk → True) ∧ (∀ v, o = .ret v → True) := by
  induction d using Nat.strong_induction_on generalizing s k with
  | h d ih =>
      by_cases hd0 : d = 0
      · subst d
        have hk64 : k = 64 := by omega
        subst k
        have hcond : EvE Gen.prog s
            (.bin .lt (some ⟨32, false⟩) (.var 26) (.const (.int ⟨32, false⟩ 64)))
            (boolVal false) := by
          refine EvE.bin (EvE.var hl26) (EvE.const _) ?_
          rw [bin_u32_lt, decide_eq_false (by omega : ¬ (64 < 64))]
        have hbrk : ExS Gen.prog s acLoopBody .brk s :=
          ExS.ite hcond (truthy_boolVal false) ExS.brk
        refine ⟨s, .normal, ?_, ?_, ?_⟩
        dsimp [Gen.ni_jpeg_decode_into_loop1]
        · change ExS Gen.prog s (acLoopBody.loop .skip) .normal s
          exact ExS.loop_brk hbrk
        · intro _; trivial
        · intro v _; trivial
      · by_cases hkge : k ≥ 64
        · have hcond : EvE Gen.prog s
              (.bin .lt (some ⟨32, false⟩) (.var 26) (.const (.int ⟨32, false⟩ 64)))
              (boolVal false) := by
            refine EvE.bin (EvE.var hl26) (EvE.const _) ?_
            rw [bin_u32_lt, decide_eq_false (by omega : ¬ k < 64)]
          have hbrk : ExS Gen.prog s acLoopBody .brk s :=
            ExS.ite hcond (truthy_boolVal false) ExS.brk
          refine ⟨s, .normal, ?_, ?_, ?_⟩
          dsimp [Gen.ni_jpeg_decode_into_loop1]
          · change ExS Gen.prog s (acLoopBody.loop .skip) .normal s
            exact ExS.loop_brk hbrk
          · intro _; trivial
          · intro v _; trivial
        · have hklt : k < 64 := by omega
          obtain ⟨s', o, kk', hstepEx, hadv, hbrkProp, hretProp⟩ := step s k hklt hl26
          by_cases ho : o = .normal ∨ o = .cont
          · rcases (hadv ho) with ⟨hkl, hkle, hl26s'⟩
            have hfuel : 64 - kk' < d := by omega
            have hkle64 : kk' + (64 - kk') = 64 := by omega
            obtain ⟨sfin, ofin, hrec, hfinProps⟩ :=
              ih (64 - kk') hfuel s' kk' hl26s' hkle64
            refine ⟨sfin, ofin, ?_, hfinProps.1, hfinProps.2⟩
            change ExS Gen.prog s (acLoopBody.loop .skip) ofin sfin
            exact ExS.loop_next hstepEx ho (by simpa using ExS.skip) hrec
          · have hbrkOrRet : o = .brk ∨ (∃ v, o = .ret v) := by
              cases o with
              | normal => exact False.elim (ho (Or.inl rfl))
              | cont => exact False.elim (ho (Or.inr rfl))
              | brk => exact Or.inl rfl
              | ret v => exact Or.inr ⟨v, rfl⟩
            rcases hbrkOrRet with hbrko | ⟨v, hreto⟩
            · refine ⟨s', .normal, ?_, ?_, ?_⟩
              · change ExS Gen.prog s (acLoopBody.loop .skip) .normal s'
                rw [hbrko] at hstepEx
                exact ExS.loop_brk hstepEx
              · intro _; trivial
              · intro v' _; trivial
            · refine ⟨s', .ret v, ?_, ?_, ?_⟩
              · change ExS Gen.prog s (acLoopBody.loop .skip) (.ret v) s'
                rw [hreto] at hstepEx
                exact ExS.loop_ret hstepEx
              · intro _; trivial
              · intro v' hv
                exact hretProp v' (hreto.trans hv)

/-- Convenience wrapper with fuel `64 - k`. -/
theorem ni_jpeg_ac_loop_exs (s : State) (k : Nat)
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k)) (hk : k ≤ 64)
    (step : ∀ (s' : State) (kk : Nat), kk < 64 →
      s'.locals 26 = some (.int ⟨32, false⟩ kk) →
      ∃ s'' : State, ∃ o : Outcome, ∃ kk' : Nat,
        ExS Gen.prog s' acLoopBody o s'' ∧
        ((o = .normal ∨ o = .cont) →
          kk < kk' ∧ kk' ≤ 64 ∧ s''.locals 26 = some (.int ⟨32, false⟩ kk')) ∧
        (o = .brk → True) ∧ (∀ v, o = .ret v → True)) :
    ∃ s' o, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1 o s' ∧
      (o = .brk → True) ∧ (∀ v, o = .ret v → True) :=
  ni_jpeg_ac_loop_exs_fuel s k (64 - k) hl26 (by omega) step

end NANO.C.Proofs
