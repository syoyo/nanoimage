/-
  Generic induction for the u64-counter loops of `ni_jpeg_decode_into`
  (loops 5-8), with per-iteration and condition hypotheses supplied by the
  color/concrete proofs.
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
import NANO.C.Proofs.NiJpegDecodeBlockCompose
import NANO.C.Proofs.NiJpegDecodeMcu
import NANO.C.Proofs.NiJpegColor

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Condition expression of an `if`-shaped loop body. -/
def loopCondOf (body : Stmt) : Expr :=
  match body with
  | .ite c _ _ => c
  | _ => .const (boolVal false)

/-- Generic fuel induction for a loop whose counter is a u64 local. -/
theorem exs_loop_u64_fuel (loopStmt : Stmt) (body step : Stmt)
    (hloop : loopStmt = .loop body step)
    (hbody : body = .ite (loopCondOf body)
      (match body with | .ite _ a _ => a | _ => .skip) .brk)
    (s : State) (id k d bound : Nat)
    (hl : s.locals id = some (.int ⟨64, false⟩ k))
    (hk : k + d = bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound →
      s'.locals id = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound →
      s'.locals id = some (.int ⟨64, false⟩ kk) →
      ∃ s'' : State, ∃ s2 : State, ∃ o : Outcome, ∃ kk' : Nat,
        ExS Gen.prog s' body o s'' ∧
        ((o = .normal ∨ o = .cont) →
          kk < kk' ∧ kk' ≤ bound ∧
          ExS Gen.prog s'' step .normal s2 ∧
          s2.locals id = some (.int ⟨64, false⟩ kk')) ∧
        (o = .brk → True) ∧ (∀ v, o = .ret v → True)) :
    ∃ s' o, ExS Gen.prog s loopStmt o s' ∧
      (o = .brk → True) ∧ (∀ v, o = .ret v → True) := by
  induction d using Nat.strong_induction_on generalizing s k with
  | h d ih =>
      by_cases hd0 : d = 0
      · subst d
        have hkbound : k = bound := by omega
        subst k
        have hc := hcond s bound (by omega) hl
        have hc' : EvE Gen.prog s (loopCondOf body) (boolVal false) := by simpa using hc
        have hbrk : ExS Gen.prog s body .brk s :=
          by rw [hbody]; exact ExS.ite hc' (truthy_boolVal false) ExS.brk
        refine ⟨s, .normal, ?_, ?_, ?_⟩
        · rw [hloop]
          exact ExS.loop_brk hbrk
        · intro _; trivial
        · intro v _; trivial
      · by_cases hkge : k ≥ bound
        · have hc := hcond s k (by omega) hl
          have hc' : EvE Gen.prog s (loopCondOf body) (boolVal false) := by
            simpa [show ¬ k < bound from by omega] using hc
          have hbrk : ExS Gen.prog s body .brk s :=
            by rw [hbody]; exact ExS.ite hc' (truthy_boolVal false) ExS.brk
          refine ⟨s, .normal, ?_, ?_, ?_⟩
          · rw [hloop]
            exact ExS.loop_brk hbrk
          · intro _; trivial
          · intro v _; trivial
        · have hklt : k < bound := by omega
          obtain ⟨s'', s2, o, kk', hBody, hadv, hbrkp, hretp⟩ := hstep s k hklt hl
          by_cases ho : o = .normal ∨ o = .cont
          · rcases (hadv ho) with ⟨hkklt, hkkle, hStepEx, hl2⟩
            have hfuel : bound - kk' < d := by omega
            have hkle : kk' + (bound - kk') = bound := by omega
            obtain ⟨sfin, ofin, hrec, hfinbrk, hfinret⟩ :=
              ih (bound - kk') hfuel s2 kk' hl2 hkle
            refine ⟨sfin, ofin, ?_, hfinbrk, hfinret⟩
            rw [hloop]
            exact ExS.loop_next hBody ho hStepEx (by simpa [hloop] using hrec)
          · have hbrkOrRet : o = .brk ∨ (∃ v, o = .ret v) := by
              cases o with
              | normal => exact False.elim (ho (Or.inl rfl))
              | cont => exact False.elim (ho (Or.inr rfl))
              | brk => exact Or.inl rfl
              | ret v => exact Or.inr ⟨v, rfl⟩
            rcases hbrkOrRet with hbrko | ⟨v, hreto⟩
            · refine ⟨s'', .normal, ?_, ?_, ?_⟩
              · rw [hloop]
                rw [hbrko] at hBody
                exact ExS.loop_brk hBody
              · intro _; trivial
              · intro v' _; trivial
            · refine ⟨s'', .ret v, ?_, ?_, ?_⟩
              · rw [hloop]
                rw [hreto] at hBody
                exact ExS.loop_ret hBody
              · intro _; trivial
              · intro v' hv
                exact hretp v' (hreto.trans hv)

/-- Generic loop induction with fuel `bound - k`. -/
theorem exs_loop_u64 (loopStmt : Stmt) (body step : Stmt)
    (hloop : loopStmt = .loop body step)
    (hbody : body = .ite (loopCondOf body)
      (match body with | .ite _ a _ => a | _ => .skip) .brk)
    (s : State) (id k bound : Nat)
    (hl : s.locals id = some (.int ⟨64, false⟩ k)) (hk : k ≤ bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound →
      s'.locals id = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound →
      s'.locals id = some (.int ⟨64, false⟩ kk) →
      ∃ s'' : State, ∃ s2 : State, ∃ o : Outcome, ∃ kk' : Nat,
        ExS Gen.prog s' body o s'' ∧
        ((o = .normal ∨ o = .cont) →
          kk < kk' ∧ kk' ≤ bound ∧
          ExS Gen.prog s'' step .normal s2 ∧
          s2.locals id = some (.int ⟨64, false⟩ kk')) ∧
        (o = .brk → True) ∧ (∀ v, o = .ret v → True)) :
    ∃ s' o, ExS Gen.prog s loopStmt o s' ∧
      (o = .brk → True) ∧ (∀ v, o = .ret v → True) :=
  exs_loop_u64_fuel loopStmt body step hloop hbody s id k (bound - k) bound hl
    (by omega) hcond hstep

end NANO.C.Proofs
