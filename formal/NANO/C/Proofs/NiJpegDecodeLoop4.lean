/-
  Concrete structure of loop 4 (the component sampling loop, u8 counter local 21)
  and a generic u8-counter induction.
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
import NANO.C.Proofs.NiJpegColor
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeOutputLoops

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

def loop4Body : Stmt := (.ite (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21)) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3312)))) (.seq (.set 47 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3313) (.var 21) 1))) (.seq (.set 48 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 26) (.var 47) 1))) (.seq (.set 49 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 29) (.var 47) 1))) (.seq (.set 50 (.bin .div (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 41) (.cast ⟨64, false⟩ (.var 48))) (.var 13))) (.seq (.set 51 (.bin .div (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 40) (.cast ⟨64, false⟩ (.var 49))) (.var 14))) (.seq (.set 52 (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.bin .div (some ⟨64, false⟩) (.var 51) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (.cast ⟨64, false⟩ (.var 48))) (.bin .div (some ⟨64, false⟩) (.var 50) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))) (.seq (.set 53 (.bin .band (some ⟨64, false⟩) (.var 50) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))) (.seq (.set 54 (.bin .band (some ⟨64, false⟩) (.var 51) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))) (.seq (.set 55 (.load (.int ⟨8, false⟩) (.index (.var 6) (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) (.var 52)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 64)))) (.bin .mul (some ⟨64, false⟩) (.var 54) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) (.var 53)) 1))) (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21)) (.const (.int ⟨32, false⟩ 0))) (.set 44 (.var 55)) (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21)) (.const (.int ⟨32, false⟩ 1))) (.set 45 (.var 55)) (.set 46 (.var 55))))))))))))) .brk)

def loop4Step : Stmt := .set 21 (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21)) (.const (.int ⟨32, true⟩ 1))))

theorem loop4_body_eq : Gen.ni_jpeg_decode_into_loop4 = .loop loop4Body loop4Step := by
  dsimp [Gen.ni_jpeg_decode_into_loop4, loop4Body, loop4Step]

theorem loop4Body_shape : loop4Body = .ite (loopCondOf loop4Body)
    (match loop4Body with | .ite _ a _ => a | _ => .skip) .brk := by
  dsimp [loop4Body]
  rfl

theorem exs_loop_u8_fuel (loopStmt : Stmt) (body step : Stmt)
    (hloop : loopStmt = .loop body step)
    (hbody : body = .ite (loopCondOf body)
      (match body with | .ite _ a _ => a | _ => .skip) .brk)
    (s : State) (id k d bound : Nat)
    (hl : s.locals id = some (.int ⟨8, false⟩ k))
    (hk : k + d = bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound →
      s'.locals id = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound →
      s'.locals id = some (.int ⟨8, false⟩ kk) →
      ∃ s'' : State, ∃ s2 : State, ∃ o : Outcome, ∃ kk' : Nat,
        ExS Gen.prog s' body o s'' ∧
        ((o = .normal ∨ o = .cont) →
          kk < kk' ∧ kk' ≤ bound ∧
          ExS Gen.prog s'' step .normal s2 ∧
          s2.locals id = some (.int ⟨8, false⟩ kk')) ∧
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



/-- Generic u8 loop induction with fuel `bound - k`. -/
theorem exs_loop_u8 (loopStmt : Stmt) (body step : Stmt)
    (hloop : loopStmt = .loop body step)
    (hbody : body = .ite (loopCondOf body)
      (match body with | .ite _ a _ => a | _ => .skip) .brk)
    (s : State) (id k bound : Nat)
    (hl : s.locals id = some (.int ⟨8, false⟩ k)) (hk : k ≤ bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound →
      s'.locals id = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound →
      s'.locals id = some (.int ⟨8, false⟩ kk) →
      ∃ s'' : State, ∃ s2 : State, ∃ o : Outcome, ∃ kk' : Nat,
        ExS Gen.prog s' body o s'' ∧
        ((o = .normal ∨ o = .cont) →
          kk < kk' ∧ kk' ≤ bound ∧
          ExS Gen.prog s'' step .normal s2 ∧
          s2.locals id = some (.int ⟨8, false⟩ kk')) ∧
        (o = .brk → True) ∧ (∀ v, o = .ret v → True)) :
    ∃ s' o, ExS Gen.prog s loopStmt o s' ∧
      (o = .brk → True) ∧ (∀ v, o = .ret v → True) :=
  exs_loop_u8_fuel loopStmt body step hloop hbody s id k (bound - k) bound hl
    (by omega) hcond hstep

/-- Loop 4 induction, with the per-component sampling/color step explicit. -/
theorem loop4_exs (s : State) (c nscan : Nat)
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c)) (hle : c ≤ nscan)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ nscan →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop4Body) (boolVal (decide (kk < nscan))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < nscan →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) →
      ∃ s'' : State, ∃ s2 : State, ∃ o : Outcome, ∃ kk' : Nat,
        ExS Gen.prog s' loop4Body o s'' ∧
        ((o = .normal ∨ o = .cont) →
          kk < kk' ∧ kk' ≤ nscan ∧
          ExS Gen.prog s'' loop4Step .normal s2 ∧
          s2.locals 21 = some (.int ⟨8, false⟩ kk')) ∧
        (o = .brk → True) ∧ (∀ v, o = .ret v → True)) :
    ∃ s' o, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop4 o s' ∧
      (o = .brk → True) ∧ (∀ v, o = .ret v → True) :=
  exs_loop_u8 Gen.ni_jpeg_decode_into_loop4 loop4Body loop4Step
    loop4_body_eq loop4Body_shape s 21 c nscan hl21 hle hcond hstep

end NANO.C.Proofs
