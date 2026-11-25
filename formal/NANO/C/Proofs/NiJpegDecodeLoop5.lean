/-
  Concrete structure of loop 5 (the MCU-column pixel loop) of `ni_jpeg_decode_into`.
  The per-pixel sampling/color work is supplied as an exact body ExS hypothesis.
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

def loop5Body : Stmt := (.ite (.bin .lt (some ⟨64, false⟩) (.var 41) (.var 15)) (.seq (.set 43 (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 19) (.var 15)) (.var 41))) (.seq (.set 44 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) (.seq (.set 45 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) (.seq (.set 46 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 43) (.cast ⟨64, false⟩ (.var 9))) .brk .skip) (.seq (.seq (.set 21 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) Gen.ni_jpeg_decode_into_loop4) (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 11)) (.const (.int ⟨32, false⟩ 1))) (.store (.int ⟨8, false⟩) (.index (.var 3) (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 12)) (.var 43)) 1) (.var 44)) (.seq (.set 56 (.cast ⟨32, true⟩ (.var 44))) (.seq (.set 57 (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 45)) (.const (.int ⟨32, true⟩ 128)))) (.seq (.set 58 (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 46)) (.const (.int ⟨32, true⟩ 128)))) (.seq (.set 59 (.bin .add (some ⟨32, true⟩) (.var 56) (.bin .shr (some ⟨32, true⟩) (.bin .mul (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 91881)) (.var 58)) (.const (.int ⟨32, true⟩ 16))))) (.seq (.set 60 (.bin .sub (some ⟨32, true⟩) (.var 56) (.bin .shr (some ⟨32, true⟩) (.bin .add (some ⟨32, true⟩) (.bin .mul (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 22554)) (.var 57)) (.bin .mul (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 46802)) (.var 58))) (.const (.int ⟨32, true⟩ 16))))) (.seq (.set 61 (.bin .add (some ⟨32, true⟩) (.var 56) (.bin .shr (some ⟨32, true⟩) (.bin .mul (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 116130)) (.var 57)) (.const (.int ⟨32, true⟩ 16))))) (.seq (.store (.int ⟨8, false⟩) (.index (.var 3) (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 12)) (.bin .mul (some ⟨64, false⟩) (.var 43) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))) 1) (.call 7 [(.var 59)])) (.seq (.store (.int ⟨8, false⟩) (.index (.var 3) (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 12)) (.bin .mul (some ⟨64, false⟩) (.var 43) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1) (.call 7 [(.var 60)])) (.store (.int ⟨8, false⟩) (.index (.var 3) (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 12)) (.bin .mul (some ⟨64, false⟩) (.var 43) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2)))) 1) (.call 7 [(.var 61)]))))))))))))))))) .brk)

def loop5Step : Stmt := .set 41 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 41)) (.const (.int ⟨64, false⟩ 1))))

theorem loop5_body_eq : Gen.ni_jpeg_decode_into_loop5 = .loop loop5Body loop5Step := by
  rfl

theorem loop5Body_shape : loop5Body = .ite (loopCondOf loop5Body)
    (match loop5Body with | .ite _ a _ => a | _ => .skip) .brk := by
  dsimp [loop5Body]
  rfl

theorem loop5_step_exs (s s' : State) (o : Outcome)
    (hBody : ExS Gen.prog s loop5Body o s') :
    ExS Gen.prog s loop5Body o s' := hBody

theorem loop5_inc_exs (s : State) (xx : Nat)
    (hl41 : s.locals 41 = some (.int ⟨64, false⟩ xx))
    (hsmall : xx + 1 < 18446744073709551616) :
    ExS Gen.prog s loop5Step .normal
      { s with locals := s.locals.upd 41 (.int ⟨64, false⟩ (xx + 1)) } := by
  have hadd : evalBin .add (some ⟨64, false⟩)
      (.int ⟨64, false⟩ xx) (.int ⟨64, false⟩ 1) = .ok (.int ⟨64, false⟩ (xx + 1)) := by
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, Nat.mod_eq_of_lt hsmall]
  have hc1 : evalCast ⟨64, false⟩ (.int ⟨64, false⟩ xx) =
      .ok (.int ⟨64, false⟩ xx) := by
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : xx < 18446744073709551616)]
  have hc2 : evalCast ⟨64, false⟩ (.int ⟨64, false⟩ (xx+1)) =
      .ok (.int ⟨64, false⟩ (xx+1)) := by
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hsmall]
  dsimp [loop5Step]
  exact ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var hl41) hc1) (EvE.const _) hadd) hc2)

theorem loop5_exs (s : State) (xx mcuW : Nat)
    (hl41 : s.locals 41 = some (.int ⟨64, false⟩ xx)) (hle : xx ≤ mcuW)
    (hmcuW64 : mcuW < 18446744073709551616)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ mcuW →
      s'.locals 41 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop5Body) (boolVal (decide (kk < mcuW))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < mcuW →
      s'.locals 41 = some (.int ⟨64, false⟩ kk) →
      ∃ s'' : State, ∃ s2 : State, ∃ o : Outcome, ∃ kk' : Nat,
        ExS Gen.prog s' loop5Body o s'' ∧
        ((o = .normal ∨ o = .cont) →
          kk < kk' ∧ kk' ≤ mcuW ∧
          ExS Gen.prog s'' loop5Step .normal s2 ∧
          s2.locals 41 = some (.int ⟨64, false⟩ kk')) ∧
        (o = .brk → True) ∧ (∀ v, o = .ret v → True)) :
    ∃ s' o, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop5 o s' ∧
      (o = .brk → True) ∧ (∀ v, o = .ret v → True) :=
  exs_loop_u64 Gen.ni_jpeg_decode_into_loop5 loop5Body loop5Step
    loop5_body_eq loop5Body_shape s 41 xx mcuW hl41 hle hcond hstep

end NANO.C.Proofs
