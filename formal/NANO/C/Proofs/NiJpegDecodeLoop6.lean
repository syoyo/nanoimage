/-
  Concrete structure of loop 6 (the MCU-row pixel loop) of `ni_jpeg_decode_into`.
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

def loop6PyExpr : Expr :=
  .bin .add (some ⟨64, false⟩)
    (.bin .mul (some ⟨64, false⟩) (.var 20) (.var 16)) (.var 40)

def loop6Then : Stmt :=
  .seq (.set 42 loop6PyExpr)
    (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 42) (.cast ⟨64, false⟩ (.var 10)))
      .brk .skip)
      (.seq (.set 41 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
        Gen.ni_jpeg_decode_into_loop5))

def loop6Body : Stmt :=
  .ite (.bin .lt (some ⟨64, false⟩) (.var 40) (.var 16)) loop6Then .brk

def loop6Step : Stmt :=
  .set 40 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
    (.cast ⟨64, false⟩ (.var 40)) (.const (.int ⟨64, false⟩ 1))))

theorem loop6_body_eq : Gen.ni_jpeg_decode_into_loop6 = .loop loop6Body loop6Step := by
  dsimp [Gen.ni_jpeg_decode_into_loop6, loop6Body, loop6Step, loop6PyExpr, loop6Then]

theorem loop6Body_shape : loop6Body = .ite (loopCondOf loop6Body)
    (match loop6Body with | .ite _ a _ => a | _ => .skip) .brk := by
  dsimp [loop6Body]
  rfl

/-- One loop-6 body iteration, row-overflow branch. -/
theorem loop6_step_brk_exs (s s1 s2 : State)
    (hSet42 : ExS Gen.prog s (.set 42 loop6PyExpr) .normal s1)
    (hCmp : EvE Gen.prog s1
      (.bin .ge (some ⟨64, false⟩) (.var 42) (.cast ⟨64, false⟩ (.var 10)))
      (boolVal true))
    (hBrk : ExS Gen.prog s1 (.ite
      (.bin .ge (some ⟨64, false⟩) (.var 42) (.cast ⟨64, false⟩ (.var 10)))
      .brk .skip) .brk s2) :
    ∃ o, ExS Gen.prog s loop6Then o s2 ∧ o = .brk := by
  refine ⟨.brk, ?_, rfl⟩
  simpa [loop6Then] using ExS.seq hSet42 (ExS.seq_brk hBrk)

/-- One loop-6 body iteration, normal pixel-row branch. -/
theorem loop6_step_normal_exs (s s1 s2 s3 s4 : State)
    (hSet42 : ExS Gen.prog s (.set 42 loop6PyExpr) .normal s1)
    (hCmp : EvE Gen.prog s1
      (.bin .ge (some ⟨64, false⟩) (.var 42) (.cast ⟨64, false⟩ (.var 10)))
      (boolVal false))
    (hSkip : ExS Gen.prog s1 (.ite
      (.bin .ge (some ⟨64, false⟩) (.var 42) (.cast ⟨64, false⟩ (.var 10)))
      .brk .skip) .normal s1)
    (hSet41 : ExS Gen.prog s1
      (.set 41 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s2)
    (hLoop5 : ExS Gen.prog s2 Gen.ni_jpeg_decode_into_loop5 .normal s3) :
    ∃ o, ExS Gen.prog s loop6Then o s3 ∧ o = .normal := by
  refine ⟨.normal, ?_, rfl⟩
  simpa [loop6Then] using
    ExS.seq hSet42 (ExS.seq hSkip (ExS.seq hSet41 hLoop5))

/-- Counter increment of loop 6. -/
theorem loop6_inc_exs (s : State) (yy : Nat)
    (hl40 : s.locals 40 = some (.int ⟨64, false⟩ yy))
    (hsmall : yy + 1 < 18446744073709551616) :
    ExS Gen.prog s loop6Step .normal
      { s with locals := s.locals.upd 40 (.int ⟨64, false⟩ (yy + 1)) } := by
  have hadd : evalBin .add (some ⟨64, false⟩)
      (.int ⟨64, false⟩ yy) (.int ⟨64, false⟩ 1) = .ok (.int ⟨64, false⟩ (yy + 1)) := by
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, Nat.mod_eq_of_lt hsmall]
  have hc1 : evalCast ⟨64, false⟩ (.int ⟨64, false⟩ yy) =
      .ok (.int ⟨64, false⟩ yy) := by
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : yy < 18446744073709551616)]
  have hc2 : evalCast ⟨64, false⟩ (.int ⟨64, false⟩ (yy+1)) =
      .ok (.int ⟨64, false⟩ (yy+1)) := by
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hsmall]
  dsimp [loop6Step]
  exact ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var hl40) hc1) (EvE.const _) hadd) hc2)

/-- Loop 6 induction with per-row pixel hypotheses. -/
theorem loop6_exs (s : State) (yy mcuH : Nat)
    (hl40 : s.locals 40 = some (.int ⟨64, false⟩ yy)) (hle : yy ≤ mcuH)
    (hmcuH64 : mcuH < 18446744073709551616)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ mcuH →
      s'.locals 40 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop6Body) (boolVal (decide (kk < mcuH))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < mcuH →
      s'.locals 40 = some (.int ⟨64, false⟩ kk) →
      ∃ s'' : State, ∃ s2 : State, ∃ o : Outcome, ∃ kk' : Nat,
        ExS Gen.prog s' loop6Body o s'' ∧
        ((o = .normal ∨ o = .cont) →
          kk < kk' ∧ kk' ≤ mcuH ∧
          ExS Gen.prog s'' loop6Step .normal s2 ∧
          s2.locals 40 = some (.int ⟨64, false⟩ kk')) ∧
        (o = .brk → True) ∧ (∀ v, o = .ret v → True)) :
    ∃ s' o, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop6 o s' ∧
      (o = .brk → True) ∧ (∀ v, o = .ret v → True) :=
  exs_loop_u64 Gen.ni_jpeg_decode_into_loop6 loop6Body loop6Step
    loop6_body_eq loop6Body_shape s 40 yy mcuH hl40 hle hcond hstep

end NANO.C.Proofs
