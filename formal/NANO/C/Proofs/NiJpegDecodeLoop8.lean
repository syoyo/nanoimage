/-
  Concrete structure of loop 8 (the MCU-row loop) of `ni_jpeg_decode_into`.
  The MCU-column work (loop 7) is supplied as an exact ExS hypothesis.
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
import NANO.C.Proofs.NiJpegDecodeOutputLoops

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

def loop8Then : Stmt :=
  .seq (.set 19 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
    Gen.ni_jpeg_decode_into_loop7

def loop8Body : Stmt :=
  .ite (.bin .lt (some ⟨64, false⟩) (.var 20) (.var 18)) loop8Then .brk

def loop8Step : Stmt :=
  .set 20 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
    (.cast ⟨64, false⟩ (.var 20)) (.const (.int ⟨64, false⟩ 1))))

theorem loop8_body_eq : Gen.ni_jpeg_decode_into_loop8 = .loop loop8Body loop8Step := by
  rfl

theorem loop8Body_shape : loop8Body = .ite (loopCondOf loop8Body)
    (match loop8Body with | .ite _ a _ => a | _ => .skip) .brk := by
  dsimp [loop8Body]
  rfl

theorem loop8_step_exs (s s1 s2 : State)
    (hl19 : s.locals 19 = some (.int ⟨64, false⟩ 0))
    (hSet19 : ExS Gen.prog s (.set 19 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s1)
    (hLoop7 : ExS Gen.prog s1 Gen.ni_jpeg_decode_into_loop7 .normal s2) :
    ExS Gen.prog s loop8Then .normal s2 := by
  simpa [loop8Then] using ExS.seq hSet19 hLoop7

/-- One row step including the counter increment. -/
theorem loop8_step_with_inc (s s1 s2 s3 : State) (byRow mcuY : Nat)
    (hl20 : s.locals 20 = some (.int ⟨64, false⟩ byRow))
    (hBody : ExS Gen.prog s loop8Body .normal s2)
    (hInc : ExS Gen.prog s2 loop8Step .normal s3)
    (hl20s3 : s3.locals 20 = some (.int ⟨64, false⟩ (byRow + 1))) :
    ∃ s' : State, ∃ kk' : Nat,
      ExS Gen.prog s loop8Body .normal s2 ∧
      ExS Gen.prog s2 loop8Step .normal s3 ∧
      kk' = byRow + 1 ∧ s3.locals 20 = some (.int ⟨64, false⟩ kk') :=
  ⟨s3, byRow + 1, hBody, hInc, rfl, hl20s3⟩

/-- Counter increment of loop 8, proved from the generated expression. -/
theorem loop8_inc_exs (s : State) (byRow : Nat)
    (hl20 : s.locals 20 = some (.int ⟨64, false⟩ byRow))
    (hsmall : byRow + 1 < 18446744073709551616) :
    ExS Gen.prog s loop8Step .normal
      { s with locals := s.locals.upd 20 (.int ⟨64, false⟩ (byRow + 1)) } := by
  have hadd : evalBin .add (some ⟨64, false⟩)
      (.int ⟨64, false⟩ byRow) (.int ⟨64, false⟩ 1) =
      .ok (.int ⟨64, false⟩ (byRow + 1)) := by
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, Nat.mod_eq_of_lt hsmall]
  have hcast : evalCast ⟨64, false⟩ (.int ⟨64, false⟩ byRow) =
      .ok (.int ⟨64, false⟩ byRow) := by
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : byRow < 18446744073709551616)]
  have hcast1 : evalCast ⟨64, false⟩ (.int ⟨64, false⟩ (byRow+1)) =
      .ok (.int ⟨64, false⟩ (byRow+1)) := by
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hsmall]
  dsimp [loop8Step]
  exact ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var hl20) hcast) (EvE.const _) hadd) hcast1)

/-- Loop 8 by generic induction, with the row-body/counter hypotheses explicit. -/
theorem loop8_exs (s : State) (byRow mcuY : Nat)
    (hl20 : s.locals 20 = some (.int ⟨64, false⟩ byRow)) (hle : byRow ≤ mcuY)
    (hmcuY64 : mcuY < 18446744073709551616)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ mcuY →
      s'.locals 20 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop8Body) (boolVal (decide (kk < mcuY))))
    (hbody : ∀ (s' : State) (kk : Nat), kk < mcuY →
      s'.locals 20 = some (.int ⟨64, false⟩ kk) →
      ∃ s'' : State, ExS Gen.prog s' loop8Then .normal s'' ∧
        s''.locals 20 = s'.locals 20) :
    ∃ s' o, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop8 o s' ∧
      (o = .brk → True) ∧ (∀ v, o = .ret v → True) := by
  apply exs_loop_u64 Gen.ni_jpeg_decode_into_loop8 loop8Body loop8Step
    loop8_body_eq loop8Body_shape s 20 byRow mcuY hl20 hle hcond
  intro s' kk hklt hlkk
  obtain ⟨s'', hThen, hl20pres⟩ := hbody s' kk hklt hlkk
  have hcondTrue := hcond s' kk (by omega) hlkk
  have hBodyEx : ExS Gen.prog s' loop8Body .normal s'' := by
    have ht : truthy (boolVal true) = .ok true := truthy_boolVal true
    exact ExS.ite (p := Gen.prog) (s := s')
      (c := loopCondOf loop8Body) (a := loop8Then) (b := .brk)
      (vc := boolVal true) (bc := true) (r := .normal) (s' := s'')
      (by simpa [decide_eq_true hklt] using hcondTrue) ht hThen
  have hsmall : kk + 1 < 18446744073709551616 := by omega
  let s2 : State := { s'' with locals := s''.locals.upd 20 (.int ⟨64, false⟩ (kk + 1)) }
  have hInc := loop8_inc_exs s'' kk (hl20pres.trans hlkk) hsmall
  refine ⟨s'', s2, .normal, kk + 1, hBodyEx, ?_, ?_, ?_⟩
  · intro ho
    refine ⟨by omega, by omega, hInc, ?_⟩
    simp [s2]
  · intro h; cases h
  · intro v h; cases h

end NANO.C.Proofs
