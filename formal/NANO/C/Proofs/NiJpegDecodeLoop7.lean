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

def loop7Then : Stmt :=
  .seq (.seq (.set 21 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0))))
          Gen.ni_jpeg_decode_into_loop3)
    (.seq (.set 40 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
      Gen.ni_jpeg_decode_into_loop6)

def loop7Body : Stmt :=
  .ite (.bin .lt (some ⟨64, false⟩) (.var 19) (.var 17)) loop7Then .brk

def loop7Step : Stmt :=
  .set 19 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
    (.cast ⟨64, false⟩ (.var 19)) (.const (.int ⟨64, false⟩ 1))))

theorem loop7_body_eq : Gen.ni_jpeg_decode_into_loop7 = .loop loop7Body loop7Step := by
  rfl

theorem loop7Body_shape : loop7Body = .ite (loopCondOf loop7Body)
    (match loop7Body with | .ite _ a _ => a | _ => .skip) .brk := by
  dsimp [loop7Body]
  rfl

theorem loop7_step_exs (s s1 s2 s3 s4 : State)
    (hSet21 : ExS Gen.prog s (.set 21 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s1)
    (hLoop3 : ExS Gen.prog s1 Gen.ni_jpeg_decode_into_loop3 .normal s2)
    (hSet40 : ExS Gen.prog s2 (.set 40 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s3)
    (hLoop6 : ExS Gen.prog s3 Gen.ni_jpeg_decode_into_loop6 .normal s4) :
    ExS Gen.prog s loop7Then .normal s4 := by
  simpa [loop7Then] using
    ExS.seq (ExS.seq hSet21 hLoop3) (ExS.seq hSet40 hLoop6)

/-- One row step including the counter increment. -/
theorem loop7_step_with_inc (s s1 s2 s3 : State) (bxCol mcuY : Nat)
    (hl19 : s.locals 19 = some (.int ⟨64, false⟩ bxCol))
    (hBody : ExS Gen.prog s loop7Body .normal s2)
    (hInc : ExS Gen.prog s2 loop7Step .normal s3)
    (hl19s3 : s3.locals 19 = some (.int ⟨64, false⟩ (bxCol + 1))) :
    ∃ s' : State, ∃ kk' : Nat,
      ExS Gen.prog s loop7Body .normal s2 ∧
      ExS Gen.prog s2 loop7Step .normal s3 ∧
      kk' = bxCol + 1 ∧ s3.locals 19 = some (.int ⟨64, false⟩ kk') :=
  ⟨s3, bxCol + 1, hBody, hInc, rfl, hl19s3⟩

/-- Counter increment of loop 8, proved from the generated expression. -/
theorem loop7_inc_exs (s : State) (bxCol : Nat)
    (hl19 : s.locals 19 = some (.int ⟨64, false⟩ bxCol))
    (hsmall : bxCol + 1 < 18446744073709551616) :
    ExS Gen.prog s loop7Step .normal
      { s with locals := s.locals.upd 19 (.int ⟨64, false⟩ (bxCol + 1)) } := by
  have hadd : evalBin .add (some ⟨64, false⟩)
      (.int ⟨64, false⟩ bxCol) (.int ⟨64, false⟩ 1) =
      .ok (.int ⟨64, false⟩ (bxCol + 1)) := by
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, Nat.mod_eq_of_lt hsmall]
  have hcast : evalCast ⟨64, false⟩ (.int ⟨64, false⟩ bxCol) =
      .ok (.int ⟨64, false⟩ bxCol) := by
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : bxCol < 18446744073709551616)]
  have hcast1 : evalCast ⟨64, false⟩ (.int ⟨64, false⟩ (bxCol+1)) =
      .ok (.int ⟨64, false⟩ (bxCol+1)) := by
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hsmall]
  dsimp [loop7Step]
  exact ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var hl19) hcast) (EvE.const _) hadd) hcast1)

/-- Loop 8 by generic induction, with the row-body/counter hypotheses explicit. -/
theorem loop7_exs (s : State) (bxCol mcuY : Nat)
    (hl19 : s.locals 19 = some (.int ⟨64, false⟩ bxCol)) (hle : bxCol ≤ mcuY)
    (hmcuY64 : mcuY < 18446744073709551616)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ mcuY →
      s'.locals 19 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop7Body) (boolVal (decide (kk < mcuY))))
    (hbody : ∀ (s' : State) (kk : Nat), kk < mcuY →
      s'.locals 19 = some (.int ⟨64, false⟩ kk) →
      ∃ s'' : State, ExS Gen.prog s' loop7Then .normal s'' ∧
        s''.locals 19 = s'.locals 19) :
    ∃ s' o, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop7 o s' ∧
      (o = .brk → True) ∧ (∀ v, o = .ret v → True) := by
  apply exs_loop_u64 Gen.ni_jpeg_decode_into_loop7 loop7Body loop7Step
    loop7_body_eq loop7Body_shape s 19 bxCol mcuY hl19 hle hcond
  intro s' kk hklt hlkk
  obtain ⟨s'', hThen, hl19pres⟩ := hbody s' kk hklt hlkk
  have hcondTrue := hcond s' kk (by omega) hlkk
  have hBodyEx : ExS Gen.prog s' loop7Body .normal s'' := by
    have ht : truthy (boolVal true) = .ok true := truthy_boolVal true
    exact ExS.ite (p := Gen.prog) (s := s')
      (c := loopCondOf loop7Body) (a := loop7Then) (b := .brk)
      (vc := boolVal true) (bc := true) (r := .normal) (s' := s'')
      (by simpa [decide_eq_true hklt] using hcondTrue) ht hThen
  have hsmall : kk + 1 < 18446744073709551616 := by omega
  let s2 : State := { s'' with locals := s''.locals.upd 19 (.int ⟨64, false⟩ (kk + 1)) }
  have hInc := loop7_inc_exs s'' kk (hl19pres.trans hlkk) hsmall
  refine ⟨s'', s2, .normal, kk + 1, hBodyEx, ?_, ?_, ?_⟩
  · intro ho
    refine ⟨by omega, by omega, hInc, ?_⟩
    simp [s2]
  · intro h; cases h
  · intro v h; cases h

end NANO.C.Proofs
