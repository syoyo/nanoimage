/-
  Component loop (loop 3) induction for `ni_jpeg_decode_into`.
  The per-component block decode is supplied as an exact step hypothesis.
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

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

def mcuCompBody : Stmt :=
  match Gen.ni_jpeg_decode_into_loop3 with
  | .loop b _ => b
  | _ => .skip

theorem mcuCompBody_eq_gen :
    Gen.ni_jpeg_decode_into_loop3 = .loop mcuCompBody
      (.set 21 (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 21)) (.const (.int ⟨32, true⟩ 1))))) := by
  rfl

/-- Component-loop induction on fuel `nscan - c`. -/
theorem ni_jpeg_decode_mcu_exs_fuel (s : State) (c d nscan : Nat)
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    (hscan : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))
      (.int ⟨8, false⟩ nscan))
    (hscanAll : ∀ s' : State,
      EvE Gen.prog s' (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))
        (.int ⟨8, false⟩ nscan))
    (hnscan32 : nscan < 4294967296)
    (hnscan256 : nscan < 256)
    (hc : c + d = nscan)
    (step : ∀ (s' : State) (cc : Nat), cc < nscan →
      s'.locals 21 = some (.int ⟨8, false⟩ cc) →
      ∃ s'' : State, ∃ o : Outcome,
        ExS Gen.prog s' mcuCompBody o s'' ∧
        s''.locals 21 = s'.locals 21 ∧
        (o = .brk → True) ∧ (∀ v, o = .ret v → True)) :
    ∃ s' o, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop3 o s' ∧
      (o = .brk → True) ∧ (∀ v, o = .ret v → True) := by
  induction d using Nat.strong_induction_on generalizing s c with
  | h d ih =>
      by_cases hd0 : d = 0
      · subst d
        have hcscan : c = nscan := by omega
        subst c
        have hcond : EvE Gen.prog s
            (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
              (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))))
            (boolVal false) := by
          have hc32 : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ nscan) =
              .ok (.int ⟨32, true⟩ nscan) := by
            simp [evalCast, IntTy.modulus, IntTy.wrap,
              Nat.mod_eq_of_lt hnscan32]
          have hcTo : IntTy.toInt ⟨32, true⟩ nscan = (nscan : Int) :=
            toInt_i32_small (by omega : nscan < 2147483648)
          have hnTo : IntTy.toInt ⟨32, true⟩ nscan = (nscan : Int) :=
            toInt_i32_small (by omega : nscan < 2147483648)
          refine EvE.bin (EvE.cast (v := .int ⟨32, true⟩ nscan) (EvE.var hl21) (by
            simp [evalCast, IntTy.modulus, IntTy.wrap,
              Nat.mod_eq_of_lt (by omega : nscan < 4294967296)]))
            (EvE.cast (v := .int ⟨32, true⟩ nscan) (hscanAll s) hc32) ?_
          simp [evalBin, evalBinInt, binInt, intOf, isPtr, hcTo, hnTo,
            show ¬ nscan < nscan from by omega]
        have hbrk : ExS Gen.prog s mcuCompBody .brk s :=
          ExS.ite hcond (truthy_boolVal false) ExS.brk
        refine ⟨s, .normal, ?_, ?_, ?_⟩
        · rw [mcuCompBody_eq_gen]
          exact ExS.loop_brk hbrk
        · intro _; trivial
        · intro v _; trivial
      · by_cases hcge : c ≥ nscan
        · have hcond : EvE Gen.prog s
              (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
                (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))))
              (boolVal false) := by
            have hc32 : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ nscan) =
                .ok (.int ⟨32, true⟩ nscan) := by
              simp [evalCast, IntTy.modulus, IntTy.wrap,
                Nat.mod_eq_of_lt hnscan32]
            have hcTo : IntTy.toInt ⟨32, true⟩ c = (c : Int) :=
              toInt_i32_small (by omega : c < 2147483648)
            have hnTo : IntTy.toInt ⟨32, true⟩ nscan = (nscan : Int) :=
              toInt_i32_small (by omega : nscan < 2147483648)
            refine EvE.bin (EvE.cast (v := .int ⟨32, true⟩ c) (EvE.var hl21) (by
              simp [evalCast, IntTy.modulus, IntTy.wrap,
                Nat.mod_eq_of_lt (by omega : c < 4294967296)]))
              (EvE.cast (v := .int ⟨32, true⟩ nscan) (hscanAll s) hc32) ?_
            simp [evalBin, evalBinInt, binInt, intOf, isPtr, hcTo, hnTo,
            show ¬ c < nscan from by omega]
          have hbrk : ExS Gen.prog s mcuCompBody .brk s :=
            ExS.ite hcond (truthy_boolVal false) ExS.brk
          refine ⟨s, .normal, ?_, ?_, ?_⟩
          · rw [mcuCompBody_eq_gen]
            exact ExS.loop_brk hbrk
          · intro _; trivial
          · intro v _; trivial
        · have hclt : c < nscan := by omega
          obtain ⟨s', o, hstep, hl21pres, hbrkp, hretp⟩ := step s c hclt hl21
          by_cases ho : o = .normal ∨ o = .cont
          ·
            let stepStmt : Stmt := .set 21 (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
              (.cast ⟨32, true⟩ (.var 21)) (.const (.int ⟨32, true⟩ 1))))
            have hc32 : c < 4294967296 := by omega
            have hc31 : c < 2147483648 := by omega
            have hc1small : c + 1 < 256 := by omega
            have hc1_31 : c + 1 < 2147483648 := by omega
            have hmod : ((c + 1 : Int) % 4294967296).toNat = c + 1 := by
              rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ c + 1)
                (by omega : (c + 1 : Int) < 4294967296)]
              rfl
            have hsum : evalBin .add (some ⟨32, true⟩)
                (.int ⟨32, true⟩ c) (.int ⟨32, true⟩ 1) =
                .ok (.int ⟨32, true⟩ (c+1)) := by
              have hin : IntTy.inRange ⟨32, true⟩ ((c : Int) + 1) = true := by
                simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.signed, IntTy.width]
                omega
              simp [evalBin, evalBinInt, binInt, intOf, isPtr, arith, hin, IntTy.wrap, IntTy.toInt,
                toInt_i32_small hc31, wrap_i32_ofNat hc1_31, IntTy.modulus,
                show ¬ 2147483648 ≤ c from by omega, hmod]
            have hc8 : evalCast ⟨8, false⟩ (.int ⟨32, true⟩ (c + 1)) =
                .ok (.int ⟨8, false⟩ (c+1)) := by
              simp [evalCast, IntTy.modulus, toInt_i32_small hc1_31]
              change ((c + 1 : Int) % 256).toNat = c + 1
              rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ c + 1) (by omega : (c + 1 : Int) < 256)]
              rfl
            have hstepc : ExS Gen.prog s' stepStmt .normal
                { s' with locals := s'.locals.upd 21 (.int ⟨8, false⟩ (c+1)) } := by
              dsimp [stepStmt]
              refine ExS.set (EvE.cast ?_ hc8)
              refine EvE.bin ?_ (EvE.const _) hsum
              exact EvE.cast (t := ⟨32, true⟩) (v := .int ⟨32, true⟩ c)
                (EvE.var (hl21pres.trans hl21)) (by
                simp [evalCast, IntTy.modulus, IntTy.wrap,
                  Nat.mod_eq_of_lt hc32])
            have hfuel : nscan - (c+1) < d := by omega
            have hkle64 : (c+1) + (nscan - (c+1)) = nscan := by omega
            obtain ⟨sfin, ofin, hrec, hfinbrk, hfinret⟩ :=
              ih (nscan - (c+1)) hfuel
                { s' with locals := s'.locals.upd 21 (.int ⟨8, false⟩ (c+1)) } (c+1)
                (by simp [hc1small]) (hscanAll _) hkle64
            refine ⟨sfin, ofin, ?_, hfinbrk, hfinret⟩
            rw [mcuCompBody_eq_gen]
            exact ExS.loop_next hstep ho hstepc hrec
          · have hbrkOrRet : o = .brk ∨ (∃ v, o = .ret v) := by
              cases o with
              | normal => exact False.elim (ho (Or.inl rfl))
              | cont => exact False.elim (ho (Or.inr rfl))
              | brk => exact Or.inl rfl
              | ret v => exact Or.inr ⟨v, rfl⟩
            rcases hbrkOrRet with hbrko | ⟨v, hreto⟩
            · refine ⟨s', .normal, ?_, ?_, ?_⟩
              · rw [mcuCompBody_eq_gen]
                rw [hbrko] at hstep
                exact ExS.loop_brk hstep
              · intro _; trivial
              · intro v' _; trivial
            · refine ⟨s', .ret v, ?_, ?_, ?_⟩
              · rw [mcuCompBody_eq_gen]
                rw [hreto] at hstep
                exact ExS.loop_ret hstep
              · intro _; trivial
              · intro v' hv
                exact hretp v' (hreto.trans hv)

/-- Component loop with fuel `nscan - c`. -/
theorem ni_jpeg_decode_mcu_exs (s : State) (c nscan : Nat)
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    (hscan : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))
      (.int ⟨8, false⟩ nscan))
    (hscanAll : ∀ s' : State,
      EvE Gen.prog s' (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))
        (.int ⟨8, false⟩ nscan))
    (hnscan32 : nscan < 4294967296) (hnscan256 : nscan < 256)
    (hc : c ≤ nscan)
    (step : ∀ (s' : State) (cc : Nat), cc < nscan →
      s'.locals 21 = some (.int ⟨8, false⟩ cc) →
      ∃ s'' : State, ∃ o : Outcome,
        ExS Gen.prog s' mcuCompBody o s'' ∧
        s''.locals 21 = s'.locals 21 ∧
        (o = .brk → True) ∧ (∀ v, o = .ret v → True)) :
    ∃ s' o, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop3 o s' ∧
      (o = .brk → True) ∧ (∀ v, o = .ret v → True) :=
  ni_jpeg_decode_mcu_exs_fuel s c (nscan - c) nscan hl21 hscan hscanAll hnscan32 hnscan256 (by omega) step

end NANO.C.Proofs
