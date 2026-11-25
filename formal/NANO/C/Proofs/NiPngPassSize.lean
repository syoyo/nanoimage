import NANO.C.Gen
import NANO.C.Hoare
import NANO.C.Lemmas
import NANO.Png

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

private theorem bin_u32_gt (a b : Nat) :
    evalBin .gt (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (boolVal (decide (a > b))) := rfl

private theorem bin_u32_sub (a b : Nat) :
    evalBin .sub (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (.int ⟨32, false⟩ (if b ≤ a then a - b else a + 4294967296 - b)) := rfl

private theorem bin_u32_add (a b : Nat) :
    evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (.int ⟨32, false⟩ ((a + b) % 4294967296)) := rfl

private theorem bin_u32_div (a b : Nat) :
    evalBin .div (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = (if b = 0 then .ub else .ok (.int ⟨32, false⟩ (a / b))) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr]

theorem ni_png_pass_size_exs (m : Mem) (ro : Bool) (dim start step : Nat)
    (hd : dim < 4294967296) (hs : start < 4294967296) (ht : step < 4294967296)
    (hstep : 0 < step) (hsafe : dim - start + step < 4294967296) :
    ExS Gen.prog ⟨frameLocals [0, 1, 2]
      [.int ⟨32, false⟩ dim, .int ⟨32, false⟩ start, .int ⟨32, false⟩ step], m, ro⟩
      Gen.ni_png_pass_size.body
      (.ret (some (.int ⟨32, false⟩ (pngPassSize dim start step))))
      ⟨frameLocals [0, 1, 2]
        [.int ⟨32, false⟩ dim, .int ⟨32, false⟩ start, .int ⟨32, false⟩ step], m, ro⟩ := by
  let s0 : State := ⟨frameLocals [0, 1, 2]
    [.int ⟨32, false⟩ dim, .int ⟨32, false⟩ start, .int ⟨32, false⟩ step], m, ro⟩
  have hv0 : EvE Gen.prog s0 (.var 0) (.int ⟨32, false⟩ dim) := EvE.var rfl
  have hv1 : EvE Gen.prog s0 (.var 1) (.int ⟨32, false⟩ start) := EvE.var rfl
  have hv2 : EvE Gen.prog s0 (.var 2) (.int ⟨32, false⟩ step) := EvE.var rfl
  by_cases hlt : start < dim
  · have hgt : dim > start := by omega
    have hcond : EvE Gen.prog s0
        (.bin .gt (some ⟨32, false⟩) (.var 0) (.var 1)) (boolVal true) := by
      refine EvE.bin hv0 hv1 ?_
      rw [bin_u32_gt, decide_eq_true hgt]
    have hsub1 : EvE Gen.prog s0
        (.bin .sub (some ⟨32, false⟩) (.var 0) (.var 1))
        (.int ⟨32, false⟩ (dim - start)) := by
      refine EvE.bin hv0 hv1 ?_
      rw [bin_u32_sub, if_pos (by omega)]
    have hadd : EvE Gen.prog s0
        (.bin .add (some ⟨32, false⟩)
          (.bin .sub (some ⟨32, false⟩) (.var 0) (.var 1)) (.var 2))
        (.int ⟨32, false⟩ (dim - start + step)) := by
      refine EvE.bin hsub1 hv2 ?_
      rw [bin_u32_add, Nat.mod_eq_of_lt hsafe]
    have hsub2 : EvE Gen.prog s0
        (.bin .sub (some ⟨32, false⟩)
          (.bin .add (some ⟨32, false⟩)
            (.bin .sub (some ⟨32, false⟩) (.var 0) (.var 1)) (.var 2))
          (.const (.int ⟨32, false⟩ 1)))
        (.int ⟨32, false⟩ (dim - start + step - 1)) := by
      refine EvE.bin hadd (EvE.const (v := .int ⟨32, false⟩ 1)) ?_
      rw [bin_u32_sub, if_pos (by omega)]
    have hdiv : EvE Gen.prog s0
        (.bin .div (some ⟨32, false⟩)
          (.bin .sub (some ⟨32, false⟩)
            (.bin .add (some ⟨32, false⟩)
              (.bin .sub (some ⟨32, false⟩) (.var 0) (.var 1)) (.var 2))
            (.const (.int ⟨32, false⟩ 1))) (.var 2))
        (.int ⟨32, false⟩ ((dim - start + step - 1) / step)) := by
      refine EvE.bin hsub2 hv2 ?_
      rw [bin_u32_div]
      rw [if_neg (show step ≠ 0 from by omega)]
    have hret : ExS Gen.prog s0
        (.ret (some (.bin .div (some ⟨32, false⟩)
          (.bin .sub (some ⟨32, false⟩)
            (.bin .add (some ⟨32, false⟩)
              (.bin .sub (some ⟨32, false⟩) (.var 0) (.var 1)) (.var 2))
            (.const (.int ⟨32, false⟩ 1))) (.var 2))))
        (.ret (some (.int ⟨32, false⟩ (pngPassSize dim start step)))) s0 := by
      simpa [pngPassSize, hlt] using ExS.ret hdiv
    have hif : ExS Gen.prog s0
        (.ite (.bin .gt (some ⟨32, false⟩) (.var 0) (.var 1))
          (.ret (some (.bin .div (some ⟨32, false⟩)
            (.bin .sub (some ⟨32, false⟩)
              (.bin .add (some ⟨32, false⟩)
                (.bin .sub (some ⟨32, false⟩) (.var 0) (.var 1)) (.var 2))
              (.const (.int ⟨32, false⟩ 1))) (.var 2)))) .skip)
        (.ret (some (.int ⟨32, false⟩ (pngPassSize dim start step)))) s0 :=
      ExS.ite (b := .skip) hcond (truthy_boolVal true) hret
    simpa [s0, Gen.ni_png_pass_size] using ExS.seq_ret hif
  · have hnotgt : ¬ dim > start := by omega
    have hcond : EvE Gen.prog s0
        (.bin .gt (some ⟨32, false⟩) (.var 0) (.var 1)) (boolVal false) := by
      refine EvE.bin hv0 hv1 ?_
      rw [bin_u32_gt, decide_eq_false hnotgt]
    have hret : ExS Gen.prog s0 (.ret (some (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.int ⟨32, false⟩ (pngPassSize dim start step)))) s0 := by
      simpa [pngPassSize, hlt] using ExS.ret (EvE.const (v := .int ⟨32, false⟩ 0))
    have hif : ExS Gen.prog s0
        (.ite (.bin .gt (some ⟨32, false⟩) (.var 0) (.var 1))
          (.ret (some (.bin .div (some ⟨32, false⟩)
            (.bin .sub (some ⟨32, false⟩)
              (.bin .add (some ⟨32, false⟩)
                (.bin .sub (some ⟨32, false⟩) (.var 0) (.var 1)) (.var 2))
              (.const (.int ⟨32, false⟩ 1))) (.var 2)))) .skip)
        .normal s0 :=
      ExS.ite (b := .skip) hcond (truthy_boolVal false) ExS.skip
    simpa [s0, Gen.ni_png_pass_size] using ExS.seq hif hret

end NANO.C.Proofs
