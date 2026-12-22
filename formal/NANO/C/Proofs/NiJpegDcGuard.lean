import NANO.C.Proofs.NiJpegPure
import NANO.C.Logic
import NANO.C.Gen

namespace NANO.C.Proofs
open NANO NANO.C

def dcRangeGate : Stmt :=
  .ite (.lor (.bin .lt (some ⟨32, true⟩) (.var 25)
          (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 32768))))
        (.bin .gt (some ⟨32, true⟩) (.var 25) (.const (.int ⟨32, true⟩ 32767))))
    (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip

theorem dc_range_gate {s : State} {n : Nat} {v : Int}
    (hl : s.locals 25 = some (.int ⟨32,true⟩ n))
    (hv : IntTy.toInt ⟨32,true⟩ n = v) :
    ExS Gen.prog s dcRangeGate
      (if v < -32768 ∨ v > 32767 then .ret (some (.int ⟨32,true⟩ 13)) else .normal) s := by
  have hneg : EvE Gen.prog s (.un .neg ⟨32,true⟩ (.const (.int ⟨32,true⟩ 32768)))
      (.int ⟨32,true⟩ 4294934528) := EvE.un (EvE.const _) rfl
  have hlo : EvE Gen.prog s (.bin .lt (some ⟨32,true⟩) (.var 25)
      (.un .neg ⟨32,true⟩ (.const (.int ⟨32,true⟩ 32768)))) (boolVal (decide (v < -32768))) := by
    refine EvE.bin (EvE.var hl) hneg ?_
    rw [← hv]; rfl
  have hhi : EvE Gen.prog s (.bin .gt (some ⟨32,true⟩) (.var 25)
      (.const (.int ⟨32,true⟩ 32767))) (boolVal (decide (v > 32767))) := by
    refine EvE.bin (EvE.var hl) (EvE.const _) ?_
    rw [← hv]; rfl
  by_cases lo : v < -32768
  · rw [if_pos (Or.inl lo)]
    rw [decide_eq_true lo] at hlo
    exact ExS.ite (EvE.lor_true hlo rfl) (by rfl) (ExS.ret (EvE.const _))
  rw [decide_eq_false lo] at hlo
  by_cases hi : v > 32767
  · rw [if_pos (Or.inr hi)]
    rw [decide_eq_true hi] at hhi
    exact ExS.ite (EvE.lor_false hlo rfl hhi (bb := true) rfl) (by rfl) (ExS.ret (EvE.const _))
  rw [if_neg (by omega : ¬ (v < -32768 ∨ v > 32767))]
  rw [decide_eq_false hi] at hhi
  exact ExS.ite (EvE.lor_false hlo rfl hhi (bb := false) rfl) (by rfl) ExS.skip

end NANO.C.Proofs
