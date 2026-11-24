/-
  GIF header refinement proofs (`ni_gif_header`, fid 27).

  This file starts the failure-branch suite with the truncation check: when
  `size < 13` the function returns `NI_GIF_ERR_SIGNATURE` (1) before touching
  memory (the signature scan and block walk are not reached).
-/
import NANO.C.Proofs.NiBmpLoop

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NANO.C.Proofs
open NANO NANO.C

theorem ni_gif_header_short_exs (m : Mem) (bd ob size : Nat) (ro : Bool)
    (hsize : size < 13) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, ro⟩
      Gen.ni_gif_header.body (.ret (some (.int ⟨32, true⟩ 1))) s' := by
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, ro⟩
  have hc0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hc1 : s0.locals 1 = some (.int ⟨64, false⟩ size) := rfl
  have hc2 : s0.locals 2 = some (.ptr ob 0) := rfl
  -- set 3 = off := 13
  have hSet3 : ExS Gen.prog s0
      (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13)))) .normal
      { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) }
  -- set 4 = gct_off := 0
  have hSet4 : ExS Gen.prog s1
      (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) }
  -- set 5 = gct_entries := 0
  have hSet5 : ExS Gen.prog s2
      (.set 5 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) }
  -- set 6 = transparent_index := 0
  have hSet6 : ExS Gen.prog s3
      (.set 6 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (by simp [evalCast, IntTy.modulus]))
  let s4 : State := { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) }
  -- set 7 = has_transparent := 0
  have hSet7 : ExS Gen.prog s4
      (.set 7 (.const (.int ⟨32, true⟩ 0))) .normal
      { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) } :=
    ExS.set (EvE.const _)
  let s5 : State := { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) }
  -- local recovery
  have h0_5 : s5.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 7 (.int ⟨32, true⟩ 0) 0 (by decide)
      (locals_upd_extract 6 (.int ⟨8, false⟩ 0) 0 (by decide)
        (locals_upd_extract 5 (.int ⟨64, false⟩ 0) 0 (by decide)
          (locals_upd_extract 4 (.int ⟨64, false⟩ 0) 0 (by decide)
            (locals_upd_extract 3 (.int ⟨64, false⟩ 13) 0 (by decide) hc0))))
  have h1_5 : s5.locals 1 = some (.int ⟨64, false⟩ size) :=
    locals_upd_extract 7 (.int ⟨32, true⟩ 0) 1 (by decide)
      (locals_upd_extract 6 (.int ⟨8, false⟩ 0) 1 (by decide)
        (locals_upd_extract 5 (.int ⟨64, false⟩ 0) 1 (by decide)
          (locals_upd_extract 4 (.int ⟨64, false⟩ 0) 1 (by decide)
            (locals_upd_extract 3 (.int ⟨64, false⟩ 13) 1 (by decide) hc1))))
  have h2_5 : s5.locals 2 = some (.ptr ob 0) :=
    locals_upd_extract 7 (.int ⟨32, true⟩ 0) 2 (by decide)
      (locals_upd_extract 6 (.int ⟨8, false⟩ 0) 2 (by decide)
        (locals_upd_extract 5 (.int ⟨64, false⟩ 0) 2 (by decide)
          (locals_upd_extract 4 (.int ⟨64, false⟩ 0) 2 (by decide)
            (locals_upd_extract 3 (.int ⟨64, false⟩ 13) 2 (by decide) hc2))))
  -- param check (bytes != NULL, info != NULL) is false
  have hEq0 : EvE Gen.prog s5 (.bin .eq none (.var 0) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var h0_5) (EvE.const _) (by rfl)
  have hEq2 : EvE Gen.prog s5 (.bin .eq none (.var 2) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var h2_5) (EvE.const _) (by rfl)
  have hParam : EvE Gen.prog s5
      (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
      (boolVal false) :=
    EvE.lor_false hEq0 (truthy_boolVal false) hEq2 (truthy_boolVal false)
  have hSkipParam : ExS Gen.prog s5
      (.ite (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
        (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal s5 :=
    ExS.ite hParam (truthy_boolVal false) ExS.skip
  -- size < 13 is true
  have hCast13 : EvE Gen.prog s5 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13)))
      (.int ⟨64, false⟩ 13) :=
    EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide))
  have hLt : EvE Gen.prog s5
      (.bin .lt (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))))
      (boolVal true) := by
    have hdec : decide (size < 13) = true := decide_eq_true hsize
    exact EvE.bin (EvE.var h1_5) hCast13 (by rw [bin_u64_lt, hdec])
  have hRet1 : ExS Gen.prog s5
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 1)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))))
          (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 1))) s5 :=
    ExS.ite hLt (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine ⟨s5, ?_⟩
  exact ExS.seq hSet3
    (ExS.seq hSet4
      (ExS.seq hSet5
        (ExS.seq hSet6
          (ExS.seq hSet7
            (ExS.seq hSkipParam (ExS.seq_ret hRet1))))))

end NANO.C.Proofs
