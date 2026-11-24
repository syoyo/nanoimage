/-
  GIF header refinement proofs (`ni_gif_header`, fid 27).

  This file starts the failure-branch suite with the truncation check: when
  `size < 13` the function returns `NI_GIF_ERR_SIGNATURE` (1) before touching
  memory (the signature scan and block walk are not reached).
-/
import NANO.C.Proofs.NiBmpLoop
import NANO.C.Proofs.NiTgaHeader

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

/-- When the block is long enough (`13 ≤ size ≤ d.length`) but `bytes[0]` is not
    `'G'` (0x47), `ni_gif_header` returns `NI_GIF_ERR_SIGNATURE` at the first
    signature test. -/
theorem ni_gif_header_sig0_exs (m : Mem) (bd ob size : Nat) (d : List UInt8) (ro : Bool)
    (hm : m bd = some d) (hsl : size ≤ d.length) (hdl : 1 ≤ d.length)
    (hsize : 13 ≤ size) (hbad0 : byteAt d 0 ≠ 71) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, ro⟩
      Gen.ni_gif_header.body (.ret (some (.int ⟨32, true⟩ 1))) s' := by
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, ro⟩
  have hc0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hc1 : s0.locals 1 = some (.int ⟨64, false⟩ size) := rfl
  have hc2 : s0.locals 2 = some (.ptr ob 0) := rfl
  have hSet3 : ExS Gen.prog s0
      (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13)))) .normal
      { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) }
  have hSet4 : ExS Gen.prog s1
      (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) }
  have hSet5 : ExS Gen.prog s2
      (.set 5 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) }
  have hSet6 : ExS Gen.prog s3
      (.set 6 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (by simp [evalCast, IntTy.modulus]))
  let s4 : State := { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) }
  have hSet7 : ExS Gen.prog s4
      (.set 7 (.const (.int ⟨32, true⟩ 0))) .normal
      { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) } :=
    ExS.set (EvE.const _)
  let s5 : State := { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) }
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
  -- param guard false
  have hEq0 : EvE Gen.prog s5 (.bin .eq none (.var 0) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var h0_5) (EvE.const _) (by rfl)
  have hEq2 : EvE Gen.prog s5 (.bin .eq none (.var 2) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var h2_5) (EvE.const _) (by rfl)
  have hSkipParam : ExS Gen.prog s5
      (.ite (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
        (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal s5 :=
    ExS.ite (EvE.lor_false hEq0 (truthy_boolVal false) hEq2 (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  -- size gate false (13 ≤ size)
  have hCast13 : EvE Gen.prog s5 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13)))
      (.int ⟨64, false⟩ 13) :=
    EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide))
  have hLtFalse : EvE Gen.prog s5
      (.bin .lt (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))))
      (boolVal false) := by
    have hdec : decide (size < 13) = false := decide_eq_false (by omega)
    exact EvE.bin (EvE.var h1_5) hCast13 (by rw [bin_u64_lt, hdec])
  have hSkipSize : ExS Gen.prog s5
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 1)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))))
          (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite hLtFalse (truthy_boolVal false) ExS.skip
  -- bytes[0] != 'G' => first signature test true
  have hmem : s5.mem = m := rfl
  have hPtr0 : ptrAdd s5.mem (.ptr bd 0) (IntTy.toInt ⟨32, true⟩ 0 * 1) = .ok (.ptr bd 0) := by
    rw [show s5.mem = m from rfl]
    simp [ptrAdd, IntTy.toInt, hm]
  have hIdx0 : EvE Gen.prog s5 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1) (.ptr bd 0) :=
    EvE.index (EvE.var h0_5) (EvE.const _) hPtr0
  have hLoad0 : EvE Gen.prog s5
      (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))
      (.int ⟨8, false⟩ (byteAt d 0)) :=
    EvE.load hIdx0 (load_byte_dyn s5.mem bd d (by rw [show s5.mem = m from rfl]; exact hm) 0 hdl)
  have hCast0 : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ (byteAt d 0))
      = .ok (.int ⟨32, false⟩ (byteAt d 0)) := by
    have hv : byteAt d 0 < 2 ^ 32 := by have := byteAt_lt d 0; omega
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hv]
  have hNe0 : EvE Gen.prog s5
      (.bin .ne (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1)))
        (.const (.int ⟨32, false⟩ 71))) (boolVal true) := by
    have hdec : decide (byteAt d 0 ≠ 71) = true := decide_eq_true hbad0
    exact EvE.bin (EvE.cast hLoad0 hCast0) (EvE.const _) (by rw [bin_u32_ne, hdec])
  have hLor1 : EvE Gen.prog s5
      (.lor
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1)))
          (.const (.int ⟨32, false⟩ 71)))
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1)))
          (.const (.int ⟨32, false⟩ 73)))) (boolVal true) :=
    EvE.lor_true hNe0 (truthy_boolVal true)
  have hLor2 : EvE Gen.prog s5
      (.lor (.lor
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1)))
          (.const (.int ⟨32, false⟩ 71)))
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1)))
          (.const (.int ⟨32, false⟩ 73))))
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1)))
          (.const (.int ⟨32, false⟩ 70)))) (boolVal true) :=
    EvE.lor_true hLor1 (truthy_boolVal true)
  have hLor3 : EvE Gen.prog s5
      (.lor (.lor (.lor
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1)))
          (.const (.int ⟨32, false⟩ 71)))
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1)))
          (.const (.int ⟨32, false⟩ 73))))
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1)))
          (.const (.int ⟨32, false⟩ 70))))
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1)))
          (.const (.int ⟨32, false⟩ 56)))) (boolVal true) :=
    EvE.lor_true hLor2 (truthy_boolVal true)
  have hSigRet : ExS Gen.prog s5
      (.ite (.lor (.lor (.lor
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1)))
          (.const (.int ⟨32, false⟩ 71)))
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1)))
          (.const (.int ⟨32, false⟩ 73))))
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1)))
          (.const (.int ⟨32, false⟩ 70))))
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1)))
          (.const (.int ⟨32, false⟩ 56))))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 1))) s5 :=
    ExS.ite hLor3 (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine ⟨s5, ?_⟩
  exact ExS.seq hSet3
    (ExS.seq hSet4
      (ExS.seq hSet5
        (ExS.seq hSet6
          (ExS.seq hSet7
            (ExS.seq hSkipParam (ExS.seq hSkipSize (ExS.seq_ret hSigRet)))))))

/-- `ptrAdd` for the address of `block[i]` with a constant signed (i32) index:
    `.index base (.const (.int i32 i)) 1` at `.ptr bd 0` resolves to `.ptr bd i`. -/
theorem ptrAdd_index_i32_zero (m : Mem) (bd i : Nat) (d : List UInt8)
    (hm : m bd = some d) (hi : i < 2147483648) (hil : i ≤ d.length) :
    ptrAdd m (.ptr bd 0) (IntTy.toInt ⟨32, true⟩ i * 1) = .ok (.ptr bd i) := by
  rw [toInt_i32_small hi]
  have hil' : (i : Int) ≤ (d.length : Int) := Int.ofNat_le.mpr hil
  simp only [ptrAdd, hm]
  rw [if_pos (by omega)]
  rw [show ((0 : Nat) : Int) + (i : Int) * 1 = (i : Int) by omega]
  rw [Int.toNat_natCast]

/-- When `bytes[0..3]` are exactly `GIF8` and `bytes[4] ∉ {0x37, 0x39}`, the
    second signature test (`b4 != '7' && b4 != '9'`) is true and the header
    returns `NI_GIF_ERR_SIGNATURE` (1). -/
theorem ni_gif_header_sig4_exs (m : Mem) (bd ob size : Nat) (d : List UInt8) (ro : Bool)
    (hm : m bd = some d) (hdl : 5 ≤ d.length) (hsize : 13 ≤ size)
    (hb0 : byteAt d 0 = 71) (hb1 : byteAt d 1 = 73) (hb2 : byteAt d 2 = 70)
    (hb3 : byteAt d 3 = 56) (hb4a : byteAt d 4 ≠ 55) (hb4b : byteAt d 4 ≠ 57) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, ro⟩
      Gen.ni_gif_header.body (.ret (some (.int ⟨32, true⟩ 1))) s' := by
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, ro⟩
  have hc0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hc1 : s0.locals 1 = some (.int ⟨64, false⟩ size) := rfl
  have hc2 : s0.locals 2 = some (.ptr ob 0) := rfl
  have hSet3 : ExS Gen.prog s0
      (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13)))) .normal
      { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) }
  have hSet4 : ExS Gen.prog s1
      (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) }
  have hSet5 : ExS Gen.prog s2
      (.set 5 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) }
  have hSet6 : ExS Gen.prog s3
      (.set 6 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (by simp [evalCast, IntTy.modulus]))
  let s4 : State := { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) }
  have hSet7 : ExS Gen.prog s4
      (.set 7 (.const (.int ⟨32, true⟩ 0))) .normal
      { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) } :=
    ExS.set (EvE.const _)
  let s5 : State := { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) }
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
  -- helpers
  have hmem : s5.mem = m := rfl
  have hm5 : s5.mem bd = some d := by rw [hmem]; exact hm
  have castOk (i : Nat) : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ (byteAt d i))
      = .ok (.int ⟨32, false⟩ (byteAt d i)) := by
    have hv : byteAt d i < 2 ^ 32 := by have := byteAt_lt d i; omega
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hv]
  have lb (i : Nat) (hi : i < d.length) (hi31 : i < 2147483648) :
      EvE Gen.prog s5 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1))
        (.int ⟨8, false⟩ (byteAt d i)) :=
    EvE.load (EvE.index (EvE.var h0_5) (EvE.const _)
        (ptrAdd_index_i32_zero s5.mem bd i d hm5 hi31 (by omega)))
      (load_byte_dyn s5.mem bd d hm5 i hi)
  have neFalse (i c : Nat) (hi : i < d.length) (hi31 : i < 2147483648) (hb : byteAt d i = c) :
      EvE Gen.prog s5
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1)))
          (.const (.int ⟨32, false⟩ c))) (boolVal false) := by
    have hdec : decide (byteAt d i ≠ c) = false := by rw [hb]; simp
    exact EvE.bin (EvE.cast (lb i hi hi31) (castOk i)) (EvE.const _) (by rw [bin_u32_ne, hdec])
  have neTrue (i c : Nat) (hi : i < d.length) (hi31 : i < 2147483648) (hb : byteAt d i ≠ c) :
      EvE Gen.prog s5
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1)))
          (.const (.int ⟨32, false⟩ c))) (boolVal true) := by
    have hdec : decide (byteAt d i ≠ c) = true := decide_eq_true hb
    exact EvE.bin (EvE.cast (lb i hi hi31) (castOk i)) (EvE.const _) (by rw [bin_u32_ne, hdec])
  -- param guard false
  have hSkipParam : ExS Gen.prog s5
      (.ite (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
        (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.lor_false
        (EvE.bin (EvE.var h0_5) (EvE.const _) (by rfl)) (truthy_boolVal false)
        (EvE.bin (EvE.var h2_5) (EvE.const _) (by rfl)) (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  -- size gate false
  have hSkipSize : ExS Gen.prog s5
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 1)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))))
          (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.bin (EvE.var h1_5) (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
        (by have hdec : decide (size < 13) = false := decide_eq_false (by omega); rw [bin_u64_lt, hdec]))
      (truthy_boolVal false) ExS.skip
  -- first signature test false (bytes 0..3 = G I F 8)
  have n0 := neFalse 0 71 (by omega) (by omega) hb0
  have n1 := neFalse 1 73 (by omega) (by omega) hb1
  have n2 := neFalse 2 70 (by omega) (by omega) hb2
  have n3 := neFalse 3 56 (by omega) (by omega) hb3
  have hSkipSig1 : ExS Gen.prog s5
      (.ite (.lor (.lor (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 71)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 73))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 70))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 56))))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.lor_false
        (EvE.lor_false
          (EvE.lor_false n0 (truthy_boolVal false) n1 (truthy_boolVal false))
          (truthy_boolVal false) n2 (truthy_boolVal false))
        (truthy_boolVal false) n3 (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  -- second signature test true (bytes[4] not 0x37/0x39)
  have m55 := neTrue 4 55 (by omega) (by omega) hb4a
  have m57 := neTrue 4 57 (by omega) (by omega) hb4b
  have hSig4 : ExS Gen.prog s5
      (.ite (.land
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 55)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 57))))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 1))) s5 :=
    ExS.ite (EvE.land_true m55 (truthy_boolVal true) m57 (truthy_boolVal true))
      (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine ⟨s5, ?_⟩
  exact ExS.seq hSet3
    (ExS.seq hSet4
      (ExS.seq hSet5
        (ExS.seq hSet6
          (ExS.seq hSet7
            (ExS.seq hSkipParam
                (ExS.seq hSkipSize (ExS.seq hSkipSig1 (ExS.seq_ret hSig4))))))))

/-- When `bytes[0..3] = GIF8`, `bytes[4] ∈ {0x37,0x39}` (either version) and
    `bytes[5] ≠ 'a'`, the third signature test fires → error 1. -/
theorem ni_gif_header_sig5_exs (m : Mem) (bd ob size : Nat) (d : List UInt8) (ro : Bool)
    (hm : m bd = some d) (hdl : 6 ≤ d.length) (hsize : 13 ≤ size)
    (hb0 : byteAt d 0 = 71) (hb1 : byteAt d 1 = 73) (hb2 : byteAt d 2 = 70)
    (hb3 : byteAt d 3 = 56) (hb4 : byteAt d 4 = 55 ∨ byteAt d 4 = 57)
    (hb5 : byteAt d 5 ≠ 97) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, ro⟩
      Gen.ni_gif_header.body (.ret (some (.int ⟨32, true⟩ 1))) s' := by
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, ro⟩
  have hc0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hc1 : s0.locals 1 = some (.int ⟨64, false⟩ size) := rfl
  have hc2 : s0.locals 2 = some (.ptr ob 0) := rfl
  have hSet3 : ExS Gen.prog s0
      (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13)))) .normal
      { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) }
  have hSet4 : ExS Gen.prog s1
      (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) }
  have hSet5 : ExS Gen.prog s2
      (.set 5 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) }
  have hSet6 : ExS Gen.prog s3
      (.set 6 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (by simp [evalCast, IntTy.modulus]))
  let s4 : State := { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) }
  have hSet7 : ExS Gen.prog s4
      (.set 7 (.const (.int ⟨32, true⟩ 0))) .normal
      { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) } :=
    ExS.set (EvE.const _)
  let s5 : State := { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) }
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
  have hmem : s5.mem = m := rfl
  have hm5 : s5.mem bd = some d := by rw [hmem]; exact hm
  have castOk (i : Nat) : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ (byteAt d i))
      = .ok (.int ⟨32, false⟩ (byteAt d i)) := by
    have hv : byteAt d i < 2 ^ 32 := by have := byteAt_lt d i; omega
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hv]
  have lb (i : Nat) (hi : i < d.length) (hi31 : i < 2147483648) :
      EvE Gen.prog s5 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1))
        (.int ⟨8, false⟩ (byteAt d i)) :=
    EvE.load (EvE.index (EvE.var h0_5) (EvE.const _)
        (ptrAdd_index_i32_zero s5.mem bd i d hm5 hi31 (by omega)))
      (load_byte_dyn s5.mem bd d hm5 i hi)
  have neFalse (i c : Nat) (hi : i < d.length) (hi31 : i < 2147483648) (hb : byteAt d i = c) :
      EvE Gen.prog s5
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1)))
          (.const (.int ⟨32, false⟩ c))) (boolVal false) := by
    have hdec : decide (byteAt d i ≠ c) = false := by rw [hb]; simp
    exact EvE.bin (EvE.cast (lb i hi hi31) (castOk i)) (EvE.const _) (by rw [bin_u32_ne, hdec])
  have neTrue (i c : Nat) (hi : i < d.length) (hi31 : i < 2147483648) (hb : byteAt d i ≠ c) :
      EvE Gen.prog s5
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1)))
          (.const (.int ⟨32, false⟩ c))) (boolVal true) := by
    have hdec : decide (byteAt d i ≠ c) = true := decide_eq_true hb
    exact EvE.bin (EvE.cast (lb i hi hi31) (castOk i)) (EvE.const _) (by rw [bin_u32_ne, hdec])
  have hSkipParam : ExS Gen.prog s5
      (.ite (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
        (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.lor_false
        (EvE.bin (EvE.var h0_5) (EvE.const _) (by rfl)) (truthy_boolVal false)
        (EvE.bin (EvE.var h2_5) (EvE.const _) (by rfl)) (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  have hSkipSize : ExS Gen.prog s5
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 1)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))))
          (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.bin (EvE.var h1_5) (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
        (by have hdec : decide (size < 13) = false := decide_eq_false (by omega); rw [bin_u64_lt, hdec]))
      (truthy_boolVal false) ExS.skip
  have n0 := neFalse 0 71 (by omega) (by omega) hb0
  have n1 := neFalse 1 73 (by omega) (by omega) hb1
  have n2 := neFalse 2 70 (by omega) (by omega) hb2
  have n3 := neFalse 3 56 (by omega) (by omega) hb3
  have hSkipSig1 : ExS Gen.prog s5
      (.ite (.lor (.lor (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 71)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 73))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 70))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 56))))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.lor_false
        (EvE.lor_false
          (EvE.lor_false n0 (truthy_boolVal false) n1 (truthy_boolVal false))
          (truthy_boolVal false) n2 (truthy_boolVal false))
        (truthy_boolVal false) n3 (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  have hSkipSig2 : ExS Gen.prog s5
      (.ite (.land
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 55)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 57))))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 := by
    rcases hb4 with hb4 | hb4
    · exact ExS.ite
        (EvE.land_false (neFalse 4 55 (by omega) (by omega) hb4) (truthy_boolVal false))
        (truthy_boolVal false) ExS.skip
    · exact ExS.ite
        (EvE.land_true (neTrue 4 55 (by omega) (by omega) (by rw [hb4]; decide))
          (truthy_boolVal true) (neFalse 4 57 (by omega) (by omega) hb4) (truthy_boolVal false))
        (truthy_boolVal false) ExS.skip
  have hSig5 : ExS Gen.prog s5
      (.ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 5)) 1))) (.const (.int ⟨32, false⟩ 97)))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 1))) s5 :=
    ExS.ite (neTrue 5 97 (by omega) (by omega) hb5) (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine ⟨s5, ?_⟩
  exact ExS.seq hSet3
    (ExS.seq hSet4
      (ExS.seq hSet5
        (ExS.seq hSet6
          (ExS.seq hSet7
            (ExS.seq hSkipParam
              (ExS.seq hSkipSize (ExS.seq hSkipSig1 (ExS.seq hSkipSig2 (ExS.seq_ret hSig5)))))))))


/-- Full signature valid, but the logical-screen width or height is zero:
    `ni_gif_header` reads width/height via `ni_read_u16le` and returns
    `NI_GIF_ERR_DIMENSIONS` (2). Exercises the reader-call composition. -/
theorem ni_gif_header_dims_exs (m : Mem) (bd ob size : Nat) (d : List UInt8) (ro : Bool)
    (hm : m bd = some d) (hdl : 11 ≤ d.length) (hlen : d.length < 2 ^ 64) (hsize : 13 ≤ size)
    (hb0 : byteAt d 0 = 71) (hb1 : byteAt d 1 = 73) (hb2 : byteAt d 2 = 70)
    (hb3 : byteAt d 3 = 56) (hb4 : byteAt d 4 = 55 ∨ byteAt d 4 = 57) (hb5 : byteAt d 5 = 97)
    (hzero : rd16le d 6 = 0 ∨ rd16le d 8 = 0) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, ro⟩
      Gen.ni_gif_header.body (.ret (some (.int ⟨32, true⟩ 2))) s' := by
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, ro⟩
  have hc0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hc1 : s0.locals 1 = some (.int ⟨64, false⟩ size) := rfl
  have hc2 : s0.locals 2 = some (.ptr ob 0) := rfl
  have hSet3 : ExS Gen.prog s0
      (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13)))) .normal
      { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) }
  have hSet4 : ExS Gen.prog s1
      (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) }
  have hSet5 : ExS Gen.prog s2
      (.set 5 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) }
  have hSet6 : ExS Gen.prog s3
      (.set 6 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (by simp [evalCast, IntTy.modulus]))
  let s4 : State := { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) }
  have hSet7 : ExS Gen.prog s4
      (.set 7 (.const (.int ⟨32, true⟩ 0))) .normal
      { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) } :=
    ExS.set (EvE.const _)
  let s5 : State := { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) }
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
  have hmem : s5.mem = m := rfl
  have hm5 : s5.mem bd = some d := by rw [hmem]; exact hm
  have castOk (i : Nat) : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ (byteAt d i))
      = .ok (.int ⟨32, false⟩ (byteAt d i)) := by
    have hv : byteAt d i < 2 ^ 32 := by have := byteAt_lt d i; omega
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hv]
  have lb (i : Nat) (hi : i < d.length) (hi31 : i < 2147483648) :
      EvE Gen.prog s5 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1))
        (.int ⟨8, false⟩ (byteAt d i)) :=
    EvE.load (EvE.index (EvE.var h0_5) (EvE.const _)
        (ptrAdd_index_i32_zero s5.mem bd i d hm5 hi31 (by omega)))
      (load_byte_dyn s5.mem bd d hm5 i hi)
  have neFalse (i c : Nat) (hi : i < d.length) (hi31 : i < 2147483648) (hb : byteAt d i = c) :
      EvE Gen.prog s5
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1)))
          (.const (.int ⟨32, false⟩ c))) (boolVal false) := by
    have hdec : decide (byteAt d i ≠ c) = false := by rw [hb]; simp
    exact EvE.bin (EvE.cast (lb i hi hi31) (castOk i)) (EvE.const _) (by rw [bin_u32_ne, hdec])
  have neTrue (i c : Nat) (hi : i < d.length) (hi31 : i < 2147483648) (hb : byteAt d i ≠ c) :
      EvE Gen.prog s5
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1)))
          (.const (.int ⟨32, false⟩ c))) (boolVal true) := by
    have hdec : decide (byteAt d i ≠ c) = true := decide_eq_true hb
    exact EvE.bin (EvE.cast (lb i hi hi31) (castOk i)) (EvE.const _) (by rw [bin_u32_ne, hdec])
  have hSkipParam : ExS Gen.prog s5
      (.ite (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
        (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.lor_false
        (EvE.bin (EvE.var h0_5) (EvE.const _) (by rfl)) (truthy_boolVal false)
        (EvE.bin (EvE.var h2_5) (EvE.const _) (by rfl)) (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  have hSkipSize : ExS Gen.prog s5
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 1)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))))
          (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.bin (EvE.var h1_5) (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
        (by have hdec : decide (size < 13) = false := decide_eq_false (by omega); rw [bin_u64_lt, hdec]))
      (truthy_boolVal false) ExS.skip
  have n0 := neFalse 0 71 (by omega) (by omega) hb0
  have n1 := neFalse 1 73 (by omega) (by omega) hb1
  have n2 := neFalse 2 70 (by omega) (by omega) hb2
  have n3 := neFalse 3 56 (by omega) (by omega) hb3
  have hSkipSig1 : ExS Gen.prog s5
      (.ite (.lor (.lor (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 71)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 73))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 70))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 56))))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.lor_false
        (EvE.lor_false
          (EvE.lor_false n0 (truthy_boolVal false) n1 (truthy_boolVal false))
          (truthy_boolVal false) n2 (truthy_boolVal false))
        (truthy_boolVal false) n3 (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  have hSkipSig2 : ExS Gen.prog s5
      (.ite (.land
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 55)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 57))))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 := by
    rcases hb4 with hb4 | hb4
    · exact ExS.ite
        (EvE.land_false (neFalse 4 55 (by omega) (by omega) hb4) (truthy_boolVal false))
        (truthy_boolVal false) ExS.skip
    · exact ExS.ite
        (EvE.land_true (neTrue 4 55 (by omega) (by omega) (by rw [hb4]; decide))
          (truthy_boolVal true) (neFalse 4 57 (by omega) (by omega) hb4) (truthy_boolVal false))
        (truthy_boolVal false) ExS.skip
  have hSkipSig3 : ExS Gen.prog s5
      (.ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 5)) 1))) (.const (.int ⟨32, false⟩ 97)))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite (neFalse 5 97 (by omega) (by omega) hb5) (truthy_boolVal false) ExS.skip
  -- reader: width = ni_read_u16le(bytes+6)
  let s6 : State := { s5 with mem := m, locals := s5.locals.upd 8 (.int ⟨16, false⟩ (rd16le d 6)) }
  have hw6 : ExS Gen.prog s5
      (.call (some 8) 0 [(.index (.var 0) (.const (.int ⟨32, true⟩ 6)) 1)]) .normal s6 :=
    ExS.call_dst (EvArgs.cons (ev_ptr_const hm5 h0_5 (by omega) (by omega)) EvArgs.nil)
      (show Gen.prog 0 = some Gen.ni_read_u16le from rfl)
      (show Gen.ni_read_u16le.params.length = 1 from rfl)
      (ni_read_u16le_exs m bd d hm 6 (by omega) hlen ro)
  have h0_6 : s6.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 8 (.int ⟨16, false⟩ (rd16le d 6)) 0 (by decide) h0_5
  have hm6 : s6.mem bd = some d := by rw [show s6.mem = m from rfl]; exact hm
  -- reader: height = ni_read_u16le(bytes+8)
  let s7 : State := { s6 with mem := m, locals := s6.locals.upd 9 (.int ⟨16, false⟩ (rd16le d 8)) }
  have hw8 : ExS Gen.prog s6
      (.call (some 9) 0 [(.index (.var 0) (.const (.int ⟨32, true⟩ 8)) 1)]) .normal s7 :=
    ExS.call_dst (EvArgs.cons (ev_ptr_const hm6 h0_6 (by omega) (by omega)) EvArgs.nil)
      (show Gen.prog 0 = some Gen.ni_read_u16le from rfl)
      (show Gen.ni_read_u16le.params.length = 1 from rfl)
      (ni_read_u16le_exs m bd d hm 8 (by omega) hlen ro)
  have h0_7 : s7.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 9 (.int ⟨16, false⟩ (rd16le d 8)) 0 (by decide) h0_6
  have hm7 : s7.mem bd = some d := by rw [show s7.mem = m from rfl]; exact hm
  -- packed := bytes[10]
  let s8 : State := { s7 with locals := s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) }
  have hSet10 : ExS Gen.prog s7
      (.set 10 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 10)) 1))) .normal s8 :=
    ExS.set (EvE.load (ev_ptr_const hm7 h0_7 (by omega) (by omega))
      (load_byte_dyn m bd d hm 10 (by omega)))
  have h8_8 : s8.locals 8 = some (.int ⟨16, false⟩ (rd16le d 6)) := by
    rw [show s8.locals = s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) from rfl,
        show s7.locals = s6.locals.upd 9 (.int ⟨16, false⟩ (rd16le d 8)) from rfl,
        show s6.locals = s5.locals.upd 8 (.int ⟨16, false⟩ (rd16le d 6)) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 10),
        Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 9), Locals.upd_same]
  have h9_8 : s8.locals 9 = some (.int ⟨16, false⟩ (rd16le d 8)) := by
    rw [show s8.locals = s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) from rfl,
        show s7.locals = s6.locals.upd 9 (.int ⟨16, false⟩ (rd16le d 8)) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (9 : Nat) = 10), Locals.upd_same]
  have hCast8 : evalCast ⟨32, false⟩ (.int ⟨16, false⟩ (rd16le d 6)) = .ok (.int ⟨32, false⟩ (rd16le d 6)) :=
    u16_u32_cast (rd16le d 6) (rd16le_lt d 6)
  have hCast9 : evalCast ⟨32, false⟩ (.int ⟨16, false⟩ (rd16le d 8)) = .ok (.int ⟨32, false⟩ (rd16le d 8)) :=
    u16_u32_cast (rd16le d 8) (rd16le_lt d 8)
  have hDims : ExS Gen.prog s8
      (.ite (.lor
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 8)) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 2)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 2))) s8 := by
    have hE8 (hb : rd16le d 6 = 0) : EvE Gen.prog s8
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 8)) (.const (.int ⟨32, false⟩ 0)))
        (boolVal true) :=
      EvE.bin (EvE.cast (EvE.var h8_8) hCast8) (EvE.const _)
        (by have hdec : decide (rd16le d 6 = 0) = true := decide_eq_true hb; rw [bin_u32_eq, hdec])
    have hE8f (hb : rd16le d 6 ≠ 0) : EvE Gen.prog s8
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 8)) (.const (.int ⟨32, false⟩ 0)))
        (boolVal false) :=
      EvE.bin (EvE.cast (EvE.var h8_8) hCast8) (EvE.const _)
        (by have hdec : decide (rd16le d 6 = 0) = false := decide_eq_false hb; rw [bin_u32_eq, hdec])
    have hE9 (hb : rd16le d 8 = 0) : EvE Gen.prog s8
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 0)))
        (boolVal true) :=
      EvE.bin (EvE.cast (EvE.var h9_8) hCast9) (EvE.const _)
        (by have hdec : decide (rd16le d 8 = 0) = true := decide_eq_true hb; rw [bin_u32_eq, hdec])
    have hLor : EvE Gen.prog s8
        (.lor
          (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 8)) (.const (.int ⟨32, false⟩ 0)))
          (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 0))))
        (boolVal true) := by
      rcases hzero with hz6 | hz8
      · exact EvE.lor_true (hE8 hz6) (truthy_boolVal true)
      · by_cases hz6 : rd16le d 6 = 0
        · exact EvE.lor_true (hE8 hz6) (truthy_boolVal true)
        · exact EvE.lor_false (hE8f hz6) (truthy_boolVal false) (hE9 hz8) (truthy_boolVal true)
    exact ExS.ite hLor (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine ⟨s8, ?_⟩
  exact ExS.seq hSet3
    (ExS.seq hSet4
      (ExS.seq hSet5
        (ExS.seq hSet6
          (ExS.seq hSet7
            (ExS.seq hSkipParam
              (ExS.seq hSkipSize
                (ExS.seq hSkipSig1
                  (ExS.seq hSkipSig2
                    (ExS.seq hSkipSig3
                      (ExS.seq hw6
                        (ExS.seq hw8 (ExS.seq hSet10 (ExS.seq_ret hDims)))))))))))))

/-- `1 << k` in the u64/u32 shape the GIF header uses for the colour-table
    count (`1u << ((packed & 7) + 1)`). -/
theorem gif_shl_one (k : Nat) (hk : k < 64) :
    evalBin .shl (some ⟨64, false⟩) (.int ⟨64, false⟩ 1) (.int ⟨32, false⟩ k)
      = .ok (.int ⟨64, false⟩ (2 ^ k)) := by
  have h2 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : (1 : Nat) < 2) hk
  have hk' : (k : Int) < 64 := by omega
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, C.guard, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt h2, hk']


/-- Full signature and non-zero dimensions, but a global colour table whose
    size runs past `size`: `ni_gif_header` returns `NI_GIF_ERR_GLOBAL_TABLE`
    (3) at the GCT overflow gate. -/
theorem ni_gif_header_gct_exs (m : Mem) (bd ob size : Nat) (d : List UInt8) (ro : Bool)
    (hm : m bd = some d) (hdl : 11 ≤ d.length) (hlen : d.length < 2 ^ 64) (hsize : 13 ≤ size)
    (hb0 : byteAt d 0 = 71) (hb1 : byteAt d 1 = 73) (hb2 : byteAt d 2 = 70)
    (hb3 : byteAt d 3 = 56) (hb4 : byteAt d 4 = 55 ∨ byteAt d 4 = 57) (hb5 : byteAt d 5 = 97)
    (hw0 : rd16le d 6 ≠ 0) (hh0 : rd16le d 8 ≠ 0)
    (hhi : byteAt d 10 &&& 128 ≠ 0) (hk7 : (byteAt d 10 &&& 7) + 1 < 64)
    (hmul64 : 2 ^ ((byteAt d 10 &&& 7) + 1) * 3 < 2 ^ 64)
    (hadd64 : 13 + 2 ^ ((byteAt d 10 &&& 7) + 1) * 3 < 2 ^ 64)
    (hover : 13 + 2 ^ ((byteAt d 10 &&& 7) + 1) * 3 > size) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, ro⟩
      Gen.ni_gif_header.body (.ret (some (.int ⟨32, true⟩ 3))) s' := by
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, ro⟩
  have hc0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hc1 : s0.locals 1 = some (.int ⟨64, false⟩ size) := rfl
  have hc2 : s0.locals 2 = some (.ptr ob 0) := rfl
  have hSet3 : ExS Gen.prog s0
      (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13)))) .normal
      { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) }
  have hSet4 : ExS Gen.prog s1
      (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) }
  have hSet5 : ExS Gen.prog s2
      (.set 5 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) }
  have hSet6 : ExS Gen.prog s3
      (.set 6 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (by simp [evalCast, IntTy.modulus]))
  let s4 : State := { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) }
  have hSet7 : ExS Gen.prog s4
      (.set 7 (.const (.int ⟨32, true⟩ 0))) .normal
      { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) } :=
    ExS.set (EvE.const _)
  let s5 : State := { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) }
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
  have hmem : s5.mem = m := rfl
  have hm5 : s5.mem bd = some d := by rw [hmem]; exact hm
  have castOk (i : Nat) : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ (byteAt d i))
      = .ok (.int ⟨32, false⟩ (byteAt d i)) := by
    have hv : byteAt d i < 2 ^ 32 := by have := byteAt_lt d i; omega
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hv]
  have lb (i : Nat) (hi : i < d.length) (hi31 : i < 2147483648) :
      EvE Gen.prog s5 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1))
        (.int ⟨8, false⟩ (byteAt d i)) :=
    EvE.load (EvE.index (EvE.var h0_5) (EvE.const _)
        (ptrAdd_index_i32_zero s5.mem bd i d hm5 hi31 (by omega)))
      (load_byte_dyn s5.mem bd d hm5 i hi)
  have neFalse (i c : Nat) (hi : i < d.length) (hi31 : i < 2147483648) (hb : byteAt d i = c) :
      EvE Gen.prog s5
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1)))
          (.const (.int ⟨32, false⟩ c))) (boolVal false) := by
    have hdec : decide (byteAt d i ≠ c) = false := by rw [hb]; simp
    exact EvE.bin (EvE.cast (lb i hi hi31) (castOk i)) (EvE.const _) (by rw [bin_u32_ne, hdec])
  have neTrue (i c : Nat) (hi : i < d.length) (hi31 : i < 2147483648) (hb : byteAt d i ≠ c) :
      EvE Gen.prog s5
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1)))
          (.const (.int ⟨32, false⟩ c))) (boolVal true) := by
    have hdec : decide (byteAt d i ≠ c) = true := decide_eq_true hb
    exact EvE.bin (EvE.cast (lb i hi hi31) (castOk i)) (EvE.const _) (by rw [bin_u32_ne, hdec])
  have hSkipParam : ExS Gen.prog s5
      (.ite (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
        (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.lor_false
        (EvE.bin (EvE.var h0_5) (EvE.const _) (by rfl)) (truthy_boolVal false)
        (EvE.bin (EvE.var h2_5) (EvE.const _) (by rfl)) (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  have hSkipSize : ExS Gen.prog s5
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 1)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))))
          (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.bin (EvE.var h1_5) (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
        (by have hdec : decide (size < 13) = false := decide_eq_false (by omega); rw [bin_u64_lt, hdec]))
      (truthy_boolVal false) ExS.skip
  have n0 := neFalse 0 71 (by omega) (by omega) hb0
  have n1 := neFalse 1 73 (by omega) (by omega) hb1
  have n2 := neFalse 2 70 (by omega) (by omega) hb2
  have n3 := neFalse 3 56 (by omega) (by omega) hb3
  have hSkipSig1 : ExS Gen.prog s5
      (.ite (.lor (.lor (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 71)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 73))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 70))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 56))))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.lor_false
        (EvE.lor_false
          (EvE.lor_false n0 (truthy_boolVal false) n1 (truthy_boolVal false))
          (truthy_boolVal false) n2 (truthy_boolVal false))
        (truthy_boolVal false) n3 (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  have hSkipSig2 : ExS Gen.prog s5
      (.ite (.land
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 55)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 57))))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 := by
    rcases hb4 with hb4 | hb4
    · exact ExS.ite
        (EvE.land_false (neFalse 4 55 (by omega) (by omega) hb4) (truthy_boolVal false))
        (truthy_boolVal false) ExS.skip
    · exact ExS.ite
        (EvE.land_true (neTrue 4 55 (by omega) (by omega) (by rw [hb4]; decide))
          (truthy_boolVal true) (neFalse 4 57 (by omega) (by omega) hb4) (truthy_boolVal false))
        (truthy_boolVal false) ExS.skip
  have hSkipSig3 : ExS Gen.prog s5
      (.ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 5)) 1))) (.const (.int ⟨32, false⟩ 97)))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite (neFalse 5 97 (by omega) (by omega) hb5) (truthy_boolVal false) ExS.skip
  let s6 : State := { s5 with mem := m, locals := s5.locals.upd 8 (.int ⟨16, false⟩ (rd16le d 6)) }
  have hw6 : ExS Gen.prog s5
      (.call (some 8) 0 [(.index (.var 0) (.const (.int ⟨32, true⟩ 6)) 1)]) .normal s6 :=
    ExS.call_dst (EvArgs.cons (ev_ptr_const hm5 h0_5 (by omega) (by omega)) EvArgs.nil)
      (show Gen.prog 0 = some Gen.ni_read_u16le from rfl)
      (show Gen.ni_read_u16le.params.length = 1 from rfl)
      (ni_read_u16le_exs m bd d hm 6 (by omega) hlen ro)
  have h0_6 : s6.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 8 (.int ⟨16, false⟩ (rd16le d 6)) 0 (by decide) h0_5
  have hm6 : s6.mem bd = some d := by rw [show s6.mem = m from rfl]; exact hm
  let s7 : State := { s6 with mem := m, locals := s6.locals.upd 9 (.int ⟨16, false⟩ (rd16le d 8)) }
  have hw8 : ExS Gen.prog s6
      (.call (some 9) 0 [(.index (.var 0) (.const (.int ⟨32, true⟩ 8)) 1)]) .normal s7 :=
    ExS.call_dst (EvArgs.cons (ev_ptr_const hm6 h0_6 (by omega) (by omega)) EvArgs.nil)
      (show Gen.prog 0 = some Gen.ni_read_u16le from rfl)
      (show Gen.ni_read_u16le.params.length = 1 from rfl)
      (ni_read_u16le_exs m bd d hm 8 (by omega) hlen ro)
  have h0_7 : s7.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 9 (.int ⟨16, false⟩ (rd16le d 8)) 0 (by decide) h0_6
  have hm7 : s7.mem bd = some d := by rw [show s7.mem = m from rfl]; exact hm
  let s8 : State := { s7 with locals := s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) }
  have hSet10 : ExS Gen.prog s7
      (.set 10 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 10)) 1))) .normal s8 :=
    ExS.set (EvE.load (ev_ptr_const hm7 h0_7 (by omega) (by omega))
      (load_byte_dyn m bd d hm 10 (by omega)))
  have h8_8 : s8.locals 8 = some (.int ⟨16, false⟩ (rd16le d 6)) := by
    rw [show s8.locals = s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) from rfl,
        show s7.locals = s6.locals.upd 9 (.int ⟨16, false⟩ (rd16le d 8)) from rfl,
        show s6.locals = s5.locals.upd 8 (.int ⟨16, false⟩ (rd16le d 6)) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 10),
        Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 9), Locals.upd_same]
  have h9_8 : s8.locals 9 = some (.int ⟨16, false⟩ (rd16le d 8)) := by
    rw [show s8.locals = s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) from rfl,
        show s7.locals = s6.locals.upd 9 (.int ⟨16, false⟩ (rd16le d 8)) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (9 : Nat) = 10), Locals.upd_same]
  have h10_8 : s8.locals 10 = some (.int ⟨8, false⟩ (byteAt d 10)) := by
    rw [show s8.locals = s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) from rfl, Locals.upd_same]
  have h1_8 : s8.locals 1 = some (.int ⟨64, false⟩ size) := by
    rw [show s8.locals = s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) from rfl,
        show s7.locals = s6.locals.upd 9 (.int ⟨16, false⟩ (rd16le d 8)) from rfl,
        show s6.locals = s5.locals.upd 8 (.int ⟨16, false⟩ (rd16le d 6)) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (1 : Nat) = 10),
        Locals.upd_ne _ _ (by decide : ¬ (1 : Nat) = 9),
        Locals.upd_ne _ _ (by decide : ¬ (1 : Nat) = 8)]
    exact h1_5
  -- dimension gate false (width, height non-zero)
  have hCast8 : evalCast ⟨32, false⟩ (.int ⟨16, false⟩ (rd16le d 6)) = .ok (.int ⟨32, false⟩ (rd16le d 6)) :=
    u16_u32_cast (rd16le d 6) (rd16le_lt d 6)
  have hCast9 : evalCast ⟨32, false⟩ (.int ⟨16, false⟩ (rd16le d 8)) = .ok (.int ⟨32, false⟩ (rd16le d 8)) :=
    u16_u32_cast (rd16le d 8) (rd16le_lt d 8)
  have hE8f : EvE Gen.prog s8
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 8)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal false) :=
    EvE.bin (EvE.cast (EvE.var h8_8) hCast8) (EvE.const _)
      (by have hdec : decide (rd16le d 6 = 0) = false := decide_eq_false hw0; rw [bin_u32_eq, hdec])
  have hE9f : EvE Gen.prog s8
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal false) :=
    EvE.bin (EvE.cast (EvE.var h9_8) hCast9) (EvE.const _)
      (by have hdec : decide (rd16le d 8 = 0) = false := decide_eq_false hh0; rw [bin_u32_eq, hdec])
  have hSkipDims : ExS Gen.prog s8
      (.ite (.lor
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 8)) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 2)))) .skip) .normal s8 :=
    ExS.ite (EvE.lor_false hE8f (truthy_boolVal false) hE9f (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  -- colour-table gate: packed & 0x80 != 0
  have hCast10 : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ (byteAt d 10)) = .ok (.int ⟨32, false⟩ (byteAt d 10)) := by
    have hv : byteAt d 10 < 2 ^ 32 := by have := byteAt_lt d 10; omega
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hv]
  have hBand128 : EvE Gen.prog s8
      (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 128)))
      (.int ⟨32, false⟩ (byteAt d 10 &&& 128)) :=
    EvE.bin (EvE.cast (EvE.var h10_8) hCast10) (EvE.const _) (bin_u32_band _ _)
  have hGctCond : EvE Gen.prog s8
      (.bin .ne (some ⟨32, false⟩)
        (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 128)))
        (.const (.int ⟨32, false⟩ 0))) (boolVal true) :=
    EvE.bin hBand128 (EvE.const _) (by rw [bin_u32_ne, decide_eq_true hhi])
  -- set 11 = 1 << ((packed & 7) + 1)
  have hBand7 : EvE Gen.prog s8
      (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 7)))
      (.int ⟨32, false⟩ (byteAt d 10 &&& 7)) :=
    EvE.bin (EvE.cast (EvE.var h10_8) hCast10) (EvE.const _) (bin_u32_band _ _)
  have hAdd1 : EvE Gen.prog s8
      (.bin .add (some ⟨32, false⟩)
        (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 7)))
        (.const (.int ⟨32, false⟩ 1))) (.int ⟨32, false⟩ ((byteAt d 10 &&& 7) + 1)) :=
    EvE.bin hBand7 (EvE.const _) (bin_u32_add _ _ (by omega))
  have hShl : EvE Gen.prog s8
      (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
        (.bin .add (some ⟨32, false⟩)
          (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 7)))
          (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨64, false⟩ (2 ^ ((byteAt d 10 &&& 7) + 1))) :=
    EvE.bin (EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide))) hAdd1 (gif_shl_one _ hk7)
  let s9 : State := { s8 with locals := s8.locals.upd 11 (.int ⟨64, false⟩ (2 ^ ((byteAt d 10 &&& 7) + 1))) }
  have hSet11 : ExS Gen.prog s8
      (.set 11 (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
        (.bin .add (some ⟨32, false⟩)
          (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 7)))
          (.const (.int ⟨32, false⟩ 1))))) .normal s9 :=
    ExS.set hShl
  have h11_9 : s9.locals 11 = some (.int ⟨64, false⟩ (2 ^ ((byteAt d 10 &&& 7) + 1))) := by
    rw [show s9.locals = s8.locals.upd 11 (.int ⟨64, false⟩ (2 ^ ((byteAt d 10 &&& 7) + 1))) from rfl,
        Locals.upd_same]
  -- set 12 = count * 3
  have hMul : EvE Gen.prog s9
      (.bin .mul (some ⟨64, false⟩) (.var 11) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
      (.int ⟨64, false⟩ (2 ^ ((byteAt d 10 &&& 7) + 1) * 3)) :=
    EvE.bin (EvE.var h11_9) (EvE.cast (EvE.const _) (u32_u64_cast 3 (by decide)))
      (bin_u64_mul _ _ hmul64)
  let s10 : State := { s9 with locals := s9.locals.upd 12 (.int ⟨64, false⟩ (2 ^ ((byteAt d 10 &&& 7) + 1) * 3)) }
  have hSet12 : ExS Gen.prog s9
      (.set 12 (.bin .mul (some ⟨64, false⟩) (.var 11) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))) .normal s10 :=
    ExS.set hMul
  have h12_10 : s10.locals 12 = some (.int ⟨64, false⟩ (2 ^ ((byteAt d 10 &&& 7) + 1) * 3)) := by
    rw [show s10.locals = s9.locals.upd 12 (.int ⟨64, false⟩ (2 ^ ((byteAt d 10 &&& 7) + 1) * 3)) from rfl,
        Locals.upd_same]
  have h1_10 : s10.locals 1 = some (.int ⟨64, false⟩ size) := by
    rw [show s10.locals = s9.locals.upd 12 (.int ⟨64, false⟩ (2 ^ ((byteAt d 10 &&& 7) + 1) * 3)) from rfl,
        show s9.locals = s8.locals.upd 11 (.int ⟨64, false⟩ (2 ^ ((byteAt d 10 &&& 7) + 1))) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (1 : Nat) = 12),
        Locals.upd_ne _ _ (by decide : ¬ (1 : Nat) = 11)]
    exact h1_8
  have hRet3 : ExS Gen.prog s10
      (.ite (.bin .gt (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))) (.var 12))
        (.var 1))
        (.ret (some (.const (.int ⟨32, true⟩ 3)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 3))) s10 :=
    ExS.ite
      (EvE.bin
        (EvE.bin (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide))) (EvE.var h12_10)
          (bin_u64_add _ _ hadd64))
        (EvE.var h1_10)
        (by have hdec : decide (13 + 2 ^ ((byteAt d 10 &&& 7) + 1) * 3 > size) = true := decide_eq_true hover
            rw [bin_u64_gt, hdec]))
      (truthy_boolVal true) (ExS.ret (EvE.const _))
  have hGctTrue : ExS Gen.prog s8
      (.seq (.set 11 (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
          (.bin .add (some ⟨32, false⟩)
            (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 7)))
            (.const (.int ⟨32, false⟩ 1)))))
        (.seq (.set 12 (.bin .mul (some ⟨64, false⟩) (.var 11) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
          (.seq (.ite (.bin .gt (some ⟨64, false⟩)
              (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))) (.var 12))
              (.var 1))
              (.ret (some (.const (.int ⟨32, true⟩ 3)))) .skip)
            (.seq (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))))
              (.seq (.set 5 (.var 11))
                (.set 3 (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))) (.var 12))))))))
      (.ret (some (.int ⟨32, true⟩ 3))) s10 :=
    ExS.seq hSet11 (ExS.seq hSet12 (ExS.seq_ret hRet3))
  have hGctIte : ExS Gen.prog s8
      (.ite (.bin .ne (some ⟨32, false⟩)
          (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 128)))
          (.const (.int ⟨32, false⟩ 0)))
        (.seq (.set 11 (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
            (.bin .add (some ⟨32, false⟩)
              (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 7)))
              (.const (.int ⟨32, false⟩ 1)))))
          (.seq (.set 12 (.bin .mul (some ⟨64, false⟩) (.var 11) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
            (.seq (.ite (.bin .gt (some ⟨64, false⟩)
                (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))) (.var 12))
                (.var 1))
                (.ret (some (.const (.int ⟨32, true⟩ 3)))) .skip)
              (.seq (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))))
                (.seq (.set 5 (.var 11))
                  (.set 3 (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))) (.var 12))))))))
        .skip)
      (.ret (some (.int ⟨32, true⟩ 3))) s10 :=
    ExS.ite hGctCond (truthy_boolVal true) hGctTrue
  refine ⟨s10, ?_⟩
  exact ExS.seq hSet3
    (ExS.seq hSet4
      (ExS.seq hSet5
        (ExS.seq hSet6
          (ExS.seq hSet7
            (ExS.seq hSkipParam
              (ExS.seq hSkipSize
                (ExS.seq hSkipSig1
                  (ExS.seq hSkipSig2
                    (ExS.seq hSkipSig3
                      (ExS.seq hw6
                        (ExS.seq hw8
                          (ExS.seq hSet10 (ExS.seq hSkipDims (ExS.seq_ret hGctIte)))))))))))))) 


/-- Success-path entry: `size = 13` makes the block-walk condition immediately
    false, so a valid header with no GCT returns `NI_GIF_ERR_NO_IMAGE` (20). -/
theorem ni_gif_header_trailer_exs (m : Mem) (bd ob size : Nat) (d : List UInt8) (ro : Bool)
    (hm : m bd = some d) (hdl : 11 ≤ d.length) (hlen : d.length < 2 ^ 64) (hsize13 : size = 13)
    (hb0 : byteAt d 0 = 71) (hb1 : byteAt d 1 = 73) (hb2 : byteAt d 2 = 70)
    (hb3 : byteAt d 3 = 56) (hb4 : byteAt d 4 = 55 ∨ byteAt d 4 = 57) (hb5 : byteAt d 5 = 97)
    (hw0 : rd16le d 6 ≠ 0) (hh0 : rd16le d 8 ≠ 0) (hlo : byteAt d 10 &&& 128 = 0) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, ro⟩
      Gen.ni_gif_header.body (.ret (some (.int ⟨32, true⟩ 20))) s' := by
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int ⟨64, false⟩ size, .ptr ob 0], m, ro⟩
  have hc0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hc1 : s0.locals 1 = some (.int ⟨64, false⟩ size) := rfl
  have hc2 : s0.locals 2 = some (.ptr ob 0) := rfl
  have hSet3 : ExS Gen.prog s0
      (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13)))) .normal
      { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 13) }
  have hSet4 : ExS Gen.prog s1
      (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ 0) }
  have hSet5 : ExS Gen.prog s2
      (.set 5 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) }
  have hSet6 : ExS Gen.prog s3
      (.set 6 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (by simp [evalCast, IntTy.modulus]))
  let s4 : State := { s3 with locals := s3.locals.upd 6 (.int ⟨8, false⟩ 0) }
  have hSet7 : ExS Gen.prog s4
      (.set 7 (.const (.int ⟨32, true⟩ 0))) .normal
      { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) } :=
    ExS.set (EvE.const _)
  let s5 : State := { s4 with locals := s4.locals.upd 7 (.int ⟨32, true⟩ 0) }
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
  have hmem : s5.mem = m := rfl
  have hm5 : s5.mem bd = some d := by rw [hmem]; exact hm
  have castOk (i : Nat) : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ (byteAt d i))
      = .ok (.int ⟨32, false⟩ (byteAt d i)) := by
    have hv : byteAt d i < 2 ^ 32 := by have := byteAt_lt d i; omega
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hv]
  have lb (i : Nat) (hi : i < d.length) (hi31 : i < 2147483648) :
      EvE Gen.prog s5 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1))
        (.int ⟨8, false⟩ (byteAt d i)) :=
    EvE.load (EvE.index (EvE.var h0_5) (EvE.const _)
        (ptrAdd_index_i32_zero s5.mem bd i d hm5 hi31 (by omega)))
      (load_byte_dyn s5.mem bd d hm5 i hi)
  have neFalse (i c : Nat) (hi : i < d.length) (hi31 : i < 2147483648) (hb : byteAt d i = c) :
      EvE Gen.prog s5
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1)))
          (.const (.int ⟨32, false⟩ c))) (boolVal false) := by
    have hdec : decide (byteAt d i ≠ c) = false := by rw [hb]; simp
    exact EvE.bin (EvE.cast (lb i hi hi31) (castOk i)) (EvE.const _) (by rw [bin_u32_ne, hdec])
  have neTrue (i c : Nat) (hi : i < d.length) (hi31 : i < 2147483648) (hb : byteAt d i ≠ c) :
      EvE Gen.prog s5
        (.bin .ne (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1)))
          (.const (.int ⟨32, false⟩ c))) (boolVal true) := by
    have hdec : decide (byteAt d i ≠ c) = true := decide_eq_true hb
    exact EvE.bin (EvE.cast (lb i hi hi31) (castOk i)) (EvE.const _) (by rw [bin_u32_ne, hdec])
  have hSkipParam : ExS Gen.prog s5
      (.ite (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
        (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.lor_false
        (EvE.bin (EvE.var h0_5) (EvE.const _) (by rfl)) (truthy_boolVal false)
        (EvE.bin (EvE.var h2_5) (EvE.const _) (by rfl)) (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  have hSkipSize : ExS Gen.prog s5
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 1)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 13))))
          (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.bin (EvE.var h1_5) (EvE.cast (EvE.const _) (u32_u64_cast 13 (by decide)))
        (by have hdec : decide (size < 13) = false := decide_eq_false (by omega); rw [bin_u64_lt, hdec]))
      (truthy_boolVal false) ExS.skip
  have n0 := neFalse 0 71 (by omega) (by omega) hb0
  have n1 := neFalse 1 73 (by omega) (by omega) hb1
  have n2 := neFalse 2 70 (by omega) (by omega) hb2
  have n3 := neFalse 3 56 (by omega) (by omega) hb3
  have hSkipSig1 : ExS Gen.prog s5
      (.ite (.lor (.lor (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 71)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 73))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 70))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 56))))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite
      (EvE.lor_false
        (EvE.lor_false
          (EvE.lor_false n0 (truthy_boolVal false) n1 (truthy_boolVal false))
          (truthy_boolVal false) n2 (truthy_boolVal false))
        (truthy_boolVal false) n3 (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  have hSkipSig2 : ExS Gen.prog s5
      (.ite (.land
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 55)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 57))))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 := by
    rcases hb4 with hb4 | hb4
    · exact ExS.ite
        (EvE.land_false (neFalse 4 55 (by omega) (by omega) hb4) (truthy_boolVal false))
        (truthy_boolVal false) ExS.skip
    · exact ExS.ite
        (EvE.land_true (neTrue 4 55 (by omega) (by omega) (by rw [hb4]; decide))
          (truthy_boolVal true) (neFalse 4 57 (by omega) (by omega) hb4) (truthy_boolVal false))
        (truthy_boolVal false) ExS.skip
  have hSkipSig3 : ExS Gen.prog s5
      (.ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 5)) 1))) (.const (.int ⟨32, false⟩ 97)))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 :=
    ExS.ite (neFalse 5 97 (by omega) (by omega) hb5) (truthy_boolVal false) ExS.skip
  let s6 : State := { s5 with mem := m, locals := s5.locals.upd 8 (.int ⟨16, false⟩ (rd16le d 6)) }
  have hw6 : ExS Gen.prog s5
      (.call (some 8) 0 [(.index (.var 0) (.const (.int ⟨32, true⟩ 6)) 1)]) .normal s6 :=
    ExS.call_dst (EvArgs.cons (ev_ptr_const hm5 h0_5 (by omega) (by omega)) EvArgs.nil)
      (show Gen.prog 0 = some Gen.ni_read_u16le from rfl)
      (show Gen.ni_read_u16le.params.length = 1 from rfl)
      (ni_read_u16le_exs m bd d hm 6 (by omega) hlen ro)
  have h0_6 : s6.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 8 (.int ⟨16, false⟩ (rd16le d 6)) 0 (by decide) h0_5
  have hm6 : s6.mem bd = some d := by rw [show s6.mem = m from rfl]; exact hm
  let s7 : State := { s6 with mem := m, locals := s6.locals.upd 9 (.int ⟨16, false⟩ (rd16le d 8)) }
  have hw8 : ExS Gen.prog s6
      (.call (some 9) 0 [(.index (.var 0) (.const (.int ⟨32, true⟩ 8)) 1)]) .normal s7 :=
    ExS.call_dst (EvArgs.cons (ev_ptr_const hm6 h0_6 (by omega) (by omega)) EvArgs.nil)
      (show Gen.prog 0 = some Gen.ni_read_u16le from rfl)
      (show Gen.ni_read_u16le.params.length = 1 from rfl)
      (ni_read_u16le_exs m bd d hm 8 (by omega) hlen ro)
  have h0_7 : s7.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 9 (.int ⟨16, false⟩ (rd16le d 8)) 0 (by decide) h0_6
  have hm7 : s7.mem bd = some d := by rw [show s7.mem = m from rfl]; exact hm
  let s8 : State := { s7 with locals := s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) }
  have hSet10 : ExS Gen.prog s7
      (.set 10 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 10)) 1))) .normal s8 :=
    ExS.set (EvE.load (ev_ptr_const hm7 h0_7 (by omega) (by omega))
      (load_byte_dyn m bd d hm 10 (by omega)))
  have h8_8 : s8.locals 8 = some (.int ⟨16, false⟩ (rd16le d 6)) := by
    rw [show s8.locals = s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) from rfl,
        show s7.locals = s6.locals.upd 9 (.int ⟨16, false⟩ (rd16le d 8)) from rfl,
        show s6.locals = s5.locals.upd 8 (.int ⟨16, false⟩ (rd16le d 6)) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 10),
        Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 9), Locals.upd_same]
  have h9_8 : s8.locals 9 = some (.int ⟨16, false⟩ (rd16le d 8)) := by
    rw [show s8.locals = s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) from rfl,
        show s7.locals = s6.locals.upd 9 (.int ⟨16, false⟩ (rd16le d 8)) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (9 : Nat) = 10), Locals.upd_same]
  have h10_8 : s8.locals 10 = some (.int ⟨8, false⟩ (byteAt d 10)) := by
    rw [show s8.locals = s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) from rfl, Locals.upd_same]
  have h1_8 : s8.locals 1 = some (.int ⟨64, false⟩ size) := by
    rw [show s8.locals = s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) from rfl,
        show s7.locals = s6.locals.upd 9 (.int ⟨16, false⟩ (rd16le d 8)) from rfl,
        show s6.locals = s5.locals.upd 8 (.int ⟨16, false⟩ (rd16le d 6)) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (1 : Nat) = 10),
        Locals.upd_ne _ _ (by decide : ¬ (1 : Nat) = 9),
        Locals.upd_ne _ _ (by decide : ¬ (1 : Nat) = 8)]
    exact h1_5
  -- dimension gate false (width, height non-zero)
  have hCast8 : evalCast ⟨32, false⟩ (.int ⟨16, false⟩ (rd16le d 6)) = .ok (.int ⟨32, false⟩ (rd16le d 6)) :=
    u16_u32_cast (rd16le d 6) (rd16le_lt d 6)
  have hCast9 : evalCast ⟨32, false⟩ (.int ⟨16, false⟩ (rd16le d 8)) = .ok (.int ⟨32, false⟩ (rd16le d 8)) :=
    u16_u32_cast (rd16le d 8) (rd16le_lt d 8)
  have hE8f : EvE Gen.prog s8
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 8)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal false) :=
    EvE.bin (EvE.cast (EvE.var h8_8) hCast8) (EvE.const _)
      (by have hdec : decide (rd16le d 6 = 0) = false := decide_eq_false hw0; rw [bin_u32_eq, hdec])
  have hE9f : EvE Gen.prog s8
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal false) :=
    EvE.bin (EvE.cast (EvE.var h9_8) hCast9) (EvE.const _)
      (by have hdec : decide (rd16le d 8 = 0) = false := decide_eq_false hh0; rw [bin_u32_eq, hdec])
  have hSkipDims : ExS Gen.prog s8
      (.ite (.lor
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 8)) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 2)))) .skip) .normal s8 :=
    ExS.ite (EvE.lor_false hE8f (truthy_boolVal false) hE9f (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  have h3_8 : s8.locals 3 = some (.int ⟨64, false⟩ 13) := by
    rw [show s8.locals = s7.locals.upd 10 (.int ⟨8, false⟩ (byteAt d 10)) from rfl,
        show s7.locals = s6.locals.upd 9 (.int ⟨16, false⟩ (rd16le d 8)) from rfl,
        show s6.locals = s5.locals.upd 8 (.int ⟨16, false⟩ (rd16le d 6)) from rfl,
        show s5.locals = s4.locals.upd 7 (.int ⟨32, true⟩ 0) from rfl,
        show s4.locals = s3.locals.upd 6 (.int ⟨8, false⟩ 0) from rfl,
        show s3.locals = s2.locals.upd 5 (.int ⟨64, false⟩ 0) from rfl,
        show s2.locals = s1.locals.upd 4 (.int ⟨64, false⟩ 0) from rfl,
        show s1.locals = s0.locals.upd 3 (.int ⟨64, false⟩ 13) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (3 : Nat) = 10),
        Locals.upd_ne _ _ (by decide : ¬ (3 : Nat) = 9),
        Locals.upd_ne _ _ (by decide : ¬ (3 : Nat) = 8),
        Locals.upd_ne _ _ (by decide : ¬ (3 : Nat) = 7),
        Locals.upd_ne _ _ (by decide : ¬ (3 : Nat) = 6),
        Locals.upd_ne _ _ (by decide : ¬ (3 : Nat) = 5),
        Locals.upd_ne _ _ (by decide : ¬ (3 : Nat) = 4),
        Locals.upd_same]
  have hCast10 : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ (byteAt d 10)) = .ok (.int ⟨32, false⟩ (byteAt d 10)) := by
    have hv : byteAt d 10 < 2 ^ 32 := by have := byteAt_lt d 10; omega
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hv]
  have hBand128 : EvE Gen.prog s8
      (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 128)))
      (.int ⟨32, false⟩ (byteAt d 10 &&& 128)) :=
    EvE.bin (EvE.cast (EvE.var h10_8) hCast10) (EvE.const _) (bin_u32_band _ _)
  have hGctFalse : EvE Gen.prog s8
      (.bin .ne (some ⟨32, false⟩)
        (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 128)))
        (.const (.int ⟨32, false⟩ 0))) (boolVal false) :=
    EvE.bin hBand128 (EvE.const _)
      (by rw [bin_u32_ne]; rw [show decide (byteAt d 10 &&& 128 ≠ 0) = false from by rw [hlo]; decide])
  have hLoopCond : EvE Gen.prog s8 (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1)) (boolVal false) := by
    have hdec : decide (13 < size) = false := by rw [hsize13]; decide
    exact EvE.bin (EvE.var h3_8) (EvE.var h1_8) (by rw [bin_u64_lt, hdec])
  have hLoop : ExS Gen.prog s8 Gen.ni_gif_header_loop1 .normal s8 := by
    apply ExS.loop_brk
    exact ExS.ite hLoopCond (truthy_boolVal false) ExS.brk
  have hRet20 : ExS Gen.prog s8 (.ret (some (.const (.int ⟨32, true⟩ 20))))
      (.ret (some (.int ⟨32, true⟩ 20))) s8 := ExS.ret (EvE.const _)
  refine ⟨s8, ?_⟩
  exact ExS.seq hSet3 <|
    ExS.seq hSet4 <|
    ExS.seq hSet5 <|
    ExS.seq hSet6 <|
    ExS.seq hSet7 <|
    ExS.seq hSkipParam <|
    ExS.seq hSkipSize <|
    ExS.seq hSkipSig1 <|
    ExS.seq hSkipSig2 <|
    ExS.seq hSkipSig3 <|
    ExS.seq hw6 <|
    ExS.seq hw8 <|
    ExS.seq hSet10 <|
    ExS.seq hSkipDims <|
    ExS.seq (ExS.ite hGctFalse (truthy_boolVal false) ExS.skip) <|
    ExS.seq hLoop hRet20

end NANO.C.Proofs
