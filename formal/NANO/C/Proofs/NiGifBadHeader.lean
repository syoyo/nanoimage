import NANO.C.Proofs.NiGifBadWalk
namespace NANO.C.Proofs
open NANO NANO.C GifBad
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem ni_gif_header_sig_prefix_exs (m : Mem) (bd ob size : Nat) (d : List UInt8) (ro : Bool)
    (hm : m bd = some d) (hdl : 5 ≤ d.length) (hsize : 13 ≤ size)
    (bad : ¬(byteAt d 0 = 71 ∧ byteAt d 1 = 73 ∧ byteAt d 2 = 70 ∧ byteAt d 3 = 56)) :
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
    by
      by_cases h0 : byteAt d 0 = 71
      · have n0 := neFalse 0 71 (by omega) (by decide) h0
        by_cases h1 : byteAt d 1 = 73
        · have n1 := neFalse 1 73 (by omega) (by decide) h1
          have q1 := EvE.lor_false n0 (truthy_boolVal false) n1 (truthy_boolVal false)
          by_cases h2 : byteAt d 2 = 70
          · have n2 := neFalse 2 70 (by omega) (by decide) h2
            have q2 := EvE.lor_false q1 (truthy_boolVal false) n2 (truthy_boolVal false)
            exact EvE.lor_false q2 (truthy_boolVal false)
              (neTrue 3 56 (by omega) (by decide) (fun h3 => bad ⟨h0,h1,h2,h3⟩)) (truthy_boolVal true)
          · exact EvE.lor_true (EvE.lor_false q1 (truthy_boolVal false)
              (neTrue 2 70 (by omega) (by decide) h2) (truthy_boolVal true)) (truthy_boolVal true)
        · exact EvE.lor_true (EvE.lor_true (EvE.lor_false n0 (truthy_boolVal false)
            (neTrue 1 73 (by omega) (by decide) h1) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)
      · exact EvE.lor_true (EvE.lor_true (EvE.lor_true
          (neTrue 0 71 (by omega) (by decide) h0) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)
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

theorem ni_gif_header_error_exs (m : Mem) (bd ob : Nat) (d : Block) (e : Nat)
    (hm : m bd = some d) (sz : d.length + 1024 < 2 ^ 64)
    (err : gifHeader d.length d = .error e) :
    ∃ t, ExS Gen.prog
      ⟨frameLocals [0,1,2] [.ptr bd 0,.int u64 d.length,.ptr ob 0],m,false⟩
      Gen.ni_gif_header.body (ret e) t := by
  by_cases short : d.length < 13
  · simp [gifHeader,short,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at err
    subst e
    exact ni_gif_header_short_exs m bd ob _ false short
  have hs : 13 ≤ d.length := by omega
  have len : d.length < 2^64 := by omega
  by_cases sig : gifSigOK d = true
  case neg =>
    simp [gifHeader,Bool.eq_false_iff.mpr sig,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at err
    subst e
    by_cases b : byteAt d 0 = 71 ∧ byteAt d 1 = 73 ∧ byteAt d 2 = 70 ∧ byteAt d 3 = 56
    case neg => exact ni_gif_header_sig_prefix_exs m bd ob _ d false hm (by omega) hs b
    obtain ⟨h0,h1,h2,h3⟩ := b
    by_cases h4 : byteAt d 4 = 55 ∨ byteAt d 4 = 57
    · exact ni_gif_header_sig5_exs m bd ob _ d false hm (by omega) hs h0 h1 h2 h3 h4
        (fun h5 => sig (by simp [gifSigOK,h0,h1,h2,h3,h4,h5]))
    · exact ni_gif_header_sig4_exs m bd ob _ d false hm (by omega) hs h0 h1 h2 h3
        (fun a => h4 (.inl a)) (fun a => h4 (.inr a))
  have sig' := sig
  simp only [gifSigOK, decide_eq_true_eq] at sig'
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := sig'
  by_cases dims : rd16le d 6 = 0 ∨ rd16le d 8 = 0
  · simp [gifHeader,short,sig,dims,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at err
    subst e
    exact ni_gif_header_dims_exs m bd ob _ d false hm (by omega) len hs h0 h1 h2 h3 h4 h5 dims
  have w : rd16le d 6 ≠ 0 := fun a => dims (.inl a)
  have h : rd16le d 8 ≠ 0 := fun a => dims (.inr a)
  let g := gifTableEntries (byteAt d 10)
  have k : (byteAt d 10 &&& 7)+1 ≤ 8 := Nat.succ_le_succ Nat.and_le_right
  have p : 2^((byteAt d 10 &&& 7)+1) ≤ 256 := Nat.pow_le_pow_right (by decide) k
  have small : g ≤ 256 := by unfold g gifTableEntries; split <;> omega
  have mul : sizeMulOK g 3 = true := by
    simp only [sizeMulOK, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
    by_cases zero : g = 0
    · exact .inl zero
    right
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
      have : sizeMax = 18446744073709551615 := rfl
      omega)
  simp only [gifHeader,short,sig,w,h,bind,Except.bind,throw,throwThe,MonadExceptOf.throw,
    Bool.not_true,Bool.false_eq_true,or_self,ite_false] at err
  by_cases big : g ≠ 0 ∧ 13 + g*3 > d.length
  · have hi : byteAt d 10 &&& 128 ≠ 0 := by
      intro z
      exact big.1 (by simp [g,gifTableEntries,z])
    have eq : g = 2^((byteAt d 10 &&& 7)+1) := by simp [g,gifTableEntries,hi]
    simp [big,mul,g] at err
    subst e
    exact ni_gif_header_gct_exs m bd ob _ d false hm (by omega) len hs h0 h1 h2 h3 h4 h5
      w h hi (by omega) (by omega) (by omega) (by omega)
  have bound : g ≠ 0 → 13+g*3 ≤ d.length := by omega
  obtain ⟨s,mem,ro,l0,l1,l2,l3,l4,l5,l6,l7,_,_,cont⟩ :=
    ni_gif_header_prefix m bd ob _ d hm (Nat.le_refl _) len hs h0 h1 h2 h3 h4 h5 w h bound
  have find : gifFindImage d.length d d.length (if g = 0 then 0 else 13) g 0 0
      (if g = 0 then 13 else 13+g*3) = .error e := by
    simpa [big,mul,g] using err
  obtain ⟨t,r,run,res⟩ := walk _ _ _ ob _ _ ⟨mem ▸ hm,l0,l1,l3,ro,sz⟩ l2 l4 l5 l6 l7
    (by split <;> omega) find
  refine ⟨t,cont _ _ ?_⟩
  rcases res with rfl | ⟨rfl,rfl⟩
  · exact ExS.seq_ret run
  · exact ExS.seq run (ExS.ret (EvE.const _))

private theorem find_error_range (n : Nat) (d : Block) (size gct global idx trans off e : Nat)
    (err : gifFindImage n d size gct global idx trans off = .error e) : 0 < e ∧ e ≤ 20 := by
  induction n generalizing idx trans off with
  | zero => simp [gifFindImage] at err; omega
  | succ n ih =>
    by_cases live : off < size
    case neg => simp [gifFindImage,live] at err; omega
    by_cases tr : byteAt d off = 59
    case pos => simp [gifFindImage,live,tr] at err; omega
    by_cases ext : byteAt d off = 33
    · simp [gifFindImage,live,tr,ext] at err
      repeat' first | exact ih _ _ _ err | split at err | (cases err <;> decide)
    by_cases z : gifTableEntries (byteAt d (off+9)) = 0
    all_goals
      simp [gifFindImage,live,tr,ext,z] at err
      repeat' first | split at err | (cases err <;> decide)

theorem gif_header_error_range (d : Block) (e : Nat) (err : gifHeader d.length d = .error e) :
    0 < e ∧ e ≤ 20 := by
  simp only [gifHeader,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at err
  repeat' first | exact find_error_range _ _ _ _ _ _ _ _ _ err | (cases err <;> decide) | split at err

end NANO.C.Proofs
