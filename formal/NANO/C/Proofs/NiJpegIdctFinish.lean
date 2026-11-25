import NANO.C.Proofs.NiJpegIdctHelpers

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

private theorem ev_clamp_u8_of_i64 {s : State} {a : Expr} {z : Int}
    (ha : EvE Gen.prog s a (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ z)))
    (h1 : -2147483648 ≤ z) (h2 : z ≤ 2147483647) :
    EvE Gen.prog s (.call Gen.fid_ni_clamp_u8 [a])
      (.int ⟨8, false⟩ (jpegClamp z).toNat) := by
  let n : Nat := IntTy.wrap ⟨32, true⟩ z
  let sf : State := ⟨frameLocals Gen.ni_clamp_u8.params [.int ⟨32, true⟩ n], s.mem, true⟩
  have hn : n < 4294967296 := by
    dsimp [n, IntTy.wrap]
    rw [show (⟨32, true⟩ : IntTy).modulus = 4294967296 from rfl]
    have hp := Int.emod_lt_of_pos z (by norm_num : (0 : Int) < 4294967296)
    omega
  have hbody : ExS Gen.prog sf Gen.ni_clamp_u8.body
      (.ret (some (.int ⟨8, false⟩ (jpegClamp z).toNat))) sf := by
    rw [jpegClamp_toNat]
    change ExS Gen.prog ⟨frameLocals [0] [.int ⟨32, true⟩ n], s.mem, true⟩
      Gen.ni_clamp_u8.body (.ret (some (.int ⟨8, false⟩ (clampU8 z))))
      ⟨frameLocals [0] [.int ⟨32, true⟩ n], s.mem, true⟩
    simpa [n, toInt_wrap_i32 h1 h2] using ni_clamp_u8_exs s.mem true n hn
  refine EvE.call (vs := [.int ⟨32, true⟩ n]) (s' := sf) ?_ rfl rfl ?_
  · exact EvArgs.cons ha EvArgs.nil
  · exact hbody

/-- The extracted final rounding, level shift, and clamp helper. -/
theorem ni_jpeg_idct_finish_exs (m : Mem) (ro : Bool) (srep : Nat) (hsrep : srep < (2 : Nat) ^ 64)
    (hs : -(2 : Int) ^ 57 ≤ IntTy.toInt ⟨64, true⟩ srep ∧
      IntTy.toInt ⟨64, true⟩ srep ≤ (2 : Int) ^ 57) :
    ∃ s' : State,
      ExS Gen.prog ⟨frameLocals [0] [.int ⟨64, true⟩ srep], m, ro⟩
        Gen.ni_jpeg_idct_finish.body
        (.ret (some (.int ⟨8, false⟩ (jpegIdctFinish (IntTy.toInt ⟨64, true⟩ srep)).toNat))) s' ∧
      s'.mem = m ∧ s'.ro = ro := by
  let z : Int := IntTy.toInt ⟨64, true⟩ srep
  let y : Int := z + (2 : Int) ^ 37
  let smp : Int := jpegAshr y 38
  let sample : Int := smp + 128
  have hy1 : -(2 : Int) ^ 58 ≤ y := by dsimp [y]; nlinarith [hs.1]
  have hy2 : y ≤ (2 : Int) ^ 58 := by dsimp [y]; nlinarith [hs.2]
  have hsmp1 : -(2 : Int) ^ 20 ≤ smp := by
    dsimp [smp, jpegAshr]
    have h := Int.ediv_le_ediv (show (0 : Int) < (2 : Int) ^ 38 by norm_num) hy1
    norm_num at h ⊢
    exact h
  have hsmp2 : smp ≤ (2 : Int) ^ 20 := by
    dsimp [smp, jpegAshr]
    have h := Int.ediv_le_ediv (show (0 : Int) < (2 : Int) ^ 38 by norm_num) hy2
    norm_num at h ⊢
    exact h
  have hsamp1 : -(2 : Int) ^ 31 ≤ sample := by dsimp [sample]; nlinarith [hsmp1]
  have hsamp2 : sample ≤ 2147483647 := by dsimp [sample]; nlinarith [hsmp2]
  let s0 : State := ⟨frameLocals [0] [.int ⟨64, true⟩ srep], m, ro⟩
  have hcast1 : EvE Gen.prog s0 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))
      (.int ⟨64, true⟩ 1) := EvE.cast (EvE.const (v := .int ⟨32, true⟩ 1)) (by rfl)
  have hsh : EvE Gen.prog s0
      (.bin .shl (some ⟨64, true⟩) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))
        (.const (.int ⟨32, true⟩ 37)))
      (.int ⟨64, true⟩ 137438953472) := by
    refine EvE.bin hcast1 (EvE.const (v := .int ⟨32, true⟩ 37)) ?_
    rw [eval_i64_shl_one_37]
  have hyrep : EvE Gen.prog s0
      (.bin .add (some ⟨64, true⟩) (.var 0)
        (.bin .shl (some ⟨64, true⟩) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))
          (.const (.int ⟨32, true⟩ 37))))
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ y)) := by
    have hz0 : -(9223372036854775808 : Int) ≤ z := by nlinarith [hs.1]
    have hz1 : z ≤ 9223372036854775807 := by nlinarith [hs.2]
    have hv0 : EvE Gen.prog s0 (.var 0) (.int ⟨64, true⟩ srep) := EvE.var rfl
    have hw0 : IntTy.wrap ⟨64, true⟩ z = srep :=
      wrap_i64_toInt srep hsrep
    have hvz : EvE Gen.prog s0 (.var 0) (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ z)) := by
      simpa [hw0] using hv0
    have hconst : EvE Gen.prog s0
        (.bin .shl (some ⟨64, true⟩) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))
          (.const (.int ⟨32, true⟩ 37)))
        (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (137438953472 : Int))) := by
      have hwc : IntTy.wrap ⟨64, true⟩ (137438953472 : Int) = 137438953472 := by
        exact wrap_i64_toInt 137438953472 (by omega)
      simpa [hwc] using hsh
    have hc1 : -(9223372036854775808 : Int) ≤ (137438953472 : Int) := by norm_num
    have hc2 : (137438953472 : Int) ≤ 9223372036854775807 := by norm_num
    have hadd := ev_add_i64 hvz hconst
      (by rw [toInt_wrap_i64 hz0 hz1, toInt_wrap_i64 hc1 hc2]; nlinarith [hy1])
      (by rw [toInt_wrap_i64 hz0 hz1, toInt_wrap_i64 hc1 hc2]; nlinarith [hy2])
    rw [toInt_wrap_i64 hz0 hz1, toInt_wrap_i64 hc1 hc2] at hadd
    simpa [y] using hadd
  have hshr : EvE Gen.prog s0
      (.bin .shr (some ⟨64, true⟩)
        (.bin .add (some ⟨64, true⟩) (.var 0)
          (.bin .shl (some ⟨64, true⟩) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))
            (.const (.int ⟨32, true⟩ 37))))
        (.const (.int ⟨32, true⟩ 38)))
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ smp)) := by
    have h := ev_i64_shr hyrep (by norm_num : 38 < 64)
    have hy64_1 : -(9223372036854775808 : Int) ≤ y := by nlinarith [hy1]
    have hy64_2 : y ≤ 9223372036854775807 := by nlinarith [hy2]
    simpa [smp, jpegAshr, toInt_wrap_i64 hy64_1 hy64_2] using h
  have hs1 : ExS Gen.prog s0 (.set 1
      (.bin .shr (some ⟨64, true⟩)
        (.bin .add (some ⟨64, true⟩) (.var 0)
          (.bin .shl (some ⟨64, true⟩) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))
            (.const (.int ⟨32, true⟩ 37))))
        (.const (.int ⟨32, true⟩ 38)))) .normal
      { s0 with locals := s0.locals.upd 1 (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ smp)) } :=
    ExS.set hshr
  let s1 : State := { s0 with locals := s0.locals.upd 1 (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ smp)) }
  have l1_1 : s1.locals 1 = some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ smp)) := by simp [s1]
  have hc128 : EvE Gen.prog s1 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 128)))
      (.int ⟨64, true⟩ 128) := EvE.cast (EvE.const (v := .int ⟨32, true⟩ 128)) (by rfl)
  have hvsmp : EvE Gen.prog s1 (.var 1) (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ smp)) := EvE.var l1_1
  have hsampleAdd : EvE Gen.prog s1
      (.bin .add (some ⟨64, true⟩) (.var 1)
        (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 128))))
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ sample)) := by
    have hsmp1' : -(9223372036854775808 : Int) ≤ smp := by nlinarith [hsmp1]
    have hsmp2' : smp ≤ 9223372036854775807 := by nlinarith [hsmp2]
    have hto128 : IntTy.toInt ⟨64, true⟩ 128 = 128 := by norm_num [IntTy.toInt]
    have hadd := ev_add_i64 hvsmp hc128
      (by rw [toInt_wrap_i64 hsmp1' hsmp2', hto128]; nlinarith [hsamp1])
      (by rw [toInt_wrap_i64 hsmp1' hsmp2', hto128]; nlinarith [hsamp2])
    rw [toInt_wrap_i64 hsmp1' hsmp2', hto128] at hadd
    simpa [sample] using hadd
  have hcast32 : EvE Gen.prog s1
      (.cast ⟨32, true⟩ (.bin .add (some ⟨64, true⟩) (.var 1)
        (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 128)))))
      (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ sample)) := by
    refine EvE.cast hsampleAdd ?_
    rw [evalCast, toInt_wrap_i64 (by nlinarith [hsamp1]) (by nlinarith [hsamp2])]
    rw [show (⟨64, true⟩ : IntTy).signed = true from rfl]
    rw [if_pos rfl]
  have hret : EvE Gen.prog s1
      (.call Gen.fid_ni_clamp_u8 [(.cast ⟨32, true⟩ (.bin .add (some ⟨64, true⟩) (.var 1)
        (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 128)))))])
      (.int ⟨8, false⟩ (jpegIdctFinish z).toNat) := by
    have hc := ev_clamp_u8_of_i64 hcast32 (by nlinarith [hsamp1]) hsamp2
    simpa [jpegIdctFinish, z, y, smp, sample] using hc
  refine ⟨s1, ?_, rfl, rfl⟩
  exact ExS.seq hs1 (ExS.ret hret)

end NANO.C.Proofs
