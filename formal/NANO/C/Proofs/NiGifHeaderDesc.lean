/-
  GIF header image-descriptor prefix: the two `ni_read_u16le` calls, the
  packed-flags byte, and the `off += 9` advance.
-/
import NANO.C.Proofs.NiGifHeader

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Descriptor prefix of `ni_gif_header_loop1`. -/
def gifDescPrefix : Stmt :=
  (.seq (.set 20 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9)))) (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 8)))) .skip) (.seq (.call (some 17) 0 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1)]) (.seq (.call (some 18) 0 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1)]) (.seq (.set 19 (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) 1))) (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9))))))))))))


/-! ### Generic field stores for a 40-byte `ni_gif_info` block -/

private theorem store_gif_u64 (m : Mem) (ob : Nat) (obl : List UInt8) (hm : m ob = some obl)
    (off v : Nat) (hoff : off + 8 ≤ obl.length) (hv : v < 18446744073709551616) :
    store m (.int ⟨64, false⟩) (.ptr ob off) (.int ⟨64, false⟩ v) =
      .ok (m.upd ob (obl.take off ++ encodeLE 8 v ++ obl.drop (off + 8))) := by
  have hbytes : IntTy.bytes ⟨64, false⟩ = 8 := rfl
  have hlen : (encodeLE 8 v).length = 8 := encodeLE_length 8 v
  simp only [store, writeBytes, hm, hbytes, hlen]
  rw [ite_true, if_pos hoff]

private theorem store_gif_u16 (m : Mem) (ob : Nat) (obl : List UInt8) (hm : m ob = some obl)
    (off v : Nat) (hoff : off + 2 ≤ obl.length) (hv : v < 65536) :
    store m (.int ⟨16, false⟩) (.ptr ob off) (.int ⟨16, false⟩ v) =
      .ok (m.upd ob (obl.take off ++ encodeLE 2 v ++ obl.drop (off + 2))) := by
  have hbytes : IntTy.bytes ⟨16, false⟩ = 2 := rfl
  have hlen : (encodeLE 2 v).length = 2 := encodeLE_length 2 v
  simp only [store, writeBytes, hm, hbytes, hlen]
  rw [ite_true, if_pos hoff]

private theorem store_gif_u8 (m : Mem) (ob : Nat) (obl : List UInt8) (hm : m ob = some obl)
    (off v : Nat) (hoff : off + 1 ≤ obl.length) (hv : v < 256) :
    store m (.int ⟨8, false⟩) (.ptr ob off) (.int ⟨8, false⟩ v) =
      .ok (m.upd ob (obl.take off ++ encodeLE 1 v ++ obl.drop (off + 1))) := by
  have hbytes : IntTy.bytes ⟨8, false⟩ = 1 := rfl
  have hlen : (encodeLE 1 v).length = 1 := encodeLE_length 1 v
  simp only [store, writeBytes, hm, hbytes, hlen]
  rw [ite_true, if_pos hoff]

def gifDescStores : Stmt :=
  (.seq (.store (.int ⟨64, false⟩) (.field (.var 2) 0) (.bin .mul (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 17)) (.cast ⟨64, false⟩ (.var 18))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))) (.seq (.store (.int ⟨64, false⟩) (.field (.var 2) 8) (.var 21)) (.seq (.store (.int ⟨64, false⟩) (.field (.var 2) 16) (.var 22)) (.seq (.store (.int ⟨64, false⟩) (.field (.var 2) 24) (.bin .add (some ⟨64, false⟩) (.var 23) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))) (.seq (.store (.int ⟨16, false⟩) (.field (.var 2) 32) (.var 17)) (.seq (.store (.int ⟨16, false⟩) (.field (.var 2) 34) (.var 18)) (.seq (.store (.int ⟨8, false⟩) (.field (.var 2) 36) (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 23) 1))) (.seq (.store (.int ⟨8, false⟩) (.field (.var 2) 37) (.var 6)) (.seq (.store (.int ⟨8, false⟩) (.field (.var 2) 38) (.cast ⟨8, false⟩ (.var 7))) (.seq (.store (.int ⟨8, false⟩) (.field (.var 2) 39) (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19)) (.const (.int ⟨32, false⟩ 64))) (.const (.int ⟨32, false⟩ 0))))) (.ret (some (.const (.int ⟨32, true⟩ 0))))))))))))))

theorem ni_gif_header_desc_prefix_exs
    (bd : Nat) (d : List UInt8) (hd : d.length < 2 ^ 64) (size off : Nat)
    (s : State) (hmem : s.mem bd = some d)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hsize : off + 9 ≤ size) (hsl : size ≤ d.length)
    (hros : s.ro = false) :
    ∃ s', ExS Gen.prog s gifDescPrefix .normal s' ∧
      s'.locals 0 = some (.ptr bd 0) ∧
      s'.locals 1 = some (.int ⟨64, false⟩ size) ∧
      s'.locals 3 = some (.int ⟨64, false⟩ (off + 9)) ∧
      s'.locals 17 = some (.int ⟨16, false⟩ (rd16le d (off + 4))) ∧
      s'.locals 18 = some (.int ⟨16, false⟩ (rd16le d (off + 6))) ∧
      s'.locals 19 = some (.int ⟨8, false⟩ (byteAt d (off + 8))) ∧
      s'.mem = s.mem ∧ s'.ro = false := by
  have hlen9 : off + 9 < 2 ^ 64 := by omega
  have hpow : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hoff64 : off < 18446744073709551616 := by
    have h : off + 9 < 18446744073709551616 := by simpa [hpow] using hlen9
    omega
  have hlt : off + 9 ≤ d.length := by omega
  have hbd : s.mem bd = some d := hmem
  -- set 20
  have hset20 : ExS Gen.prog s
      (.set 20 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
      .normal { s with locals := s.locals.upd 20 (.int ⟨64, false⟩ 0) } :=
    ExS.set (p := Gen.prog) (i := 20) (e := .cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))
      (v := .int ⟨64, false⟩ 0)
      (EvE.cast (EvE.const (v := .int ⟨32, false⟩ 0)) (u32_u64_cast 0 (by omega)))
  let s1 : State := { s with locals := s.locals.upd 20 (.int ⟨64, false⟩ 0) }
  have hl0_1 : s1.locals 0 = some (.ptr bd 0) := locals_upd_extract 20 (.int ⟨64, false⟩ 0) 0 (by decide) hl0
  have hl1_1 : s1.locals 1 = some (.int ⟨64, false⟩ size) := locals_upd_extract 20 (.int ⟨64, false⟩ 0) 1 (by decide) hl1
  have hl3_1 : s1.locals 3 = some (.int ⟨64, false⟩ off) := locals_upd_extract 20 (.int ⟨64, false⟩ 0) 3 (by decide) hl3
  -- size gate skipped
  have hgtF : EvE Gen.prog s1
      (.bin .gt (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.var 3)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9)))) (.var 1)) (boolVal false) := by
    have hc9 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9)))
        (.int ⟨64, false⟩ 9) :=
      EvE.cast (EvE.const _) (u32_u64_cast 9 (by omega))
    have hadd : EvE Gen.prog s1
        (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9))))
        (.int ⟨64, false⟩ (off + 9)) :=
      EvE.bin (EvE.var hl3_1) hc9 (bin_u64_add off 9 (by omega))
    exact EvE.bin hadd (EvE.var hl1_1) (by rw [bin_u64_gt]; simp [decide_eq_false (by omega : ¬ off + 9 > size)])
  have hskip : ExS Gen.prog s1
      (.ite (.bin .gt (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.var 3)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9)))) (.var 1))
        (.ret (some (.const (.int ⟨32, true⟩ 8)))) .skip) .normal s1 :=
    ExS.ite hgtF (truthy_boolVal false) ExS.skip
  -- read_u16le at off + 4
  have hPtr4 : EvE Gen.prog s1 (.index (.var 0)
      (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1) (.ptr bd (off + 4)) := by
    refine EvE.index (i := off + 4) (t := ⟨64, false⟩) (EvE.var hl0_1) ?_ ?_
    · exact EvE.bin (EvE.var hl3_1)
        (EvE.cast (EvE.const _) (u32_u64_cast 4 (by omega)))
        (bin_u64_add off 4 (by omega))
    · simpa using (ptrAddN_ok hbd (by omega : 0 + (off + 4) * 1 ≤ d.length))
  have hArgs17 : EvArgs Gen.prog s1
      [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1)] [.ptr bd (off + 4)] :=
    EvArgs.cons hPtr4 EvArgs.nil
  let sP4 : State := ⟨frameLocals [0] [.ptr bd (off + 4)], s1.mem, s1.ro⟩
  have hbody17 : ExS Gen.prog sP4 Gen.ni_read_u16le.body
      (.ret (some (.int ⟨16, false⟩ (rd16le d (off + 4))))) sP4 := by
    simpa [sP4, Gen.ni_read_u16le] using
      ni_read_u16le_exs s1.mem bd d (by simpa [s1] using hbd) (off + 4) (by omega) hd s1.ro
  have hcall17 : ExS Gen.prog s1
      (.call (some 17) 0 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1)]) .normal
      { s1 with locals := s1.locals.upd 17 (.int ⟨16, false⟩ (rd16le d (off + 4))), mem := sP4.mem, ro := sP4.ro } :=
    ExS.call_dst hArgs17 rfl rfl hbody17
  let s2 : State := { s1 with locals := s1.locals.upd 17 (.int ⟨16, false⟩ (rd16le d (off + 4))) }
  have hl0_2 : s2.locals 0 = some (.ptr bd 0) := locals_upd_extract 17 (.int ⟨16, false⟩ (rd16le d (off + 4))) 0 (by decide) hl0_1
  have hl1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) := locals_upd_extract 17 (.int ⟨16, false⟩ (rd16le d (off + 4))) 1 (by decide) hl1_1
  have hl3_2 : s2.locals 3 = some (.int ⟨64, false⟩ off) := locals_upd_extract 17 (.int ⟨16, false⟩ (rd16le d (off + 4))) 3 (by decide) hl3_1
  have hl17 : s2.locals 17 = some (.int ⟨16, false⟩ (rd16le d (off + 4))) := by simp [s2]
  -- read_u16le at off + 6
  have hPtr6 : EvE Gen.prog s2 (.index (.var 0)
      (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1) (.ptr bd (off + 6)) := by
    refine EvE.index (i := off + 6) (t := ⟨64, false⟩) (EvE.var hl0_2) ?_ ?_
    · exact EvE.bin (EvE.var hl3_2)
        (EvE.cast (EvE.const _) (u32_u64_cast 6 (by omega)))
        (bin_u64_add off 6 (by omega))
    · simpa using (ptrAddN_ok hbd (by omega : 0 + (off + 6) * 1 ≤ d.length))
  have hArgs18 : EvArgs Gen.prog s2
      [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1)] [.ptr bd (off + 6)] :=
    EvArgs.cons hPtr6 EvArgs.nil
  let sP6 : State := ⟨frameLocals [0] [.ptr bd (off + 6)], s2.mem, s2.ro⟩
  have hbody18 : ExS Gen.prog sP6 Gen.ni_read_u16le.body
      (.ret (some (.int ⟨16, false⟩ (rd16le d (off + 6))))) sP6 := by
    simpa [sP6, Gen.ni_read_u16le] using
      ni_read_u16le_exs s2.mem bd d (by simpa [s2] using hbd) (off + 6) (by omega) hd s2.ro
  have hcall18 : ExS Gen.prog s2
      (.call (some 18) 0 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1)]) .normal
      { s2 with locals := s2.locals.upd 18 (.int ⟨16, false⟩ (rd16le d (off + 6))), mem := sP6.mem, ro := sP6.ro } :=
    ExS.call_dst hArgs18 rfl rfl hbody18
  let s3 : State := { s2 with locals := s2.locals.upd 18 (.int ⟨16, false⟩ (rd16le d (off + 6))) }
  have hl0_3 : s3.locals 0 = some (.ptr bd 0) := locals_upd_extract 18 (.int ⟨16, false⟩ (rd16le d (off + 6))) 0 (by decide) hl0_2
  have hl1_3 : s3.locals 1 = some (.int ⟨64, false⟩ size) := locals_upd_extract 18 (.int ⟨16, false⟩ (rd16le d (off + 6))) 1 (by decide) hl1_2
  have hl3_3 : s3.locals 3 = some (.int ⟨64, false⟩ off) := locals_upd_extract 18 (.int ⟨16, false⟩ (rd16le d (off + 6))) 3 (by decide) hl3_2
  have hl17_3 : s3.locals 17 = some (.int ⟨16, false⟩ (rd16le d (off + 4))) :=
    locals_upd_extract 18 (.int ⟨16, false⟩ (rd16le d (off + 6))) 17 (by decide) hl17
  have hl18_3 : s3.locals 18 = some (.int ⟨16, false⟩ (rd16le d (off + 6))) := by simp [s3]
  -- set 19: packed = d[off+8]
  have hPtr8 : EvE Gen.prog s3 (.index (.var 0)
      (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) 1) (.ptr bd (off + 8)) := by
    refine EvE.index (i := off + 8) (t := ⟨64, false⟩) (EvE.var hl0_3) ?_ ?_
    · exact EvE.bin (EvE.var hl3_3)
        (EvE.cast (EvE.const _) (u32_u64_cast 8 (by omega)))
        (bin_u64_add off 8 (by omega))
    · simpa using (ptrAddN_ok hbd (by omega : 0 + (off + 8) * 1 ≤ d.length))
  have hLoad8 : EvE Gen.prog s3
      (.load (.int ⟨8, false⟩) (.index (.var 0)
        (.bin .add (some ⟨64, false⟩) (.var 3)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) 1))
      (.int ⟨8, false⟩ (byteAt d (off + 8))) :=
    EvE.load hPtr8 (by simpa using load_byte_at s3.mem bd d (by simpa [s3] using hbd) (off + 8) (by omega))
  have hset19 : ExS Gen.prog s3
      (.set 19 (.load (.int ⟨8, false⟩) (.index (.var 0)
        (.bin .add (some ⟨64, false⟩) (.var 3)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) 1))) .normal
      { s3 with locals := s3.locals.upd 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) } :=
    ExS.set hLoad8
  let s4 : State := { s3 with locals := s3.locals.upd 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) }
  have hl0_4 : s4.locals 0 = some (.ptr bd 0) := locals_upd_extract 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) 0 (by decide) hl0_3
  have hl1_4 : s4.locals 1 = some (.int ⟨64, false⟩ size) := locals_upd_extract 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) 1 (by decide) hl1_3
  have hl3_4 : s4.locals 3 = some (.int ⟨64, false⟩ off) := locals_upd_extract 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) 3 (by decide) hl3_3
  have hl17_4 : s4.locals 17 = some (.int ⟨16, false⟩ (rd16le d (off + 4))) :=
    locals_upd_extract 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) 17 (by decide) hl17_3
  have hl18_4 : s4.locals 18 = some (.int ⟨16, false⟩ (rd16le d (off + 6))) :=
    locals_upd_extract 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) 18 (by decide) hl18_3
  have hl19_4 : s4.locals 19 = some (.int ⟨8, false⟩ (byteAt d (off + 8))) := by simp [s4]
  -- set 3: off += 9
  have hAdd9 : EvE Gen.prog s4
      (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 3))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9))))))
      (.int ⟨64, false⟩ (off + 9)) := by
    have hc3 : EvE Gen.prog s4 (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ off) :=
      EvE.cast (EvE.var hl3_4) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff64])
    have hc9 : EvE Gen.prog s4
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9))))
        (.int ⟨64, false⟩ 9) := by
      have h1 : EvE Gen.prog s4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9)))
          (.int ⟨64, false⟩ 9) := EvE.cast (EvE.const _) (u32_u64_cast 9 (by omega))
      exact EvE.cast h1 (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega)])
    have hoff9 : off + 9 < 18446744073709551616 := by simpa [hpow] using hlen9
    exact EvE.cast (EvE.bin hc3 hc9 (bin_u64_add off 9 hlen9))
      (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff9])
  have hset3 : ExS Gen.prog s4
      (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 3))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9))))))) .normal
      { s4 with locals := s4.locals.upd 3 (.int ⟨64, false⟩ (off + 9)) } :=
    ExS.set (v := .int ⟨64, false⟩ (off + 9)) hAdd9
  let s5 : State := { locals := s4.locals.upd 3 (.int ⟨64, false⟩ (off + 9)), mem := s4.mem, ro := s4.ro }
  have hmem5 : s5.mem = s.mem := rfl
  have hro5 : s5.ro = false := by simp [s5, s4, s3, s2, s1, hros]
  refine ⟨s5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem5, hro5⟩
  · dsimp [gifDescPrefix]
    exact ExS.seq hset20 (ExS.seq hskip (ExS.seq hcall17 (ExS.seq hcall18
      (ExS.seq hset19 (by simpa [s5] using hset3)))))
  · exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 9)) 0 (by decide) hl0_4
  · exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 9)) 1 (by decide) hl1_4
  · simp [s5]
  · exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 9)) 17 (by decide) hl17_4
  · exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 9)) 18 (by decide) hl18_4
  · exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 9)) 19 (by decide) hl19_4

end NANO.C.Proofs
