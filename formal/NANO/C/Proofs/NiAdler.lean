import NANO.C.Proofs.NiZlib
import NANO.C.Proofs.NiGifDecodeLoops
import NANO.C.Proofs.NiBmpLoop
namespace NANO.C.Proofs
open NANO NANO.C
set_option maxHeartbeats 1500000
namespace Adler
open Adler32.Spec (updateByte updateList Valid pack updateByte_valid)

private theorem cast64 (n : Nat) (h : n < 2^64) :
    evalCast u64 (.int u64 n) = .ok (.int u64 n) := by
  simp [evalCast,IntTy.modulus,u64,Nat.mod_eq_of_lt h]

private theorem reduce (a b : Nat) (small : a+b < 2^32) :
    evalBin .add (some u32) (.int u32 a) (.int u32 b) = .ok (.int u32 (a+b)) :=
  bin_u32_add _ _ small

private theorem modulo (a : Nat) :
    evalBin .mod (some u32) (.int u32 a) (.int u32 65521) =
      .ok (.int u32 (a%65521)) := rfl

private theorem loop (d suffix : List UInt8) (bd : Nat) (sz : d.length < 2^64)
    (s : State) (i : Nat) (ab : Adler32.Spec.State)
    (hm : s.mem bd = some (d ++ suffix)) (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int u64 d.length))
    (l2 : s.locals 2 = some (.int u32 ab.1)) (l3 : s.locals 3 = some (.int u32 ab.2))
    (l4 : s.locals 4 = some (.int u64 i)) (valid : Valid ab) :
    ∃ t, ExS Gen.prog s Gen.ni_adler32_loop0 .normal t ∧ t.mem = s.mem ∧
      t.locals 2 = some (.int u32 (updateList ab (d.drop i)).1) ∧
      t.locals 3 = some (.int u32 (updateList ab (d.drop i)).2) := by
  have cond : EvE Gen.prog s (.bin .lt (some u64) (.var 4) (.var 1))
      (boolVal (decide (i < d.length))) := EvE.bin (EvE.var l4) (EvE.var l1) (bin_u64_lt ..)
  by_cases hi : i < d.length
  case neg =>
    rw [decide_eq_false hi] at cond
    rw [List.drop_eq_nil_of_le (by omega : d.length ≤ i)]
    exact ⟨s,ExS.loop_brk (ExS.ite cond (truthy_boolVal false) ExS.brk),rfl,l2,l3⟩
  rw [decide_eq_true hi] at cond
  let x := d[i]
  let next := updateByte ab x
  let u := {s with locals := s.locals.upd 2 (.int u32 next.1)}
  let v := {u with locals := u.locals.upd 3 (.int u32 next.2)}
  let w := {v with locals := v.locals.upd 4 (.int u64 (i+1))}
  have read : EvE Gen.prog s (.load (.int u8) (.index (.var 0) (.var 4) 1)) (.int u8 x.toNat) := by
    have eq : x.toNat = byteAt (d ++ suffix) i := by
      simp [byteAt,x,List.getD,List.getElem?_append_left hi,List.getElem?_eq_getElem hi]
    rw [eq]
    have live : i < (d ++ suffix).length := by simp; omega
    exact EvE.load (EvE.index (EvE.var l0) (EvE.var l4) (ptrAddN_ok hm (by omega)))
      (load_byte_at _ _ _ hm i live)
  have va : ab.1 < 65521 := valid.1
  have vb : ab.2 < 65521 := valid.2
  have vn : next.1 < 65521 := (updateByte_valid ab x).1
  have l3' : u.locals 3 = some (.int u32 ab.2) := by simpa [u,Locals.upd] using l3
  have l4' : v.locals 4 = some (.int u64 i) := by simpa [v,u,Locals.upd] using l4
  obtain ⟨t,run,mem,a,b⟩ := loop d suffix bd sz w (i+1) next hm
    (by simpa [w,v,u,Locals.upd] using l0) (by simpa [w,v,u,Locals.upd] using l1)
    rfl rfl rfl (updateByte_valid ..)
  rw [List.drop_eq_getElem_cons hi]
  refine ⟨t,?_,mem,a,b⟩
  unfold Gen.ni_adler32_loop0
  refine ExS.loop_next (s1 := v) (ExS.ite cond (truthy_boolVal true) ?_) (Or.inl rfl) ?_ run
  · refine ExS.seq (s1 := u) (ExS.set (EvE.bin (EvE.bin (EvE.var l2)
      (EvE.cast read (gif_cast_u8_u32 _ (UInt8.toNat_lt x))) (reduce _ _ (by have := (UInt8.toNat_lt x); omega)))
      (EvE.const _) (modulo _))) ?_
    exact ExS.set (EvE.bin (EvE.bin (EvE.var l3') (EvE.var rfl)
      (reduce ab.2 next.1 (by omega))) (EvE.const _) (modulo _))
  · exact ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var l4') (cast64 _ (by omega)))
      (EvE.const _) (bin_u64_add i 1 (by omega))) (cast64 _ (by omega)))
termination_by d.length-i
decreasing_by omega

private theorem result (s : State) (ab : Adler32.Spec.State) (valid : Valid ab)
    (ha : s.locals 2 = some (.int u32 ab.1)) (hb : s.locals 3 = some (.int u32 ab.2)) :
    EvE Gen.prog s (.bin .bor (some u32)
      (.bin .shl (some u32) (.var 3) (.const (.int u32 16))) (.var 2))
      (.int u32 (pack ab).toNat) := by
  have a : ab.1 < 2^32 := by have h : ab.1 < 65521 := valid.1; omega
  have b : ab.2 < 2^32 := by have h : ab.2 < 65521 := valid.2; omega
  simp only [pack, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat,
    UInt32.toNat_ofNat', Nat.shiftLeft_eq, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]
  exact EvE.bin (EvE.bin (EvE.var hb) (EvE.const _) (gif_bin_u32_shl _ 16 (by decide)))
    (EvE.var ha) rfl

theorem ni_adler32_prefix (m : Mem) (bd : Nat) (d suffix : List UInt8) (ro : Bool)
    (hm : m bd = some (d ++ suffix)) (sz : d.length < 2^64) :
    ∃ t, ExS Gen.prog
      ⟨frameLocals [0,1] [.ptr bd 0,.int u64 d.length],m,ro⟩ Gen.ni_adler32.body
      (.ret (some (.int u32 (Adler32.Native.adler32 1 (NiZlib.listToByteArray d)).toNat))) t ∧
      t.mem = m := by
  let s : State := ⟨frameLocals [0,1] [.ptr bd 0,.int u64 d.length],m,ro⟩
  let l := ((s.locals.upd 2 (.int u32 1)).upd 3 (.int u32 0)).upd 4 (.int u64 0)
  obtain ⟨t,run,mem,a,b⟩ := loop d suffix bd sz ⟨l,m,ro⟩ 0 Adler32.Spec.init hm
    rfl rfl rfl rfl rfl Adler32.Spec.init_valid
  have ok := Adler32.Spec.updateList_valid _ Adler32.Spec.init_valid (d.drop 0)
  have start : Adler32.Spec.unpack 1 = Adler32.Spec.init := by decide
  rw [Adler32.Native.adler32,Adler32.Native.updateBytes_eq_updateList,start]
  simp [NiZlib.listToByteArray]
  refine ⟨t,?_,mem⟩
  exact ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.set (EvE.const _))
    (ExS.seq (ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))) run)
      (ExS.ret (result t _ ok a b))))

theorem ni_adler32_exs (m : Mem) (bd : Nat) (d : List UInt8) (ro : Bool)
    (hm : m bd = some d) (sz : d.length < 2^64) :
    ∃ t, ExS Gen.prog
      ⟨frameLocals [0,1] [.ptr bd 0,.int u64 d.length],m,ro⟩ Gen.ni_adler32.body
      (.ret (some (.int u32 (Adler32.Native.adler32 1 (NiZlib.listToByteArray d)).toNat))) t ∧
      t.mem = m := by
  exact ni_adler32_prefix m bd d [] ro (by simpa using hm) sz

end Adler
end NANO.C.Proofs
