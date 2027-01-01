import Zip.Spec.DecodeCorrect
import NANO.C.Proofs.NiZlib
import NANO.C.Proofs.NiGifDecodeLoops
import NANO.C.Proofs.NiBmpLoop
import NANO.C.Proofs.NiTgaHeader

namespace NANO.C.Proofs.Inflate
open NANO NANO.C
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def source (pre : Block) (dist i : Nat) : UInt8 :=
  pre[pre.length - dist + i % dist]!

def repeated (pre : Block) (dist k : Nat) : Block :=
  List.ofFn (fun i : Fin k => source pre dist i.val)

@[simp] theorem repeated_len (pre : Block) (dist k : Nat) :
    (repeated pre dist k).length = k := by simp [repeated]

private theorem repeat_succ (pre : Block) (dist k : Nat) :
    repeated pre dist (k+1) = repeated pre dist k ++ [source pre dist k] := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  by_cases lt : i < k
  · rw [List.getElem_append_left (by simpa using lt)]
    simp only [repeated,List.getElem_ofFn]
  · have eq : i = k := by simp at hi; omega
    subst i
    rw [List.getElem_append_right (by simp)]
    simp only [repeated,List.getElem_ofFn,List.length_ofFn,Nat.sub_self]; rfl

def copied (pre rest : Block) (dist k : Nat) : Block :=
  (pre ++ repeated pre dist k) ++ rest.drop k

private theorem get_source (pre rest : Block) (dist k : Nat)
    (pos : 0 < dist) (le : dist ≤ pre.length) :
    byteAt (copied pre rest dist k) (pre.length+k-dist) = (source pre dist k).toNat := by
  have ok : pre.length+k-dist < (pre ++ repeated pre dist k).length := by simp; omega
  have lt : pre.length+k-dist < (copied pre rest dist k).length := by
    unfold copied; rw [List.length_append]; omega
  unfold copied at lt ⊢
  simp only [byteAt,List.getD,List.getElem?_eq_getElem lt,Option.getD_some]
  rw [List.getElem_append_left ok]
  by_cases small : k < dist
  · rw [List.getElem_append_left (by omega)]
    simp [source,Nat.mod_eq_of_lt small,show pre.length-dist+k = pre.length+k-dist by omega,
      List.getElem?_eq_getElem (show pre.length+k-dist < pre.length by omega)]
  · rw [List.getElem_append_right (by omega)]
    simp [repeated,source,show pre.length+k-dist-pre.length = k-dist by omega,
      Nat.mod_eq_sub_mod (show k ≥ dist by omega)]

private theorem copyStore {s : State} {ob dist k : Nat} {pre rest : Block}
    (m : s.mem ob = some (copied pre rest dist k)) (live : k < rest.length) :
    store s.mem (.int u8) (.ptr ob (pre.length+k)) (.int u8 (source pre dist k).toNat) =
      .ok (s.mem.upd ob (copied pre rest dist (k+1))) := by
  rw [gif_store_u8 _ _ _ m _ _ (by simp [copied]; omega) (UInt8.toNat_lt _)]
  have enc : encodeLE 1 (source pre dist k).toNat = [source pre dist k] := by
    simp [encodeLE,Nat.mod_eq_of_lt (UInt8.toNat_lt _)]
  rw [enc]
  have l : pre.length + k = (pre ++ repeated pre dist k).length := by simp
  unfold copied
  rw [l,List.take_left,← List.drop_drop,List.drop_left,List.drop_drop,repeat_succ]
  simp [List.append_assoc]

def copyScratch (head tail : Block) (p : Nat) := head ++ encodeLE 8 p ++ tail

private theorem extract (head tail : Block) (p : Nat) (h : head.length = 24) :
    ((copyScratch head tail p).drop 24).take 8 = encodeLE 8 p := by
  unfold copyScratch
  rw [List.append_assoc,← h,List.drop_left]
  simpa only [encodeLE_length] using (List.take_left (l₁ := encodeLE 8 p) (l₂ := tail))

private theorem bump {m : Mem} {sb p : Nat} {head tail : Block}
    (hm : m sb = some (copyScratch head tail p)) (h : head.length = 24) (fit : p+1 < 2^64) :
    store m (.int u64) (.ptr sb 24) (.int u64 (p+1)) =
      .ok (m.upd sb (copyScratch head tail (p+1))) := by
  rw [gif_store_u64 _ _ _ hm _ _ (by simp [copyScratch,h,encodeLE_length]; omega) fit]
  unfold copyScratch
  rw [List.append_assoc head (encodeLE 8 p),← h,List.take_left,← List.drop_drop,List.drop_left]
  have eq : (encodeLE 8 p ++ tail).drop 8 = tail := by
    simpa only [encodeLE_length] using (List.drop_left (l₁ := encodeLE 8 p) (l₂ := tail))
  rw [eq]

private theorem cast (n : Nat) (h : n < 2^64) :
    evalCast u64 (.int u64 n) = .ok (.int u64 n) := by
  simp [evalCast,IntTy.modulus,u64,Nat.mod_eq_of_lt h]

private theorem minus (a b : Nat) (le : b ≤ a) :
    evalBin .sub (some u64) (.int u64 a) (.int u64 b) = .ok (.int u64 (a-b)) := by
  simp [evalBin,evalBinInt,binInt,intOf,isPtr,u64,le]

private def copyBody : Stmt := match Gen.ni_inflate_codes_loop0 with | .loop a _ => a | _ => .skip

theorem copy_loop (pre rest head tail : Block) (ob sb dist len : Nat)
    (pos : 0 < dist) (le : dist ≤ pre.length) (ds : dist < 2^31)
    (ls : len < 2^31) (cap : len ≤ rest.length)
    (sz : pre.length + rest.length < 2^64) (h : head.length = 24)
    (ne : ob ≠ sb) (s : State) (i : Nat) (lim : i ≤ len)
    (l0 : s.locals 0 = some (.ptr sb 0)) (l3 : s.locals 3 = some (.ptr ob 0))
    (l7 : s.locals 7 = some (.int i32 len)) (l8 : s.locals 8 = some (.int i32 dist))
    (l9 : s.locals 9 = some (.int u64 i)) (ro : s.ro = false)
    (ms : s.mem sb = some (copyScratch head tail (pre.length+i)))
    (mo : s.mem ob = some (copied pre rest dist i)) :
    ∃ t, ExS Gen.prog s Gen.ni_inflate_codes_loop0 .normal t ∧
      t.mem ob = some (copied pre rest dist len) ∧
      t.mem sb = some (copyScratch head tail (pre.length+len)) ∧
      t.ro = false ∧ (∀ j, j < 5 → t.locals j = s.locals j) ∧
      ∀ b, b ≠ ob → b ≠ sb → t.mem b = s.mem b := by
  have cond : EvE Gen.prog s (.bin .lt (some u64) (.var 9) (.cast u64 (.var 7)))
      (boolVal (decide (i < len))) :=
    EvE.bin (EvE.var l9) (EvE.cast (EvE.var l7) (i32_u64_cast _ ls)) (bin_u64_lt ..)
  by_cases live : i < len
  case neg =>
    rw [decide_eq_false live] at cond
    have : i = len := by omega
    subst i
    exact ⟨s,ExS.loop_brk (ExS.ite cond (truthy_boolVal false) ExS.brk),mo,ms,ro,by intros; rfl,by intros; rfl⟩
  rw [decide_eq_true live] at cond
  let p := pre.length+i
  let u := {s with mem := s.mem.upd ob (copied pre rest dist (i+1))}
  let v := {u with mem := u.mem.upd sb (copyScratch head tail (p+1))}
  let w := {v with locals := v.locals.upd 9 (.int u64 (i+1))}
  have mu : u.mem sb = some (copyScratch head tail p) := by
    dsimp only [u]; rw [Mem.upd_ne _ _ (Ne.symm ne)]; exact ms
  have field (a : State) (f : a.locals 0 = some (.ptr sb 0))
      (m : a.mem sb = some (copyScratch head tail p)) :
      EvE Gen.prog a (.field (.var 0) 24) (.ptr sb 24) :=
    EvE.field (EvE.var f) (ptrAddN_ok m (by simp [copyScratch,h,encodeLE_length]))
  have get (a : State) (f : a.locals 0 = some (.ptr sb 0))
      (m : a.mem sb = some (copyScratch head tail p)) :
      EvE Gen.prog a (.load (.int u64) (.field (.var 0) 24)) (.int u64 p) :=
    EvE.load (field a f m) (gif_load_u64 _ _ _ _ _ m
      (by simp [copyScratch,h,encodeLE_length]; omega) (extract _ _ _ h) (by dsimp [p]; omega))
  have outlen : p < (copied pre rest dist i).length := by simp [copied,p]; omega
  have src : p-dist < (copied pre rest dist i).length := by omega
  have one : p+1 < 2^64 := by dsimp [p]; omega
  have body : ExS Gen.prog s copyBody .normal v := by
    unfold copyBody
    refine ExS.ite cond (truthy_boolVal true) (ExS.seq (s1 := u) ?_ ?_)
    · have loadByte := load_byte_at _ _ _ mo _ src
      rw [get_source pre rest dist i pos le] at loadByte
      have write := copyStore (s := s) mo (by omega)
      rw [show pre.length+i = 0+p*1 by dsimp [p]; omega] at write
      exact ExS.store (EvE.index (EvE.var l3) (get s l0 ms) (ptrAddN_ok mo (by omega)))
        (EvE.load (EvE.index (EvE.var l3) (EvE.bin (get s l0 ms)
          (EvE.cast (EvE.var l8) (i32_u64_cast _ ds)) (minus p dist (by dsimp [p]; omega)))
          (ptrAddN_ok mo (by omega))) loadByte) ro write
    · exact ExS.store (field u l0 mu) (EvE.cast (EvE.bin
        (EvE.cast (get u l0 mu) (cast _ (by omega)))
        (EvE.cast (EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide))) (cast 1 (by decide)))
        (bin_u64_add _ _ one)) (cast _ one)) ro (bump mu h one)
  have mw : w.mem ob = some (copied pre rest dist (i+1)) := by
    dsimp only [w,v,u]; rw [Mem.upd_ne _ _ ne,Mem.upd_same]
  obtain ⟨t,run,out,sc,rt,lt,fr⟩ := copy_loop pre rest head tail ob sb dist len pos le ds ls cap sz h ne
    w (i+1) live l0 l3 l7 l8 rfl ro (Mem.upd_same ..) mw
  refine ⟨t,ExS.loop_next body (Or.inl rfl) ?_ run,out,sc,rt,?_,?_⟩
  · exact ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var l9) (cast _ (by omega)))
      (EvE.const _) (bin_u64_add i 1 (by omega))) (cast _ (by omega)))
  · intro j hj
    rw [lt j hj]
    simp [w,v,u,Locals.upd,show j ≠ 9 by omega]
  · intro b bo bs
    rw [fr b bo bs]
    dsimp only [w,v,u]
    rw [Mem.upd_ne _ _ bs,Mem.upd_ne _ _ bo]
termination_by len-i
decreasing_by omega

open NiZlib
private theorem toBytes_size (xs : Block) : (listToByteArray xs).size = xs.length := by
  change xs.toArray.size = _
  simp

theorem ni_inflate_copy_exact (pre rest head tail : Block) (ob sb dist len : Nat)
    (pos : 0 < dist) (le : dist ≤ pre.length) (ds : dist < 2^31)
    (ls : len < 2^31) (cap : len ≤ rest.length)
    (sz : pre.length + rest.length < 2^64) (h : head.length = 24)
    (ne : ob ≠ sb) (s : State)
    (l0 : s.locals 0 = some (.ptr sb 0)) (l3 : s.locals 3 = some (.ptr ob 0))
    (l7 : s.locals 7 = some (.int i32 len)) (l8 : s.locals 8 = some (.int i32 dist))
    (l9 : s.locals 9 = some (.int u64 0)) (ro : s.ro = false)
    (ms : s.mem sb = some (copyScratch head tail pre.length))
    (mo : s.mem ob = some (pre ++ rest)) :
    ∃ t, ExS Gen.prog s Gen.ni_inflate_codes_loop0 .normal t ∧
      t.mem ob = some ((Zip.Native.Inflate.copyLoop (listToByteArray pre)
        ((listToByteArray pre).size-dist) dist 0 len pos
        (by rw [toBytes_size]; omega)).data.toList ++ rest.drop len) ∧
      t.mem sb = some (copyScratch head tail (pre.length+len)) ∧
      t.ro = false ∧ (∀ j, j < 5 → t.locals j = s.locals j) ∧
      ∀ b, b ≠ ob → b ≠ sb → t.mem b = s.mem b := by
  rw [Deflate.Correctness.copyLoop_eq_ofFn _ _ _ pos (by rw [toBytes_size]; exact le)]
  rw [toBytes_size]
  simp [listToByteArray]
  simpa [copied,repeated,source] using
    copy_loop pre rest head tail ob sb dist len pos le ds ls cap sz h ne s 0
      (Nat.zero_le _) l0 l3 l7 l8 l9 ro ms (by simpa [copied,repeated] using mo)


end NANO.C.Proofs.Inflate
