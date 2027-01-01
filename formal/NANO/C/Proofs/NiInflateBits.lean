import NANO.C.Proofs.NiGifDecodeLoops
import NANO.C.Proofs.NiBmpLoop
namespace NANO.C.Proofs.Inflate
open NANO NANO.C
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

/-- Buffer, code value, previous symbol, bit count, input offset and remaining scratch. -/
def scratch (buf value sym count pos : Nat) (tail : Block) : Block :=
  encodeLE 4 buf ++ encodeLE 4 value ++ encodeLE 4 sym ++ encodeLE 4 count ++ encodeLE 8 pos ++ tail

@[simp] theorem scratch_len (b v y c p : Nat) (r : Block) :
    (scratch b v y c p r).length = 24 + r.length := by simp [scratch,encodeLE_length]; omega

structure Bits where
  buf : Nat
  count : Nat
  pos : Nat
  deriving Repr

/-- Read least-significant bits first. The position advances only on a refill. -/
def readBits (d : Block) (need : Nat) (x : Bits) : Option (Nat × Bits) :=
  if x.count < need then
    if x.pos < d.length then
      readBits d need ⟨x.buf ||| (byteAt d x.pos <<< x.count),x.count+8,x.pos+1⟩
    else none
  else some (x.buf % 2^need, ⟨x.buf / 2^need,x.count-need,x.pos⟩)
termination_by d.length - x.pos
decreasing_by omega

theorem addr {s : State} {b : Nat} {r : Block} (l : s.locals 0 = some (.ptr b 0))
    (m : s.mem b = some r) (k : Nat) (h : k ≤ r.length) :
    EvE Gen.prog s (.field (.var 0) k) (.ptr b k) := by
  simpa using (EvE.field (p := Gen.prog) (s := s) (off := k) (EvE.var l) (ptrAddN_ok m (by omega)))

theorem ld32 {m : Mem} {b : Nat} {r : Block}
    (hm : m b = some r) (o v : Nat) (fit : o+4 ≤ r.length)
    (sl : (r.drop o).take 4 = encodeLE 4 v) (hv : v < 2^32) :
    load m (.int u32) (.ptr b o) = .ok (.int u32 v) := by
  have bytes : IntTy.bytes u32 = 4 := rfl
  simp only [load, readBytes,hm,bytes,Ty.size]
  rw [ite_eq_left fit, sl]
  simp [decodeLE_encodeLE,Nat.mod_eq_of_lt hv,u32]

theorem st32 {m : Mem} {b : Nat} {r : Block}
    (hm : m b = some r) (o v : Nat) (fit : o+4 ≤ r.length) :
    store m (.int u32) (.ptr b o) (.int u32 v) =
      .ok (m.upd b (r.take o ++ encodeLE 4 v ++ r.drop (o+4))) := by
  have bytes : IntTy.bytes u32 = 4 := rfl
  have sz := encodeLE_length 4 v
  simp only [store,writeBytes,hm,bytes,sz]
  rw [ite_eq_left fit]
  simp

theorem cast64 (n : Nat) (h : n < 2^64) :
    evalCast u64 (.int u64 n) = .ok (.int u64 n) := by
  simp [evalCast,IntTy.modulus,u64,Nat.mod_eq_of_lt h]

private theorem sub (a b : Nat) (le : b ≤ a) :
    evalBin .sub (some u32) (.int u32 a) (.int u32 b) = .ok (.int u32 (a-b)) := by
  simp [evalBin,evalBinInt,binInt,intOf,isPtr,u32,le]

private theorem shr (a k : Nat) (hk : k < 32) :
    evalBin .shr (some u32) (.int u32 a) (.int u32 k) =
      .ok (.int u32 (a / 2 ^ k)) := by
  have hki : (k : Int) < 32 := by omega
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, IntTy.toInt,u32,C.guard,hki]

theorem shl (a k : Nat) (hk : k < 32) (fit : a * 2^k < 2^32) :
    evalBin .shl (some u32) (.int u32 a) (.int u32 k) = .ok (.int u32 (a * 2^k)) := by
  have eq := gif_bin_u32_shl a k hk
  rw [Nat.mod_eq_of_lt fit] at eq
  exact eq

private theorem mask (a k : Nat) (_hk : k ≤ 24) :
    evalBin .band (some u32) (.int u32 a) (.int u32 (1 * 2^k - 1)) =
      .ok (.int u32 (a % 2^k)) := by
  rw [Nat.one_mul, ← Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem sliceByte {s : State} {db i : Nat} {pre d post : Block} {e : Expr}
    (m : s.mem db = some (pre ++ d ++ post)) (l : s.locals 1 = some (.ptr db pre.length))
    (v : EvE Gen.prog s e (.int u64 i)) (ok : i < d.length) :
    EvE Gen.prog s (.load (.int u8) (.index (.var 1) e 1)) (.int u8 (byteAt d i)) := by
  have fit : pre.length+i < (pre ++ d ++ post).length := by simp; omega
  have rd := load_byte_at _ _ _ m _ fit
  have eq : byteAt (pre ++ d ++ post) (pre.length+i) = byteAt d i := by
    simp [byteAt,List.getD,List.getElem?_append_left ok,List.getElem?_append_right]
  rw [eq,Nat.zero_add,Nat.mul_one] at rd
  refine EvE.load (EvE.index (EvE.var l) v (ptrAddN_ok m (by omega))) ?_
  simpa only [Nat.mul_one] using rd

structure Inv (pre post : Block) (s : State) (d : Block) (db sb need initial value sym : Nat) (r : Block) (x : Bits) : Prop where
  l0 : s.locals 0 = some (.ptr sb 0)
  l1 : s.locals 1 = some (.ptr db pre.length)
  l2 : s.locals 2 = some (.int u64 d.length)
  l3 : s.locals 3 = some (.int u32 need)
  l4 : s.locals 4 = some (.ptr sb 4)
  l5 : s.locals 5 = some (.int u32 x.buf)
  input : s.mem db = some (pre ++ d ++ post)
  block : s.mem sb = some (scratch initial value sym x.count x.pos r)
  ro : s.ro = false
  pos : x.pos ≤ d.length
  count : x.count < 32
  buf : x.buf < 2^32

private def loopBody : Stmt := match Gen.ni_inflate_bits_loop0 with | .loop a _ => a | _ => .skip

private theorem refill (pre post : Block) (s : State) (d : Block) (db sb need initial value sym : Nat) (r : Block)
    (x : Bits) (inv : Inv pre post s d db sb need initial value sym r x)
    (hne : db ≠ sb) (sz : d.length < 2^64) (small : need ≤ 24) :
    (readBits d need x = none ∧
      ∃ t, ExS Gen.prog s Gen.ni_inflate_bits_loop0 (.ret (some (.int i32 0))) t) ∨
    ∃ t y, ExS Gen.prog s Gen.ni_inflate_bits_loop0 .normal t ∧
      Inv pre post t d db sb need initial value sym r y ∧ need ≤ y.count ∧
      t.mem = s.mem.upd sb (scratch initial value sym y.count y.pos r) ∧
      readBits d need x = some (y.buf % 2^need,⟨y.buf / 2^need,y.count-need,y.pos⟩) := by
  have m := inv.block
  have hc := inv.count
  have hp := inv.pos
  have count : EvE Gen.prog s (.load (.int u32) (.field (.var 0) 12)) (.int u32 x.count) :=
    EvE.load (addr inv.l0 m _ (by simp; omega)) (ld32 m _ _ (by simp; omega) rfl (by omega))
  have test := EvE.bin count (EvE.var inv.l3) (bin_u32_lt x.count need)
  rw [readBits]
  split
  case isFalse done =>
    rw [decide_eq_false done] at test
    refine Or.inr ⟨s,x,ExS.loop_brk (ExS.ite test (truthy_boolVal false) ExS.brk),inv,
      by omega,?_,rfl⟩
    funext j
    by_cases hj : j = sb
    · subst j; simp [m]
    · rw [Mem.upd_ne _ _ hj]
  next more =>
    rw [decide_eq_true more] at test
    have pos : EvE Gen.prog s (.load (.int u64) (.field (.var 0) 16)) (.int u64 x.pos) :=
      EvE.load (addr inv.l0 m _ (by simp; omega)) (gif_load_u64 _ _ 16 x.pos _ m (by simp) rfl (by omega))
    split
    case isFalse short =>
      refine Or.inl ⟨rfl,s,ExS.loop_ret (ExS.ite test (truthy_boolVal true)
        (ExS.seq_ret (ExS.ite (EvE.bin pos (EvE.var inv.l2) (bin_u64_ge_true _ _ (by omega)))
          (truthy_boolVal true) (ExS.ret (EvE.const _)))))⟩
    next live =>
      let a := byteAt d x.pos
      have ha : a < 256 := byteAt_lt ..
      have hmul : a * 2^x.count < 2^32 := by
        have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show x.count ≤ 23 by omega)
        have := Nat.mul_le_mul (Nat.le_of_lt ha) p
        omega
      let y : Bits := ⟨x.buf ||| (a <<< x.count),x.count+8,x.pos+1⟩
      have by32 : y.buf < 2^32 := Nat.or_lt_two_pow inv.buf (by rwa [Nat.shiftLeft_eq])
      let u := {s with locals := s.locals.upd 6 (.int u8 a)}
      let v := {u with mem := s.mem.upd sb (scratch initial value sym x.count y.pos r)}
      let w := {v with locals := v.locals.upd 5 (.int u32 y.buf)}
      let z := {w with mem := v.mem.upd sb (scratch initial value sym y.count y.pos r)}
      have vm : v.mem sb = some (scratch initial value sym x.count y.pos r) := Mem.upd_same ..
      have vi : Inv pre post z d db sb need initial value sym r y := by
        refine ⟨inv.l0,inv.l1,inv.l2,inv.l3,inv.l4,rfl,?_,Mem.upd_same ..,inv.ro,live,by dsimp [y]; omega,by32⟩
        dsimp only [z,v]
        rw [Mem.upd_ne _ _ hne,Mem.upd_ne _ _ hne]
        exact inv.input
      have read : EvE Gen.prog s (.load (.int u8) (.index (.var 1)
          (.load (.int u64) (.field (.var 0) 16)) 1)) (.int u8 a) :=
        sliceByte inv.input inv.l1 pos live
      have p1 : EvE Gen.prog u (.load (.int u64) (.field (.var 0) 16)) (.int u64 x.pos) :=
        EvE.load (addr (s := u) inv.l0 m _ (by simp; omega))
          (gif_load_u64 _ _ 16 x.pos _ m (by simp) rfl (by omega))
      have c1 : EvE Gen.prog v (.load (.int u32) (.field (.var 0) 12)) (.int u32 x.count) :=
        EvE.load (addr (s := v) inv.l0 vm _ (by simp; omega)) (ld32 vm _ _ (by simp; omega) rfl (by omega))
      have c2 : EvE Gen.prog w (.load (.int u32) (.field (.var 0) 12)) (.int u32 x.count) :=
        EvE.load (addr (s := w) inv.l0 vm _ (by simp; omega)) (ld32 vm _ _ (by simp; omega) rfl (by omega))
      have body : ExS Gen.prog s loopBody .normal z := by
        unfold loopBody
        refine ExS.ite test (truthy_boolVal true) ?_
        refine ExS.seq (ExS.ite (EvE.bin pos (EvE.var inv.l2) (bin_u64_ge_false _ _ live))
          (truthy_boolVal false) ExS.skip) (ExS.seq (ExS.set read) ?_)
        refine ExS.seq (s1 := v) (ExS.store (addr (s := u) inv.l0 m _ (by simp; omega))
          (EvE.cast (EvE.bin (EvE.cast p1 (cast64 _ (by omega)))
            (EvE.cast (EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide))) (cast64 1 (by decide)))
            (bin_u64_add _ _ (by omega))) (cast64 _ (by omega))) inv.ro
          (gif_store_u64 _ _ _ m 16 (x.pos+1) (by simp) (by omega))) ?_
        have or32 : x.buf ||| (a * 2^x.count) < 2^32 := Nat.or_lt_two_pow inv.buf hmul
        refine ExS.seq (s1 := w) (ExS.set (EvE.cast (EvE.bin
          (EvE.cast (EvE.var inv.l5) (u32_u32_cast _ inv.buf))
          (EvE.cast (EvE.bin (EvE.cast (EvE.var rfl) (gif_cast_u8_u32 a ha)) c1
            (shl _ _ hc hmul)) (u32_u32_cast _ hmul))
          (gif_bin_u32_or _ _ or32)) (by simpa only [y,Nat.shiftLeft_eq] using u32_u32_cast _ or32))) ?_
        exact ExS.store (addr (s := w) inv.l0 vm _ (by simp; omega))
          (EvE.cast (EvE.bin (EvE.cast c2 (u32_u32_cast _ (by omega)))
            (EvE.cast (EvE.const _) (u32_u32_cast 8 (by decide)))
            (bin_u32_add _ _ (by omega))) (u32_u32_cast _ (by omega))) inv.ro
          (st32 vm 12 (x.count+8) (by simp; omega))
      rcases refill pre post z d db sb need initial value sym r y vi hne sz small with
        ⟨none,t,run⟩ | ⟨t,q,run,inv',done,mem,eq⟩
      · exact Or.inl ⟨none,t,ExS.loop_next body (Or.inl rfl) ExS.skip run⟩
      · refine Or.inr ⟨t,q,ExS.loop_next body (Or.inl rfl) ExS.skip run,inv',done,?_,eq⟩
        rw [mem]
        dsimp only [z,v]
        rw [mem_upd_same,mem_upd_same]
termination_by d.length-x.pos
decreasing_by omega

/-- Every call site uses the scratch value field as the destination.
A truncated refill may modify the scratch position and bit count. -/
theorem ni_inflate_bits_exs (pre post : Block) (m : Mem) (db sb : Nat) (d : Block)
    (need value sym : Nat) (r : Block) (x : Bits)
    (input : m db = some (pre ++ d ++ post)) (blk : m sb = some (scratch x.buf value sym x.count x.pos r))
    (hne : db ≠ sb) (sz : d.length < 2^64) (small : need ≤ 24)
    (pos : x.pos ≤ d.length) (cnt : x.count < 32) (buf : x.buf < 2^32) :
    ∃ t code, ExS Gen.prog
      ⟨frameLocals [0,1,2,3,4] [.ptr sb 0,.ptr db pre.length,.int u64 d.length,.int u32 need,.ptr sb 4],
        m,false⟩ Gen.ni_inflate_bits.body (.ret (some (.int i32 code))) t ∧
      match readBits d need x with
      | none => code = 0
      | some (v,y) => code = 1 ∧
          t.mem = m.upd sb (scratch y.buf v sym y.count y.pos r) := by
  let s : State := ⟨frameLocals [0,1,2,3,4]
    [.ptr sb 0,.ptr db pre.length,.int u64 d.length,.int u32 need,.ptr sb 4], m,false⟩
  let s1 := {s with locals := s.locals.upd 5 (.int u32 x.buf)}
  have init : ExS Gen.prog s (.set 5 (.load (.int u32) (.field (.var 0) 0))) .normal s1 :=
    ExS.set (EvE.load (addr (s := s) rfl blk _ (by simp)) (ld32 blk _ _ (by simp; omega) rfl buf))
  have inv : Inv pre post s1 d db sb need x.buf value sym r x :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,input,blk,rfl,pos,cnt,buf⟩
  rcases refill pre post s1 d db sb need x.buf value sym r x inv hne sz small with
    ⟨eq,t,ret⟩ | ⟨t,y,run,iv,done,mem,eq⟩
  · rw [eq]
    exact ⟨t,0,ExS.seq init (ExS.seq_ret ret),rfl⟩
  rw [eq]
  let v := y.buf % 2^need
  let b := y.buf / 2^need
  let u := {t with mem := t.mem.upd sb (scratch x.buf v sym y.count y.pos r)}
  let w := {u with mem := u.mem.upd sb (scratch b v sym y.count y.pos r)}
  let z := {w with mem := w.mem.upd sb (scratch b v sym (y.count-need) y.pos r)}
  have um : u.mem sb = some (scratch x.buf v sym y.count y.pos r) := Mem.upd_same ..
  have wm : w.mem sb = some (scratch b v sym y.count y.pos r) := Mem.upd_same ..
  refine ⟨z,1,ExS.seq init (ExS.seq run ?_),rfl,?_⟩
  · have pow : 1 * 2^need < 2^32 := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) small
      omega
    have one : 1 ≤ 1 * 2^need := by have := Nat.two_pow_pos need; omega
    refine ExS.seq (s1 := u) (ExS.store (EvE.var iv.l4)
      (EvE.bin (EvE.var iv.l5) (EvE.bin (EvE.bin (EvE.const _) (EvE.var iv.l3)
        (shl _ _ (by omega) pow)) (EvE.const _) (sub _ _ one)) (mask _ _ small))
      iv.ro (st32 iv.block 4 v (by simp; omega))) ?_
    refine ExS.seq (s1 := w) (ExS.store (addr (s := u) iv.l0 um 0 (by simp))
      (EvE.bin (EvE.var iv.l5) (EvE.var iv.l3) (shr _ _ (by omega)))
      iv.ro (st32 um 0 b (by simp; omega))) ?_
    have hc := iv.count
    have wc : EvE Gen.prog w (.load (.int u32) (.field (.var 0) 12)) (.int u32 y.count) :=
      EvE.load (addr (s := w) iv.l0 wm _ (by simp; omega)) (ld32 wm _ _ (by simp; omega) rfl (by omega))
    exact ExS.seq (ExS.store (addr (s := w) iv.l0 wm 12 (by simp; omega))
      (EvE.cast (EvE.bin (EvE.cast wc (u32_u32_cast _ (by omega)))
        (EvE.cast (EvE.var iv.l3) (u32_u32_cast _ (by omega))) (sub _ _ done))
        (u32_u32_cast _ (by omega))) iv.ro (st32 wm 12 _ (by simp; omega)))
      (ExS.ret (EvE.const _))
  · dsimp only [z,w,u]
    rw [mem,mem_upd_same,mem_upd_same,mem_upd_same]

end NANO.C.Proofs.Inflate
