import NANO.C.Proofs.NiInflateBits

namespace NANO.C.Proofs.Inflate
open NANO NANO.C
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

def storedBlock (v sym i o : Nat) (tail : Block) :=
  scratch 0 v sym 0 i (encodeLE 8 o ++ tail)

@[simp] theorem stored_length (v sym i o : Nat) (tail : Block) :
    (storedBlock v sym i o tail).length = 32 + tail.length := by
  simp [storedBlock,encodeLE_length]; omega

private theorem readPos {s : State} {sb v sym i o : Nat} {tail : Block}
    (l : s.locals 0 = some (.ptr sb 0))
    (m : s.mem sb = some (storedBlock v sym i o tail)) (fit : i < 2^64) :
    EvE Gen.prog s (.load (.int u64) (.field (.var 0) 16)) (.int u64 i) :=
  EvE.load (addr l m _ (by simp; omega))
    (gif_load_u64 _ _ 16 _ _ m (by simp; omega) rfl fit)

private theorem writePos {s : State} {sb v sym i o : Nat} {tail : Block}
    (l : s.locals 0 = some (.ptr sb 0))
    (m : s.mem sb = some (storedBlock v sym i o tail)) (fit : o < 2^64) :
    EvE Gen.prog s (.load (.int u64) (.field (.var 0) 24)) (.int u64 o) :=
  EvE.load (addr l m _ (by simp; omega))
    (gif_load_u64 _ _ 24 _ _ m (by simp) rfl fit)

def storedOut (pre rest d : Block) (off n : Nat) :=
  (pre ++ (d.drop off).take n) ++ rest.drop n

private theorem putByte {m : Mem} {ob : Nat} {pre rest d : Block} {off k : Nat}
    (mo : m ob = some (storedOut pre rest d off k))
    (live : k < rest.length) (src : off+k < d.length) :
    store m (.int u8) (.ptr ob (0+(pre.length+k)*1)) (.int u8 (byteAt d (off+k))) =
      .ok (m.upd ob (storedOut pre rest d off (k+1))) := by
  have fit : k < (d.drop off).length := by simp; omega
  have h : pre.length + k = (pre ++ (d.drop off).take k).length := by
    rw [List.length_append,List.length_take,Nat.min_eq_left (by omega)]
  rw [Nat.mul_one,Nat.zero_add,gif_store_u8 _ _ _ mo _ _ (by unfold storedOut; rw [List.length_append,← h]; simp; omega) (byteAt_lt ..)]
  have enc : encodeLE 1 (byteAt d (off+k)) = [d[off+k]] := by
    simp [byteAt,List.getD,List.getElem?_eq_getElem src,encodeLE]
  rw [enc]
  unfold storedOut
  rw [h,List.take_left,← List.drop_drop,List.drop_left,List.drop_drop,List.take_succ_eq_append_getElem fit]
  simp [List.append_assoc]

private def storedBody : Stmt := match Gen.ni_inflate_stored_loop0 with | .loop a _ => a | _ => .skip

theorem stored_loop (before after pre rest d tail : Block) (ob sb db v sym off len : Nat)
    (ls : len < 2^32) (cap : len ≤ rest.length) (fits : off+len ≤ d.length)
    (sz : pre.length + rest.length < 2^64) (ds : d.length < 2^64)
    (ne : ob ≠ sb) (di : db ≠ sb) (do' : db ≠ ob)
    (s : State) (i : Nat) (lim : i ≤ len)
    (l0 : s.locals 0 = some (.ptr sb 0)) (l1 : s.locals 1 = some (.ptr db before.length))
    (l3 : s.locals 3 = some (.ptr ob 0)) (l5 : s.locals 5 = some (.int u32 len))
    (l7 : s.locals 7 = some (.int u64 i)) (ro : s.ro = false)
    (ms : s.mem sb = some (storedBlock v sym (off+i) (pre.length+i) tail))
    (mo : s.mem ob = some (storedOut pre rest d off i)) (md : s.mem db = some (before ++ d ++ after)) :
    ∃ t, ExS Gen.prog s Gen.ni_inflate_stored_loop0 .normal t ∧
      t.mem ob = some (storedOut pre rest d off len) ∧
      t.mem sb = some (storedBlock v sym (off+len) (pre.length+len) tail) ∧
      ∀ b, b ≠ ob → b ≠ sb → t.mem b = s.mem b := by
  have cond : EvE Gen.prog s (.bin .lt (some u64) (.var 7) (.cast u64 (.var 5)))
      (boolVal (decide (i < len))) :=
    EvE.bin (EvE.var l7) (EvE.cast (EvE.var l5) (u32_u64_cast _ ls)) (bin_u64_lt ..)
  by_cases live : i < len
  case neg =>
    rw [decide_eq_false live] at cond
    have : i = len := by omega
    subst i
    exact ⟨s,ExS.loop_brk (ExS.ite cond (truthy_boolVal false) ExS.brk),mo,ms,by intros; rfl⟩
  rw [decide_eq_true live] at cond
  let p := pre.length+i
  let q := off+i
  let u := {s with mem := s.mem.upd ob (storedOut pre rest d off (i+1))}
  let a := {u with mem := u.mem.upd sb (storedBlock v sym q (p+1) tail)}
  let b := {a with mem := a.mem.upd sb (storedBlock v sym (q+1) (p+1) tail)}
  let w := {b with locals := b.locals.upd 7 (.int u64 (i+1))}
  have mu : u.mem sb = some (storedBlock v sym q p tail) := by
    dsimp only [u]; rw [Mem.upd_ne _ _ (Ne.symm ne)]; exact ms
  have ma : a.mem sb = some (storedBlock v sym q (p+1) tail) := Mem.upd_same ..
  have pl : p < (storedOut pre rest d off i).length := by simp [storedOut,p]; omega
  have ql : q < d.length := by dsimp [q]; omega
  have one : p+1 < 2^64 := by dsimp [p]; omega
  have body : ExS Gen.prog s storedBody .normal b := by
    unfold storedBody
    refine ExS.ite cond (truthy_boolVal true) (ExS.seq (s1 := u) ?_ (ExS.seq (s1 := a) ?_ ?_))
    · exact ExS.store (EvE.index (EvE.var l3) (writePos l0 ms (by omega)) (ptrAddN_ok mo (by dsimp [p] at pl; omega)))
        (sliceByte md l1 (readPos l0 ms (by omega)) ql) ro (putByte mo (by omega) ql)
    · exact ExS.store (addr (s := u) l0 mu _ (by simp; omega)) (EvE.cast (EvE.bin
        (EvE.cast (writePos (s := u) l0 mu (by omega)) (cast64 _ (by omega)))
        (EvE.cast (EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide))) (cast64 1 (by decide)))
        (bin_u64_add _ _ one)) (cast64 _ one)) ro (gif_store_u64 _ _ _ mu 24 (p+1) (by simp) one)
    · exact ExS.store (addr (s := a) l0 ma _ (by simp; omega)) (EvE.cast (EvE.bin
        (EvE.cast (readPos (s := a) l0 ma (by omega)) (cast64 _ (by omega)))
        (EvE.cast (EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide))) (cast64 1 (by decide)))
        (bin_u64_add q 1 (by omega))) (cast64 _ (by omega))) ro
        (gif_store_u64 _ _ _ ma 16 (q+1) (by simp; omega) (by omega))
  have mw : w.mem ob = some (storedOut pre rest d off (i+1)) := by
    dsimp only [w,b,a,u]; rw [mem_upd_same,Mem.upd_ne _ _ ne,Mem.upd_same]
  have dw : w.mem db = some (before ++ d ++ after) := by
    dsimp only [w,b,a,u]; rw [mem_upd_same,Mem.upd_ne _ _ di,Mem.upd_ne _ _ do',md]
  obtain ⟨t,run,out,sc,fr⟩ := stored_loop before after pre rest d tail ob sb db v sym off len ls cap fits sz ds
    ne di do' w (i+1) live l0 l1 l3 l5 rfl ro (Mem.upd_same ..) mw dw
  refine ⟨t,ExS.loop_next body (Or.inl rfl) ?_ run,out,sc,?_⟩
  · exact ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var l7) (cast64 _ (by omega)))
      (EvE.const _) (bin_u64_add i 1 (by omega))) (cast64 _ (by omega)))
  · intro j bo bs
    rw [fr j bo bs]
    dsimp only [w,b,a,u]
    rw [mem_upd_same,Mem.upd_ne _ _ bs,Mem.upd_ne _ _ bo]
termination_by len-i
decreasing_by omega

private theorem pair {s : State} {before d after : Block} {db i : Nat} {a b : Expr}
    (m : s.mem db = some (before ++ d ++ after)) (l : s.locals 1 = some (.ptr db before.length))
    (fit : i+2 ≤ d.length)
    (lo : EvE Gen.prog s a (.int u64 i)) (hi : EvE Gen.prog s b (.int u64 (i+1))) :
    EvE Gen.prog s (.bin .bor (some u32)
      (.cast u32 (.load (.int u8) (.index (.var 1) a 1)))
      (.bin .shl (some u32) (.cast u32 (.load (.int u8) (.index (.var 1) b 1)))
        (.const (.int u32 8)))) (.int u32 (rd16le d i)) := by
  have x := byteAt_lt d i
  have y := byteAt_lt d (i+1)
  have top : byteAt d (i+1) * 2^8 < 2^32 := by omega
  have bor : evalBin .bor (some u32) (.int u32 (byteAt d i)) (.int u32 (byteAt d (i+1)*2^8)) =
      .ok (.int u32 (rd16le d i)) := by
    unfold rd16le
    rw [← or_mul_two_pow (k := 8) x]
    rfl
  exact EvE.bin (EvE.cast (sliceByte m l lo (by omega)) (gif_cast_u8_u32 _ x))
    (EvE.bin (EvE.cast (sliceByte m l hi (by omega)) (gif_cast_u8_u32 _ y))
      (EvE.const _) (shl _ _ (by decide) top)) bor

def storedOK (d : Block) (off cap : Nat) : Prop :=
  off+4 ≤ d.length ∧ rd16le d off ^^^ 65535 = rd16le d (off+2) ∧
  off+4+rd16le d off ≤ d.length ∧ rd16le d off ≤ cap

theorem ni_inflate_stored_exs (before after pre rest d tail : Block) (ob sb db v sym off buf count : Nat)
    (m : Mem) (ms : m sb = some (scratch buf v sym count off (encodeLE 8 pre.length ++ tail)))
    (mo : m ob = some (pre ++ rest)) (md : m db = some (before ++ d ++ after))
    (ne : ob ≠ sb) (di : db ≠ sb) (do' : db ≠ ob)
    (input : off ≤ d.length) (ds : d.length+65540 < 2^64)
    (sz : pre.length+rest.length+65536 < 2^64) :
    ∃ t code, ExS Gen.prog
      ⟨frameLocals [0,1,2,3,4] [.ptr sb 0,.ptr db before.length,.int u64 d.length,.ptr ob 0,
        .int u64 (pre.length+rest.length)],m,false⟩
      Gen.ni_inflate_stored.body (.ret (some (.int i32 code))) t ∧
      ((code = 0 ∧ ¬ storedOK d off rest.length) ∨
       (code = 1 ∧ storedOK d off rest.length ∧
        t.mem ob = some (storedOut pre rest d (off+4) (rd16le d off)) ∧
        t.mem sb = some (storedBlock v sym (off+4+rd16le d off) (pre.length+rd16le d off) tail) ∧
        ∀ j, j ≠ ob → j ≠ sb → t.mem j = m j)) := by
  let s : State := ⟨frameLocals [0,1,2,3,4] [.ptr sb 0,.ptr db before.length,.int u64 d.length,.ptr ob 0,
      .int u64 (pre.length+rest.length)],m,false⟩
  let u := {s with mem := m.upd sb (scratch 0 v sym count off (encodeLE 8 pre.length ++ tail))}
  let a := {u with mem := u.mem.upd sb (storedBlock v sym off pre.length tail)}
  have mu : u.mem sb = some (scratch 0 v sym count off (encodeLE 8 pre.length ++ tail)) := Mem.upd_same ..
  have ma : a.mem sb = some (storedBlock v sym off pre.length tail) := Mem.upd_same ..
  have da : a.mem db = some (before ++ d ++ after) := by
    dsimp only [a,u]; rw [mem_upd_same,Mem.upd_ne _ _ di,md]
  have reset0 : ExS Gen.prog s (.store (.int u32) (.field (.var 0) 0) (.const (.int u32 0))) .normal u :=
    ExS.store (addr (s := s) rfl ms _ (by simp)) (EvE.const _) rfl (st32 ms 0 0 (by simp; omega))
  have reset1 : ExS Gen.prog u (.store (.int u32) (.field (.var 0) 12) (.const (.int u32 0))) .normal a :=
    ExS.store (addr (s := u) rfl mu _ (by simp; omega)) (EvE.const _) rfl (st32 mu 12 0 (by simp; omega))
  have atOff (t : State) (l : t.locals 0 = some (.ptr sb 0))
      (mem : t.mem sb = some (storedBlock v sym off pre.length tail))
      (k : Nat) (hk : k ≤ 4) :
      EvE Gen.prog t (.bin .add (some u64) (.load (.int u64) (.field (.var 0) 16))
        (.cast u64 (.const (.int u32 k)))) (.int u64 (off+k)) :=
    EvE.bin (readPos l mem (by omega)) (EvE.cast (EvE.const _) (u32_u64_cast _ (by omega)))
      (bin_u64_add _ _ (by omega))
  have guard0 : EvE Gen.prog a (.bin .gt (some u64)
      (.bin .add (some u64) (.load (.int u64) (.field (.var 0) 16))
        (.cast u64 (.const (.int u32 4)))) (.var 2)) (boolVal (decide (off+4 > d.length))) :=
    EvE.bin (atOff a rfl ma 4 (by decide)) (EvE.var rfl) (bin_u64_gt ..)
  by_cases hdr : off+4 > d.length
  · rw [decide_eq_true hdr] at guard0
    exact ⟨a,0,ExS.seq reset0 (ExS.seq reset1 (ExS.seq_ret (ExS.ite guard0
      (truthy_boolVal true) (ExS.ret (EvE.const _))))),Or.inl ⟨rfl,fun h => by have := h.1; omega⟩⟩
  rw [decide_eq_false hdr] at guard0
  let n := rd16le d off
  let nl := rd16le d (off+2)
  have hn : n < 65536 := rd16le_lt ..
  let b := {a with locals := a.locals.upd 5 (.int u32 n)}
  let c := {b with locals := b.locals.upd 6 (.int u32 nl)}
  let e := {c with mem := c.mem.upd sb (storedBlock v sym (off+4) pre.length tail)}
  have me : e.mem sb = some (storedBlock v sym (off+4) pre.length tail) := Mem.upd_same ..
  have left := pair (s := a) (i := off) da rfl (by omega)
    (readPos (s := a) rfl ma (by omega)) (atOff a rfl ma 1 (by decide))
  have right := pair (s := b) (i := off+2) da rfl (by omega)
    (atOff b rfl ma 2 (by decide)) (atOff b rfl ma 3 (by decide))
  have bump4 : ExS Gen.prog c (.store (.int u64) (.field (.var 0) 16)
      (.cast u64 (.bin .add (some u64)
        (.cast u64 (.load (.int u64) (.field (.var 0) 16)))
        (.cast u64 (.cast u64 (.const (.int u32 4))))))) .normal e :=
    ExS.store (addr (s := c) rfl ma _ (by simp; omega))
      (EvE.cast (EvE.bin (EvE.cast (readPos (s := c) rfl ma (by omega)) (cast64 _ (by omega)))
        (EvE.cast (EvE.cast (EvE.const _) (u32_u64_cast 4 (by decide))) (cast64 _ (by decide)))
        (bin_u64_add _ _ (by omega))) (cast64 _ (by omega))) rfl
      (gif_store_u64 _ _ _ ma 16 (off+4) (by simp; omega) (by omega))
  have guard1 : EvE Gen.prog e (.bin .ne (some u32)
      (.bin .bxor (some u32) (.var 5) (.const (.int u32 65535))) (.var 6))
      (boolVal (decide (n ^^^ 65535 ≠ nl))) :=
    EvE.bin (EvE.bin (EvE.var (v := .int u32 n) rfl) (EvE.const _) (v := .int u32 (n ^^^ 65535)) rfl)
      (EvE.var rfl) (bin_u32_ne ..)
  have guard2 : EvE Gen.prog e (.bin .gt (some u64) (.bin .add (some u64)
      (.load (.int u64) (.field (.var 0) 16)) (.cast u64 (.var 5))) (.var 2))
      (boolVal (decide (off+4+n > d.length))) :=
    EvE.bin (EvE.bin (readPos (s := e) rfl me (by omega))
      (EvE.cast (EvE.var rfl) (u32_u64_cast n (by omega))) (bin_u64_add _ _ (by omega)))
      (EvE.var rfl) (bin_u64_gt ..)
  have guard3 : EvE Gen.prog e (.bin .gt (some u64) (.bin .add (some u64)
      (.load (.int u64) (.field (.var 0) 24)) (.cast u64 (.var 5))) (.var 4))
      (boolVal (decide (pre.length+n > pre.length+rest.length))) :=
    EvE.bin (EvE.bin (writePos (s := e) rfl me (by omega))
      (EvE.cast (EvE.var rfl) (u32_u64_cast n (by omega))) (bin_u64_add _ _ (by omega)))
      (EvE.var rfl) (bin_u64_gt ..)
  by_cases bad : n ^^^ 65535 ≠ nl
  · rw [decide_eq_true bad] at guard1
    refine ⟨e,0,?_,Or.inl ⟨rfl,fun h => bad h.2.1⟩⟩
    exact ExS.seq reset0 (ExS.seq reset1 (ExS.seq (ExS.ite guard0 (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.set left) (ExS.seq (ExS.set right) (ExS.seq bump4
        (ExS.seq_ret (ExS.ite guard1 (truthy_boolVal true) (ExS.ret (EvE.const _)))))))))
  rw [decide_eq_false bad] at guard1
  by_cases short : off+4+n > d.length
  · rw [decide_eq_true short] at guard2
    refine ⟨e,0,?_,Or.inl ⟨rfl,fun h => Nat.not_lt_of_ge h.2.2.1 short⟩⟩
    exact ExS.seq reset0 (ExS.seq reset1 (ExS.seq (ExS.ite guard0 (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.set left) (ExS.seq (ExS.set right) (ExS.seq bump4
        (ExS.seq (ExS.ite guard1 (truthy_boolVal false) ExS.skip)
          (ExS.seq_ret (ExS.ite guard2 (truthy_boolVal true) (ExS.ret (EvE.const _))))))))))
  rw [decide_eq_false short] at guard2
  by_cases space : pre.length+n > pre.length+rest.length
  · rw [decide_eq_true space] at guard3
    refine ⟨e,0,?_,Or.inl ⟨rfl,fun h => by have : n ≤ rest.length := h.2.2.2; omega⟩⟩
    exact ExS.seq reset0 (ExS.seq reset1 (ExS.seq (ExS.ite guard0 (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.set left) (ExS.seq (ExS.set right) (ExS.seq bump4
        (ExS.seq (ExS.ite guard1 (truthy_boolVal false) ExS.skip)
          (ExS.seq (ExS.ite guard2 (truthy_boolVal false) ExS.skip)
            (ExS.seq_ret (ExS.ite guard3 (truthy_boolVal true) (ExS.ret (EvE.const _)))))))))))
  rw [decide_eq_false space] at guard3
  let f := {e with locals := e.locals.upd 7 (.int u64 0)}
  have frame : ∀ j, j ≠ sb → f.mem j = m j := by
    intro j hj
    dsimp only [f,e,c,b,a,u]
    rw [mem_upd_same,mem_upd_same,Mem.upd_ne _ _ hj]
  obtain ⟨t,run,out,sc,fr⟩ := stored_loop before after pre rest d tail ob sb db v sym (off+4) n
    (by omega) (by omega) (by omega) (by omega) (by omega) ne di do' f 0 (by omega)
    rfl rfl rfl rfl rfl rfl me (by rw [frame ob ne]; simpa [storedOut] using mo)
    (by rw [frame db di,md])
  have ok : storedOK d off rest.length :=
    ⟨by omega,Classical.not_not.mp bad,Nat.le_of_not_gt short,show n ≤ rest.length by omega⟩
  refine ⟨t,1,?_,Or.inr ⟨rfl,ok,out,sc,fun j jo js => (fr j jo js).trans (frame j js)⟩⟩
  exact ExS.seq reset0 (ExS.seq reset1 (ExS.seq (ExS.ite guard0 (truthy_boolVal false) ExS.skip)
    (ExS.seq (ExS.set left) (ExS.seq (ExS.set right) (ExS.seq bump4
      (ExS.seq (ExS.ite guard1 (truthy_boolVal false) ExS.skip)
        (ExS.seq (ExS.ite guard2 (truthy_boolVal false) ExS.skip)
          (ExS.seq (ExS.ite guard3 (truthy_boolVal false) ExS.skip)
            (ExS.seq (ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))) run)
              (ExS.ret (EvE.const _)))))))))))

end NANO.C.Proofs.Inflate
