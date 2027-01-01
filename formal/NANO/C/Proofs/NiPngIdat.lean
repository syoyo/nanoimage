import NANO.PngIdat
import NANO.C.Proofs.NiPngHeaderChunk

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace NANO.C.Proofs.Idat
open NANO.C NANO.PngIdat

def record (b : Nat) (x : Span) : List UInt8 :=
  encodeLE 8 x.1 ++ encodeLE 8 x.2

def table (b : Nat) (xs : List Span) := xs.flatMap (record b)

theorem table_length (b : Nat) (xs : List Span) : (table b xs).length = xs.length*16 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (record b x ++ table b xs).length = _
    rw [List.length_append,ih,List.length_cons]
    simp only [record,List.length_append,encodeLE_length]
    omega

/-- Write one field at the boundary between a completed prefix and arbitrary scratch. -/
theorem fieldWrite (m : Mem) (o : Nat) (dst pre bs : List UInt8)
    (h : pre.length + bs.length ≤ dst.length) :
    writeBytes (m.upd o (pre ++ dst.drop pre.length)) o pre.length bs =
      .ok (m.upd o ((pre ++ bs) ++ dst.drop (pre ++ bs).length)) := by
  unfold writeBytes
  rw [Mem.upd_same]
  simp only [List.length_append,List.length_drop]
  rw [ite_eq_left (by omega),List.take_left, ← List.drop_drop, List.drop_left,List.drop_drop,Mem.upd_upd]

def entry : Expr := .index (.var 8) (.var 4) 16
def source : Expr := .bin .add (some u64) (.var 3) (.cast u64 (.const (.int u32 8)))
def put : Stmt := .store (.int u64) (.field entry 0) source
def putLen : Stmt := .store (.int u64) (.field entry 8) (.cast u64 (.var 5))

theorem entryEval (s : State) (o n : Nat) (buf : List UInt8) (hm : s.mem o = some buf)
    (hn : n*16+16 ≤ buf.length) (h4 : s.locals 4 = some (.int u64 n))
    (h8 : s.locals 8 = some (.ptr o 0)) :
    EvE Gen.prog s entry (.ptr o (n*16)) := by
  refine EvE.index (EvE.var h8) (EvE.var h4) ?_
  simp [ptrAddN,hm,show n*16 ≤ buf.length by omega]

def fill (m : Mem) (o b : Nat) (dst : List UInt8) (xs : List Span) :=
  m.upd o (table b xs ++ dst.drop (xs.length*16))

theorem stores (s : State) (m : Mem) (b o off len : Nat) (d dst : List UInt8)
    (xs : List Span) (hm : s.mem = fill m o b dst xs) (hd : s.mem b = some d)
    (hr : s.ro = false) (h0 : s.locals 0 = some (.ptr b 0))
    (h3 : s.locals 3 = some (.int u64 off)) (h4 : s.locals 4 = some (.int u64 xs.length))
    (h5 : s.locals 5 = some (.int u32 len)) (h8 : s.locals 8 = some (.ptr o 0))
    (ho : off+8 ≤ d.length) (hs : d.length < 2^64) (hl : len < 2^32)
    (hc : xs.length*16+16 ≤ dst.length) :
    ∃ t, ExS Gen.prog s put .normal t ∧
      ExS Gen.prog t putLen .normal {s with mem := fill m o b dst (xs ++ [(off+8,len)])} := by
  let pre := table b xs
  let ptr := encodeLE 8 (off+8)
  let mid := pre ++ ptr
  have pl : pre.length = xs.length*16 := table_length _ _
  have ml : mid.length = xs.length*16+8 := by rw [List.length_append,pl,encodeLE_length]
  have mo : s.mem o = some (pre ++ dst.drop pre.length) := by
    rw [hm,fill,Mem.upd_same,pl]
  have space : xs.length*16+16 ≤ (pre ++ dst.drop pre.length).length := by
    rw [List.length_append,List.length_drop]; omega
  have base := entryEval s o _ _ mo space h4 h8
  have addr : EvE Gen.prog s (.field entry 0) (.ptr o (xs.length*16)) := by
    refine EvE.field base ?_
    simp [ptrAddN,mo]; omega
  have src : EvE Gen.prog s source (.int u64 (off+8)) :=
    EvE.bin (EvE.var h3) (EvE.cast (EvE.const _) (u32_u64_cast 8 (by decide)))
      (bin_u64_add _ _ (by omega))
  let t := {s with mem := m.upd o (mid ++ dst.drop mid.length)}
  have wr : ExS Gen.prog s put .normal t := by
    refine ExS.store addr src hr ?_
    change writeBytes s.mem o (xs.length*16) (encodeLE 8 (off+8)) = .ok _
    rw [hm]
    simpa only [store,fill,pl,pre,table_length] using fieldWrite m o dst pre ptr
      (by rw [pl,encodeLE_length]; omega)
  have mt : t.mem o = some (mid ++ dst.drop mid.length) := Mem.upd_same _ _ _
  have space' : xs.length*16+16 ≤ (mid ++ dst.drop mid.length).length := by
    rw [List.length_append,List.length_drop]; omega
  have addr' : EvE Gen.prog t (.field entry 8) (.ptr o (xs.length*16+8)) := by
    refine EvE.field (entryEval t o _ _ mt space' h4 h8) ?_
    simp [ptrAddN,mt]; omega
  refine ⟨t,wr,ExS.store addr' (EvE.cast (EvE.var (i := 5) h5) (u32_u64_cast _ hl)) hr ?_⟩
  have eq : table b (xs ++ [(off+8,len)]) = mid ++ encodeLE 8 len := by
    simp [table,record,mid,pre,ptr]
  change writeBytes t.mem o (xs.length*16+8) (encodeLE 8 len) = .ok (fill _ _ _ _ _)
  unfold fill
  rw [← table_length b (xs ++ [(off+8,len)]),eq,← ml]
  exact fieldWrite m o dst mid _ (by rw [ml,encodeLE_length]; omega)

def lit (n : Nat) : Expr := .cast u64 (.const (.int u32 n))
def retCode (n : Nat) : Stmt := .ret (some (.const (.int i32 n)))
def more : Expr := .land (.bin .le (some u64) (.var 3) (.var 1))
  (.bin .ge (some u64) (.bin .sub (some u64) (.var 1) (.var 3)) (lit 12))
def trunc : Expr := .bin .gt (some u64) (.var 6) (.bin .sub (some u64) (.var 1) (.var 3))
def inc : Stmt := .set 4 (.cast u64 (.bin .add (some u64) (.cast u64 (.var 4))
  (.cast u64 (lit 1))))
def handle (write : Bool) : Stmt :=
  if write then .seq (.ite (.bin .ge (some u64) (.var 4) (.var 7)) (retCode 15) .skip)
    (.seq put (.seq putLen inc)) else inc
def dispatch (write : Bool) : Stmt := .ite (pngKindTest 73 68 65 84) (handle write)
  (.ite (pngKindTest 73 69 78 68) .brk .skip)
def advance : Stmt := .set 3 (.cast u64 (.bin .add (some u64)
  (.cast u64 (.var 3)) (.cast u64 (.var 6))))
def body (write : Bool) : Stmt :=
  .ite more
    (.seq (.set 5 (.call 4 [.index (.var 0) (.var 3) 1]))
      (.seq (.set 6 (.bin .add (some u64)
        (.bin .add (some u64) (lit 8) (.cast u64 (.var 5))) (lit 4)))
        (.seq (.ite trunc (retCode 2) .skip) (.seq (dispatch write) advance)))) .brk


theorem testMore {s : State} {off size : Nat} (h1 : s.locals 1 = some (.int u64 size))
    (h3 : s.locals 3 = some (.int u64 off)) :
    EvE Gen.prog s more (boolVal (decide (off+12 ≤ size))) := by
  have a := EvE.bin (p := Gen.prog) (s := s) (EvE.var h3) (EvE.var h1) (bin_u64_le _ _)
  by_cases h : off ≤ size
  · rw [decide_eq_true h] at a
    have b := EvE.bin (p := Gen.prog) (s := s)
      (EvE.bin (EvE.var h1) (EvE.var h3) (bin_u64_sub _ _ h))
      (EvE.cast (EvE.const _) (u32_u64_cast 12 (by decide))) (bin_u64_ge _ _)
    rw [show decide (size-off ≥ 12) = decide (off+12 ≤ size) by apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, decide_eq_true_eq]; omega] at b
    exact EvE.land_true a (truthy_boolVal true) b (truthy_boolVal _)
  · rw [decide_eq_false h] at a
    rw [decide_eq_false (show ¬off+12 ≤ size by omega)]
    exact EvE.land_false a (truthy_boolVal false)

theorem cast64 (n : Nat) (h : n < 2^64) :
    evalCast u64 (.int u64 n) = .ok (.int u64 n) := by
  simp [evalCast,IntTy.modulus,u64]; omega

theorem increment {s : State} {n : Nat} (h4 : s.locals 4 = some (.int u64 n))
    (hn : n+1 < 2^64) :
    ExS Gen.prog s inc .normal {s with locals := s.locals.upd 4 (.int u64 (n+1))} :=
  ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var h4) (cast64 _ (by omega)))
    (EvE.cast (EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide))) (cast64 _ (by decide)))
    (bin_u64_add _ _ hn)) (cast64 _ hn))

theorem kind {s : State} {b off : Nat} {d : List UInt8} (hd : s.mem b = some d)
    (ho : off+8 ≤ d.length) (hs : d.length < 2^64)
    (h0 : s.locals 0 = some (.ptr b 0)) (h3 : s.locals 3 = some (.int u64 off))
    (a c e f : UInt8) :
    EvE Gen.prog s (pngKindTest a.toNat c.toNat e.toNat f.toNat)
      (boolVal (decide ((d.drop (off+4)).take 4 = [a,c,e,f]))) := by
  have hk := take4_eq_lit d (off+4) a c e f ho
  have eq : decide ((d.drop (off+4)).take 4 = [a,c,e,f]) =
      decide (byteAt d (off+4) = a.toNat ∧ byteAt d (off+5) = c.toNat ∧
        byteAt d (off+6) = e.toNat ∧ byteAt d (off+7) = f.toNat) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact hk
  rw [eq]
  exact png_kind_evE hd ho hs h0 h3 _ _ _ _ a.toNat_lt c.toNat_lt e.toNat_lt f.toNat_lt

/-- The passes share cursor and counter locals. Only the second pass
    needs an array of 16-byte records. -/
structure Input where
  m : Mem
  b : Nat
  o : Nat
  p : Nat
  d : List UInt8
  dst : List UInt8
  blk : List UInt8
  write : Bool
  cap : Nat
  data : m b = some d
  word : m p = some blk
  wordLen : blk.length = 8
  size : d.length < 2^64
  buf : write = true → m o = some dst
  space : write = true → cap * 16 ≤ dst.length
  sep : write = true → b ≠ o
  sep' : write = true → p ≠ o
  cap64 : cap < 2^64

def mem (q : Input) (xs : List Span) :=
  if q.write then fill q.m q.o q.b q.dst xs else q.m

structure Inv (q : Input) (s : State) (off : Nat) (xs : List Span) : Prop where
  m : s.mem = mem q xs
  ro : s.ro = false
  l0 : s.locals 0 = some (.ptr q.b 0)
  l1 : s.locals 1 = some (.int u64 q.d.length)
  l2 : s.locals 2 = some (.ptr q.p 0)
  l3 : s.locals 3 = some (.int u64 off)
  l4 : s.locals 4 = some (.int u64 xs.length)
  l7 : q.write = true → s.locals 7 = some (.int u64 q.cap)
  l8 : q.write = true → s.locals 8 = some (.ptr q.o 0)
  bound : xs.length ≤ off
  off64 : off < 2^64

theorem data {q : Input} {s : State} {off xs} (h : Inv q s off xs) :
    s.mem q.b = some q.d := by
  rw [h.m,mem]
  split
  · rename_i w; rw [fill,Mem.upd_ne _ _ (q.sep w),q.data]
  · exact q.data

def outcome (code : Nat) : Outcome :=
  if code = 0 then .normal else .ret (some (.int i32 code))

def Runs (q : Input) (s : State) (r : Nat × List Span) : Prop :=
  ∃ t, ExS Gen.prog s (.loop (body q.write) .skip) (outcome r.1) t ∧
    t.mem = mem q r.2 ∧ t.ro = false ∧ t.locals 2 = some (.ptr q.p 0) ∧
    t.locals 4 = some (.int u64 r.2.length)

theorem next {q : Input} {s t r} (step : ExS Gen.prog s (body q.write) .normal t)
    (h : Runs q t r) : Runs q s r := by
  obtain ⟨u,ex,post⟩ := h
  exact ⟨u,ExS.loop_next step (Or.inl rfl) ExS.skip ex,post⟩

theorem stepOff {q : Input} {s : State} {off len : Nat} {xs : List Span}
    (h : Inv q s off xs) (h6 : s.locals 6 = some (.int u64 len))
    (hl : off+len ≤ q.d.length) :
    ∃ t, ExS Gen.prog s advance .normal t ∧ Inv q t (off+len) xs := by
  have hs := q.size
  refine ⟨_,ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var h.l3) (cast64 _ h.off64))
    (EvE.cast (EvE.var h6) (cast64 _ (by omega))) (bin_u64_add _ _ (by omega)))
    (cast64 _ (by omega))),?_⟩
  exact ⟨h.m,h.ro,h.l0,h.l1,h.l2,rfl,h.l4,h.l7,h.l8,by have := h.bound; omega,by omega⟩

theorem appendSpan {q : Input} {s : State} {off len : Nat} {xs : List Span}
    (h : Inv q s off xs) (h5 : s.locals 5 = some (.int u32 len))
    (h6 : s.locals 6 = some (.int u64 (8+len+4)))
    (hl : off+(8+len+4) ≤ q.d.length) (hlen : len < 2^32)
    (hc : q.write = true → xs.length < q.cap) :
    ∃ u t, ExS Gen.prog s (handle q.write) .normal u ∧ ExS Gen.prog u advance .normal t ∧
      Inv q t (off+(8+len+4)) (xs ++ [(off+8,len)]) := by
  let ys := xs ++ [(off+8,len)]
  have yl : ys.length = xs.length+1 := by simp [ys]
  have hs := q.size
  have bound := h.bound
  let a := {s with mem := mem q ys}
  let u := {a with locals := a.locals.upd 4 (.int u64 (xs.length+1))}
  have act : ExS Gen.prog s (handle q.write) .normal u := by
    unfold handle
    split
    · rename_i hw
      have hc' := hc hw
      have gt := EvE.bin (p := Gen.prog) (s := s) (EvE.var h.l4) (EvE.var (h.l7 hw))
        (bin_u64_ge_false _ _ hc')
      have buf := q.space hw
      obtain ⟨t,st1,st2⟩ := stores s q.m q.b q.o off len q.d q.dst xs
        (by rw [h.m,mem,ite_eq_left hw]) (data h) h.ro h.l0 h.l3 h.l4 h5 (h.l8 hw)
        (by omega) hs hlen (by omega)
      have st : ExS Gen.prog t putLen .normal a := by
        unfold a mem
        rw [ite_eq_left hw]
        exact st2
      exact ExS.seq (ExS.ite gt (truthy_boolVal false) ExS.skip) (ExS.seq st1
        (ExS.seq st (increment (s := a) h.l4 (by omega))))
    · rename_i hw
      have eq : a = s := by
        have ma : mem q ys = s.mem := by rw [h.m,mem,mem,ite_eq_right hw,ite_eq_right hw]
        simp [a,ma]
      unfold u
      rw [eq]
      exact increment h.l4 (by omega)
  have adv := ExS.set (p := Gen.prog) (s := u) (i := 3)
    (EvE.cast (EvE.bin (EvE.cast (EvE.var (i := 3) h.l3) (cast64 _ h.off64))
      (EvE.cast (EvE.var (i := 6) h6) (cast64 _ (by omega))) (bin_u64_add _ _ (by omega)))
      (cast64 _ (by omega)))
  refine ⟨_, _, act, adv, rfl,h.ro,h.l0,h.l1,h.l2,rfl,?_,h.l7,h.l8,?_,by omega⟩
  · rw [yl]; rfl
  · rw [yl]; omega

theorem loopExec (q : Input) (fuel off : Nat) (xs : List Span) (s : State)
    (h : Inv q s off xs) (hf : q.d.length < off+12+fuel) :
    Runs q s (walk q.d q.write q.cap fuel off xs) := by
  induction fuel generalizing off xs s
  all_goals
    have test := testMore (s := s) h.l1 h.l3
    by_cases ho : off+12 ≤ q.d.length
    case neg =>
      rw [decide_eq_false ho] at test
      simp only [walk,ite_eq_right ho]
      exact ⟨s,ExS.loop_brk (ExS.ite test (truthy_boolVal false) ExS.brk),h.m,h.ro,h.l2,h.l4⟩
    try omega
  · rename_i fuel ih
    rw [decide_eq_true ho] at test
    let n := rd32be q.d off
    let tag := (q.d.drop (off+4)).take 4
    have hn : n < 2^32 := rd32be_lt _ _
    have hs := q.size
    let a := {s with locals := s.locals.upd 5 (.int u32 n)}
    let t := {a with locals := a.locals.upd 6 (.int u64 (8+n+4))}
    have l5 : a.locals 5 = some (.int u32 n) := rfl
    have read := ExS.set (i := 5) (png_clen_evE (s := s) (data h) (by omega) hs h.l0 h.l3)
    have total := ExS.set (s := a) (p := Gen.prog) (i := 6)
      (EvE.bin (EvE.bin (EvE.cast (EvE.const _) (u32_u64_cast 8 (by decide)))
        (EvE.cast (EvE.var l5) (u32_u64_cast _ hn)) (bin_u64_add _ _ (by omega)))
        (EvE.cast (EvE.const _) (u32_u64_cast 4 (by decide))) (bin_u64_add _ _ (by omega)))
    have ht : Inv q t off xs :=
      ⟨h.m,h.ro,h.l0,h.l1,h.l2,h.l3,h.l4,h.l7,h.l8,h.bound,h.off64⟩
    have l6 : t.locals 6 = some (.int u64 (8+n+4)) := rfl
    have truncE := EvE.bin (p := Gen.prog) (s := t) (EvE.var l6)
      (EvE.bin (EvE.var ht.l1) (EvE.var ht.l3) (bin_u64_sub _ _ (by omega))) (bin_u64_gt _ _)
    simp only [walk,ite_eq_left ho]
    by_cases bad : off+(8+n+4) > q.d.length
    · rw [ite_eq_left bad]
      rw [decide_eq_true (show 8+n+4 > q.d.length-off by omega)] at truncE
      exact ⟨_, ExS.loop_ret (ExS.ite test (truthy_boolVal true)
        (ExS.seq read (ExS.seq total (ExS.seq_ret (ExS.ite truncE (truthy_boolVal true)
          (ExS.ret (EvE.const _))))))),ht.m,ht.ro,ht.l2,ht.l4⟩
    rw [ite_eq_right bad]
    rw [decide_eq_false (show ¬8+n+4 > q.d.length-off by omega)] at truncE
    have gate : ExS Gen.prog t (.ite trunc (retCode 2) .skip) .normal t :=
      ExS.ite truncE (truthy_boolVal false) ExS.skip
    have link : ∀ u r, ExS Gen.prog t (.seq (dispatch q.write) advance) r u →
        ExS Gen.prog s (body q.write) r u := fun _ _ ex =>
      ExS.ite test (truthy_boolVal true) (ExS.seq read (ExS.seq total (ExS.seq gate ex)))
    have idat : EvE Gen.prog t (pngKindTest 73 68 65 84) (boolVal (decide (tag = cIDAT))) :=
      kind (data ht) (by omega) hs ht.l0 ht.l3 73 68 65 84
    by_cases isData : tag = cIDAT
    · rw [ite_eq_left isData]
      rw [decide_eq_true isData] at idat
      by_cases full : (q.write && decide (xs.length ≥ q.cap)) = true
      · rw [ite_eq_left full]
        obtain ⟨hw,hc⟩ := Bool.and_eq_true_iff.mp full
        have ge := EvE.bin (s := t) (p := Gen.prog) (EvE.var ht.l4) (EvE.var (ht.l7 hw))
          (bin_u64_ge_true _ _ (of_decide_eq_true hc))
        have fail : ExS Gen.prog t (handle q.write) (.ret (some (.int i32 15))) t := by
          rw [hw]
          exact ExS.seq_ret (ExS.ite ge (truthy_boolVal true) (ExS.ret (EvE.const _)))
        exact ⟨t,ExS.loop_ret (link _ _ (ExS.seq_ret (ExS.ite idat (truthy_boolVal true) fail))),
          ht.m,ht.ro,ht.l2,ht.l4⟩
      rw [ite_eq_right full]
      obtain ⟨v,u,act,adv,hu⟩ := appendSpan ht (len := n) rfl l6 (by omega) hn
        (by intro w; simp [w] at full; omega)
      exact next (link _ _ (ExS.seq (ExS.ite idat (truthy_boolVal true) act) adv))
        (ih _ _ _ hu (by omega))
    rw [ite_eq_right isData]
    rw [decide_eq_false isData] at idat
    have iend : EvE Gen.prog t (pngKindTest 73 69 78 68) (boolVal (decide (tag = cIEND))) :=
      kind (data ht) (by omega) hs ht.l0 ht.l3 73 69 78 68
    by_cases stop : tag = cIEND
    · rw [ite_eq_left stop]
      rw [decide_eq_true stop] at iend
      exact ⟨t,ExS.loop_brk (link _ _ (ExS.seq_brk (ExS.ite idat (truthy_boolVal false)
        (ExS.ite iend (truthy_boolVal true) ExS.brk)))),ht.m,ht.ro,ht.l2,ht.l4⟩
    rw [ite_eq_right stop]
    rw [decide_eq_false stop] at iend
    obtain ⟨u,adv,hu⟩ := stepOff ht l6 (by omega)
    exact next (link _ _ (ExS.seq (ExS.ite idat (truthy_boolVal false)
      (ExS.ite iend (truthy_boolVal false) ExS.skip)) adv)) (ih _ _ _ hu (by omega))

def fn (write : Bool) := if write then Gen.ni_png_collect_idat else Gen.ni_png_idat_count

def args (q : Input) : List Val :=
  if q.write then [.ptr q.b 0,.int u64 q.d.length,.ptr q.o 0,.int u64 q.cap,.ptr q.p 0]
  else [.ptr q.b 0,.int u64 q.d.length,.ptr q.p 0]

def start (q : Input) : State := ⟨frameLocals (fn q.write).params (args q),q.m,false⟩

def init (q : Input) : State :=
  {(start q) with locals := ((start q).locals.upd 3 (.int u64 8)).upd 4 (.int u64 0)}

theorem initial (q : Input) : Inv q (init q) 8 [] := by
  constructor
  · change q.m = mem q []
    unfold mem
    split
    · rename_i hw
      change q.m = q.m.upd q.o q.dst
      funext j
      by_cases hj : j = q.o
      · subst j; rw [Mem.upd_same,q.buf hw]
      · rw [Mem.upd_ne _ _ hj]
    · rfl
  · rfl
  · unfold init start args fn; cases q.write <;> rfl
  · unfold init start args fn; cases q.write <;> rfl
  · unfold init start args fn; cases q.write <;> rfl
  · rfl
  · rfl
  · intro w; unfold init start args fn; rw [w]; rfl
  · intro w; unfold init start args fn; rw [w]; rfl
  · decide
  · decide

def tailStmt : Stmt := .seq (.store (.int u64) (.var 2) (.var 4)) (retCode 0)
def post (q : Input) (r : Nat × List Span) :=
  if r.1 = 0 then (mem q r.2).upd q.p (encodeLE 8 r.2.length) else mem q r.2

def Executes (q : Input) (r : Nat × List Span) : Prop :=
  ∃ t, ExS Gen.prog (start q) (fn q.write).body (.ret (some (.int i32 r.1))) t ∧
    t.mem = post q r

theorem execute (q : Input) :
    Executes q (walk q.d q.write q.cap q.d.length 8 []) := by
  have h := loopExec q q.d.length 8 [] (init q) (initial q) (by omega)
  generalize walk q.d q.write q.cap q.d.length 8 [] = r at h ⊢
  obtain ⟨t,loop,mt,rt,l2,l4⟩ := h
  have first := ExS.set (p := Gen.prog) (s := start q) (i := 3)
    (EvE.cast (EvE.const _) (u32_u64_cast 8 (by decide)))
  have link : ∀ u, ExS Gen.prog (init q) (.seq (.loop (body q.write) .skip) tailStmt)
      (.ret (some (.int i32 r.1))) u → u.mem = post q r → Executes q r := by
    intro u ex final
    have eq : (fn q.write).body = .seq (.set 3 (lit 8)) (.seq (.set 4 (lit 0))
        (.seq (.loop (body q.write) .skip) tailStmt)) := by cases q.write <;> rfl
    refine ⟨u,?_,final⟩
    rw [eq]
    exact ExS.seq first (ExS.seq (ExS.set (EvE.cast (EvE.const _)
      (u32_u64_cast 0 (by decide)))) ex)
  by_cases ok : r.1 = 0
  · have mw : t.mem q.p = some q.blk := by
      rw [mt,mem]
      split
      · rename_i w; rw [fill,Mem.upd_ne _ _ (q.sep' w),q.word]
      · exact q.word
    have storeWord : store t.mem (.int u64) (.ptr q.p 0) (.int u64 r.2.length) =
        .ok (post q r) := by
      simp only [store,writeBytes,mw,post,ite_eq_left ok]
      change (if 0+ (encodeLE 8 r.2.length).length ≤ q.blk.length then
        Res.ok (t.mem.upd q.p (q.blk.take 0 ++ encodeLE 8 r.2.length ++
          q.blk.drop (0+(encodeLE 8 r.2.length).length))) else Res.ub) = _
      rw [encodeLE_length,ite_eq_left (by have := q.wordLen; omega),
          List.drop_eq_nil_of_le (by have := q.wordLen; omega),mt]
      simp
    rw [outcome,ite_eq_left ok] at loop
    refine link {t with mem := post q r} ?_ rfl
    rw [ok]
    exact ExS.seq loop (ExS.seq (ExS.store (EvE.var l2) (EvE.var l4) rt storeWord)
      (ExS.ret (EvE.const _)))
  · rw [outcome,ite_eq_right ok] at loop
    exact link t (ExS.seq_ret loop) (by rw [post,ite_eq_right ok,mt])

theorem validated (q : Input) (cs : List PngChunk)
    (h : pngWalkChunks q.d.length q.d q.d.length 8 = .ok cs)
    (hc : q.write = true → (spans cs).length ≤ q.cap) :
    Executes q (0,spans cs) := by
  have ex := execute q
  rw [walk_valid _ _ _ _ _ _ _ h (by simpa using hc),List.nil_append] at ex
  exact ex

def readTable (b : Nat) (d : List UInt8) : Nat → List UInt8 → Option (List (List UInt8))
  | 0, _ => some []
  | n+1, buf => do
    let off := decodeLE (buf.take 8)
    let len := decodeLE ((buf.drop 8).take 8)
    if off+len > d.length then none else
      let rest ← readTable b d n (buf.drop 16)
      return (d.drop off).take len :: rest

theorem readTable_exact (b : Nat) (d tail : List UInt8) (xs : List Span)
    (hs : d.length < 2^64)
    (valid : ∀ x ∈ xs, x.1+x.2 ≤ d.length) :
    readTable b d xs.length (table b xs ++ tail) = some (payloads d xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := valid x (by simp)
    have recStep := ih (fun y hy => valid y (by simp [hy]))
    let p := encodeLE 8 x.1
    let n := encodeLE 8 x.2
    let rest := table b xs ++ tail
    have eq : table b (x::xs) ++ tail = p ++ (n ++ rest) := by
      change (record b x ++ table b xs) ++ tail = _
      simp [record,p,n,rest]
    have pl : p.length = 8 := encodeLE_length _ _
    have nl : n.length = 8 := encodeLE_length _ _
    have tp : (p ++ (n ++ rest)).take 8 = p := by rw [← pl,List.take_left]
    have dp : (p ++ (n ++ rest)).drop 8 = n ++ rest := by rw [← pl,List.drop_left]
    have tn : (n ++ rest).take 8 = n := by rw [← nl,List.take_left]
    have dn : (p ++ (n ++ rest)).drop 16 = rest := by
      rw [show 16 = 8+8 from rfl, ← List.drop_drop,dp,← nl,List.drop_left]
    have ep : decodeLE p = x.1 := by rw [decodeLE_encodeLE,Nat.mod_eq_of_lt (by omega)]
    have en : decodeLE n = x.2 := by rw [decodeLE_encodeLE,Nat.mod_eq_of_lt (by omega)]
    rw [List.length_cons,readTable,eq,tp,ep,dp,tn,en,dn]
    simp [show ¬ x.1 + x.2 > d.length by omega,rest,recStep,payloads]

theorem chunksOfLoop (d : List UInt8) (fuel off : Nat) (st st' : PngSt)
    (h : pngHeaderLoop fuel d d.length off st = .ok st') :
    ∃ cs, pngWalkChunks fuel d d.length off = .ok cs := by
  induction fuel generalizing off st with
  | zero => simp [pngHeaderLoop] at h
  | succ fuel ih =>
    rw [pngHeaderLoop.eq_2] at h
    rw [pngWalkChunks.eq_2]
    dsimp only at h ⊢
    split at h
    case isFalse ho => rw [ite_eq_right ho]; exact ⟨_,rfl⟩
    case isTrue ho =>
      rw [ite_eq_left ho]
      split at h
      case isTrue => contradiction
      case isFalse hn =>
        rw [ite_eq_right hn]
        split at h
        case isTrue => contradiction
        case isFalse crc =>
          rw [ite_eq_right crc]
          split at h
          · contradiction
          · split at h
            case isTrue he => rw [ite_eq_left he]; exact ⟨_,rfl⟩
            case isFalse he =>
              obtain ⟨cs,hw⟩ := ih _ _ h
              rw [ite_eq_right he, hw]
              exact ⟨_,rfl⟩

theorem chunksOfHeader (d : List UInt8) (h : PngInfo)
    (hs : pngHeader d.length d = .ok h) :
    ∃ cs, pngWalkChunks d.length d d.length 8 = .ok cs := by
  unfold pngHeader at hs
  simp only [bind,Except.bind] at hs
  split at hs
  · simp [throw,throwThe,MonadExceptOf.throw] at hs
  · cases hl : pngHeaderLoop d.length d d.length 8 pngStInit with
    | error e => simp [hl] at hs
    | ok st => exact chunksOfLoop _ _ _ _ _ hl


theorem inBounds (d : List UInt8) (fuel off : Nat) (acc : List Span)
    (ha : ∀ x ∈ acc, x.1+x.2 ≤ d.length) :
    ∀ x ∈ (walk d false 0 fuel off acc).2, x.1+x.2 ≤ d.length := by
  induction fuel generalizing off acc with
  | zero => exact ha
  | succ fuel ih =>
    rw [walk]
    dsimp only
    split
    case isFalse => exact ha
    split
    case isTrue => exact ha
    case isFalse hn =>
      split
      · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        apply ih
        intro x hx
        simp only [List.mem_append,List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact ha x hx
        · dsimp; omega
      · split
        · exact ha
        · exact ih _ _ ha

def counter (q : Input) : Input :=
  {q with write := false, buf := by simp, space := by simp, sep := by simp, sep' := by simp}

def collected (q : Input) (xs : List Span) : Prop :=
  ∃ t u buf,
    ExS Gen.prog (start (counter q)) Gen.ni_png_idat_count.body
      (.ret (some (.int i32 0))) t ∧
    t.mem = q.m.upd q.p (encodeLE 8 xs.length) ∧
    ExS Gen.prog {(start q) with mem := t.mem} Gen.ni_png_collect_idat.body
      (.ret (some (.int i32 0))) u ∧
    u.mem q.p = some (encodeLE 8 xs.length) ∧
    u.mem q.o = some buf ∧ u.mem q.b = some q.d ∧
    readTable q.b q.d xs.length buf = some (payloads q.d xs) ∧
    ∀ j, j ≠ q.o → j ≠ q.p → u.mem j = q.m j

/-- Run the count pass followed by the collection pass in its resulting
    memory. Each record stores a 64-bit input offset and payload length. -/
theorem twoPass (q : Input) (cs : List PngChunk)
    (hw : q.write = true) (hne : q.b ≠ q.p)
    (hc : q.cap = (spans cs).length)
    (h : pngWalkChunks q.d.length q.d q.d.length 8 = .ok cs) :
    collected q (spans cs) := by
  let xs := spans cs
  obtain ⟨t,ht,mt⟩ := validated (counter q) cs h (by simp [counter])
  change t.mem = q.m.upd q.p (encodeLE 8 xs.length) at mt
  have word : t.mem q.p = some (encodeLE 8 xs.length) := by rw [mt,Mem.upd_same]
  have md : t.mem q.b = some q.d := by rw [mt,Mem.upd_ne _ _ hne,q.data]
  have mo : t.mem q.o = some q.dst := by
    rw [mt,Mem.upd_ne _ _ (Ne.symm (q.sep' hw)),q.buf hw]
  let r : Input := {q with m := t.mem, blk := encodeLE 8 xs.length, data := md, word := word, wordLen := encodeLE_length _ _, buf := fun _ => mo}
  obtain ⟨u,hu,mu⟩ := validated r cs h (fun _ => Nat.le_of_eq hc.symm)
  have eq : (fn r.write).body = Gen.ni_png_collect_idat.body := by
    change (fn q.write).body = _
    rw [hw]; rfl
  rw [eq] at hu
  change u.mem = (mem r xs).upd q.p (encodeLE 8 xs.length) at mu
  rw [mem,ite_eq_left (show r.write = true from hw)] at mu
  let buf := table q.b xs ++ q.dst.drop (xs.length*16)
  change u.mem = (t.mem.upd q.o buf).upd q.p (encodeLE 8 xs.length) at mu
  have hframe : ∀ j, j ≠ q.o → j ≠ q.p → u.mem j = q.m j := by
    intro j jo jp
    rw [mu,mt,Mem.upd_ne _ _ jp,Mem.upd_ne _ _ jo,Mem.upd_ne _ _ jp]
  refine ⟨t,u,buf,ht,mt,hu,?_,?_,(hframe _ (q.sep hw) hne).trans q.data,?_,hframe⟩
  · rw [mu,Mem.upd_same]
  · rw [mu,Mem.upd_ne _ _ (Ne.symm (q.sep' hw)),Mem.upd_same]
  · have valid := inBounds q.d q.d.length 8 [] (by simp)
    rw [walk_valid _ _ _ _ _ _ _ h (by simp), List.nil_append] at valid
    exact readTable_exact _ _ _ _ q.size valid

end NANO.C.Proofs.Idat
