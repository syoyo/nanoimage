import NANO.C.Proofs.NiInflateBuildModel

namespace NANO.C.Proofs.Inflate.Build
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

structure Ctx where
  mem : Mem
  sb : Nat
  lay : Layout
  a : Nat → Nat
  lengths : ∀ i, i < lay.n → a i < 16

structure Frame (q : Ctx) (s : State) (b : Block) : Prop where
  mem : s.mem = q.mem.upd q.sb b
  size : b.length = 1088
  data : ∀ i, i < q.lay.n → byteAt b (768 + (q.lay.start+i)) = q.a i
  ro : s.ro = false
  l0 : s.locals 0 = some (.ptr q.sb 0)
  l1 : s.locals 1 = some (.ptr q.sb q.lay.c)
  l2 : s.locals 2 = some (.ptr q.sb q.lay.z)
  l3 : s.locals 3 = some (.int u64 q.lay.start)
  l4 : s.locals 4 = some (.int u64 q.lay.n)

def save (s : State) (q : Ctx) (b : Block) := {s with mem := s.mem.upd q.sb b}
def setL (s : State) (i : Nat) (x : Val) := {s with locals := s.locals.upd i x}

variable {q : Ctx} {s : State} {b : Block}

theorem Frame.ms (f : Frame q s b) : s.mem q.sb = some b := by rw [f.mem,Mem.upd_same]

theorem Frame.set (f : Frame q s b) (i : Nat) (x : Val) (hi : 5 ≤ i) :
    Frame q (setL s i x) b := by
  refine ⟨f.mem,f.size,f.data,f.ro,?_,?_,?_,?_,?_⟩
  all_goals simp only [setL,Locals.upd,ite_eq_right (by omega : 0 ≠ i),
    ite_eq_right (by omega : 1 ≠ i),ite_eq_right (by omega : 2 ≠ i),
    ite_eq_right (by omega : 3 ≠ i),ite_eq_right (by omega : 4 ≠ i),f.l0,f.l1,f.l2,f.l3,f.l4]

theorem Frame.save (f : Frame q s b) (o x : Nat) (fit : o+2 ≤ 768) :
    Frame q (Build.save s q (put b o x)) (put b o x) := by
  have h := f.size
  refine ⟨?_,(put_len (by omega) x).trans f.size,?_,f.ro,f.l0,f.l1,f.l2,f.l3,f.l4⟩
  · unfold Build.save
    simp only [f.mem]
    funext j
    by_cases eq : j = q.sb
    · subst j; simp
    · simp [eq]
  · intro i hi
    rw [byte_ne (by omega) _ (by omega),f.data i hi]

theorem Frame.read (f : Frame q s b) (o v : Nat) (fit : o+2 ≤ 768) (eq : get b o = v) :
    load s.mem (.int u16) (.ptr q.sb o) = .ok (.int u16 v) := by
  subst v
  exact load_int_some _ _ _ _ _ f.ms (by have := f.size; have : u16.bytes = 2 := rfl; omega)

theorem Frame.write (f : Frame q s b) (o v : Nat) (fit : o+2 ≤ 768) (sm : v < 65536) :
    store s.mem (.int u16) (.ptr q.sb o) (.int u16 v) =
      .ok (s.mem.upd q.sb (put b o v)) :=
  gif_store_u16 _ _ _ f.ms _ _ (by rw [f.size]; omega) sm

def stepI : Stmt := .set 5 (.cast u64 (.bin .add (some u64) (.cast u64 (.var 5))
  (.const (.int u64 1))))

theorem incI (i : Nat) (l : s.locals 5 = some (.int u64 i)) (sm : i ≤ 320) :
    ExS Gen.prog s stepI .normal (setL s 5 (.int u64 (i+1))) :=
  ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var l) (cast64 _ (by omega)))
    (EvE.const _) (bin_u64_add i 1 (by omega))) (cast64 _ (by omega)))

def stepK : Stmt := .set 6 (.cast u32 (.bin .add (some u32) (.cast u32 (.var 6))
  (.const (.int u32 1))))

theorem incK (k : Nat) (l : s.locals 6 = some (.int u32 k)) (sm : k ≤ 15) :
    ExS Gen.prog s stepK .normal (setL s 6 (.int u32 (k+1))) :=
  ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var l) (u32_u32_cast _ (by omega)))
    (EvE.const _) (bin_u32_add k 1 (by omega))) (u32_u32_cast _ (by omega)))

def lenExpr : Expr := .load (.int u8) (.index (.field (.var 0) 768)
  (.bin .add (some u64) (.var 3) (.var 5)) 1)

theorem Frame.lengthEv (f : Frame q s b) (i : Nat)
    (l : s.locals 5 = some (.int u64 i)) (hi : i < q.lay.n) :
    EvE Gen.prog s lenExpr (.int u8 (q.a i)) := by
  have := q.lay.stop
  have size := f.size
  have add := EvE.bin (p := Gen.prog) (s := s) (EvE.var f.l3) (EvE.var l)
    (bin_u64_add _ _ (by omega))
  have ptr : EvE Gen.prog s (.index (.field (.var 0) 768)
      (.bin .add (some u64) (.var 3) (.var 5)) 1) (.ptr q.sb (768+(q.lay.start+i))) := by
    refine EvE.index (addr f.l0 f.ms 768 (by omega)) add ?_
    simp only [Bool.false_eq_true,ite_false,Nat.mul_one]
    exact ptrAddN_ok f.ms (by omega)
  rw [← f.data i hi]
  have e := load_byte_at _ _ _ f.ms (768+(q.lay.start+i)) (by omega)
  simp only [Nat.zero_add,Nat.mul_one] at e
  exact EvE.load ptr e

theorem Frame.countFit (f : Frame q s b) (k : Nat) (hk : k < 16) :
    q.lay.c+k*2+2 ≤ 768 := by
  have := q.lay.between
  have := q.lay.upper
  omega

theorem narrow (x : Nat) (sm : x < 65536) :
    evalCast u16 (.int i32 x) = .ok (.int u16 x) := by
  change Res.ok (Val.int u16 (u16.wrap (i32.toInt x))) = _
  rw [toInt_i32_small (by omega : x < 2147483648)]
  have h : (x : Int) < 65536 := by omega
  simp [IntTy.wrap,u16,IntTy.modulus,Int.emod_eq_of_lt (Int.natCast_nonneg x) h]

theorem clearLoop (fuel i : Nat) (f : Frame q s b) (l : s.locals 5 = some (.int u64 i))
    (left : s.locals 7 = some (.int u32 1)) (endAt : fuel+i = 16)
    (zero : ∀ k, k < i → get b (q.lay.c+k*2) = 0) :
    ∃ t, ExS Gen.prog s Gen.ni_inflate_build_loop0 .normal t ∧
      Frame q t (clear q.lay.c fuel i b) ∧ t.locals 7 = some (.int u32 1) ∧
      ∀ k, k < 16 → get (clear q.lay.c fuel i b) (q.lay.c+k*2) = 0 := by
  induction fuel generalizing i s b with
  | zero =>
    have g := EvE.bin (s := s) (p := Gen.prog) (EvE.var l)
      (EvE.cast (EvE.const _) (u32_u64_cast 15 (by decide))) (bin_u64_le i 15)
    rw [decide_eq_false (by omega : ¬ i ≤ 15)] at g
    exact ⟨s,ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),f,left,fun k hk => zero k (by omega)⟩
  | succ fuel ih =>
    have g := EvE.bin (s := s) (p := Gen.prog) (EvE.var l)
      (EvE.cast (EvE.const _) (u32_u64_cast 15 (by decide))) (bin_u64_le i 15)
    rw [decide_eq_true (by omega : i ≤ 15)] at g
    have fit := f.countFit i (by omega)
    have size := f.size
    let o := q.lay.c+i*2
    let a := save s q (put b o 0)
    let u := setL a 5 (.int u64 (i+1))
    have frame : Frame q u (put b o 0) := (f.save o 0 fit).set _ _ (by decide)
    have l7 : u.locals 7 = some (.int u32 1) := by simpa [u,setL,a,save,Locals.upd] using left
    have next : ∀ k, k < i+1 → get (put b o 0) (q.lay.c+k*2) = 0 := by
      intro k hk
      by_cases eq : k = i
      · subst k; exact get_put (by omega) _ (by decide)
      rw [get_ne (by omega) _ (by omega),zero k (by omega)]
    obtain ⟨t,loop,ft,l7t,zt⟩ := ih _ frame rfl l7 (by omega) next
    refine ⟨t,?_,ft,l7t,zt⟩
    exact ExS.loop_next (s1 := a) (ExS.ite g (truthy_boolVal true)
      (ExS.store (EvE.index (EvE.var f.l1) (EvE.var l) (ptrAddN_ok f.ms (by omega)))
        (EvE.cast (EvE.const _) rfl) f.ro (f.write o 0 fit (by decide)))) (Or.inl rfl)
      (incI i l (by omega)) loop

def Counts (q : Ctx) (b : Block) (i : Nat) : Prop :=
  ∀ k, k < 16 → get b (q.lay.c+k*2) = freq q.a k i

theorem histLoop (fuel i : Nat) (f : Frame q s b) (l : s.locals 5 = some (.int u64 i))
    (left : s.locals 7 = some (.int u32 1)) (endAt : fuel+i = q.lay.n)
    (counts : Counts q b i) :
    ∃ t, ExS Gen.prog s Gen.ni_inflate_build_loop1 .normal t ∧
      Frame q t (histogram q.a q.lay.c fuel i b) ∧ t.locals 7 = some (.int u32 1) ∧
      Counts q (histogram q.a q.lay.c fuel i b) q.lay.n := by
  induction fuel generalizing i s b with
  | zero =>
    have g := EvE.bin (s := s) (p := Gen.prog) (EvE.var l) (EvE.var f.l4) (bin_u64_lt i _)
    rw [decide_eq_false (by omega : ¬ i < q.lay.n)] at g
    rw [show q.lay.n = i by omega] at *
    exact ⟨s,ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),f,left,counts⟩
  | succ fuel ih =>
    have hi : i < q.lay.n := by omega
    have g := EvE.bin (s := s) (p := Gen.prog) (EvE.var l) (EvE.var f.l4) (bin_u64_lt i _)
    rw [decide_eq_true hi] at g
    have endPos := q.lay.stop
    have hk := q.lengths i hi
    have fit := f.countFit _ hk
    have size := f.size
    let o := q.lay.c+q.a i*2
    let v := freq q.a (q.a i) i
    have bound : v ≤ i := freq_le ..
    let a := save s q (put b o (v+1))
    let u := setL a 5 (.int u64 (i+1))
    have frame : Frame q u (put b o (v+1)) := (f.save o _ fit).set _ _ (by decide)
    have l7 : u.locals 7 = some (.int u32 1) := by simpa [u,setL,a,save,Locals.upd] using left
    have next : Counts q (put b o (v+1)) (i+1) := by
      intro k h
      rw [freq]
      by_cases eq : q.a i = k
      · subst k; rw [ite_eq_left rfl]; exact get_put (by omega) _ (by omega)
      rw [get_ne (by omega) _ (by omega),counts k h,ite_eq_right eq,Nat.add_zero]
    obtain ⟨t,loop,ft,l7t,ct⟩ := ih _ frame rfl l7 (by omega) next
    have idx : EvE Gen.prog s (.index (.var 1) lenExpr 2) (.ptr q.sb o) :=
      EvE.index (EvE.var f.l1) (f.lengthEv i l hi) (ptrAddN_ok f.ms (by omega))
    have add := EvE.bin (EvE.cast (EvE.load idx (f.read o v fit (counts _ hk)))
      (gif_cast_u16_i32 _ (by omega))) (EvE.const _) (signedAdd v 1 (by omega))
    refine ⟨t,?_,ft,l7t,ct⟩
    exact ExS.loop_next (s1 := a) (ExS.ite g (truthy_boolVal true)
      (ExS.store idx (EvE.cast add (narrow _ (by omega))) f.ro (f.write o _ fit (by omega))))
      (Or.inl rfl) (incI i l (by omega)) loop

end NANO.C.Proofs.Inflate.Build
