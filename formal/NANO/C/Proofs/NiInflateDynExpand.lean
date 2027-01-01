import NANO.C.Proofs.NiInflateDynCount
namespace NANO.C.Proofs.Inflate.Dyn
open NANO NANO.C
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

def chooseStmt : Stmt := .seq (.set 9 (.cast u8 (.const (.int u32 0))))
  (.ite (.bin .eq (some i32) Codes.symExpr (.const (.int i32 16))) prevStmt
    (.ite (.bin .eq (some i32) Codes.symExpr (.const (.int i32 17))) (countStmt 3 3) (countStmt 7 11)))

def choose (q : Ctx) (c : Cur) (i : Nat) :=
  if c.z = 16 then previous q c i
  else if c.z = 17 then count q c 0 3 3 else count q c 0 7 11

variable {q : Ctx} {s : State} {c : Cur} {p : Build.Sizes} {i : Nat}

theorem chooseRun (f : Frame q s c) (a : Args p s) (li : s.locals 7 = some (.int u64 i))
    (hi : i < 320) (prev : Small c i) (sm : c.z < 65536) :
    Counted q p s i chooseStmt (choose q c i) := by
  have fu := f.set 9 (.int u8 0) (by decide)
  have au : Args p (set s 9 (.int u8 0)) := ⟨a.l4,a.l5⟩
  have g (k : Nat) (h : k ≤ 17) := EvE.bin (fu.symbol sm) (EvE.const _)
    (gif_bin_i32_eq_small _ k (by omega) (by omega))
  unfold chooseStmt choose
  refine Counted.seq (u := set s 9 (.int u8 0)) (ExS.set (EvE.cast (EvE.const _) rfl))
    (Counted.branch (g 16 (by decide)) ?_)
  by_cases eq : c.z = 16
  · rw [decide_eq_true eq,ite_eq_left eq]
    exact prevRun fu au li hi prev
  rw [decide_eq_false eq,ite_eq_right eq]
  refine Counted.branch (g 17 (by decide)) ?_
  by_cases eq' : c.z = 17
  · rw [decide_eq_true eq',ite_eq_left eq']
    exact countRun fu au 0 3 3 li rfl (by decide) (by decide) (by decide) (by decide) prev
  rw [decide_eq_false eq',ite_eq_right eq']
  exact countRun fu au 0 7 11 li rfl (by decide) (by decide) (by decide) (by decide) prev

def limit : Expr := .bin .add (some u64) (.var 4) (.var 5)
def total (p : Build.Sizes) := p.nl+p.nd
theorem totalBound (p : Build.Sizes) : total p ≤ 320 := by
  have := p.hi
  have := p.maxD
  unfold total
  omega

theorem Args.limit (a : Args p s) : EvE Gen.prog s Dyn.limit (.int u64 (total p)) :=
  EvE.bin (EvE.var a.l4) (EvE.var a.l5)
    (bin_u64_add _ _ (by have := totalBound p; unfold total at this; omega))

def Expanded (q : Ctx) (p : Build.Sizes) (s : State) (i : Nat) (stmt : Stmt)
    (ans : Option (Cur × Nat)) : Prop :=
  ∃ t, match ans with
  | none => ExS Gen.prog s stmt (ret 0) t
  | some (y,j) => ExS Gen.prog s stmt .normal t ∧ Frame q t y ∧ Args p t ∧
      t.locals 7 = some (.int u64 j) ∧ i < j ∧ j ≤ total p ∧ Small y j

def expandStmt : Stmt := match chooseStmt with
  | .seq a b => .seq a (.seq b (.seq (.ite (.bin .gt (some u64)
      (.bin .add (some u64) (.var 7) (.cast u64 (.var 8))) limit) Codes.fail .skip)
        Gen.ni_inflate_dynamic_loop2))
  | _ => .skip

def expand (q : Ctx) (p : Build.Sizes) (c : Cur) (i : Nat) :=
  match choose q c i with
  | none => none
  | some (y,n,v) => if i+n > total p then none else some (fill v n i y,i+n)

theorem expandRun (f : Frame q s c) (a : Args p s) (li : s.locals 7 = some (.int u64 i))
    (hi : i < total p) (prev : Small c i) (sm : c.z < 65536) :
    Expanded q p s i expandStmt (expand q p c i) := by
  have := totalBound p
  obtain ⟨u,h⟩ := chooseRun f a li (by omega) prev sm
  unfold Expanded expand
  cases eq : choose q c i with
  | none =>
    rw [eq] at h
    refine ⟨u,?_⟩
    apply ExS.seq_assoc
    exact ExS.seq_ret h
  | some pair =>
    obtain ⟨y,n,v⟩ := pair
    rw [eq] at h
    obtain ⟨run,fu,au,l,ln,lv,pos,sn,sv,sy⟩ := h
    have g := EvE.bin (EvE.bin (EvE.var l) (EvE.cast (EvE.var ln) (u8_u64_cast n sn))
      (bin_u64_add i n (by omega))) au.limit (bin_u64_gt _ _)
    simp only
    by_cases bad : i+n > total p
    · rw [ite_eq_left bad]
      rw [decide_eq_true bad] at g
      refine ⟨u,?_⟩
      apply ExS.seq_assoc
      exact ExS.seq run (ExS.seq_ret (ExS.ite g (truthy_boolVal true) (ExS.ret (EvE.const _))))
    rw [ite_eq_right bad]
    rw [decide_eq_false bad] at g
    obtain ⟨t,loop,ft,at',lt,good⟩ := repeatRun n i v fu au l ln lv (by omega) sn sv sy
    refine ⟨t,?_,ft,at',lt,by omega,by omega,good⟩
    apply ExS.seq_assoc
    exact ExS.seq run (ExS.seq (ExS.ite g (truthy_boolVal false) ExS.skip) loop)
end NANO.C.Proofs.Inflate.Dyn
