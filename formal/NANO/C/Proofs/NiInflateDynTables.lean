import NANO.C.Proofs.NiInflateDynFinish
namespace NANO.C.Proofs.Inflate.Dyn
open NANO NANO.C
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000

def layout : Build.Layout := ⟨96,704,0,19,by decide,by decide,by decide,by decide⟩

def tables (q : Ctx) (p : Build.Sizes) (c : Cur) : Option Cur :=
  if Build.success layout c.a then expandAll q p (reframe c (Build.build c.a layout c.b).2)
  else none

variable {q : Ctx} {s : State} {c : Cur} {p : Build.Sizes}

def tail (n : Nat) := Build.suffix n Gen.ni_inflate_dynamic.body

theorem tableRun (f : Frame q s c) (a : Args p s) (sm : Small c 19) :
    Result q s (tail 11) (tables q p c) := by
  obtain ⟨u,x,call,xEq,fu,lu,loc,_,same,_,_⟩ := Build.dynamicCall layout c.a
    (.cast u64 (.const (.int u32 0))) (.cast u64 (.const (.int u32 19)))
    (EvE.cast (EvE.const _) rfl) (EvE.cast (EvE.const _) rfl) sm f.fixed
    (by intro j hj; simp [layout,Cur.a])
  refine Result.seq call ?_
  unfold tables
  cases eq : Build.success layout c.a with
  | false =>
    simp only [eq,Bool.false_eq_true,ite_false] at lu
    exact Result.early (checkBad lu)
  | true =>
    simp only [eq,ite_true] at lu
    have mem : u.mem = s.mem.upd q.sb x := by
      rw [fu.mem,f.mem]
      funext j
      by_cases h : j = q.sb
      · subst j; simp
      · simp [h]
    have frame := f.reframe x mem fu.size same fu.ro (loc 0 (by decide))
      (loc 1 (by decide)) (loc 2 (by decide))
    have au : Args p u := ⟨(loc 4 (by decide)).trans a.l4,(loc 5 (by decide)).trans a.l5⟩
    simp only [ite_true,← xEq]
    exact Result.seq (checkOk lu) (restRun frame au)

def headerTables (q : Ctx) (p : Build.Sizes) (k : Nat) (c : Cur) :=
  match alphabet q k 0 (fill 0 19 0 c) with
  | none => none
  | some y => tables q p y

theorem headerTablesRun (k : Nat) (f : Frame q s c) (a : Args p s)
    (lk : s.locals 6 = some (.int u64 k)) (hk : k ≤ 19) :
    Result q s (tail 9) (headerTables q p k c) := by
  obtain ⟨u,zero,fu,au,ku,good⟩ := clearRun 19 0 k (f.set 7 (.int u64 0) (by decide))
    (p := p) ⟨a.l4,a.l5⟩ rfl lk rfl (by simp [Small])
  obtain ⟨v,h⟩ := alphabetRun k 0 k (fu.set 7 (.int u64 0) (by decide))
    (p := p) ⟨au.l4,au.l5⟩ rfl ku rfl hk good
  refine Result.seq (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl)) zero) ?_
  unfold headerTables
  cases eq : alphabet q k 0 (fill 0 19 0 c) with
  | none =>
    rw [eq] at h
    exact Result.early (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl)) h)
  | some y =>
    rw [eq] at h
    obtain ⟨run,fv,av,sm⟩ := h
    exact Result.seq (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl)) run) (tableRun fv av sm)
end NANO.C.Proofs.Inflate.Dyn
