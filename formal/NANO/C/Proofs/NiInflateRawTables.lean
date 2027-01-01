import NANO.C.Proofs.NiInflateRawBlocks
namespace NANO.C.Proofs.Inflate.Raw
open NANO NANO.C
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {q : Ctx} {s : State} {c : Cur}

def setup (id : Nat) (args : List Expr) : Stmt :=
  .seq (.call (some 6) id args) (.seq (check 3) (blockStmt 65))

def fixed (c : Cur) : Cur := {c with tail := (Build.fixed c.b).drop 32}

theorem newTail (c : Cur) (x : Block) (same : x.take 32 = c.b.take 32) :
    ({c with tail := x.drop 32} : Cur).b = x := by
  let h := scratch c.x.buf c.val c.sym c.x.count c.x.pos (encodeLE 8 c.pre.length)
  have len : h.length = 32 := by simp [h,encodeLE_length]
  have eq (r : Block) : ({c with tail := r} : Cur).b = h ++ r := by
    simp [Cur.b,Cur.r,h,scratch,List.append_assoc]
  have base : c.b = h ++ c.tail := eq c.tail
  rw [base,← len,List.take_left] at same
  rw [len] at same
  rw [eq,← same]
  exact List.take_append_drop _ _

theorem setupOk {id : Nat} {args : List Expr} {y : Cur} {t : State}
    (f : Frame q s c) (call : ExS Gen.prog s (.call (some 6) id args) .normal (resume s t 1))
    (ready : Ready q t.mem y) (le : left q y ≤ left q c) :
    BlockRun q s (setup id args) (codes q y) (left q c) := by
  obtain ⟨v,h⟩ := codesRun (f.resume t 1 ready)
  refine ⟨v,?_⟩
  cases eq : codes q y with
  | none =>
    rw [eq] at h
    exact ExS.seq call (ExS.seq (good _ rfl) h)
  | some z =>
    rw [eq] at h
    obtain ⟨run,fv,loc,rem⟩ := h
    exact ⟨ExS.seq call (ExS.seq (good _ rfl) run),fv,loc,Nat.le_trans rem le⟩

theorem fixedRun (f : Frame q s c) :
    BlockRun q s (setup 62 [.var 5]) (codes q (fixed c)) (left q c) := by
  obtain ⟨u,x,run,eq,mu,sz,same,_⟩ := Build.ni_inflate_fixed_exs s.mem q.sb c.b f.ms f.size
  rw [show fixed c = ({c with tail := x.drop 32} : Cur) by rw [eq]; rfl]
  have call := ExS.call_dst (d := 6) (EvArgs.cons (s := s) (EvE.var f.l5) EvArgs.nil)
    (show Gen.prog 62 = some Gen.ni_inflate_fixed from rfl) rfl
    (by rw [f.ro]; exact run : ExS Gen.prog
      ⟨frameLocals Gen.ni_inflate_fixed.params [.ptr q.sb 0],s.mem,s.ro⟩
      Gen.ni_inflate_fixed.body (ret 1) u)
  refine setupOk (t := u) (y := {c with tail := x.drop 32}) f call ?_ (Nat.le_refl (left q c))
  refine ⟨?_,?_,?_,f.live,by simp [sz],f.cap⟩
  · rw [mu,Mem.upd_same]
    exact congrArg some (newTail c _ same).symm
  · rw [mu,Mem.upd_ne _ _ q.os]
    exact f.mo
  · intro j js jo
    rw [mu,Mem.upd_ne _ _ js,f.keep j js jo]

def dynContext (q : Ctx) (c : Cur) : Dyn.Ctx :=
  ⟨mem q c,q.db,q.sb,q.pre,q.d,q.post,input q c,by have := q.size; omega,
    q.ds,encodeLE 8 c.pre.length,left q c⟩
def afterDyn (c : Cur) (y : Dyn.Cur) : Cur :=
  ⟨⟨y.x,y.v,y.z,c.pre,c.rest⟩,y.r.drop 8⟩
def dynamic (q : Ctx) (c : Cur) :=
  match Dyn.run (dynContext q c) c.dyn with
  | none => none
  | some y => codes q (afterDyn c y)

theorem dynamicRun (f : Frame q s c) :
    BlockRun q s (setup 64 [.var 5,.var 0,.var 1]) (dynamic q c) (left q c) := by
  let z := dynContext q c
  have mark : c.dyn.r.take 8 = z.mark := by
    simpa only [encodeLE_length,Cur.dyn,Cur.r,z,dynContext] using
      (List.take_left (l₁ := encodeLE 8 c.pre.length) (l₂ := c.tail))
  obtain ⟨u,h⟩ := Dyn.ni_inflate_dynamic_exs z c.dyn (Mem.upd_same ..) f.live
    (by simp [Cur.dyn,Cur.r,encodeLE_length,f.len]) mark (Nat.le_refl _)
  have call (n : Nat) (run : ExS Gen.prog (Dyn.entry z) Gen.ni_inflate_dynamic.body (ret n) u) :
      ExS Gen.prog s (.call (some 6) 64 [.var 5,.var 0,.var 1]) .normal (resume s u n) := by
    apply ExS.call_dst (EvArgs.cons (EvE.var f.l5) (EvArgs.cons (EvE.var f.l0)
      (EvArgs.cons (EvE.var f.l1) EvArgs.nil))) (show Gen.prog 64 = some Gen.ni_inflate_dynamic from rfl) rfl
    rw [f.ro,f.toReady.eq]
    exact run
  unfold dynamic
  cases eq : Dyn.run z c.dyn with
  | none =>
    rw [eq] at h
    exact ⟨_,ExS.seq (call 0 h) (ExS.seq_ret (bad _ rfl))⟩
  | some y =>
    rw [eq] at h
    obtain ⟨run,fu⟩ := h
    refine setupOk (t := u) f (call 1 run) ?_ fu.rem
    have saved (j : Nat) (ne : j ≠ q.sb) : u.mem j = s.mem j := by
      rw [f.toReady.eq]
      exact fu.keep j ne
    refine ⟨?_,(saved _ q.os).trans f.mo,fun j js jo => (saved j js).trans (f.keep j js jo),
      fu.live,by simp [afterDyn,fu.len],f.cap⟩
    have eqr : (afterDyn c y).r = y.r := by
      change encodeLE 8 c.pre.length ++ y.r.drop 8 = _
      rw [← show y.r.take 8 = encodeLE 8 c.pre.length from fu.mark,List.take_append_drop]
    rw [Cur.b,eqr]
    exact fu.ms
end NANO.C.Proofs.Inflate.Raw
