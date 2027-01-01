import NANO.C.Proofs.NiInflateDynAlphabet
namespace NANO.C.Proofs.Inflate.Dyn
open NANO NANO.C
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def Result (q : Ctx) (s : State) (stmt : Stmt) (res : Option Cur) :=
  ∃ t, match res with
  | none => ExS Gen.prog s stmt (ret 0) t
  | some y => ExS Gen.prog s stmt (ret 1) t ∧ Frame q t y

variable {q : Ctx} {s t : State} {c : Cur} {p : Build.Sizes}
  {a b : Stmt} {res : Option Cur}

theorem Result.seq (prev : ExS Gen.prog s a .normal t) (next : Result q t b res) :
    Result q s (.seq a b) res := by
  obtain ⟨u,h⟩ := next
  cases res with
  | none => exact ⟨u,ExS.seq prev h⟩
  | some y => exact ⟨u,ExS.seq prev h.1,h.2⟩

theorem Result.early (prev : ExS Gen.prog s a (ret 0) t) :
    Result q s (.seq a b) none := ⟨t,ExS.seq_ret prev⟩

def reframe (c : Cur) (x : Block) := {c with r := x.drop 24}

theorem headEq (c : Cur) (x : Block) (same : x.take 32 = c.b.take 32) :
    (reframe c x).b = x ∧ (x.drop 24).take 8 = c.r.take 8 := by
  let h := encodeLE 4 c.x.buf ++ encodeLE 4 c.v ++ encodeLE 4 c.z ++
    encodeLE 4 c.x.count ++ encodeLE 8 c.x.pos
  have len : h.length = 24 := by simp [h,encodeLE_length]
  have pre : x.take 24 = h := by
    have ht : x.take 24 = c.b.take 24 := by
      simpa [List.take_take] using congrArg (List.take 24) same
    rw [ht]
    change (h ++ c.r).take 24 = h
    rw [← len,List.take_left]
  constructor
  · change h ++ x.drop 24 = x
    rw [← pre,List.take_append_drop]
  · have eq := congrArg (List.drop 24) same
    change (x.take 32).drop 24 = ((h ++ c.r).take 32).drop 24 at eq
    rw [List.drop_take,List.drop_take,show (h ++ c.r).drop 24 = c.r by rw [← len,List.drop_left]] at eq
    exact eq

theorem Frame.reframe (f : Frame q s c) (x : Block)
    (mem : t.mem = s.mem.upd q.sb x) (sz : x.length = 1088) (same : x.take 32 = c.b.take 32)
    (ro : t.ro = false) (l0 : t.locals 0 = s.locals 0)
    (l1 : t.locals 1 = s.locals 1) (l2 : t.locals 2 = s.locals 2) :
    Frame q t (Dyn.reframe c x) := by
  obtain ⟨eq,mark⟩ := headEq c x same
  refine ⟨by rw [mem,Mem.upd_same,eq],?_,ro,l0.trans f.l0,l1.trans f.l1,l2.trans f.l2,
    f.live,by simp [Dyn.reframe,sz],mark.trans f.mark,f.rem⟩
  intro j ne
  rw [mem,Mem.upd_ne _ _ ne,f.keep j ne]

def finish (p : Build.Sizes) (c : Cur) : Option Cur :=
  if Build.valid p c.a then
    some (reframe c (Build.build (Build.second p c.a) p.d (Build.build c.a p.l c.b).2).2)
  else none

def tailStmt := Build.suffix 15 Gen.ni_inflate_dynamic.body

theorem finishRun (f : Frame q s c) (a : Args p s) (sm : Small c (total p)) :
    Result q s tailStmt (finish p c) := by
  obtain ⟨u,x,run,mem,sz,same,post⟩ := Build.ni_inflate_dynamic_end s q.sb c.b p c.a
    f.ms f.size f.ro f.l0 a.l4 a.l5 (fun _ _ => rfl) sm
  unfold finish
  cases h : Build.valid p c.a with
  | false =>
    simp only [h,Bool.false_eq_true,ite_false] at run
    exact ⟨u,run⟩
  | true =>
    simp only [h,ite_true] at run
    obtain ⟨ro,loc,eq,_,_⟩ := post h
    simp only [ite_true,← eq]
    exact ⟨u,run,f.reframe x mem sz same ro (loc 0 (by decide)) (loc 1 (by decide)) (loc 2 (by decide))⟩

def expandAll (q : Ctx) (p : Build.Sizes) (c : Cur) : Option Cur :=
  match lengths q p (total p+1) 0 c with
  | none => none
  | some y => finish p y

def restStmt := Build.suffix 13 Gen.ni_inflate_dynamic.body

theorem restRun (f : Frame q s c) (a : Args p s) : Result q s restStmt (expandAll q p c) := by
  obtain ⟨t,h⟩ := lengthsRun (total p+1) (f.set 7 (.int u64 0) (by decide))
    (p := p) ⟨a.l4,a.l5⟩ (i := 0) rfl (by omega) (by simp [Small]) (by omega)
  refine Result.seq (t := set s 7 (.int u64 0)) (ExS.set (EvE.cast (EvE.const _) rfl)) ?_
  unfold expandAll
  cases eq : lengths q p (total p+1) 0 c with
  | none =>
    rw [eq] at h
    exact Result.early h
  | some y =>
    rw [eq] at h
    obtain ⟨loop,ft,at',sm⟩ := h
    exact Result.seq loop (finishRun ft at' sm)

end NANO.C.Proofs.Inflate.Dyn
