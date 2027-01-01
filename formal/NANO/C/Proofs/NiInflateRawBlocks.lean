import NANO.C.Proofs.NiInflateRawState
namespace NANO.C.Proofs.Inflate.Raw
open NANO NANO.C
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {q : Ctx} {s : State} {c : Cur}

def blockArgs : List Expr := [.var 5,.var 0,.var 1,.var 2,.var 3]
def blockStmt (id : Nat) : Stmt := .seq (.call (some 6) id blockArgs) (check 3)

theorem Frame.args (f : Frame q s c) : EvArgs Gen.prog s blockArgs
    [.ptr q.sb 0,.ptr q.db q.pre.length,.int u64 q.d.length,.ptr q.ob 0,.int u64 q.cap] :=
  EvArgs.cons (EvE.var f.l5) (EvArgs.cons (EvE.var f.l0) (EvArgs.cons (EvE.var f.l1)
    (EvArgs.cons (EvE.var f.l2) (EvArgs.cons (EvE.var f.l3) EvArgs.nil))))

def codesContext (q : Ctx) (c : Cur) (len : c.tail.length = 1056) : Codes.Context :=
  ⟨mem q c,q.db,q.sb,q.ob,q.pre,q.d,q.post,c.tail,q.cap,input q c,
    by have := q.size; omega,by have := q.room; omega,len,q.ds,q.dout,q.os⟩

def codes (q : Ctx) (c : Cur) : Option Cur :=
  if h : c.tail.length = 1056 then
    match Codes.run (codesContext q c h) (left q c+1) c.toCursor with
    | none => none
    | some y => some ⟨y,c.tail⟩
  else none

theorem codesRun (f : Frame q s c) : BlockRun q s (blockStmt 65) (codes q c) (left q c) := by
  let z := codesContext q c f.len
  have ms : z.m z.sb = some (c.toCursor.blk z) := Mem.upd_same ..
  have mo : z.m z.ob = some (c.pre ++ c.rest) := by
    change mem q c q.ob = _
    unfold mem
    rw [Mem.upd_ne _ _ q.os,Mem.upd_same]
  obtain ⟨u,h⟩ := Codes.ni_inflate_codes_exs z c.toCursor f.live ms mo f.cap
  have call (n : Nat) (run : ExS Gen.prog (Codes.entry z) Gen.ni_inflate_codes.body (ret n) u) :
      ExS Gen.prog s (.call (some 6) 65 blockArgs) .normal (resume s u n) := by
    apply ExS.call_dst f.args (show Gen.prog 65 = some Gen.ni_inflate_codes from rfl) rfl
    rw [f.ro,f.toReady.eq]
    exact run
  unfold codes
  rw [dite_eq_left f.len]
  rw [show remaining z.d c.x = left q c from rfl] at h
  rw [show codesContext q c f.len = z from rfl]
  cases eq : Codes.run z (left q c+1) c.toCursor with
  | none =>
    rw [eq] at h
    exact ⟨_,ExS.seq (call 0 h) (bad _ rfl)⟩
  | some y =>
    rw [eq] at h
    obtain ⟨run,fu,less⟩ := h
    refine ⟨_,ExS.seq (call 1 run) (good _ rfl),f.resume u 1 ?_,rfl,Nat.le_of_lt less⟩
    refine ⟨fu.sc,fu.out,?_,fu.live,f.len,fu.cap⟩
    intro j js jo
    exact (fu.keep j js jo).trans (by change mem q c j = _; rw [← f.toReady.eq]; exact f.keep j js jo)

def storeCur (q : Ctx) (c : Cur) : Cur :=
  let i := c.x.pos+4
  let n := rd16le q.d c.x.pos
  ⟨⟨⟨0,0,i+n⟩,c.val,c.sym,c.pre ++ (q.d.drop i).take n,c.rest.drop n⟩,c.tail⟩

def stored (q : Ctx) (c : Cur) : Option Cur := by
  letI : Decidable (storedOK q.d c.x.pos c.rest.length) := by unfold storedOK; infer_instance
  exact if storedOK q.d c.x.pos c.rest.length then some (storeCur q c) else none

theorem storedRun (f : Frame q s c) : BlockRun q s (blockStmt 61) (stored q c) (left q c) := by
  obtain ⟨u,n,run,h⟩ := ni_inflate_stored_exs q.pre q.post c.pre c.rest q.d c.tail q.ob q.sb q.db
    c.val c.sym c.x.pos c.x.buf c.x.count s.mem f.ms f.mo f.input q.os q.ds q.dout f.live.pos q.size
    (by rw [f.cap]; exact q.room)
  rw [f.cap] at run
  have call := ExS.call_dst (d := 6) f.args (show Gen.prog 61 = some Gen.ni_inflate_stored from rfl)
    rfl (by rw [f.ro]; exact run : ExS Gen.prog ⟨frameLocals Gen.ni_inflate_stored.params
      [.ptr q.sb 0,.ptr q.db q.pre.length,.int u64 q.d.length,.ptr q.ob 0,.int u64 q.cap],s.mem,s.ro⟩
      Gen.ni_inflate_stored.body (ret n) u)
  unfold stored
  rcases h with ⟨rfl,badData⟩|⟨rfl,ok,mo,ms,keep⟩
  · rw [ite_eq_right badData]
    exact ⟨_,ExS.seq call (bad _ rfl)⟩
  rw [ite_eq_left ok]
  obtain ⟨_,_,fit,cap⟩ := ok
  have size : ((q.d.drop (c.x.pos+4)).take (rd16le q.d c.x.pos)).length = rd16le q.d c.x.pos := by
    simp; omega
  refine ⟨_,ExS.seq call (good _ rfl),f.resume u 1 ?_,rfl,?_⟩
  · refine ⟨?_,mo,fun j js jo => (keep j jo js).trans (f.keep j js jo),
      ⟨fit,by simp [storeCur],by simp [storeCur]⟩,f.len,?_⟩
    · simpa only [storeCur,Cur.b,Cur.r,List.length_append,size,storedBlock] using ms
    · have := f.cap
      simp only [storeCur,List.length_append,List.length_drop,size]; omega
  · simp only [left,storeCur,remaining]; omega
end NANO.C.Proofs.Inflate.Raw
