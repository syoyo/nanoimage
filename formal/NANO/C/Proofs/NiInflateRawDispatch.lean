import NANO.C.Proofs.NiInflateRawTables
namespace NANO.C.Proofs.Inflate.Raw
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

def tag (n : Nat) : Expr := .bin .eq (some u32) value (.const (.int u32 n))
def dispatchStmt : Stmt := .ite (tag 0) (blockStmt 61) (.ite (tag 1) (setup 62 [.var 5])
  (.ite (tag 2) (setup 64 [.var 5,.var 0,.var 1]) (error 2)))

def finishBlock : Option Cur → Except Nat Cur
  | none => .error 3
  | some c => .ok c

def dispatch (q : Ctx) (c : Cur) : Except Nat Cur :=
  if c.val = 0 then finishBlock (stored q c)
  else if c.val = 1 then finishBlock (codes q (fixed c))
  else if c.val = 2 then finishBlock (dynamic q c)
  else .error 2

def Step (q : Ctx) (s : State) (stmt : Stmt) (ans : Except Nat Cur) (budget : Nat) :=
  ∃ t, match ans with
  | .error n => ExS Gen.prog s stmt (ret n) t ∧ (0 < n ∧ n < 2^31)
  | .ok y => ExS Gen.prog s stmt .normal t ∧ Frame q t y ∧
      t.locals 7 = s.locals 7 ∧ left q y ≤ budget

variable {q : Ctx} {s : State} {c : Cur} {n : Nat} {a b : Stmt} {ans : Except Nat Cur}

theorem Step.branch {e : Expr} {cond : Bool} (g : EvE Gen.prog s e (boolVal cond))
    (next : Step q s (if cond then a else b) ans n) :
    Step q s (.ite e a b) ans n := by
  obtain ⟨t,h⟩ := next
  cases ans with
  | error i => exact ⟨t,ExS.ite g (truthy_boolVal cond) h.1,h.2⟩
  | ok y => exact ⟨t,ExS.ite g (truthy_boolVal cond) h.1,h.2⟩

theorem BlockRun.step {r : Option Cur} (h : BlockRun q s a r n) : Step q s a (finishBlock r) n := by
  obtain ⟨t,ht⟩ := h
  cases r with
  | none => exact ⟨t,ht,by decide⟩
  | some y => exact ⟨t,ht⟩

theorem dispatchRun (f : Frame q s c) (sm : c.val < 4) :
    Step q s dispatchStmt (dispatch q c) (left q c) := by
  have g (i : Nat) : EvE Gen.prog s (tag i) (boolVal (decide (c.val = i))) :=
    EvE.bin (f.value (by omega)) (EvE.const _) rfl
  unfold dispatch dispatchStmt
  refine Step.branch (g 0) ?_
  by_cases z : c.val = 0
  · rw [decide_eq_true z,ite_eq_left z]
    exact (storedRun f).step
  rw [decide_eq_false z,ite_eq_right z]
  refine Step.branch (g 1) ?_
  by_cases one : c.val = 1
  · rw [decide_eq_true one,ite_eq_left one]
    exact (fixedRun f).step
  rw [decide_eq_false one,ite_eq_right one]
  refine Step.branch (g 2) ?_
  by_cases two : c.val = 2
  · rw [decide_eq_true two,ite_eq_left two]
    exact (dynamicRun f).step
  rw [decide_eq_false two,ite_eq_right two]
  exact ⟨s,ExS.ret (EvE.const _),by decide⟩

def bitsStmt (k : Nat) : Stmt :=
  .call (some 6) 54 [.var 5,.var 0,.var 1,.const (.int u32 k),.field (.var 5) 4]
def bits (q : Ctx) (c : Cur) (k : Nat) : Option Cur := do
  let (v,y) ← readBits q.d k c.x
  return {c with x := y,val := v}

theorem read (f : Frame q s c) (k : Nat) (sm : k ≤ 24) :
    ∃ t, ExS Gen.prog s (bitsStmt k) .normal t ∧
      match bits q c k with
      | none => ExS Gen.prog t (check 1) (ret 1) t
      | some y => ExS Gen.prog t (check 1) .normal t ∧ Frame q t y ∧
          y.val < 2^k ∧ left q y + k = left q c ∧ t.locals 7 = s.locals 7 := by
  obtain ⟨u,n,run,h⟩ := ni_inflate_bits_exs q.pre q.post s.mem q.db q.sb q.d k c.val c.sym c.r c.x
    f.input f.ms q.ds (by have := q.size; omega) sm f.live.pos f.live.cnt f.live.buf
  have args : EvArgs Gen.prog s [.var 5,.var 0,.var 1,.const (.int u32 k),.field (.var 5) 4]
      [.ptr q.sb 0,.ptr q.db q.pre.length,.int u64 q.d.length,.int u32 k,.ptr q.sb 4] :=
    EvArgs.cons (EvE.var f.l5) (EvArgs.cons (EvE.var f.l0) (EvArgs.cons (EvE.var f.l1)
      (EvArgs.cons (EvE.const _) (EvArgs.cons (f.field 4 (by decide)) EvArgs.nil))))
  have call := ExS.call_dst (d := 6) args (show Gen.prog 54 = some Gen.ni_inflate_bits from rfl)
    rfl (by rw [f.ro]; exact run : ExS Gen.prog ⟨frameLocals Gen.ni_inflate_bits.params
      [.ptr q.sb 0,.ptr q.db q.pre.length,.int u64 q.d.length,.int u32 k,.ptr q.sb 4],s.mem,s.ro⟩
      Gen.ni_inflate_bits.body (ret n) u)
  refine ⟨resume s u n,call,?_⟩
  unfold bits
  cases eq : readBits q.d k c.x with
  | none =>
    rw [eq] at h
    have z : n = 0 := h
    subst n
    exact bad _ rfl
  | some pair =>
    obtain ⟨v,y⟩ := pair
    rw [eq] at h
    obtain ⟨rfl,mu⟩ := h
    obtain ⟨ly,hv,rem⟩ := read_progress _ _ _ _ _ sm f.live eq
    refine ⟨good _ rfl,f.resume u 1 ?_,hv,rem,rfl⟩
    refine ⟨?_,?_,?_,ly,f.len,f.cap⟩
    · rw [mu,Mem.upd_same]; rfl
    · rw [mu,Mem.upd_ne _ _ q.os]; exact f.mo
    · intro j js jo
      rw [mu,Mem.upd_ne _ _ js,f.keep j js jo]
end NANO.C.Proofs.Inflate.Raw
