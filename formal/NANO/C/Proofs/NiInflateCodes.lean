import NANO.C.Proofs.NiInflateCodesLiteral
namespace NANO.C.Proofs.Inflate.Codes
open NANO NANO.C
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000
variable {q : Context} {s : State} {c : Cursor}

def action : Stmt := .ite (.bin .lt (some i32) symExpr (.const (.int i32 256))) literalStmt
  (.ite (.bin .eq (some i32) symExpr (.const (.int i32 256))) (.ret (some (.const (.int i32 1)))) lenStmt)

def emit (q : Context) (c : Cursor) : Option Cursor :=
  if c.sym < 256 then literal c else lengthPair q c

theorem branch (f : Frame q s c) (sm : c.sym < 65536) :
    if c.sym = 256 then ExS Gen.prog s action (ret 1) s else
      Work q s action (emit q c) (remaining q.d c.x) := by
  have cmp : evalBin .lt (some i32) (.int i32 c.sym) (.int i32 256) =
      .ok (boolVal (decide (c.sym < 256))) := by
    rw [bin_i32_lt,toInt_i32_small (by omega),toInt_i32_small (by decide)]
    simp only [Int.ofNat_lt]
  have g := EvE.bin (f.symbol sm) (EvE.const _) cmp
  have eq := EvE.bin (f.symbol sm) (EvE.const _) (gif_bin_i32_eq_small _ 256 (by omega) (by decide))
  by_cases small : c.sym < 256
  · rw [ite_eq_right (by omega : c.sym ≠ 256),emit,ite_eq_left small]
    rw [decide_eq_true small] at g
    obtain ⟨t,h⟩ := literalRun f small
    refine ⟨t,?_⟩
    cases e : literal c with
    | none =>
      rw [e] at h
      exact ExS.ite g (truthy_boolVal true) h
    | some u =>
      rw [e] at h
      exact ⟨ExS.ite g (truthy_boolVal true) h.1,h.2⟩
  rw [decide_eq_false small] at g
  split
  next done =>
    rw [decide_eq_true done] at eq
    exact ExS.ite g (truthy_boolVal false) (ExS.ite eq (truthy_boolVal true) (ExS.ret (EvE.const _)))
  next other =>
    rw [decide_eq_false other] at eq
    rw [emit,ite_eq_right small]
    obtain ⟨t,h⟩ := lengthRun f sm (by omega)
    refine ⟨t,?_⟩
    cases e : lengthPair q c with
    | none =>
      rw [e] at h
      exact ExS.ite g (truthy_boolVal false) (ExS.ite eq (truthy_boolVal false) h)
    | some u =>
      rw [e] at h
      exact ⟨ExS.ite g (truthy_boolVal false) (ExS.ite eq (truthy_boolVal false) h.1),h.2⟩

def run (q : Context) : Nat → Cursor → Option Cursor
  | 0,_ => none
  | k+1,c =>
    match nextSymbol q lit c with
    | none => none
    | some u =>
      if u.sym = 256 then some u else
        match emit q u with
        | none => none
        | some y => run q k y

def Result (q : Context) (s : State) (ans : Option Cursor) (budget : Nat) :=
  ∃ t, match ans with
  | none => ExS Gen.prog s Gen.ni_inflate_codes.body (ret 0) t
  | some u => ExS Gen.prog s Gen.ni_inflate_codes.body (ret 1) t ∧ Frame q t u ∧
      remaining q.d u.x < budget

theorem loop (fuel : Nat) (f : Frame q s c) (bound : remaining q.d c.x < fuel) :
    Result q s (run q fuel c) (remaining q.d c.x) := by
  induction fuel generalizing c s with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨u,call,h⟩ := readSym f lit (.inl rfl)
    have always : truthy (.int i32 1) = .ok true := rfl
    rw [run]
    cases eq : nextSymbol q lit c with
    | none =>
      rw [eq] at h
      exact ⟨u,ExS.loop_ret (ExS.ite (EvE.const _) always
        (ExS.seq call (ExS.seq_ret h)))⟩
    | some y =>
      rw [eq] at h
      obtain ⟨ok,fu,⟨sm,lt⟩,_⟩ := h
      have step := branch fu sm
      simp only
      by_cases done : y.sym = 256
      · rw [ite_eq_left done] at step ⊢
        exact ⟨u,ExS.loop_ret (ExS.ite (EvE.const _) always
          (ExS.seq call (ExS.seq ok step))),fu,lt⟩
      rw [ite_eq_right done] at step ⊢
      obtain ⟨v,hv⟩ := step
      cases e : emit q y with
      | none =>
        rw [e] at hv
        exact ⟨v,ExS.loop_ret (ExS.ite (EvE.const _) always
          (ExS.seq call (ExS.seq ok hv)))⟩
      | some z =>
        rw [e] at hv
        obtain ⟨out,fv,rem⟩ := hv
        obtain ⟨t,ht⟩ := ih fv (by omega)
        refine ⟨t,?_⟩
        simp only
        cases finish : run q fuel z with
        | none =>
          rw [finish] at ht
          exact ExS.loop_next (ExS.ite (EvE.const _) always (ExS.seq call (ExS.seq ok out)))
            (Or.inl rfl) ExS.skip ht
        | some endState =>
          rw [finish] at ht
          obtain ⟨last,ft,less⟩ := ht
          exact ⟨ExS.loop_next (ExS.ite (EvE.const _) always (ExS.seq call (ExS.seq ok out)))
            (Or.inl rfl) ExS.skip last,ft,by omega⟩

def entry (q : Context) : State :=
  ⟨frameLocals Gen.ni_inflate_codes.params [.ptr q.sb 0,.ptr q.db q.before.length,
    .int u64 q.d.length,.ptr q.ob 0,.int u64 q.cap],q.m,false⟩

theorem ni_inflate_codes_exs (q : Context) (c : Cursor) (live : Live q.d c.x)
    (sc : q.m q.sb = some (c.blk q)) (out : q.m q.ob = some (c.pre ++ c.rest))
    (cap : c.pre.length+c.rest.length = q.cap) :
    Result q (entry q) (run q (remaining q.d c.x+1) c) (remaining q.d c.x) :=
  loop _ ⟨sc,out,by intros; rfl,rfl,rfl,rfl,rfl,rfl,rfl,live,cap⟩ (by omega)
end NANO.C.Proofs.Inflate.Codes
