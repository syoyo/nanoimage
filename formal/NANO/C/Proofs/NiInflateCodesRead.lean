import NANO.C.Proofs.NiInflateCodesState
namespace NANO.C.Proofs.Inflate.Codes
open NANO NANO.C
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def lit : Table := ⟨40,104,288⟩
def dist : Table := ⟨72,680,32⟩

def symStmt (a : Table) : Stmt := .call (some 5) 56
  [.var 0,.var 1,.var 2,.field (.var 0) (24+a.counts),.field (.var 0) (24+a.symbols),
    .cast u64 (.const (.int u32 a.cap)),.field (.var 0) 8]

def nextSymbol (q : Context) (a : Table) (c : Cursor) : Option Cursor := do
  let (z,v,y) ← symbol q.d (c.r q) a 15 1 0 0 0 c.x
  return {c with sym := z,val := v,x := y}

def bitsStmt (j : Nat) : Stmt := .call (some 5) 54
  [.var 0,.var 1,.var 2,.cast u32 (.var j),.field (.var 0) 4]

def nextBits (q : Context) (k : Nat) (c : Cursor) : Option Cursor := do
  let (v,y) ← readBits q.d k c.x
  return {c with val := v,x := y}

def Checked (q : Context) (s : State) (stmt : Stmt) (result : Option Cursor)
    (P : Cursor → Prop) : Prop :=
  ∃ t, ExS Gen.prog s stmt .normal t ∧
    match result with
    | none => ExS Gen.prog t check (ret 0) t
    | some u => ExS Gen.prog t check .normal t ∧ Frame q t u ∧ P u ∧
        ∀ j, 6 ≤ j → t.locals j = s.locals j

variable {q : Context} {s : State} {c : Cursor}

theorem readSym (f : Frame q s c) (a : Table) (which : a = lit ∨ a = dist) :
    Checked q s (symStmt a) (nextSymbol q a c)
      (fun u => u.sym < 65536 ∧ remaining q.d u.x < remaining q.d c.x) := by
  have tc : a.counts+32 ≤ (c.r q).length := by rw [rsize]; rcases which with rfl|rfl <;> decide
  have ts : a.symbols+a.cap*2 ≤ (c.r q).length := by rw [rsize]; rcases which with rfl|rfl <;> decide
  have ac : a.cap < 2^32 := by rcases which with rfl|rfl <;> decide
  obtain ⟨w,code,run,res⟩ := ni_inflate_decode_exs q.before q.after q.d (c.r q) a q.db q.sb
    c.val c.sym s.mem c.x q.ds q.size tc ts f.input f.sc f.live.pos f.live.cnt f.live.buf
  rw [rsize] at tc ts
  have args : EvArgs Gen.prog s [.var 0,.var 1,.var 2,.field (.var 0) (24+a.counts),
      .field (.var 0) (24+a.symbols),.cast u64 (.const (.int u32 a.cap)),.field (.var 0) 8]
      [.ptr q.sb 0,.ptr q.db q.before.length,.int u64 q.d.length,.ptr q.sb (24+a.counts),
       .ptr q.sb (24+a.symbols),.int u64 a.cap,.ptr q.sb 8] :=
    EvArgs.cons (EvE.var f.l0) (EvArgs.cons (EvE.var f.l1) (EvArgs.cons (EvE.var f.l2)
      (EvArgs.cons (addr f.l0 f.sc _ (by rw [bsize]; omega))
        (EvArgs.cons (addr f.l0 f.sc _ (by rw [bsize]; omega))
          (EvArgs.cons (EvE.cast (EvE.const _) (u32_u64_cast _ ac))
            (EvArgs.cons (addr f.l0 f.sc _ (by simp)) EvArgs.nil))))))
  have call := ExS.call_dst (d := 5) args
    (show Gen.prog 56 = some Gen.ni_inflate_decode from rfl) rfl
    (by rw [f.ro]; exact run : ExS Gen.prog
      ⟨frameLocals Gen.ni_inflate_decode.params
        [.ptr q.sb 0,.ptr q.db q.before.length,.int u64 q.d.length,.ptr q.sb (24+a.counts),
         .ptr q.sb (24+a.symbols),.int u64 a.cap,.ptr q.sb 8],s.mem,s.ro⟩
      Gen.ni_inflate_decode.body (ret code) w)
  refine ⟨_,call,?_⟩
  unfold nextSymbol
  cases eq : symbol q.d (c.r q) a 15 1 0 0 0 c.x with
  | none =>
    rw [eq] at res
    have h : code = 0 := res
    subst code
    exact checkBad rfl
  | some p =>
    obtain ⟨z,v,y⟩ := p
    rw [eq] at res
    obtain ⟨rfl,mu⟩ := res
    obtain ⟨ly,hz,_,less,_⟩ := symbol_progress _ _ _ _ _ _ _ _ _ _ _ _ f.live eq
    refine ⟨checkOk rfl,f.update w y v z ly mu,⟨hz,less⟩,?_⟩
    intro j hj
    simp [Locals.upd,show j ≠ 5 by omega]

theorem readExtra (f : Frame q s c) (j k : Nat) (sm : k ≤ 13)
    (lk : s.locals j = some (.int i32 k)) :
    Checked q s (bitsStmt j) (nextBits q k c)
      (fun u => u.val < 2^k ∧ remaining q.d u.x ≤ remaining q.d c.x) := by
  obtain ⟨w,code,run,res⟩ := ni_inflate_bits_exs q.before q.after s.mem q.db q.sb q.d k
    c.val c.sym (c.r q) c.x f.input f.sc q.ds q.size (by omega) f.live.pos f.live.cnt f.live.buf
  have cast : evalCast u32 (.int i32 k) = .ok (.int u32 k) := by
    change Res.ok (Val.int u32 (u32.wrap (i32.toInt k))) = _
    rw [toInt_i32_small (by omega)]
    simp [IntTy.wrap,u32,IntTy.modulus,Int.emod_eq_of_lt (Int.natCast_nonneg k) (by omega : (k : Int) < 4294967296)]
  have args : EvArgs Gen.prog s [.var 0,.var 1,.var 2,.cast u32 (.var j),.field (.var 0) 4]
      [.ptr q.sb 0,.ptr q.db q.before.length,.int u64 q.d.length,.int u32 k,.ptr q.sb 4] :=
    EvArgs.cons (EvE.var f.l0) (EvArgs.cons (EvE.var f.l1) (EvArgs.cons (EvE.var f.l2)
      (EvArgs.cons (EvE.cast (EvE.var lk) cast)
        (EvArgs.cons (addr f.l0 f.sc _ (by simp)) EvArgs.nil))))
  have call := ExS.call_dst (d := 5) args
    (show Gen.prog 54 = some Gen.ni_inflate_bits from rfl) rfl
    (by rw [f.ro]; exact run : ExS Gen.prog
      ⟨frameLocals Gen.ni_inflate_bits.params
        [.ptr q.sb 0,.ptr q.db q.before.length,.int u64 q.d.length,.int u32 k,.ptr q.sb 4],s.mem,s.ro⟩
      Gen.ni_inflate_bits.body (ret code) w)
  refine ⟨_,call,?_⟩
  unfold nextBits
  cases eq : readBits q.d k c.x with
  | none =>
    rw [eq] at res
    have h : code = 0 := res
    subst code
    exact checkBad rfl
  | some pair =>
    obtain ⟨v,y⟩ := pair
    rw [eq] at res
    obtain ⟨rfl,mu⟩ := res
    obtain ⟨ly,hv,rem⟩ := read_progress _ _ _ _ _ (by omega) f.live eq
    refine ⟨checkOk rfl,f.update w y v c.sym ly mu,⟨hv,by dsimp; omega⟩,?_⟩
    intro i hi
    simp [Locals.upd,show i ≠ 5 by omega]
end NANO.C.Proofs.Inflate.Codes
