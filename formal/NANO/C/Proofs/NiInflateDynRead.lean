import NANO.C.Proofs.NiInflateDynState
namespace NANO.C.Proofs.Inflate.Dyn
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def check : Stmt := .ite (.un .lnot i32 (.var 3)) Codes.fail .skip
def ret := Codes.ret

def bitsStmt (k : Nat) : Stmt := .call (some 3) 54
  [.var 0,.var 1,.var 2,.const (.int u32 k),.field (.var 0) 4]
def symStmt : Stmt := .call (some 3) 56
  [.var 0,.var 1,.var 2,.field (.var 0) 96,.field (.var 0) 704,
    .cast u64 (.const (.int u32 32)),.field (.var 0) 8]

def bits (q : Ctx) (c : Cur) (k : Nat) : Option Cur := do
  let (v,y) ← readBits q.d k c.x
  return {c with v := v,x := y}

def decode (q : Ctx) (c : Cur) : Option Cur := do
  let (z,v,y) ← symbol q.d c.r Codes.dist 15 1 0 0 0 c.x
  return {c with z := z,v := v,x := y}

def Checked (q : Ctx) (s : State) (c : Cur) (stmt : Stmt) (result : Option Cur)
    (P : Cur → Prop) : Prop :=
  ∃ t, ExS Gen.prog s stmt .normal t ∧
    match result with
    | none => ExS Gen.prog t check (ret 0) t
    | some u => ExS Gen.prog t check .normal t ∧ Frame q t u ∧ P u ∧
        u.r = c.r ∧ ∀ j, 4 ≤ j → t.locals j = s.locals j

variable {q : Ctx} {s : State} {c : Cur}

theorem checkOk (l : s.locals 3 = some (.int i32 1)) : ExS Gen.prog s check .normal s :=
  ExS.ite (EvE.un (EvE.var l) rfl) (truthy_boolVal false) ExS.skip

theorem checkBad (l : s.locals 3 = some (.int i32 0)) : ExS Gen.prog s check (ret 0) s :=
  ExS.ite (EvE.un (EvE.var l) rfl) (truthy_boolVal true) (ExS.ret (EvE.const _))

theorem sameA {a b : Cur} (eq : a.r = b.r) : a.a = b.a := by
  have h (v : Cur) (i : Nat) : v.a i = byteAt v.r (744+i) := by
    simp only [Cur.a,Cur.b,scratch,byteAt,List.getD,List.getElem?_append_right
      (by simp [encodeLE_length]; omega :
        (encodeLE 4 v.x.buf ++ encodeLE 4 v.v ++ encodeLE 4 v.z ++
        encodeLE 4 v.x.count ++ encodeLE 8 v.x.pos).length ≤ 768+i)]
    simp [encodeLE_length,show 768+i-24 = 744+i by omega]
  funext i
  rw [h,h,eq]

theorem sameSmall {a b : Cur} {n : Nat} (eq : a.r = b.r) (h : Small b n) : Small a n := by
  unfold Small
  rw [sameA eq]
  exact h

theorem Frame.update (f : Frame q s c) (u : State) (x : Bits) (v z : Nat) (h : Live q.d x)
    (less : remaining q.d x ≤ remaining q.d c.x)
    (mu : u.mem = s.mem.upd q.sb (scratch x.buf v z x.count x.pos c.r)) :
    Frame q {s with mem := u.mem,locals := s.locals.upd 3 (.int i32 1)}
      {c with x := x,v := v,z := z} := by
  refine ⟨?_,?_,f.ro,f.l0,f.l1,f.l2,h,f.len,f.mark,Nat.le_trans less f.rem⟩
  · simp only [mu,Mem.upd_same]; rfl
  · intro b bs
    simp only [mu,Mem.upd_ne _ _ bs,f.keep b bs]

theorem readSym (f : Frame q s c) : Checked q s c symStmt (decode q c) (fun y => y.z < 65536) := by
  let a := Codes.dist
  have tc : a.counts+32 ≤ c.r.length := by rw [f.len]; decide
  have ts : a.symbols+a.cap*2 ≤ c.r.length := by rw [f.len]; decide
  have ac : a.cap < 2^32 := by decide
  obtain ⟨w,code,run,res⟩ := ni_inflate_decode_exs q.pre q.post q.d c.r a q.db q.sb
    c.v c.z s.mem c.x q.ne q.size tc ts f.input f.ms f.live.pos f.live.cnt f.live.buf
  rw [f.len] at tc ts
  have args : EvArgs Gen.prog s [.var 0,.var 1,.var 2,.field (.var 0) (24+a.counts),
      .field (.var 0) (24+a.symbols),.cast u64 (.const (.int u32 a.cap)),.field (.var 0) 8]
      [.ptr q.sb 0,.ptr q.db q.pre.length,.int u64 q.d.length,.ptr q.sb (24+a.counts),
       .ptr q.sb (24+a.symbols),.int u64 a.cap,.ptr q.sb 8] :=
    EvArgs.cons (EvE.var f.l0) (EvArgs.cons (EvE.var f.l1) (EvArgs.cons (EvE.var f.l2)
      (EvArgs.cons (addr f.l0 f.ms _ (by rw [f.size]; omega))
        (EvArgs.cons (addr f.l0 f.ms _ (by rw [f.size]; omega))
          (EvArgs.cons (EvE.cast (EvE.const _) (u32_u64_cast _ ac))
            (EvArgs.cons (addr f.l0 f.ms _ (by rw [f.size]; decide)) EvArgs.nil))))))
  have call := ExS.call_dst (d := 3) args
    (show Gen.prog 56 = some Gen.ni_inflate_decode from rfl) rfl
    (by rw [f.ro]; exact run : ExS Gen.prog
      ⟨frameLocals Gen.ni_inflate_decode.params
        [.ptr q.sb 0,.ptr q.db q.pre.length,.int u64 q.d.length,.ptr q.sb (24+a.counts),
         .ptr q.sb (24+a.symbols),.int u64 a.cap,.ptr q.sb 8],s.mem,s.ro⟩
      Gen.ni_inflate_decode.body (ret code) w)
  refine ⟨_,call,?_⟩
  unfold decode
  cases eq : symbol q.d c.r a 15 1 0 0 0 c.x with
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
    refine ⟨checkOk rfl,f.update w y v z ly (Nat.le_of_lt less) mu,hz,rfl,?_⟩
    intro j hj
    simp [Locals.upd,show j ≠ 3 by omega]

theorem read (f : Frame q s c) (k : Nat) (sm : k ≤ 24) :
    Checked q s c (bitsStmt k) (bits q c k) (fun y => y.v < 2^k) := by
  obtain ⟨w,code,run,res⟩ := ni_inflate_bits_exs q.pre q.post s.mem q.db q.sb q.d k
    c.v c.z c.r c.x f.input f.ms q.ne q.size (by omega) f.live.pos f.live.cnt f.live.buf
  have args : EvArgs Gen.prog s [.var 0,.var 1,.var 2,.const (.int u32 k),.field (.var 0) 4]
      [.ptr q.sb 0,.ptr q.db q.pre.length,.int u64 q.d.length,.int u32 k,.ptr q.sb 4] :=
    EvArgs.cons (EvE.var f.l0) (EvArgs.cons (EvE.var f.l1) (EvArgs.cons (EvE.var f.l2)
      (EvArgs.cons (EvE.const _)
        (EvArgs.cons (addr f.l0 f.ms _ (by rw [f.size]; decide)) EvArgs.nil))))
  have call := ExS.call_dst (d := 3) args
    (show Gen.prog 54 = some Gen.ni_inflate_bits from rfl) rfl
    (by rw [f.ro]; exact run : ExS Gen.prog
      ⟨frameLocals Gen.ni_inflate_bits.params
        [.ptr q.sb 0,.ptr q.db q.pre.length,.int u64 q.d.length,.int u32 k,.ptr q.sb 4],s.mem,s.ro⟩
      Gen.ni_inflate_bits.body (ret code) w)
  refine ⟨_,call,?_⟩
  unfold bits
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
    refine ⟨checkOk rfl,f.update w y v c.z ly (by omega) mu,hv,rfl,?_⟩
    intro i hi
    simp [Locals.upd,show i ≠ 3 by omega]
end NANO.C.Proofs.Inflate.Dyn
