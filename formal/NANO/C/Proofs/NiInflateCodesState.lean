import NANO.C.Proofs.NiInflateProgress
import NANO.C.Proofs.NiInflateCopy
import NANO.C.Proofs.NiInflateTables

namespace NANO.C.Proofs.Inflate.Codes
open NANO NANO.C
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

structure Context where
  m : Mem
  db : Nat
  sb : Nat
  ob : Nat
  before : Block
  d : Block
  after : Block
  tail : Block
  cap : Nat
  input : m db = some (before ++ d ++ after)
  size : d.length < 2^64
  room : cap+258 < 2^64
  space : tail.length = 1056
  ds : db ≠ sb
  do' : db ≠ ob
  os : ob ≠ sb

structure Cursor where
  x : Bits
  val : Nat
  sym : Nat
  pre : Block
  rest : Block

def Cursor.r (c : Cursor) (q : Context) := encodeLE 8 c.pre.length ++ q.tail
def Cursor.blk (c : Cursor) (q : Context) :=
  scratch c.x.buf c.val c.sym c.x.count c.x.pos (c.r q)

structure Frame (q : Context) (s : State) (c : Cursor) : Prop where
  sc : s.mem q.sb = some (c.blk q)
  out : s.mem q.ob = some (c.pre ++ c.rest)
  keep : ∀ b, b ≠ q.sb → b ≠ q.ob → s.mem b = q.m b
  ro : s.ro = false
  l0 : s.locals 0 = some (.ptr q.sb 0)
  l1 : s.locals 1 = some (.ptr q.db q.before.length)
  l2 : s.locals 2 = some (.int u64 q.d.length)
  l3 : s.locals 3 = some (.ptr q.ob 0)
  l4 : s.locals 4 = some (.int u64 q.cap)
  live : Live q.d c.x
  cap : c.pre.length+c.rest.length = q.cap

variable {q : Context} {s : State} {c : Cursor}

@[simp] theorem rsize (c : Cursor) (q : Context) : (c.r q).length = 1064 := by
  simp [Cursor.r,encodeLE_length,q.space]
@[simp] theorem bsize (c : Cursor) (q : Context) : (c.blk q).length = 1088 := by
  simp [Cursor.blk]

def set (s : State) (j : Nat) (v : Val) := {s with locals := s.locals.upd j v}

theorem Frame.input (f : Frame q s c) : s.mem q.db = some (q.before ++ q.d ++ q.after) :=
  (f.keep _ q.ds q.do').trans q.input

theorem Frame.set (f : Frame q s c) (j : Nat) (v : Val) (hj : 5 ≤ j) :
    Frame q (Codes.set s j v) c := by
  refine ⟨f.sc,f.out,f.keep,f.ro,?_,?_,?_,?_,?_,f.live,f.cap⟩
  all_goals simp [Codes.set,Locals.upd,show 0 ≠ j by omega,show 1 ≠ j by omega,
    show 2 ≠ j by omega,show 3 ≠ j by omega,show 4 ≠ j by omega,f.l0,f.l1,f.l2,f.l3,f.l4]

theorem Frame.update (f : Frame q s c) (u : State) (x : Bits) (v z : Nat) (h : Live q.d x)
    (mu : u.mem = s.mem.upd q.sb (scratch x.buf v z x.count x.pos (c.r q))) :
    Frame q {s with mem := u.mem,locals := s.locals.upd 5 (.int i32 1)}
      {c with x := x,val := v,sym := z} := by
  refine ⟨?_,?_,?_,f.ro,f.l0,f.l1,f.l2,f.l3,f.l4,h,f.cap⟩
  · simp only [mu,Mem.upd_same]; rfl
  · simp only [mu,Mem.upd_ne _ _ q.os,f.out]
  · intro b bs bo
    simp only [mu,Mem.upd_ne _ _ bs,f.keep b bs bo]

theorem Frame.pos (f : Frame q s c) :
    EvE Gen.prog s (.load (.int u64) (.field (.var 0) 24)) (.int u64 c.pre.length) :=
  EvE.load (addr f.l0 f.sc _ (by simp))
    (gif_load_u64 _ _ _ _ _ f.sc (by simp) rfl (by have := f.cap; have := q.room; omega))

theorem Frame.value (f : Frame q s c) (sm : c.val < 2^32) :
    EvE Gen.prog s (.load (.int u32) (.field (.var 0) 4)) (.int u32 c.val) :=
  EvE.load (addr f.l0 f.sc _ (by simp)) (ld32 f.sc _ _ (by simp) rfl sm)

theorem Frame.symbol (f : Frame q s c) (sm : c.sym < 65536) :
    EvE Gen.prog s (.load (.int i32) (.field (.var 0) 8)) (.int i32 c.sym) := by
  refine EvE.load (addr f.l0 f.sc _ (by simp)) ?_
  rw [load_int_some _ _ _ _ _ f.sc (by rw [bsize]; decide)]
  change Res.ok (Val.int i32 (decodeLE (encodeLE 4 c.sym))) = _
  rw [decodeLE_encodeLE,Nat.mod_eq_of_lt (by omega)]

def check : Stmt := .ite (.un .lnot i32 (.var 5)) (.ret (some (.const (.int i32 0)))) .skip

theorem checkOk (l : s.locals 5 = some (.int i32 1)) : ExS Gen.prog s check .normal s :=
  ExS.ite (EvE.un (EvE.var l) rfl) (truthy_boolVal false) ExS.skip

def ret (i : Nat) : Outcome := .ret (some (.int i32 i))
theorem checkBad (l : s.locals 5 = some (.int i32 0)) : ExS Gen.prog s check (ret 0) s :=
  ExS.ite (EvE.un (EvE.var l) rfl) (truthy_boolVal true) (ExS.ret (EvE.const _))
end NANO.C.Proofs.Inflate.Codes
