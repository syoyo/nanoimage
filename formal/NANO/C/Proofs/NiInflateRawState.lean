import NANO.C.Proofs.NiInflateDynamic
import NANO.C.Proofs.NiInflateStored
import NANO.C.Proofs.NiZlibReference
namespace NANO.C.Proofs.Inflate.Raw
open NANO NANO.C
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

structure Ctx where
  m : Mem
  db : Nat
  sb : Nat
  ob : Nat
  word : Nat
  pre : Block
  d : Block
  post : Block
  cap : Nat
  md : m db = some (pre ++ d ++ post)
  size : d.length+65540 < 2^64
  room : cap+65536 < 2^64
  ds : db ≠ sb
  dout : db ≠ ob
  os : ob ≠ sb
  ws : word ≠ sb
  wo : word ≠ ob
  dw : db ≠ word

structure Cur extends Codes.Cursor where
  tail : Block

def Cur.r (c : Cur) := encodeLE 8 c.pre.length ++ c.tail
def Cur.b (c : Cur) := scratch c.x.buf c.val c.sym c.x.count c.x.pos c.r
def Cur.dyn (c : Cur) : Dyn.Cur := ⟨c.x,c.val,c.sym,c.r⟩

def mem (q : Ctx) (c : Cur) := (q.m.upd q.ob (c.pre ++ c.rest)).upd q.sb c.b
def left (q : Ctx) (c : Cur) := remaining q.d c.x

structure Ready (q : Ctx) (m : Mem) (c : Cur) : Prop where
  ms : m q.sb = some c.b
  mo : m q.ob = some (c.pre ++ c.rest)
  keep : ∀ j, j ≠ q.sb → j ≠ q.ob → m j = q.m j
  live : Live q.d c.x
  len : c.tail.length = 1056
  cap : c.pre.length+c.rest.length = q.cap

structure Frame (q : Ctx) (s : State) (c : Cur) : Prop extends Ready q s.mem c where
  ro : s.ro = false
  l0 : s.locals 0 = some (.ptr q.db q.pre.length)
  l1 : s.locals 1 = some (.int u64 q.d.length)
  l2 : s.locals 2 = some (.ptr q.ob 0)
  l3 : s.locals 3 = some (.int u64 q.cap)
  l4 : s.locals 4 = some (.ptr q.word 0)
  l5 : s.locals 5 = some (.ptr q.sb 0)

variable {q : Ctx} {s : State} {c : Cur} {m : Mem}

theorem input (q : Ctx) (c : Cur) : mem q c q.db = some (q.pre ++ q.d ++ q.post) := by
  unfold mem
  rw [Mem.upd_ne _ _ q.ds,Mem.upd_ne _ _ q.dout,q.md]

theorem Ready.eq (f : Ready q m c) : m = mem q c := by
  funext j
  unfold mem
  by_cases js : j = q.sb
  · subst j; rw [Mem.upd_same,f.ms]
  rw [Mem.upd_ne _ _ js]
  by_cases jo : j = q.ob
  · subst j; rw [Mem.upd_same,f.mo]
  rw [Mem.upd_ne _ _ jo,f.keep j js jo]

theorem Ready.input (f : Ready q m c) : m q.db = some (q.pre ++ q.d ++ q.post) :=
  (f.keep _ q.ds q.dout).trans q.md

theorem Ready.size (f : Ready q m c) : c.b.length = 1088 := by
  simp [Cur.b,Cur.r,f.len,encodeLE_length]

theorem Frame.field (f : Frame q s c) (i : Nat) (hi : i ≤ 1088) :
    EvE Gen.prog s (.field (.var 5) i) (.ptr q.sb i) := by
  simpa using (EvE.field (p := Gen.prog) (s := s) (off := i) (EvE.var f.l5)
    (ptrAddN_ok f.ms (by rw [f.size]; omega)))

def value : Expr := .load (.int u32) (.field (.var 5) 4)
theorem Frame.value (f : Frame q s c) (sm : c.val < 2^32) :
    EvE Gen.prog s Raw.value (.int u32 c.val) :=
  EvE.load (f.field 4 (by decide)) (ld32 f.ms _ _ (by rw [f.size]; decide) rfl sm)

def resume (s : State) (t : State) (code : Nat) :=
  {s with mem := t.mem,locals := s.locals.upd 6 (.int i32 code)}
theorem Frame.resume (f : Frame q s c) {y : Cur} (t : State) (code : Nat)
    (r : Ready q t.mem y) : Frame q (Raw.resume s t code) y :=
  ⟨r,f.ro,f.l0,f.l1,f.l2,f.l3,f.l4,f.l5⟩

def ret := Codes.ret
def error (n : Nat) : Stmt := .ret (some (.const (.int i32 n)))
def check (n : Nat) : Stmt := .ite (.un .lnot i32 (.var 6)) (error n) .skip
theorem good (n : Nat) (l : s.locals 6 = some (.int i32 1)) :
    ExS Gen.prog s (check n) .normal s :=
  ExS.ite (EvE.un (EvE.var l) rfl) (truthy_boolVal false) ExS.skip

theorem bad (n : Nat) (l : s.locals 6 = some (.int i32 0)) :
    ExS Gen.prog s (check n) (ret n) s :=
  ExS.ite (EvE.un (EvE.var l) rfl) (truthy_boolVal true) (ExS.ret (EvE.const _))

def BlockRun (q : Ctx) (s : State) (stmt : Stmt) (ans : Option Cur) (budget : Nat) :=
  ∃ t, match ans with
  | none => ExS Gen.prog s stmt (ret 3) t
  | some y => ExS Gen.prog s stmt .normal t ∧ Frame q t y ∧
      t.locals 7 = s.locals 7 ∧ left q y ≤ budget
end NANO.C.Proofs.Inflate.Raw
