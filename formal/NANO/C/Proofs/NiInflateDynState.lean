import NANO.C.Proofs.NiInflateCodes
import NANO.C.Proofs.NiInflateDynamicEnd
namespace NANO.C.Proofs.Inflate.Dyn
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

structure Ctx where
  m : Mem
  db : Nat
  sb : Nat
  pre : Block
  d : Block
  post : Block
  input : m db = some (pre ++ d ++ post)
  size : d.length < 2^64
  ne : db ≠ sb
  mark : Block
  budget : Nat

structure Cur where
  x : Bits
  v : Nat
  z : Nat
  r : Block

def Cur.b (c : Cur) := scratch c.x.buf c.v c.z c.x.count c.x.pos c.r
def Cur.a (c : Cur) (j : Nat) := byteAt c.b (768+j)
def Small (c : Cur) (n : Nat) := ∀ j, j < n → c.a j < 16

structure Frame (q : Ctx) (s : State) (c : Cur) : Prop where
  ms : s.mem q.sb = some c.b
  keep : ∀ b, b ≠ q.sb → s.mem b = q.m b
  ro : s.ro = false
  l0 : s.locals 0 = some (.ptr q.sb 0)
  l1 : s.locals 1 = some (.ptr q.db q.pre.length)
  l2 : s.locals 2 = some (.int u64 q.d.length)
  live : Live q.d c.x
  len : c.r.length = 1064
  mark : c.r.take 8 = q.mark
  rem : remaining q.d c.x ≤ q.budget

variable {q : Ctx} {s : State} {c : Cur}

theorem Frame.size (f : Frame q s c) : c.b.length = 1088 := by simp [Cur.b,f.len]
theorem Frame.input (f : Frame q s c) : s.mem q.db = some (q.pre ++ q.d ++ q.post) :=
  (f.keep _ q.ne).trans q.input
theorem Frame.mem (f : Frame q s c) : s.mem = q.m.upd q.sb c.b := by
  funext i
  by_cases eq : i = q.sb
  · subst i; rw [f.ms,Mem.upd_same]
  · rw [Mem.upd_ne _ _ eq,f.keep i eq]
theorem Frame.fixed (f : Frame q s c) : Build.FixedState q.m q.sb s c.b :=
  ⟨f.mem,f.size,f.ro,f.l0⟩

abbrev set := Build.setL
theorem Frame.set (f : Frame q s c) (j : Nat) (v : Val) (hj : 3 ≤ j) :
    Frame q (Dyn.set s j v) c := by
  refine ⟨f.ms,f.keep,f.ro,?_,?_,?_,f.live,f.len,f.mark,f.rem⟩
  all_goals simp [Dyn.set,Build.setL,Locals.upd,show 0 ≠ j by omega,show 1 ≠ j by omega,
    show 2 ≠ j by omega,f.l0,f.l1,f.l2]

theorem Frame.value (f : Frame q s c) (sm : c.v < 2^32) :
    EvE Gen.prog s (.load (.int u32) (.field (.var 0) 4)) (.int u32 c.v) :=
  EvE.load (addr f.l0 f.ms _ (by rw [f.size]; decide)) (ld32 f.ms _ _ (by rw [f.size]; decide) rfl sm)

theorem Frame.symbol (f : Frame q s c) (sm : c.z < 65536) :
    EvE Gen.prog s Codes.symExpr (.int i32 c.z) := by
  refine EvE.load (addr f.l0 f.ms _ (by rw [f.size]; decide)) ?_
  rw [load_int_some _ _ _ _ _ f.ms (by rw [f.size]; decide)]
  change Res.ok (Val.int i32 (decodeLE (encodeLE 4 c.z))) = _
  rw [decodeLE_encodeLE,Nat.mod_eq_of_lt (by omega)]

def write (c : Cur) (i v : Nat) := {c with r := c.r.set (744+i) v.toUInt8}
def save (s : State) (q : Ctx) (c : Cur) := {s with mem := s.mem.upd q.sb c.b}

theorem write_eq (i v : Nat) : (write c i v).b = c.b.set (768+i) v.toUInt8 := by
  unfold Cur.b scratch
  rw [List.set_append_right _ _ (by simp [encodeLE_length]; omega)]
  simp [write,encodeLE_length,show 768+i-24 = 744+i by omega]

theorem Frame.write (f : Frame q s c) (i v : Nat) :
    Frame q (save s q (Dyn.write c i v)) (Dyn.write c i v) := by
  refine ⟨Mem.upd_same ..,?_,f.ro,f.l0,f.l1,f.l2,f.live,by simp [Dyn.write,f.len],?_,f.rem⟩
  · intro b ne
    dsimp only [save]
    rw [Mem.upd_ne _ _ ne,f.keep b ne]
  · simp only [Dyn.write,List.take_set_of_le (by omega : 8 ≤ 744+i),f.mark]

theorem Frame.put (f : Frame q s c) (i v : Nat) (hi : i < 320) (hv : v < 256) :
    store s.mem (.int u8) (.ptr q.sb (768+i)) (.int u8 v) =
      .ok (s.mem.upd q.sb (Dyn.write c i v).b) := by
  rw [write_eq]
  exact gif_store_u8_set _ _ _ f.ms _ _ (by rw [f.size]; omega) hv

theorem Frame.small (f : Frame q s c) (i v n : Nat) (hi : i < 320)
    (hv : v < 16) (h : Small c n) :
    Small (Dyn.write c i v) n := by
  intro j hj
  unfold Cur.a
  rw [write_eq]
  by_cases eq : i = j
  · subst j
    simp [byteAt,List.getD,List.getElem?_set_self (by rw [f.size]; omega : 768+i < c.b.length),
      Nat.toUInt8,Nat.mod_eq_of_lt (by omega : v < 256),hv]
  · simpa [byteAt,List.getD,List.getElem?_set_ne (by omega : 768+i ≠ 768+j),Cur.a] using h j hj

theorem appendSmall (f : Frame q s c) (i v : Nat) (hi : i < 320)
    (hv : v < 16) (h : Small c i) : Small (write c i v) (i+1) := by
  intro j hj
  by_cases eq : j = i
  · subst j
    simp [Cur.a,write_eq,byteAt,List.getD,List.getElem?_set_self (by rw [f.size]; omega : 768+i < c.b.length),
      Nat.toUInt8,Nat.mod_eq_of_lt (by omega : v < 256),hv]
  · exact f.small i v i hi hv h j (by omega)

end NANO.C.Proofs.Inflate.Dyn
