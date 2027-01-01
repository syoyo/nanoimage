import NANO.C.Proofs.NiInflateDynRepeat
namespace NANO.C.Proofs.Inflate.Dyn
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def countStmt (k b : Nat) : Stmt :=
  .seq (bitsStmt k) (.seq check (.set 8 (.cast u8 (.bin .add (some u32) (.const (.int u32 b))
    (.load (.int u32) (.field (.var 0) 4))))))

def count (q : Ctx) (c : Cur) (v k b : Nat) : Option (Cur × Nat × Nat) := do
  let y ← bits q c k
  return (y,b+y.v,v)

def Counted (q : Ctx) (p : Build.Sizes) (s : State) (i : Nat) (stmt : Stmt)
    (ans : Option (Cur × Nat × Nat)) : Prop :=
  ∃ t, match ans with
    | none => ExS Gen.prog s stmt (ret 0) t
    | some (y,n,v) => ExS Gen.prog s stmt .normal t ∧ Frame q t y ∧ Args p t ∧
        t.locals 7 = some (.int u64 i) ∧ t.locals 8 = some (.int u8 n) ∧
        t.locals 9 = some (.int u8 v) ∧ 0 < n ∧ n < 256 ∧ v < 16 ∧ Small y i

variable {q : Ctx} {s : State} {c : Cur} {p : Build.Sizes} {i : Nat}
  {ans : Option (Cur × Nat × Nat)} {a b : Stmt}

theorem Counted.seq {u : State} (run : ExS Gen.prog s a .normal u)
    (next : Counted q p u i b ans) : Counted q p s i (.seq a b) ans := by
  obtain ⟨t,h⟩ := next
  cases ans with
  | none => exact ⟨t,ExS.seq run h⟩
  | some pair =>
    obtain ⟨y,n,v⟩ := pair
    exact ⟨t,ExS.seq run h.1,h.2⟩

theorem Counted.branch {e : Expr} {cond : Bool} (g : EvE Gen.prog s e (boolVal cond))
    (next : Counted q p s i (if cond then a else b) ans) :
    Counted q p s i (.ite e a b) ans := by
  obtain ⟨t,h⟩ := next
  cases ans with
  | none => exact ⟨t,ExS.ite g (truthy_boolVal cond) h⟩
  | some pair =>
    obtain ⟨y,n,v⟩ := pair
    exact ⟨t,ExS.ite g (truthy_boolVal cond) h.1,h.2⟩

theorem countRun (f : Frame q s c) (args : Args p s) (v k b : Nat)
    (li : s.locals 7 = some (.int u64 i)) (lv : s.locals 9 = some (.int u8 v))
    (hv : v < 16) (hk : k ≤ 7) (pos : 0 < b) (hb : b ≤ 11) (prev : Small c i) :
    Counted q p s i (countStmt k b) (count q c v k b) := by
  obtain ⟨u,call,h⟩ := read f k (by omega)
  unfold countStmt count
  cases eq : bits q c k with
  | none =>
    rw [eq] at h
    exact ⟨u,ExS.seq call (ExS.seq_ret h)⟩
  | some y =>
    rw [eq] at h
    obtain ⟨ok,fu,sm,eqr,loc⟩ := h
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have add := EvE.bin (EvE.const _) (fu.value (by omega)) (bin_u32_add b y.v (by omega))
    have au := args.keep loc
    refine ⟨set u 8 (.int u8 (b+y.v)),ExS.seq call (ExS.seq ok
      (ExS.set (EvE.cast add (u32_u8_cast _ (by omega))))),fu.set _ _ (by decide),
      ⟨au.l4,au.l5⟩,(loc 7 (by decide)).trans li,rfl,(loc 9 (by decide)).trans lv,
      by omega,by omega,hv,sameSmall eqr prev⟩

def prevStmt : Stmt :=
  .seq (.ite (.bin .eq (some u64) (.var 7) (.cast u64 (.const (.int u32 0)))) Codes.fail .skip)
    (.seq (.set 9 (.load (.int u8) (.index (.field (.var 0) 768)
      (.bin .sub (some u64) (.var 7) (.cast u64 (.const (.int u32 1)))) 1))) (countStmt 2 3))

def previous (q : Ctx) (c : Cur) (i : Nat) :=
  if i = 0 then none else count q c (c.a (i-1)) 2 3

theorem prevRun (f : Frame q s c) (args : Args p s)
    (li : s.locals 7 = some (.int u64 i)) (hi : i < 320) (prev : Small c i) :
    Counted q p s i prevStmt (previous q c i) := by
  have g := EvE.bin (s := s) (p := Gen.prog) (EvE.var li)
    (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide))) (bin_u64_eq i 0)
  unfold previous prevStmt
  by_cases z : i = 0
  · rw [ite_eq_left z]
    rw [decide_eq_true z] at g
    exact ⟨s,ExS.seq_ret (ExS.ite g (truthy_boolVal true) (ExS.ret (EvE.const _)))⟩
  rw [ite_eq_right z]
  rw [decide_eq_false z] at g
  have sub : evalBin .sub (some u64) (.int u64 i) (.int u64 1) = .ok (.int u64 (i-1)) := by
    simp [evalBin,evalBinInt,binInt,intOf,isPtr,u64,show 1 ≤ i by omega]
  have ix := EvE.bin (s := s) (p := Gen.prog) (EvE.var li)
    (EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide))) sub
  have read := load_byte_at _ _ _ f.ms (768+(i-1)) (by rw [f.size]; omega)
  rw [Nat.zero_add,Nat.mul_one] at read
  let v := c.a (i-1)
  have fu := f.set 9 (.int u8 v) (by decide)
  refine Counted.seq (ExS.ite g (truthy_boolVal false) ExS.skip)
    (Counted.seq (ExS.set (EvE.load (EvE.index (addr f.l0 f.ms _ (by rw [f.size]; decide))
      ix (ptrAddN_ok f.ms (by rw [f.size]; omega))) ?_))
      (countRun fu ⟨args.l4,args.l5⟩ v 2 3 li rfl (prev _ (by omega)) (by decide) (by decide)
        (by decide) prev))
  simpa only [Nat.mul_one,v,Cur.a,u8] using read

end NANO.C.Proofs.Inflate.Dyn
