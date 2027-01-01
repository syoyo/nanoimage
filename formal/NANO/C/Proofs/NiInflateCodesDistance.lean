import NANO.C.Proofs.NiInflateCodesCopy
namespace NANO.C.Proofs.Inflate.Codes
open NANO NANO.C
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
variable {q : Context} {s u : State} {c : Cursor} {a b : Stmt} {r : Option Cursor} {n m : Nat}

theorem Work.seq (prev : ExS Gen.prog s a .normal u) (next : Work q u b r n) :
    Work q s (.seq a b) r n := by
  obtain ⟨t,h⟩ := next
  cases r with
  | none => exact ⟨t,ExS.seq prev h⟩
  | some y => exact ⟨t,ExS.seq prev h.1,h.2⟩

theorem Work.early (prev : ExS Gen.prog s a (ret 0) u) :
    Work q s (.seq a b) none n := ⟨u,ExS.seq_ret prev⟩

theorem Work.weaken (w : Work q s a r n) (le : n ≤ m) : Work q s a r m := by
  obtain ⟨t,h⟩ := w
  cases r with
  | none => exact ⟨t,h⟩
  | some y => exact ⟨t,h.1,h.2.1,Nat.le_trans h.2.2 le⟩

def dStmt : Stmt := .seq (.ite (.bin .ge (some i32) symExpr (.const (.int i32 30))) fail .skip)
  (.seq (.call (some 8) 59 [symExpr]) (.seq (.call (some 11) 60 [symExpr])
    (.seq (adjust 8 11) copyStmt)))

def distance (q : Context) (c : Cursor) (len : Nat) : Option Cursor :=
  if c.sym ≥ 30 then none else
    match extend q c (db c.sym) (de c.sym) with
    | none => none
    | some (d,y) => copy y len d

theorem distanceRun (f : Frame q s c) (sm : c.sym < 65536)
    (len : Nat) (ll : s.locals 7 = some (.int i32 len)) (bound : len ≤ 258) :
    Work q s dStmt (distance q c len) (remaining q.d c.x) := by
  have guard := EvE.bin (f.symbol sm) (EvE.const _) (gif_bin_i32_ge_small c.sym 30 (by omega) (by decide))
  unfold distance dStmt
  by_cases bad : c.sym ≥ 30
  · rw [ite_eq_left bad]
    rw [decide_eq_true bad] at guard
    exact Work.early (ExS.ite guard (truthy_boolVal true) (ExS.ret (EvE.const _)))
  rw [ite_eq_right bad]
  rw [decide_eq_false bad] at guard
  have hi : c.sym < 30 := by omega
  obtain ⟨pos,small,fit⟩ := distBound c.sym hi
  obtain ⟨base,extra⟩ := distLookup f hi
  refine Work.seq (ExS.ite guard (truthy_boolVal false) ExS.skip) (Work.seq base (Work.seq extra ?_))
  have fu := (f.set 8 (.int i32 (db c.sym)) (by decide)).set 11 (.int i32 (de c.sym)) (by decide)
  have pow := Nat.pow_pos (a := 2) (n := de c.sym) (by decide)
  obtain ⟨t,h⟩ := adjusted fu 8 11 (db c.sym) (de c.sym) (by decide) small (by omega) rfl rfl
  cases eq : extend q c (db c.sym) (de c.sym) with
  | none =>
    rw [eq] at h
    exact Work.early h
  | some pair =>
    obtain ⟨d,y⟩ := pair
    rw [eq] at h
    obtain ⟨run,ft,ld,lo,up,rem,loc⟩ := h
    exact Work.seq run ((copyRun ft len d bound (by omega) (by omega)
      ((loc 7 (by decide) (by decide)).trans ll) ld).weaken rem)

def readDist (q : Context) (c : Cursor) (len : Nat) : Option Cursor :=
  match nextSymbol q dist c with
  | none => none
  | some u => distance q u len

def readDistStmt : Stmt := .seq (symStmt dist) (.seq check dStmt)

theorem readDistRun (f : Frame q s c) (len : Nat) (ll : s.locals 7 = some (.int i32 len))
    (bound : len ≤ 258) :
    Work q s readDistStmt (readDist q c len) (remaining q.d c.x) := by
  obtain ⟨u,call,res⟩ := readSym f dist (.inr rfl)
  unfold readDistStmt readDist
  refine Work.seq call ?_
  cases eq : nextSymbol q dist c with
  | none =>
    rw [eq] at res
    exact Work.early res
  | some y =>
    rw [eq] at res
    obtain ⟨ok,fu,⟨sm,lt⟩,loc⟩ := res
    exact Work.seq ok ((distanceRun fu sm len ((loc 7 (by decide)).trans ll) bound).weaken (Nat.le_of_lt lt))
end NANO.C.Proofs.Inflate.Codes
