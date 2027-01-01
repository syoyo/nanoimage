import NANO.C.Proofs.NiInflateCodesDistance
namespace NANO.C.Proofs.Inflate.Codes
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def lenStmt : Stmt :=
  .seq (.set 6 (.bin .sub (some i32) symExpr (.const (.int i32 257))))
    (.seq (.ite (.bin .ge (some i32) (.var 6) (.const (.int i32 29))) fail .skip)
      (.seq (.call (some 7) 57 [.var 6]) (.seq (.call (some 10) 58 [.var 6])
        (.seq (adjust 7 10) readDistStmt))))

def lengthPair (q : Context) (c : Cursor) : Option Cursor :=
  let i := c.sym-257
  if i ≥ 29 then none else
    match extend q c (lb i) (le i) with
    | none => none
    | some (n,y) => readDist q y n

theorem lengthRun {q : Context} {s : State} {c : Cursor} (f : Frame q s c)
    (sm : c.sym < 65536) (lo : 257 ≤ c.sym) :
    Work q s lenStmt (lengthPair q c) (remaining q.d c.x) := by
  let i := c.sym-257
  let v := set s 6 (.int i32 i)
  have fv : Frame q v c := f.set 6 _ (by decide)
  have li : v.locals 6 = some (.int i32 i) := rfl
  have guard := EvE.bin (p := Gen.prog) (s := v) (EvE.var li) (EvE.const _)
    (gif_bin_i32_ge_small i 29 (by dsimp [i]; omega) (by decide))
  unfold lenStmt
  refine Work.seq (u := v) (ExS.set (EvE.bin (f.symbol sm) (EvE.const _)
    (signedSub _ _ (by omega) lo))) ?_
  change Work _ _ _ (if i ≥ 29 then none else match extend q c (lb i) (le i) with
    | none => none
    | some (n,y) => readDist q y n) _
  by_cases bad : i ≥ 29
  · rw [ite_eq_left bad]
    rw [decide_eq_true bad] at guard
    exact Work.early (ExS.ite guard (truthy_boolVal true) (ExS.ret (EvE.const _)))
  rw [ite_eq_right bad]
  rw [decide_eq_false bad] at guard
  have hi : i < 29 := by omega
  obtain ⟨_,small,fit⟩ := lenBound i hi
  have pow := Nat.pow_pos (a := 2) (n := le i) (by decide)
  obtain ⟨base,extra⟩ := lenLookup fv i hi li
  refine Work.seq (ExS.ite guard (truthy_boolVal false) ExS.skip) (Work.seq base (Work.seq extra ?_))
  have fu := (fv.set 7 (.int i32 (lb i)) (by decide)).set 10 (.int i32 (le i)) (by decide)
  obtain ⟨t,h⟩ := adjusted fu 7 10 (lb i) (le i) (by decide) (by omega) (by omega) rfl rfl
  cases eq : extend q c (lb i) (le i) with
  | none =>
    rw [eq] at h
    exact Work.early h
  | some pair =>
    obtain ⟨n,y⟩ := pair
    rw [eq] at h
    obtain ⟨run,ft,ln,_,up,rem,_⟩ := h
    exact Work.seq run ((readDistRun ft n ln (by omega)).weaken rem)
end NANO.C.Proofs.Inflate.Codes
