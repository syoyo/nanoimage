import NANO.C.Proofs.NiInflateCodesExtra
namespace NANO.C.Proofs.Inflate.Codes
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def outputPos : Expr := .load (.int u64) (.field (.var 0) 24)
def fail : Stmt := .ret (some (.const (.int i32 0)))
def copyStmt : Stmt :=
  .seq (.ite (.bin .gt (some u64) (.cast u64 (.var 8)) outputPos) fail .skip)
    (.seq (.ite (.bin .gt (some u64) (.bin .add (some u64) outputPos (.cast u64 (.var 7))) (.var 4))
      fail .skip) (.seq (.set 9 (.cast u64 (.const (.int u32 0)))) Gen.ni_inflate_codes_loop0))

def copy (c : Cursor) (len distance : Nat) : Option Cursor :=
  if distance > c.pre.length then none
  else if len > c.rest.length then none
  else some {c with pre := c.pre ++ repeated c.pre distance len,rest := c.rest.drop len}

def Work (q : Context) (s : State) (stmt : Stmt) (result : Option Cursor) (budget : Nat) :=
  ∃ t, match result with
  | none => ExS Gen.prog s stmt (ret 0) t
  | some u => ExS Gen.prog s stmt .normal t ∧ Frame q t u ∧ remaining q.d u.x ≤ budget

theorem copyRun {q : Context} {s : State} {c : Cursor} (f : Frame q s c)
    (n d : Nat) (len : n ≤ 258) (pos : 0 < d) (size : d ≤ 32768)
    (ln : s.locals 7 = some (.int i32 n)) (ld : s.locals 8 = some (.int i32 d)) :
    Work q s copyStmt (copy c n d) (remaining q.d c.x) := by
  have cap := f.cap
  have room := q.room
  have guard := EvE.bin (EvE.cast (EvE.var ld) (i32_u64_cast _ (by omega))) f.pos
    (bin_u64_gt d c.pre.length)
  unfold Work copy
  by_cases bad : d > c.pre.length
  · rw [ite_eq_left bad]
    rw [decide_eq_true bad] at guard
    exact ⟨s,ExS.seq_ret (ExS.ite guard (truthy_boolVal true) (ExS.ret (EvE.const _)))⟩
  rw [ite_eq_right bad]
  rw [decide_eq_false bad] at guard
  have limit := EvE.bin (EvE.bin f.pos (EvE.cast (EvE.var ln) (i32_u64_cast _ (by omega)))
    (bin_u64_add _ _ (by omega))) (EvE.var f.l4) (bin_u64_gt _ _)
  by_cases short : n > c.rest.length
  · rw [ite_eq_left short]
    rw [decide_eq_true (by omega : c.pre.length+n > q.cap)] at limit
    exact ⟨s,ExS.seq (ExS.ite guard (truthy_boolVal false) ExS.skip)
      (ExS.seq_ret (ExS.ite limit (truthy_boolVal true) (ExS.ret (EvE.const _))))⟩
  rw [ite_eq_right short]
  rw [decide_eq_false (by omega : ¬ c.pre.length+n > q.cap)] at limit
  let head := scratch c.x.buf c.val c.sym c.x.count c.x.pos []
  let a := set s 9 (.int u64 0)
  have h : head.length = 24 := by simp [head]
  have ms : a.mem q.sb = some (copyScratch head q.tail (c.pre.length+0)) := by
    simpa [a,set,head,copyScratch,Cursor.blk,Cursor.r,scratch,List.append_assoc] using f.sc
  obtain ⟨t,loop,out,sc,ro,locals,fr⟩ := copy_loop c.pre c.rest head q.tail q.ob q.sb d n pos
    (by omega) (by omega) (by omega) (by omega) (by omega) h q.os a 0 (by omega)
    f.l0 f.l3 ln ld rfl f.ro ms (by simpa [a,set,copied,repeated] using f.out)
  refine ⟨t,ExS.seq (ExS.ite guard (truthy_boolVal false) ExS.skip)
    (ExS.seq (ExS.ite limit (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl)) loop)),?_,Nat.le_refl _⟩
  refine ⟨?_,out,?_,ro,(locals 0 (by decide)).trans f.l0,(locals 1 (by decide)).trans f.l1,
    (locals 2 (by decide)).trans f.l2,(locals 3 (by decide)).trans f.l3,
    (locals 4 (by decide)).trans f.l4,f.live,?_⟩
  · simpa [head,copyScratch,Cursor.blk,Cursor.r,scratch,List.append_assoc] using sc
  · intro b bs bo
    exact (fr b bo bs).trans (f.keep b bs bo)
  · simp; omega
end NANO.C.Proofs.Inflate.Codes
