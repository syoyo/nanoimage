import NANO.C.Proofs.NiInflateCodesLength
namespace NANO.C.Proofs.Inflate.Codes
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def literalStmt : Stmt := .seq (.ite (.bin .ge (some u64) outputPos (.var 4)) fail .skip)
  (.seq (.store (.int u8) (.index (.var 3) outputPos 1) (.cast u8 symExpr))
    (.store (.int u64) (.field (.var 0) 24) (.cast u64 (.bin .add (some u64)
      (.cast u64 outputPos) (.cast u64 (.cast u64 (.const (.int u32 1))))))))

def push (c : Cursor) := {c with pre := c.pre ++ [c.sym.toUInt8],rest := c.rest.drop 1}
def literal (c : Cursor) : Option Cursor := if c.rest.length = 0 then none else some (push c)

theorem literalRun {q : Context} {s : State} {c : Cursor} (f : Frame q s c)
    (sm : c.sym < 256) :
    Work q s literalStmt (literal c) (remaining q.d c.x) := by
  have cap := f.cap
  have room := q.room
  have guard := EvE.bin f.pos (EvE.var f.l4) (bin_u64_ge _ _)
  unfold literal literalStmt
  by_cases short : c.rest.length = 0
  · rw [ite_eq_left short]
    rw [decide_eq_true (by omega : c.pre.length ≥ q.cap)] at guard
    exact Work.early (ExS.ite guard (truthy_boolVal true) (ExS.ret (EvE.const _)))
  rw [ite_eq_right short]
  rw [decide_eq_false (by omega : ¬ c.pre.length ≥ q.cap)] at guard
  refine Work.seq (ExS.ite guard (truthy_boolVal false) ExS.skip) ?_
  let b := (push c).pre ++ (push c).rest
  let u := {s with mem := s.mem.upd q.ob b}
  let t := {u with mem := u.mem.upd q.sb ((push c).blk q)}
  have bo : c.pre.length+1 ≤ (c.pre ++ c.rest).length := by simp; omega
  have st : store s.mem (.int u8) (.ptr q.ob (0+c.pre.length*1)) (.int u8 c.sym) =
      .ok (s.mem.upd q.ob b) := by
    rw [Nat.mul_one,Nat.zero_add,gif_store_u8 _ _ _ f.out _ _ bo sm]
    have enc : encodeLE 1 c.sym = [c.sym.toUInt8] := by
      simp [encodeLE,Nat.toUInt8,Nat.mod_eq_of_lt sm]
    rw [enc,List.take_left,← List.drop_drop,List.drop_left]
    rfl
  have wr : ExS Gen.prog s (.store (.int u8) (.index (.var 3) outputPos 1)
      (.cast u8 symExpr)) .normal u :=
    ExS.store (EvE.index (EvE.var f.l3) f.pos (ptrAddN_ok f.out (by omega)))
      (EvE.cast (f.symbol (by omega)) (i32_u8_cast _ sm)) f.ro st
  have ms : u.mem q.sb = some (c.blk q) := by
    dsimp only [u]
    rw [Mem.upd_ne _ _ (Ne.symm q.os),f.sc]
  have pos : EvE Gen.prog u outputPos (.int u64 c.pre.length) :=
    EvE.load (addr (s := u) f.l0 ms _ (by simp)) (gif_load_u64 _ _ _ _ _ ms (by simp) rfl (by omega))
  have one : c.pre.length+1 < 2^64 := by omega
  have write : store u.mem (.int u64) (.ptr q.sb 24) (.int u64 (c.pre.length+1)) =
      .ok (u.mem.upd q.sb ((push c).blk q)) := by
    rw [gif_store_u64 _ _ _ ms _ _ (by simp) one]
    simp only [Cursor.blk,push,List.length_append,List.length_cons,List.length_nil,Cursor.r]
    rfl
  refine ⟨t,ExS.seq wr (ExS.store (addr (s := u) f.l0 ms _ (by simp))
    (EvE.cast (EvE.bin (EvE.cast pos (cast64 _ (by omega)))
      (EvE.cast (EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide))) (cast64 1 (by decide)))
      (bin_u64_add _ _ one)) (cast64 _ one)) f.ro write),?_,Nat.le_refl _⟩
  refine ⟨Mem.upd_same ..,?_,?_,f.ro,f.l0,f.l1,f.l2,f.l3,f.l4,f.live,?_⟩
  · dsimp only [t,u]
    rw [Mem.upd_ne _ _ q.os,Mem.upd_same]
  · intro k ks ko
    dsimp only [t,u]
    rw [Mem.upd_ne _ _ ks,Mem.upd_ne _ _ ko,f.keep k ks ko]
  · simp [push]; omega
end NANO.C.Proofs.Inflate.Codes
