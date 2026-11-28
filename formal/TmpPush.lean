import NANO.C.Semantics

namespace NANO.C

/-- Push a continuation into the rightmost slot of a sequence tree. -/
def seqPush : Stmt → Stmt → Stmt
  | .seq a b, k => .seq a (seqPush b k)
  | a, k => .seq a k

theorem execStmt_seqPush (p : Prog) (a k : Stmt) : ∀ (n : Nat) (s : State),
    execStmt p n s (.seq a k) = execStmt p n s (seqPush a k)
  | 0, s => rfl
  | n + 1, s => by
      cases a with
      | seq b c =>
          cases n with
          | zero =>
              simp [execStmt, seqPush]
          | succ m =>
              simp only [execStmt, seqPush]
              cases hb : execStmt p (m + 1) s b with
              | ub => simp [hb]
              | timeout => simp [hb]
              | ok res =>
                  rcases res with ⟨o, s1⟩
                  simp [hb]
                  cases o with
                  | normal =>
                      simp [execStmt, seqPush, execStmt_seqPush p c k (m + 1) s1]
                  | brk => rfl
                  | cont => rfl
                  | ret v => rfl
      | _ => rfl

theorem ExS.seqPush {p : Prog} {s s' : State} {a k : Stmt} {r : Outcome}
    (h : ExS p s (.seq a k) r s') : ExS p s (seqPush a k) r s' := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun n hn => by rw [execStmt_seqPush p a k n s, hK n hn]⟩

end NANO.C
