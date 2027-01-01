import NANO.C.Proofs.NiInflateCodesLookup
namespace NANO.C.Proofs.Inflate.Codes
open NANO NANO.C
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def adjust (i j : Nat) : Stmt := .ite (.bin .ne (some i32) (.var j) (.const (.int i32 0)))
  (.seq (bitsStmt j) (.seq check (.set i (.cast i32 (.bin .add (some i32)
    (.cast i32 (.var i)) (.cast i32 (.cast i32 (.load (.int u32) (.field (.var 0) 4))))))))) .skip

def extend (q : Context) (c : Cursor) (base k : Nat) : Option (Nat × Cursor) :=
  if k = 0 then some (base,c) else do
    let u ← nextBits q k c
    return (base+u.val,u)

theorem castUI (x : Nat) (sm : x < 2147483648) :
    evalCast i32 (.int u32 x) = .ok (.int i32 x) := by
  change Res.ok (Val.int i32 (i32.wrap (Int.ofNat x))) = _
  have h : (x : Int) < 4294967296 := by omega
  simp [IntTy.wrap,i32,IntTy.modulus,Int.emod_eq_of_lt (Int.natCast_nonneg x) h]

theorem adjusted {q : Context} {s : State} {c : Cursor} (f : Frame q s c)
    (i j base k : Nat) (hi : 6 ≤ i) (sm : k ≤ 13) (fit : base ≤ 32768)
    (li : s.locals i = some (.int i32 base)) (lj : s.locals j = some (.int i32 k)) :
    ∃ t, match extend q c base k with
      | none => ExS Gen.prog s (adjust i j) (ret 0) t
      | some (n,u) => ExS Gen.prog s (adjust i j) .normal t ∧ Frame q t u ∧
          t.locals i = some (.int i32 n) ∧ base ≤ n ∧ n < base+2^k ∧
          remaining q.d u.x ≤ remaining q.d c.x ∧
          ∀ r, 6 ≤ r → r ≠ i → t.locals r = s.locals r := by
  have g := EvE.bin (p := Gen.prog) (s := s) (EvE.var lj) (EvE.const _)
    (gif_bin_i32_ne_small k 0 (by omega) (by decide))
  unfold extend
  by_cases z : k = 0
  · subst k
    rw [decide_eq_false (by simp : ¬ (0 : Nat) ≠ 0)] at g
    exact ⟨s,ExS.ite g (truthy_boolVal false) ExS.skip,f,li,Nat.le_refl _,by simp,
      Nat.le_refl _,by intros; rfl⟩
  rw [ite_eq_right z]
  rw [decide_eq_true z] at g
  obtain ⟨u,call,res⟩ := readExtra f j k sm lj
  cases e : nextBits q k c with
  | none =>
    rw [e] at res
    exact ⟨u,ExS.ite g (truthy_boolVal true) (ExS.seq call (ExS.seq_ret res))⟩
  | some y =>
    rw [e] at res
    obtain ⟨ok,fu,⟨hv,rem⟩,locals⟩ := res
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) sm
    have vi := EvE.var (s := u) (p := Gen.prog) ((locals i hi).trans li)
    have add := EvE.bin (EvE.cast vi (signed _ (by omega)))
      (EvE.cast (EvE.cast (fu.value (by omega)) (castUI _ (by omega))) (signed _ (by omega)))
      (signedAdd _ _ (by omega))
    refine ⟨_,ExS.ite g (truthy_boolVal true) (ExS.seq call (ExS.seq ok
      (ExS.set (EvE.cast add (signed _ (by omega)))))),
      fu.set i _ (by omega),?_,by omega,by omega,rem,?_⟩
    · simp [Locals.upd]
    · intro r hr ne
      simp [Locals.upd,ne,locals r hr]
end NANO.C.Proofs.Inflate.Codes
