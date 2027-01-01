import NANO.C.Proofs.NiInflateCodesRead
import NANO.C.Mono
namespace NANO.C.Proofs.Inflate.Codes
open NANO NANO.C Zip.Native.Inflate
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem lookup {s : State} {e : Expr} {i f n : Nat} (d : Nat) (ro : s.ro = false)
    (arg : EvE Gen.prog s e (.int i32 i))
    (h : callFunc Gen.prog 100 f [.int i32 i] s.mem = .ok (some (.int i32 n),s.mem)) :
    ExS Gen.prog s (.call (some d) f [e]) .normal (set s d (.int i32 n)) := by
  unfold callFunc at h
  split at h
  · contradiction
  rename_i fn hf
  split at h
  case isFalse => contradiction
  rename_i len
  generalize eq : execStmt _ _ _ _ = r at h
  cases r with
  | ub | timeout => contradiction
  | ok pair =>
    obtain ⟨o,u⟩ := pair
    cases o with
    | ret v =>
      simp only [Res.ok.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,mu⟩ := h
      have body : ExS Gen.prog
          ⟨frameLocals fn.params [.int i32 i],s.mem,s.ro⟩ fn.body (.ret (some (.int i32 n))) u := by
        rw [ro]
        exact ⟨100,execStmt_mono _ _ _ _ _ _ eq⟩
      have run := ExS.call_dst (d := d) (EvArgs.cons arg EvArgs.nil) hf len body
      rw [mu] at run
      exact run
    | _ => simp at h

def lb (i : Nat) := if h : i < 29 then (lengthBase[i]'(by simpa using h)).toNat else 0
def le (i : Nat) := if h : i < 29 then (lengthExtra[i]'(by simpa using h)).toNat else 0
def db (i : Nat) := if h : i < 30 then (distBase[i]'(by simpa using h)).toNat else 0
def de (i : Nat) := if h : i < 30 then (distExtra[i]'(by simpa using h)).toNat else 0

theorem lenBound (i : Nat) (hi : i < 29) : 3 ≤ lb i ∧ le i ≤ 5 ∧ lb i + 2^le i ≤ 259 :=
  (show ∀ j : Fin 29, 3 ≤ lb j ∧ le j ≤ 5 ∧ lb j + 2^le j ≤ 259 by decide +kernel) ⟨i,hi⟩
theorem distBound (i : Nat) (hi : i < 30) : 1 ≤ db i ∧ de i ≤ 13 ∧ db i + 2^de i ≤ 32769 :=
  (show ∀ j : Fin 30, 1 ≤ db j ∧ de j ≤ 13 ∧ db j + 2^de j ≤ 32769 by decide +kernel) ⟨i,hi⟩

variable {s : State} {q : Context} {c : Cursor}

theorem lenLookup (f : Frame q s c) (i : Nat) (hi : i < 29)
    (l : s.locals 6 = some (.int i32 i)) :
    ExS Gen.prog s (.call (some 7) 57 [.var 6]) .normal (set s 7 (.int i32 (lb i))) ∧
    ExS Gen.prog (set s 7 (.int i32 (lb i))) (.call (some 10) 58 [.var 6]) .normal
      (set (set s 7 (.int i32 (lb i))) 10 (.int i32 (le i))) := by
  constructor
  · apply lookup _ f.ro (EvE.var l)
    simp only [lb,dite_eq_left hi]
    exact ni_inflate_length_base_exact _ _ hi
  · let u := set s 7 (.int i32 (lb i))
    have hu : u.locals 6 = some (.int i32 i) := l
    apply lookup (s := u) _ f.ro (EvE.var hu)
    simp only [le,dite_eq_left hi]
    exact ni_inflate_length_extra_exact _ _ hi

def symExpr : Expr := .load (.int i32) (.field (.var 0) 8)
theorem distLookup (f : Frame q s c) (hi : c.sym < 30) :
    ExS Gen.prog s (.call (some 8) 59 [symExpr]) .normal (set s 8 (.int i32 (db c.sym))) ∧
    ExS Gen.prog (set s 8 (.int i32 (db c.sym))) (.call (some 11) 60 [symExpr]) .normal
      (set (set s 8 (.int i32 (db c.sym))) 11 (.int i32 (de c.sym))) := by
  constructor
  · apply lookup _ f.ro (f.symbol (by omega))
    simp only [db,dite_eq_left hi]
    exact ni_inflate_dist_base_exact _ _ hi
  · have fu := f.set 8 (.int i32 (db c.sym)) (by decide)
    apply lookup _ fu.ro (fu.symbol (by omega))
    simp only [de,dite_eq_left hi]
    exact ni_inflate_dist_extra_exact _ _ hi
end NANO.C.Proofs.Inflate.Codes
