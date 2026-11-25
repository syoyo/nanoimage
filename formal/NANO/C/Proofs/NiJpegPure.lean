import Mathlib
/-
  JPEG pure-helper refinement proofs.

  `ni_jpeg_c`, `ni_jpeg_cos`, `ni_jpeg_extend` and `ni_jpeg_zigzag` are
  side-effect-free scalar helpers of `src/nanoimage_jpeg_core.c`.  Each theorem
  states that the translated body returns the spec value for every input,
  leaving the state untouched (params are read-only locals).
-/
import NANO.C.Gen
import NANO.C.Hoare
import NANO.C.Lemmas
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Hoare

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

private theorem t_true : truthy (boolVal true) = .ok true := truthy_boolVal true
private theorem t_false : truthy (boolVal false) = .ok false := truthy_boolVal false

/-! ## `ni_jpeg_c` -/

/-- Cast a small signed i32 to signed i64 preserves the value. -/
private theorem ev_cast_i32_i64 (n : Nat) (hn : n < 2147483648) :
    evalCast ⟨64, true⟩ (.int ⟨32, true⟩ n) = .ok (.int ⟨64, true⟩ n) := by
  have h2 : IntTy.toInt ⟨32, true⟩ n = (n : Int) := toInt_i32_small hn
  have h3 : (n : Int) % (18446744073709551616 : Int) = (n : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  simp [evalCast, IntTy.modulus, IntTy.wrap, h2, h3, Int.toNat_natCast]

theorem ni_jpeg_c_exs (m : Mem) (ro : Bool) (f : Nat) (hf : f < 2147483648) :
    ExS Gen.prog ⟨frameLocals [0] [.int i32 f], m, ro⟩ Gen.ni_jpeg_c.body
      (.ret (some (.int ⟨64, true⟩ (jpegC f).toNat)))
      ⟨frameLocals [0] [.int i32 f], m, ro⟩ := by
  have hvr : EvE Gen.prog ⟨frameLocals [0] [.int i32 f], m, ro⟩ (.var 0) (.int i32 f) :=
    EvE.var rfl
  have heq : EvE Gen.prog ⟨frameLocals [0] [.int i32 f], m, ro⟩
      (.bin .eq (some i32) (.var 0) (.const (.int i32 0)))
      (boolVal (decide (IntTy.toInt i32 f = IntTy.toInt i32 0))) :=
    EvE.bin hvr (EvE.const _) (by rw [bin_i32_eq])
  have hc2896 : EvE Gen.prog ⟨frameLocals [0] [.int i32 f], m, ro⟩ (.const (.int i32 2896))
      (.int i32 2896) := EvE.const _
  have hc4096 : EvE Gen.prog ⟨frameLocals [0] [.int i32 f], m, ro⟩ (.const (.int i32 4096))
      (.int i32 4096) := EvE.const _
  have hri : IntTy.toInt i32 0 = 0 := by simp [IntTy.toInt]
  by_cases h0 : f = 0
  · have hdec : decide (IntTy.toInt i32 f = IntTy.toInt i32 0) = true := by
      rw [hri, toInt_i32_small hf, h0]; rfl
    have htrue : truthy (boolVal (decide (IntTy.toInt i32 f = IntTy.toInt i32 0))) = .ok true := by
      rw [hdec]; exact truthy_boolVal true
    have hvc : EvE Gen.prog ⟨frameLocals [0] [.int i32 f], m, ro⟩
        (.cond (.bin .eq (some i32) (.var 0) (.const (.int i32 0)))
            (.const (.int i32 2896)) (.const (.int i32 4096))) (.int i32 2896) :=
      EvE.cond (b := .const (.int i32 4096)) (v := .int i32 2896) heq htrue hc2896
    have hcast : EvE Gen.prog ⟨frameLocals [0] [.int i32 f], m, ro⟩
        (.cast ⟨64, true⟩ (.cond (.bin .eq (some i32) (.var 0) (.const (.int i32 0)))
            (.const (.int i32 2896)) (.const (.int i32 4096)))) (.int ⟨64, true⟩ 2896) :=
      EvE.cast hvc (ev_cast_i32_i64 2896 (by omega))
    have hv : jpegC f = 2896 := by simp [jpegC, h0]
    rw [hv, show (2896 : Int).toNat = 2896 from rfl]
    exact ExS.ret hcast
  · have hdec : decide (IntTy.toInt i32 f = IntTy.toInt i32 0) = false := by
      rw [hri, toInt_i32_small hf]
      exact decide_eq_false (by intro h; exact h0 (Int.ofNat_inj.mp h))
    have htrue : truthy (boolVal (decide (IntTy.toInt i32 f = IntTy.toInt i32 0))) = .ok false := by
      rw [hdec]; exact truthy_boolVal false
    have hvc : EvE Gen.prog ⟨frameLocals [0] [.int i32 f], m, ro⟩
        (.cond (.bin .eq (some i32) (.var 0) (.const (.int i32 0)))
            (.const (.int i32 2896)) (.const (.int i32 4096))) (.int i32 4096) :=
      EvE.cond (b := .const (.int i32 4096)) (v := .int i32 4096) heq htrue hc4096
    have hcast : EvE Gen.prog ⟨frameLocals [0] [.int i32 f], m, ro⟩
        (.cast ⟨64, true⟩ (.cond (.bin .eq (some i32) (.var 0) (.const (.int i32 0)))
            (.const (.int i32 2896)) (.const (.int i32 4096)))) (.int ⟨64, true⟩ 4096) :=
      EvE.cast hvc (ev_cast_i32_i64 4096 (by omega))
    have hv : jpegC f = 4096 := by simp [jpegC, h0]
    rw [hv, show (4096 : Int).toNat = 4096 from rfl]
    exact ExS.ret hcast


/-! ## `ni_jpeg_extend` -/

private theorem pow2_lt (b : Nat) (hb : b < 32) : 2 ^ b < 4294967296 := by
  have h : 2 ^ b ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have h31 : (2 : Nat) ^ 31 = 2147483648 := by rfl
  omega

/-- `IntTy.wrap i32 (-k)` for `0 < k < 2^32`. -/
private theorem wrap_i32_neg (k : Nat) (hk : 0 < k) (hk2 : k < 4294967296) :
    IntTy.wrap ⟨32, true⟩ (-(k : Int)) = 4294967296 - k := by
  show ((-(k : Int)) % ((⟨32, true⟩ : IntTy).modulus : Int)).toNat = 4294967296 - k
  have hm : ((⟨32, true⟩ : IntTy).modulus : Int) = (4294967296 : Int) := rfl
  rw [hm]
  have h : (-(k : Int)) % (4294967296 : Int) = (4294967296 : Int) - k := by omega
  rw [h]
  omega

/-- `.shl` on u32 by a constant in range. -/
private theorem evalBin_shl_u32 (a k : Nat) (hk : k < 32) :
    evalBin .shl (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ k)
      = .ok (.int ⟨32, false⟩ ((a * 2 ^ k) % 4294967296)) := by
  have hkI : ((k : Int) < 32) := by exact_mod_cast hk
  simp [evalBin, evalBinInt, binInt, intOf, IntTy.modulus, IntTy.toInt, isPtr, ptrEq,
    C.guard, IntTy.signed, hkI, Int.toNat_natCast]

/-- `.bnot` on u32. -/
private theorem evalUn_bnot_u32 (n : Nat) :
    evalUn .bnot ⟨32, false⟩ (.int ⟨32, false⟩ n) = .ok (.int ⟨32, false⟩ (4294967295 - n)) := by
  simp [evalUn, intOf, IntTy.modulus]

private theorem mul_shift_sub (b : Nat) :
    (4294967295 : Nat) * 2 ^ b = 4294967296 * 2 ^ b - 2 ^ b := by
  have h : (4294967295 : Nat) = 4294967296 - 1 := rfl
  rw [h, Nat.sub_mul, Nat.one_mul]

private theorem mod_shift (b : Nat) (hb : 2 ^ b < 4294967296) :
    (4294967296 * 2 ^ b - 2 ^ b) % 4294967296 = 4294967296 - 2 ^ b := by
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
  have h2 : 4294967296 * 2 ^ b - 2 ^ b = 4294967296 * (2 ^ b - 1) + (4294967296 - 2 ^ b) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
  rw [h2]
  rw [Nat.add_comm]
  rw [Nat.mul_comm 4294967296 (2 ^ b - 1)]
  rw [Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Arithmetic value of the two's-complement extension term, as a `Nat` word. -/
private theorem extend_word (v b : Nat) (hb : 0 < b) (hb2 : b < 31) (hv : v < 2 ^ (b - 1)) :
    (v + ((4294967295 : Nat) * 2 ^ b) % 4294967296 + 1) % 4294967296
      = v + 4294967296 - 2 ^ b + 1 := by
  have hb32 : b < 32 := by omega
  have hpow := pow2_lt b hb32
  rw [mul_shift_sub, mod_shift b hpow]
  have hp : 2 ^ (b - 1) * 2 = 2 ^ b := by
    have h : b = (b - 1) + 1 := by omega
    rw [h]; exact (Nat.pow_succ 2 (b - 1)).symm
  have hp2 : 2 ^ (b - 1) ≤ 2 ^ b := by
    have : 0 < 2 ^ (b - 1) := Nat.two_pow_pos _
    omega
  have hb1 : 2 ≤ 2 ^ b := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hbound : v + (4294967296 - 2 ^ b) + 1 < 4294967296 := by
    have : v < 2 ^ (b - 1) := hv
    omega
  rw [Nat.mod_eq_of_lt hbound]
  omega

/-- The spec value equals the wrapped i32 for the negative branch. -/
private theorem extend_neg_eq (v b : Nat) (hb : 0 < b) (hb2 : b < 31) (hv : v < 2 ^ (b - 1)) :
    IntTy.wrap ⟨32, true⟩ ((v : Int) - ((2 : Int) ^ b - 1)) = v + 4294967296 - 2 ^ b + 1 := by
  have hb32 : b < 32 := by omega
  have hpow := pow2_lt b hb32
  have hbI : ((2 : Int) ^ b) = ((2 ^ b : Nat) : Int) := by push_cast; rfl
  have hk : v ≤ 2 ^ b - 1 := by
    have hp : 2 ^ (b - 1) * 2 = 2 ^ b := by
      have h : b = (b - 1) + 1 := by omega
      rw [h]; exact (Nat.pow_succ 2 (b - 1)).symm
    have hpos : 0 < 2 ^ (b - 1) := Nat.two_pow_pos _
    have h2 : 0 < 2 ^ b := Nat.two_pow_pos _
    omega
  have hpos : 0 < (2 ^ b : Nat) := Nat.two_pow_pos _
  have hneg : (v : Int) - ((2 : Int) ^ b - 1) = -((2 ^ b - 1 - v : Nat) : Int) := by
    rw [hbI]
    have hcast : ((2 ^ b - 1 - v : Nat) : Int) = ((2 ^ b : Nat) : Int) - 1 - v := by
      have : ((2 ^ b - 1 - v : Nat) : Int) + v = ((2 ^ b : Nat) : Int) - 1 := by
        rw [← Int.natCast_add]
        congr 1
        omega
      omega
    rw [hcast]
    omega
  have hk2' : 2 ^ b - 1 - v < 4294967296 := by omega
  have hk1' : 0 < 2 ^ b - 1 - v := by
    have hp : 2 ^ (b - 1) * 2 = 2 ^ b := by
      have h : b = (b - 1) + 1 := by omega
      rw [h]; exact (Nat.pow_succ 2 (b - 1)).symm
    have h2 : 0 < 2 ^ b := Nat.two_pow_pos _
    have hpos : 0 < 2 ^ (b - 1) := Nat.two_pow_pos _
    omega
  rw [hneg, wrap_i32_neg _ hk1' hk2']
  omega

private theorem evalBin_lt_u32 (a b : Nat) :
    evalBin .lt (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (boolVal (decide (a < b))) := rfl

private theorem evalBin_ge_u32 (a b : Nat) :
    evalBin .ge (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (boolVal (decide (a ≥ b))) := rfl

private theorem evalBin_eq_u32 (a b : Nat) :
    evalBin .eq (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (boolVal (decide (a = b))) := rfl

private theorem evalBin_sub_u32 (a b : Nat) :
    evalBin .sub (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (.int ⟨32, false⟩ (if b ≤ a then a - b else a + 4294967296 - b)) := rfl

private theorem evalBin_add_u32 (a b : Nat) :
    evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (.int ⟨32, false⟩ ((a + b) % 4294967296)) := rfl

private theorem cast_u32_i32_pure (n : Nat) (h : n < 4294967296) :
    evalCast ⟨32, true⟩ (.int ⟨32, false⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  simp [evalCast, IntTy.modulus, IntTy.wrap, Int.ofNat_lt, Nat.mod_eq_of_lt h,
    Int.toNat_natCast]

private theorem u32_eq_true (a k : Nat) (h : a = k) :
    evalBin .eq (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ k)
      = .ok (boolVal true) := by rw [evalBin_eq_u32, decide_eq_true h]
private theorem u32_eq_false (a k : Nat) (h : a ≠ k) :
    evalBin .eq (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ k)
      = .ok (boolVal false) := by rw [evalBin_eq_u32, decide_eq_false h]
private theorem u32_ge_true (a k : Nat) (h : a ≥ k) :
    evalBin .ge (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ k)
      = .ok (boolVal true) := by rw [evalBin_ge_u32, decide_eq_true h]
private theorem u32_ge_false (a k : Nat) (h : ¬ a ≥ k) :
    evalBin .ge (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ k)
      = .ok (boolVal false) := by rw [evalBin_ge_u32, decide_eq_false h]
private theorem u32_lt_true (a k : Nat) (h : a < k) :
    evalBin .lt (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ k)
      = .ok (boolVal true) := by rw [evalBin_lt_u32, decide_eq_true h]
private theorem u32_lt_false (a k : Nat) (h : ¬ a < k) :
    evalBin .lt (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ k)
      = .ok (boolVal false) := by rw [evalBin_lt_u32, decide_eq_false h]

private abbrev jextSt (m : Mem) (ro : Bool) (v b : Nat) : State :=
  ⟨frameLocals [0, 1] [.int ⟨32, false⟩ v, .int ⟨32, false⟩ b], m, ro⟩

private def jextLor : Expr :=
  .lor (.bin .eq (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 0)))
       (.bin .ge (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 31)))

private theorem extend_cond_true (m : Mem) (ro : Bool) (v b : Nat)
    (h : b = 0 ∨ 31 ≤ b) :
    EvE Gen.prog (jextSt m ro v b) jextLor (boolVal true) := by
  have hv1 : EvE Gen.prog (jextSt m ro v b) (.var 1) (.int ⟨32, false⟩ b) := EvE.var rfl
  rcases h with h0 | h0
  · exact EvE.lor_true (b := .bin .ge (some ⟨32, false⟩) (.var 1)
      (.const (.int ⟨32, false⟩ 31))) (EvE.bin hv1 (EvE.const _) (u32_eq_true b 0 h0))
      (truthy_boolVal true)
  · have hb0 : b ≠ 0 := by omega
    exact EvE.lor_false (b := .bin .ge (some ⟨32, false⟩) (.var 1)
      (.const (.int ⟨32, false⟩ 31))) (bb := true)
      (EvE.bin hv1 (EvE.const _) (u32_eq_false b 0 hb0)) (truthy_boolVal false)
      (EvE.bin hv1 (EvE.const _) (u32_ge_true b 31 h0)) (truthy_boolVal true)

private theorem extend_cond_false (m : Mem) (ro : Bool) (v b : Nat)
    (h0 : b ≠ 0) (h1 : ¬ 31 ≤ b) :
    EvE Gen.prog (jextSt m ro v b) jextLor (boolVal false) := by
  have hv1 : EvE Gen.prog (jextSt m ro v b) (.var 1) (.int ⟨32, false⟩ b) := EvE.var rfl
  exact EvE.lor_false (b := .bin .ge (some ⟨32, false⟩) (.var 1)
    (.const (.int ⟨32, false⟩ 31))) (bb := false)
    (EvE.bin hv1 (EvE.const _) (u32_eq_false b 0 h0)) (truthy_boolVal false)
    (EvE.bin hv1 (EvE.const _) (u32_ge_false b 31 h1)) (truthy_boolVal false)

private theorem extend_short (m : Mem) (ro : Bool) (v b : Nat) (hv : v < 4294967296) :
    EvE Gen.prog (jextSt m ro v b) (.cast ⟨32, true⟩ (.var 0)) (.int ⟨32, true⟩ v) :=
  EvE.cast (EvE.var rfl) (cast_u32_i32_pure v hv)

private def jextS1 (m : Mem) (ro : Bool) (v b : Nat) : State :=
  { jextSt m ro v b with locals := (jextSt m ro v b).locals.upd 2 (.int ⟨32, false⟩ (b - 1)) }

private theorem extend_set (m : Mem) (ro : Bool) (v b : Nat) (hb1 : 1 ≤ b) :
    ExS Gen.prog (jextSt m ro v b)
      (.set 2 (.bin .sub (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 1))))
      .normal (jextS1 m ro v b) := by
  have hv1 : EvE Gen.prog (jextSt m ro v b) (.var 1) (.int ⟨32, false⟩ b) := EvE.var rfl
  have hsub : EvE Gen.prog (jextSt m ro v b)
      (.bin .sub (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (b - 1)) := by
    refine EvE.bin hv1 (EvE.const _) ?_
    rw [evalBin_sub_u32, if_pos hb1]
  exact ExS.set hsub

private def jextCond : Expr :=
  .bin .lt (some ⟨32, false⟩) (.var 0)
    (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 2))

private def jextNeg : Expr :=
  .cast ⟨32, true⟩ (.bin .add (some ⟨32, false⟩)
    (.bin .add (some ⟨32, false⟩) (.var 0)
      (.bin .shl (some ⟨32, false⟩) (.un .bnot ⟨32, false⟩ (.const (.int ⟨32, false⟩ 0))) (.var 1)))
    (.const (.int ⟨32, false⟩ 1)))

private theorem extend_cond_at_true (m : Mem) (ro : Bool) (v b : Nat)
    (hbLt : b < 31) (hcase : v < 2 ^ (b - 1)) :
    EvE Gen.prog (jextS1 m ro v b) jextCond (boolVal true) := by
  have hv0 : EvE Gen.prog (jextS1 m ro v b) (.var 0) (.int ⟨32, false⟩ v) := EvE.var rfl
  have hv2 : EvE Gen.prog (jextS1 m ro v b) (.var 2) (.int ⟨32, false⟩ (b - 1)) := EvE.var rfl
  have hb1lt : b - 1 < 32 := by omega
  have hshl : EvE Gen.prog (jextS1 m ro v b)
      (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 2))
      (.int ⟨32, false⟩ (2 ^ (b - 1))) := by
    refine EvE.bin (EvE.const _) hv2 ?_
    rw [evalBin_shl_u32 1 (b - 1) hb1lt, Nat.one_mul,
      Nat.mod_eq_of_lt (pow2_lt (b - 1) hb1lt)]
  exact EvE.bin hv0 hshl (u32_lt_true v (2 ^ (b - 1)) hcase)

private theorem extend_cond_at_false (m : Mem) (ro : Bool) (v b : Nat)
    (hbLt : b < 31) (hcase : ¬ v < 2 ^ (b - 1)) :
    EvE Gen.prog (jextS1 m ro v b) jextCond (boolVal false) := by
  have hv0 : EvE Gen.prog (jextS1 m ro v b) (.var 0) (.int ⟨32, false⟩ v) := EvE.var rfl
  have hv2 : EvE Gen.prog (jextS1 m ro v b) (.var 2) (.int ⟨32, false⟩ (b - 1)) := EvE.var rfl
  have hb1lt : b - 1 < 32 := by omega
  have hshl : EvE Gen.prog (jextS1 m ro v b)
      (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 2))
      (.int ⟨32, false⟩ (2 ^ (b - 1))) := by
    refine EvE.bin (EvE.const _) hv2 ?_
    rw [evalBin_shl_u32 1 (b - 1) hb1lt, Nat.one_mul,
      Nat.mod_eq_of_lt (pow2_lt (b - 1) hb1lt)]
  exact EvE.bin hv0 hshl (u32_lt_false v (2 ^ (b - 1)) hcase)

private theorem extend_neg_at (m : Mem) (ro : Bool) (v b : Nat)
    (hb1 : 1 ≤ b) (hbLt : b < 31) (hcase : v < 2 ^ (b - 1)) :
    EvE Gen.prog (jextS1 m ro v b) jextNeg
      (.int ⟨32, true⟩ (v + 4294967296 - 2 ^ b + 1)) := by
  have hv0 : EvE Gen.prog (jextS1 m ro v b) (.var 0) (.int ⟨32, false⟩ v) := EvE.var rfl
  have hv1 : EvE Gen.prog (jextS1 m ro v b) (.var 1) (.int ⟨32, false⟩ b) := EvE.var rfl
  have hp : 2 ^ (b - 1) * 2 = 2 ^ b := by
    have h : b = (b - 1) + 1 := by omega
    rw [h]; exact (Nat.pow_succ 2 (b - 1)).symm
  have hpos : 0 < 2 ^ (b - 1) := Nat.two_pow_pos _
  have hbnot : EvE Gen.prog (jextS1 m ro v b)
      (.un .bnot ⟨32, false⟩ (.const (.int ⟨32, false⟩ 0)))
      (.int ⟨32, false⟩ (4294967295 : Nat)) :=
    EvE.un (EvE.const _) (evalUn_bnot_u32 0)
  have hshl2 : EvE Gen.prog (jextS1 m ro v b)
      (.bin .shl (some ⟨32, false⟩) (.un .bnot ⟨32, false⟩ (.const (.int ⟨32, false⟩ 0)))
        (.var 1)) (.int ⟨32, false⟩ (4294967296 - 2 ^ b)) := by
    refine EvE.bin hbnot hv1 ?_
    rw [evalBin_shl_u32 4294967295 b (by omega), mul_shift_sub,
      mod_shift b (pow2_lt b (by omega))]
  have hadd1 : EvE Gen.prog (jextS1 m ro v b)
      (.bin .add (some ⟨32, false⟩) (.var 0)
        (.bin .shl (some ⟨32, false⟩) (.un .bnot ⟨32, false⟩ (.const (.int ⟨32, false⟩ 0)))
          (.var 1)))
      (.int ⟨32, false⟩ ((v + (4294967296 - 2 ^ b)) % 4294967296)) :=
    EvE.bin hv0 hshl2 (evalBin_add_u32 v (4294967296 - 2 ^ b))
  have hbpow : 2 ^ b < 4294967296 := pow2_lt b (by omega)
  have hfin : ((v + (4294967296 - 2 ^ b)) % 4294967296 + 1) % 4294967296
      = v + 4294967296 - 2 ^ b + 1 := by
    have hbnd : v + (4294967296 - 2 ^ b) < 4294967296 := by omega
    have hbnd2 : v + (4294967296 - 2 ^ b) + 1 < 4294967296 := by omega
    rw [Nat.mod_eq_of_lt hbnd, Nat.mod_eq_of_lt hbnd2]
    omega
  have hadd2 : EvE Gen.prog (jextS1 m ro v b)
      (.bin .add (some ⟨32, false⟩)
        (.bin .add (some ⟨32, false⟩) (.var 0)
          (.bin .shl (some ⟨32, false⟩) (.un .bnot ⟨32, false⟩ (.const (.int ⟨32, false⟩ 0)))
            (.var 1)))
        (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (v + 4294967296 - 2 ^ b + 1)) := by
    refine EvE.bin hadd1 (EvE.const _) ?_
    rw [evalBin_add_u32, hfin]
  have hwv : v + 4294967296 - 2 ^ b + 1 < 4294967296 := by omega
  exact EvE.cast hadd2 (cast_u32_i32_pure _ hwv)

private theorem jext_short_at (m : Mem) (ro : Bool) (v b : Nat) (hv : v < 4294967296) :
    EvE Gen.prog (jextS1 m ro v b) (.cast ⟨32, true⟩ (.var 0)) (.int ⟨32, true⟩ v) :=
  EvE.cast (EvE.var rfl) (cast_u32_i32_pure v hv)

theorem ni_jpeg_extend_exs (m : Mem) (ro : Bool) (v b : Nat)
    (hv : v < 4294967296) :
    ∃ s', ExS Gen.prog (jextSt m ro v b) Gen.ni_jpeg_extend.body
      (.ret (some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (jpegExtend v b))))) s' := by
  by_cases hsd : b = 0 ∨ 31 ≤ b
  · have hspec : jpegExtend v b = (v : Int) := by unfold jpegExtend; rw [if_pos hsd]
    have hvv : IntTy.wrap ⟨32, true⟩ (v : Int) = v := by
      show ((v : Int) % ((⟨32, true⟩ : IntTy).modulus : Int)).toNat = v
      rw [show ((⟨32, true⟩ : IntTy).modulus : Int) = (4294967296 : Int) from rfl,
          Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    rw [hspec, hvv]
    exact ⟨_, ExS.seq_ret (ExS.ite (extend_cond_true m ro v b hsd) (truthy_boolVal true)
      (ExS.ret (extend_short m ro v b hv)))⟩
  · have hb0 : b ≠ 0 := by rintro rfl; exact hsd (Or.inl rfl)
    have hb31 : ¬ 31 ≤ b := by rintro h; exact hsd (Or.inr h)
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
    have hbLt : b < 31 := by omega
    have hc1f := extend_cond_false m ro v b hb0 hb31
    have hA : ExS Gen.prog (jextSt m ro v b)
        (.ite jextLor (.ret (some (.cast ⟨32, true⟩ (.var 0)))) .skip) .normal (jextSt m ro v b) :=
      ExS.ite hc1f (truthy_boolVal false) (ExS.skip (p := Gen.prog) (s := jextSt m ro v b))
    have hset := extend_set m ro v b hb1
    by_cases hcase : v < 2 ^ (b - 1)
    · have hspec : jpegExtend v b = (v : Int) - ((2 : Int) ^ b - 1) := by
        unfold jpegExtend; rw [if_neg hsd, if_pos hcase]
      have heqval : IntTy.wrap ⟨32, true⟩ ((v : Int) - ((2 : Int) ^ b - 1))
          = v + 4294967296 - 2 ^ b + 1 :=
        extend_neg_eq v b (by omega) (by omega) hcase
      rw [hspec, heqval]
      refine ⟨_, ExS.seq hA (ExS.seq hset (ExS.seq_ret (ExS.ite
        (extend_cond_at_true m ro v b hbLt hcase) (truthy_boolVal true)
        (ExS.ret (extend_neg_at m ro v b hb1 hbLt hcase)))) )⟩
    · have hspec : jpegExtend v b = (v : Int) := by
        unfold jpegExtend; rw [if_neg hsd, if_neg hcase]
      have hvv : IntTy.wrap ⟨32, true⟩ (v : Int) = v := by
        show ((v : Int) % ((⟨32, true⟩ : IntTy).modulus : Int)).toNat = v
        rw [show ((⟨32, true⟩ : IntTy).modulus : Int) = (4294967296 : Int) from rfl,
            Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      rw [hspec, hvv]
      refine ⟨_, ExS.seq hA (ExS.seq hset (ExS.seq
        (ExS.ite (extend_cond_at_false m ro v b hbLt hcase) (truthy_boolVal false)
          (ExS.skip (p := Gen.prog) (s := jextS1 m ro v b)))
        (ExS.ret (jext_short_at m ro v b hv))))⟩

/-! ## `ni_jpeg_zigzag` -/

/-- The translated 64-way chain returns the zigzag table entry, for every
    `k < 64` (the only inputs the decoder produces: `k` is a block index). -/
theorem ni_jpeg_zigzag_exs (m : Mem) (ro : Bool) (k : Nat) (hk : k < 64) :
    ∃ s', ExS Gen.prog ⟨frameLocals [0] [.int ⟨32, true⟩ k], m, ro⟩ Gen.ni_jpeg_zigzag.body
      (.ret (some (.int ⟨32, true⟩ (jpegZigzagAt k)))) s' := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
             k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
             k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
             k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨
             k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨
             k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 ∨ k = 45 ∨ k = 46 ∨ k = 47 ∨
             k = 48 ∨ k = 49 ∨ k = 50 ∨ k = 51 ∨ k = 52 ∨ k = 53 ∨ k = 54 ∨ k = 55 ∨
             k = 56 ∨ k = 57 ∨ k = 58 ∨ k = 59 ∨ k = 60 ∨ k = 61 ∨ k = 62 ∨ k = 63 := by
    omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, ExS.of_eq 300 (fun n => rfl)⟩

/-! ## `ni_jpeg_cos` -/

/-- The translated 64-way cos table returns `jpegCos f p` for `f, p < 8`. -/
theorem ni_jpeg_cos_exs (m : Mem) (ro : Bool) (f p : Nat) (hf : f < 8) (hp : p < 8) :
    ExS Gen.prog ⟨frameLocals [0, 1] [.int ⟨32, true⟩ f, .int ⟨32, true⟩ p], m, ro⟩
      Gen.ni_jpeg_cos.body (.ret (some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (jpegCos f p)))))
      ⟨frameLocals [0, 1] [.int ⟨32, true⟩ f, .int ⟨32, true⟩ p], m, ro⟩ := by
  have hfp : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7 := by omega
  have hpp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  rcases hfp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hpp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ExS.of_eq 400 (fun n => ?_) <;>
    rfl

/-! ## Call-composition glue (used by the IDCT proof) -/

/-- `ni_jpeg_c` as an expression call: `(%34)(f)`. -/
theorem ev_jpeg_c (m : Mem) (ro : Bool) (f : Nat) (hf : f < 2147483648) :
    EvE Gen.prog ⟨frameLocals [] [], m, ro⟩ (.call Gen.fid_ni_jpeg_c [.const (.int ⟨32, true⟩ f)])
      (.int ⟨64, true⟩ (jpegC f).toNat) := by
  refine EvE.call (vs := [.int ⟨32, true⟩ f])
    (s' := ⟨frameLocals [0] [.int ⟨32, true⟩ f], m, true⟩) ?_ rfl rfl ?_
  · exact EvArgs.cons (EvE.const _) EvArgs.nil
  · simpa [Gen.ni_jpeg_c] using ni_jpeg_c_exs m true f hf

/-- `ni_jpeg_cos` as an expression call: `(%35)(f, p)` (evaluated read-only). -/
theorem ev_jpeg_cos (m : Mem) (ro : Bool) (f p : Nat) (hf : f < 8) (hp : p < 8) :
    EvE Gen.prog ⟨frameLocals [] [], m, ro⟩
      (.call Gen.fid_ni_jpeg_cos [.const (.int ⟨32, true⟩ f), .const (.int ⟨32, true⟩ p)])
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (jpegCos f p))) := by
  refine EvE.call (vs := [.int ⟨32, true⟩ f, .int ⟨32, true⟩ p])
    (s' := ⟨frameLocals [0, 1] [.int ⟨32, true⟩ f, .int ⟨32, true⟩ p], m, true⟩) ?_ rfl rfl ?_
  · exact EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)
  · simpa [Gen.ni_jpeg_cos] using ni_jpeg_cos_exs m true f p hf hp

/-! ## IDCT memory/arithmetic primitives -/

/-- A signed `int16` load from `blk` at byte offset `o`. -/
theorem ev_load_i16 {s : State} {b o : Nat} {blk : List UInt8}
    (hm : s.mem b = some blk) (ho : o + 2 ≤ blk.length) :
    EvE Gen.prog s (.load (.int ⟨16, true⟩) (.const (.ptr b o)))
      (.int ⟨16, true⟩ (decodeLE ((blk.drop o).take 2))) := by
  refine EvE.load (EvE.const _) ?_
  have h2 : (16 : Nat) / 8 = 2 := by decide
  simp only [load, readBytes, Ty.size, IntTy.bytes, IntTy.width, h2, hm]
  rw [if_pos ho]; rfl

/-- Casting a signed `int16` word to signed `int64`. -/
theorem cast_i16_i64 (n : Nat) :
    evalCast ⟨64, true⟩ (.int ⟨16, true⟩ n) = .ok (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (IntTy.toInt ⟨16, true⟩ n))) :=
  rfl

/-- A signed `int16` load through an arbitrary address expression. -/
theorem ev_load_i16_at {s : State} {addr : Expr} {b o : Nat} {blk : List UInt8}
    (ha : EvE Gen.prog s addr (.ptr b o)) (hm : s.mem b = some blk) (ho : o + 2 ≤ blk.length) :
    EvE Gen.prog s (.load (.int ⟨16, true⟩) addr)
      (.int ⟨16, true⟩ (decodeLE ((blk.drop o).take 2))) := by
  refine EvE.load ha ?_
  have h2 : (16 : Nat) / 8 = 2 := by decide
  simp only [load, readBytes, Ty.size, IntTy.bytes, h2, hm]
  rw [if_pos ho]; rfl

/-- `base[idx]` for a signed `int32` index, `elem = 2`: a pointer at `o + idx*2`. -/
theorem ev_index_ptr2 {s : State} {base idxe : Expr} {b o i : Nat} {blk : List UInt8}
    (hb : EvE Gen.prog s base (.ptr b o)) (hi : EvE Gen.prog s idxe (.int ⟨32, true⟩ i))
    (hm : s.mem b = some blk) (hlt : i < 2147483648)
    (hlo : o + i * 2 ≤ blk.length) :
    EvE Gen.prog s (.index base idxe 2) (.ptr b (o + i * 2)) := by
  refine EvE.index hb hi ?_
  have hi' : IntTy.toInt ⟨32, true⟩ i = (i : Int) := toInt_i32_small hlt
  rw [show (⟨32, true⟩ : IntTy).signed = true from rfl, if_pos rfl, hi']
  simp only [ptrAdd, hm]
  rw [if_pos (by omega)]
  have hcast : ((↑o : Int) + ↑i * (↑(2 : Nat) : Int)) = ((o + i * 2 : Nat) : Int) := by
    push_cast; rfl
  rw [hcast, Int.toNat_natCast]

/-- `%34(arg)` for a variable argument. -/
theorem ev_jpeg_c_var {s : State} {arg : Expr} {f : Nat}
    (ha : EvE Gen.prog s arg (.int ⟨32, true⟩ f)) (hf : f < 2147483648) :
    EvE Gen.prog s (.call Gen.fid_ni_jpeg_c [arg]) (.int ⟨64, true⟩ (jpegC f).toNat) := by
  refine EvE.call (vs := [.int ⟨32, true⟩ f])
    (s' := ⟨frameLocals [0] [.int ⟨32, true⟩ f], s.mem, true⟩) ?_ rfl rfl ?_
  · exact EvArgs.cons ha EvArgs.nil
  · simpa [Gen.ni_jpeg_c] using ni_jpeg_c_exs s.mem true f hf

/-- `%35(farg, parg)` for variable arguments. -/
theorem ev_jpeg_cos_var {s : State} {farg parg : Expr} {f p : Nat}
    (hf' : EvE Gen.prog s farg (.int ⟨32, true⟩ f))
    (hp' : EvE Gen.prog s parg (.int ⟨32, true⟩ p)) (hf : f < 8) (hp : p < 8) :
    EvE Gen.prog s (.call Gen.fid_ni_jpeg_cos [farg, parg])
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (jpegCos f p))) := by
  refine EvE.call (vs := [.int ⟨32, true⟩ f, .int ⟨32, true⟩ p])
    (s' := ⟨frameLocals [0, 1] [.int ⟨32, true⟩ f, .int ⟨32, true⟩ p], s.mem, true⟩) ?_ rfl rfl ?_
  · exact EvArgs.cons hf' (EvArgs.cons hp' EvArgs.nil)
  · simpa [Gen.ni_jpeg_cos] using ni_jpeg_cos_exs s.mem true f p hf hp

/-! ## IDCT value bounds (int64 range side-conditions) -/

theorem jpegC_bound (f : Nat) : -4096 ≤ jpegC f ∧ jpegC f ≤ 4096 := by
  unfold jpegC; split <;> omega

theorem jpegCosTab_bounded :
    jpegCosTab.all (fun x => decide (-4096 ≤ x ∧ x ≤ 4096)) = true := by decide

theorem jpegCos_bound (f p : Nat) : -4096 ≤ jpegCos f p ∧ jpegCos f p ≤ 4096 := by
  have hall := jpegCosTab_bounded
  have hP : ∀ x ∈ jpegCosTab, -4096 ≤ x ∧ x ≤ 4096 := by
    intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp hall x hx)
  unfold jpegCos
  rw [List.getD_eq_getElem?_getD]
  cases h : jpegCosTab[f * 8 + p]? with
  | none => simp
  | some y => exact hP y (List.mem_of_getElem? h)

theorem i16_toInt_bound (n : Nat) (hn : n < 65536) :
    -32768 ≤ IntTy.toInt ⟨16, true⟩ n ∧ IntTy.toInt ⟨16, true⟩ n ≤ 32767 := by
  unfold IntTy.toInt
  simp only [IntTy.width, IntTy.signed, IntTy.modulus, true_and]
  have h15 : (2 : Nat) ^ (16 - 1) = 32768 := by rfl
  rw [h15]
  split <;> omega

/-! ## int64 arithmetic lemmas (for the IDCT) -/

theorem inRange_i64_rng {z : Int} (h1 : -9223372036854775808 ≤ z) (h2 : z ≤ 9223372036854775807) :
    IntTy.inRange ⟨64, true⟩ z = true := by
  rw [show IntTy.inRange ⟨64, true⟩ z =
    (decide (-9223372036854775808 ≤ z) && decide (z ≤ 9223372036854775807)) from rfl]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem arith_i64_rng {z : Int} (h1 : -9223372036854775808 ≤ z) (h2 : z ≤ 9223372036854775807) :
    arith ⟨64, true⟩ z = .ok (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ z)) := by
  unfold arith
  rw [if_pos rfl, if_pos (inRange_i64_rng h1 h2)]

theorem toInt_wrap_i64 {z : Int} (h1 : -9223372036854775808 ≤ z) (h2 : z ≤ 9223372036854775807) :
    IntTy.toInt ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ z) = z := by
  have hm : (⟨64, true⟩ : IntTy).modulus = 18446744073709551616 := rfl
  have hw : (⟨64, true⟩ : IntTy).width = 64 := rfl
  have h63 : (2 : Nat) ^ (64 - 1) = 9223372036854775808 := by rfl
  unfold IntTy.toInt IntTy.wrap
  rw [hm, hw, show (⟨64, true⟩ : IntTy).signed = true from rfl]
  simp only [true_and]
  split <;> omega

theorem bin_i64_add (n k : Nat) :
    evalBin .add (some ⟨64, true⟩) (.int ⟨64, true⟩ n) (.int ⟨64, true⟩ k)
      = arith ⟨64, true⟩ (IntTy.toInt ⟨64, true⟩ n + IntTy.toInt ⟨64, true⟩ k) := rfl

theorem bin_i64_mul (n k : Nat) :
    evalBin .mul (some ⟨64, true⟩) (.int ⟨64, true⟩ n) (.int ⟨64, true⟩ k)
      = arith ⟨64, true⟩ (IntTy.toInt ⟨64, true⟩ n * IntTy.toInt ⟨64, true⟩ k) := rfl

/-- int64 multiply as an expression, given its result is in range. -/
theorem ev_mul_i64 {s : State} {a b : Expr} {na nb : Nat}
    (ha : EvE Gen.prog s a (.int ⟨64, true⟩ na)) (hb : EvE Gen.prog s b (.int ⟨64, true⟩ nb))
    (h1 : -9223372036854775808 ≤ IntTy.toInt ⟨64, true⟩ na * IntTy.toInt ⟨64, true⟩ nb)
    (h2 : IntTy.toInt ⟨64, true⟩ na * IntTy.toInt ⟨64, true⟩ nb ≤ 9223372036854775807) :
    EvE Gen.prog s (.bin .mul (some ⟨64, true⟩) a b)
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (IntTy.toInt ⟨64, true⟩ na * IntTy.toInt ⟨64, true⟩ nb))) :=
  EvE.bin ha hb (by rw [bin_i64_mul, arith_i64_rng h1 h2])

/-- int64 add as an expression, given its result is in range. -/
theorem ev_add_i64 {s : State} {a b : Expr} {na nb : Nat}
    (ha : EvE Gen.prog s a (.int ⟨64, true⟩ na)) (hb : EvE Gen.prog s b (.int ⟨64, true⟩ nb))
    (h1 : -9223372036854775808 ≤ IntTy.toInt ⟨64, true⟩ na + IntTy.toInt ⟨64, true⟩ nb)
    (h2 : IntTy.toInt ⟨64, true⟩ na + IntTy.toInt ⟨64, true⟩ nb ≤ 9223372036854775807) :
    EvE Gen.prog s (.bin .add (some ⟨64, true⟩) a b)
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (IntTy.toInt ⟨64, true⟩ na + IntTy.toInt ⟨64, true⟩ nb))) :=
  EvE.bin ha hb (by rw [bin_i64_add, arith_i64_rng h1 h2])

/-- Every int64 word is the wrap of its own interpretation. -/
theorem wrap_i64_toInt (n : Nat) (hn : n < 18446744073709551616) :
    IntTy.wrap ⟨64, true⟩ (IntTy.toInt ⟨64, true⟩ n) = n := by
  unfold IntTy.wrap IntTy.toInt
  simp only [IntTy.modulus, IntTy.width, IntTy.signed, true_and]
  have hn64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hn63 : (2 : Nat) ^ (64 - 1) = 9223372036854775808 := by decide
  rw [hn64, hn63]
  by_cases h : 9223372036854775808 ≤ n
  · rw [if_pos h]
    have hthis : ((n : Int) - ((18446744073709551616 : Nat) : Int)) %
        ((18446744073709551616 : Nat) : Int) = (n : Int) := by omega
    rw [hthis, Int.toNat_natCast]
  · rw [if_neg h]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    exact Int.toNat_natCast n

/-- int64→int64 casts are the identity on representations. -/
theorem cast_i64_id (n : Nat) (hn : n < 18446744073709551616) :
    evalCast ⟨64, true⟩ (.int ⟨64, true⟩ n) = .ok (.int ⟨64, true⟩ n) := by
  simp only [evalCast, IntTy.signed, ↓reduceIte]
  rw [wrap_i64_toInt n hn]

/-- int64→int64 cast as an expression. -/
theorem ev_cast_i64_id {s : State} {a : Expr} {n : Nat}
    (ha : EvE Gen.prog s a (.int ⟨64, true⟩ n)) (hn : n < 18446744073709551616) :
    EvE Gen.prog s (.cast ⟨64, true⟩ a) (.int ⟨64, true⟩ n) :=
  EvE.cast ha (cast_i64_id n hn)

/-- Interpreting a non-negative int64 word yields the original integer. -/
theorem toInt_i64_ofNat (z : Int) (h0 : 0 ≤ z) (h2 : z < 9223372036854775808) :
    IntTy.toInt ⟨64, true⟩ z.toNat = z := by
  unfold IntTy.toInt
  simp only [IntTy.modulus, IntTy.width, IntTy.signed, true_and]
  have hn64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hn63 : (2 : Nat) ^ (64 - 1) = 9223372036854775808 := by decide
  rw [hn64, hn63, Int.toNat_of_nonneg h0]
  rw [if_neg (by omega)]

/-- A 1- or 2-byte little-endian decode is a valid int16 word range. -/
theorem decodeLE_le2_lt (bs : List UInt8) (h : bs.length ≤ 2) : decodeLE bs < 65536 := by
  match bs with
  | [] => simp [decodeLE]
  | [a] => simp [decodeLE]; have := a.toNat_lt; omega
  | [a, b] => simp [decodeLE]; have := a.toNat_lt; have := b.toNat_lt; omega

theorem bin_i32_mul (n k : Nat) :
    evalBin .mul (some ⟨32, true⟩) (.int ⟨32, true⟩ n) (.int ⟨32, true⟩ k)
      = arith ⟨32, true⟩ (IntTy.toInt ⟨32, true⟩ n * IntTy.toInt ⟨32, true⟩ k) := rfl

/-- int32 multiply of two small non-negative words, result as a plain Nat. -/
theorem ev_mul_i32_small {s : State} {a b : Expr} {n k : Nat}
    (ha : EvE Gen.prog s a (.int ⟨32, true⟩ n)) (hb : EvE Gen.prog s b (.int ⟨32, true⟩ k))
    (hn : n < 2147483648) (hk : k < 2147483648) (hp : n * k < 2147483648) :
    EvE Gen.prog s (.bin .mul (some ⟨32, true⟩) a b) (.int ⟨32, true⟩ (n * k)) := by
  refine EvE.bin ha hb ?_
  rw [bin_i32_mul, toInt_i32_small hn, toInt_i32_small hk,
    arith_i32_rng (by omega) (by omega)]
  rw [show IntTy.wrap ⟨32, true⟩ ((n : Int) * k) = n * k from
    wrap_u32_small (by omega)]

/-- int32 add of two small words, result as a plain Nat. -/
theorem ev_add_i32_small {s : State} {a b : Expr} {n k : Nat}
    (ha : EvE Gen.prog s a (.int ⟨32, true⟩ n)) (hb : EvE Gen.prog s b (.int ⟨32, true⟩ k))
    (hn : n < 2147483648) (hk : k < 2147483648) (hp : n + k < 2147483648) :
    EvE Gen.prog s (.bin .add (some ⟨32, true⟩) a b) (.int ⟨32, true⟩ (n + k)) := by
  refine EvE.bin ha hb ?_
  rw [bin_i32_add, toInt_i32_small hn, toInt_i32_small hk,
    arith_i32_rng (by omega) (by omega)]
  rw [show IntTy.wrap ⟨32, true⟩ ((n : Int) + k) = n + k from
    wrap_u32_small (by omega)]

/-- int64 wraps are always valid words. -/
theorem wrap_i64_lt (z : Int) : IntTy.wrap ⟨64, true⟩ z < 18446744073709551616 := by
  unfold IntTy.wrap
  rw [show ((⟨64, true⟩ : IntTy).modulus : Int) = 18446744073709551616 from rfl]
  have h0 : 0 ≤ z % 18446744073709551616 := Int.emod_nonneg _ (by omega)
  have hlt : z % 18446744073709551616 < 18446744073709551616 := Int.emod_lt_of_pos _ (by omega)
  omega

/-- The IDCT triple product fits in int64 (needs Mathlib's nlinarith). -/
theorem idct_prod_bound (c i co : Int) (hc1 : -4096 ≤ c) (hc2 : c ≤ 4096)
    (hi1 : -32768 ≤ i) (hi2 : i ≤ 32767) (hco1 : -4096 ≤ co) (hco2 : co ≤ 4096) :
    -549755813888 ≤ c * i * co ∧ c * i * co ≤ 549755813888 := by
  have hx1 : -(4096 * 32768 : Int) ≤ c * i := by nlinarith
  have hx2 : c * i ≤ 4096 * 32768 := by nlinarith
  constructor <;> nlinarith [hx1, hx2, hco1, hco2]

theorem idct_sum_bound (sr p : Int) (h1 : -1099511627776 ≤ sr) (h2 : sr ≤ 1099511627776)
    (hp1 : -549755813888 ≤ p) (hp2 : p ≤ 549755813888) :
    -9223372036854775808 ≤ sr + p ∧ sr + p ≤ 9223372036854775807 := by
  constructor <;> omega

theorem idct_acc_core {s : State} {eC eL eCos : Expr} {v y D srep : Nat}
    (h7 : EvE Gen.prog s (.var 7) (.int ⟨64,true⟩ srep))
    (hC : EvE Gen.prog s eC (.int ⟨64,true⟩ (jpegC v).toNat))
    (hL : EvE Gen.prog s eL (.int ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (IntTy.toInt ⟨16,true⟩ D))))
    (hCos : EvE Gen.prog s eCos (.int ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (jpegCos v y))))
    (hD : D < 65536) (hsrep : srep < 18446744073709551616)
    (hslo : -1099511627776 ≤ IntTy.toInt ⟨64,true⟩ srep)
    (hshi : IntTy.toInt ⟨64,true⟩ srep ≤ 1099511627776) :
    EvE Gen.prog s (.cast ⟨64,true⟩ (.bin .add (some ⟨64,true⟩)
        (.cast ⟨64,true⟩ (.var 7))
        (.cast ⟨64,true⟩ (.bin .mul (some ⟨64,true⟩)
          (.bin .mul (some ⟨64,true⟩) eC eL) eCos))))
      (.int ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩
        (IntTy.toInt ⟨64,true⟩ srep + (jpegC v * IntTy.toInt ⟨16,true⟩ D * jpegCos v y)))) := by
  have hC0 : 0 ≤ jpegC v := by unfold jpegC; split <;> omega
  have hCb := jpegC_bound v
  have hDb := i16_toInt_bound D hD
  have hCob := jpegCos_bound v y
  have hCi : jpegC v < 9223372036854775808 := by omega
  have hDi1 : -9223372036854775808 ≤ IntTy.toInt ⟨16,true⟩ D := by omega
  have hDi2 : IntTy.toInt ⟨16,true⟩ D ≤ 9223372036854775807 := by omega
  have hCoi1 : -9223372036854775808 ≤ jpegCos v y := by omega
  have hCoi2 : jpegCos v y ≤ 9223372036854775807 := by omega
  have hp1 : -549755813888 ≤ jpegC v * IntTy.toInt ⟨16,true⟩ D := by nlinarith
  have hp2 : jpegC v * IntTy.toInt ⟨16,true⟩ D ≤ 549755813888 := by nlinarith
  have hp1' : -9223372036854775808 ≤ jpegC v * IntTy.toInt ⟨16,true⟩ D := by omega
  have hp2' : jpegC v * IntTy.toInt ⟨16,true⟩ D ≤ 9223372036854775807 := by omega
  have hprod := idct_prod_bound (jpegC v) (IntTy.toInt ⟨16,true⟩ D) (jpegCos v y)
    hCb.1 hCb.2 hDb.1 hDb.2 hCob.1 hCob.2
  have h11 : -9223372036854775808 ≤
      IntTy.toInt ⟨64,true⟩ (jpegC v).toNat * IntTy.toInt ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (IntTy.toInt ⟨16,true⟩ D)) := by
    rw [toInt_i64_ofNat (jpegC v) hC0 hCi, toInt_wrap_i64 hDi1 hDi2]; omega
  have h12 : IntTy.toInt ⟨64,true⟩ (jpegC v).toNat *
      IntTy.toInt ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (IntTy.toInt ⟨16,true⟩ D)) ≤ 9223372036854775807 := by
    rw [toInt_i64_ofNat (jpegC v) hC0 hCi, toInt_wrap_i64 hDi1 hDi2]; omega
  have hmul1 : EvE Gen.prog s (.bin .mul (some ⟨64,true⟩) eC eL)
      (.int ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (jpegC v * IntTy.toInt ⟨16,true⟩ D))) := by
    have hh := ev_mul_i64 hC hL h11 h12
    rwa [toInt_i64_ofNat (jpegC v) hC0 hCi, toInt_wrap_i64 hDi1 hDi2] at hh
  have h21 : -9223372036854775808 ≤
      IntTy.toInt ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (jpegC v * IntTy.toInt ⟨16,true⟩ D)) *
      IntTy.toInt ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (jpegCos v y)) := by
    rw [toInt_wrap_i64 hp1' hp2', toInt_wrap_i64 hCoi1 hCoi2]; omega
  have h22 : IntTy.toInt ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (jpegC v * IntTy.toInt ⟨16,true⟩ D)) *
      IntTy.toInt ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (jpegCos v y)) ≤ 9223372036854775807 := by
    rw [toInt_wrap_i64 hp1' hp2', toInt_wrap_i64 hCoi1 hCoi2]; omega
  have hmul2 : EvE Gen.prog s (.bin .mul (some ⟨64,true⟩) (.bin .mul (some ⟨64,true⟩) eC eL) eCos)
      (.int ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (jpegC v * IntTy.toInt ⟨16,true⟩ D * jpegCos v y))) := by
    have hh := ev_mul_i64 hmul1 hCos h21 h22
    rwa [toInt_wrap_i64 hp1' hp2', toInt_wrap_i64 hCoi1 hCoi2] at hh
  have c7 : EvE Gen.prog s (.cast ⟨64,true⟩ (.var 7)) (.int ⟨64,true⟩ srep) :=
    ev_cast_i64_id h7 hsrep
  have c2 : EvE Gen.prog s (.cast ⟨64,true⟩ (.bin .mul (some ⟨64,true⟩) (.bin .mul (some ⟨64,true⟩) eC eL) eCos))
      (.int ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (jpegC v * IntTy.toInt ⟨16,true⟩ D * jpegCos v y))) :=
    ev_cast_i64_id hmul2 (wrap_i64_lt _)
  have hb1 : -9223372036854775808 ≤
      IntTy.toInt ⟨64,true⟩ srep +
      IntTy.toInt ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (jpegC v * IntTy.toInt ⟨16,true⟩ D * jpegCos v y)) := by
    rw [toInt_wrap_i64 (by omega) (by omega)]; omega
  have hb2 : IntTy.toInt ⟨64,true⟩ srep +
      IntTy.toInt ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (jpegC v * IntTy.toInt ⟨16,true⟩ D * jpegCos v y)) ≤ 9223372036854775807 := by
    rw [toInt_wrap_i64 (by omega) (by omega)]; omega
  have hadd := ev_add_i64 c7 c2 hb1 hb2
  have hfin := ev_cast_i64_id hadd (wrap_i64_lt _)
  rw [toInt_wrap_i64 (by omega) (by omega)] at hfin
  exact hfin


def idctSt (m : Mem) (inb inoff u y v srep : Nat) : State :=
  ⟨frameLocals [0, 3, 4, 6, 7]
    [.ptr inb inoff, .int ⟨32,true⟩ u, .int ⟨32,true⟩ y, .int ⟨32,true⟩ v, .int ⟨64,true⟩ srep], m, false⟩

theorem idct_acc_step {m : Mem} {inb inoff u y v srep : Nat} {blk : List UInt8}
    (hm : m inb = some blk) (hv : v < 8) (hu : u < 8) (hy : y < 8)
    (hsrep : srep < 18446744073709551616)
    (hslo : -1099511627776 ≤ IntTy.toInt ⟨64,true⟩ srep)
    (hshi : IntTy.toInt ⟨64,true⟩ srep ≤ 1099511627776)
    (hb : inoff + (v*8+u)*2 + 2 ≤ blk.length) :
    ExS Gen.prog (idctSt m inb inoff u y v srep)
      (.set 7 (.cast ⟨64,true⟩ (.bin .add (some ⟨64,true⟩)
        (.cast ⟨64,true⟩ (.var 7))
        (.cast ⟨64,true⟩ (.bin .mul (some ⟨64,true⟩)
          (.bin .mul (some ⟨64,true⟩) (.call Gen.fid_ni_jpeg_c [(.var 6)])
            (.cast ⟨64,true⟩ (.load (.int ⟨16,true⟩) (.index (.var 0)
              (.bin .add (some ⟨32,true⟩) (.bin .mul (some ⟨32,true⟩) (.var 6) (.const (.int ⟨32,true⟩ 8))) (.var 3)) 2))))
          (.call Gen.fid_ni_jpeg_cos [(.var 6), (.var 4)]))))))
      .normal
      { idctSt m inb inoff u y v srep with locals := (idctSt m inb inoff u y v srep).locals.upd 7 (.int ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (IntTy.toInt ⟨64,true⟩ srep + (jpegC v * IntTy.toInt ⟨16,true⟩ (decodeLE ((blk.drop (inoff + (v*8+u)*2)).take 2)) * jpegCos v y)))) } := by
  have hv6 : EvE Gen.prog (idctSt m inb inoff u y v srep) (.var 6) (.int ⟨32,true⟩ v) := EvE.var rfl
  have hv4 : EvE Gen.prog (idctSt m inb inoff u y v srep) (.var 4) (.int ⟨32,true⟩ y) := EvE.var rfl
  have hv3 : EvE Gen.prog (idctSt m inb inoff u y v srep) (.var 3) (.int ⟨32,true⟩ u) := EvE.var rfl
  have hv0 : EvE Gen.prog (idctSt m inb inoff u y v srep) (.var 0) (.ptr inb inoff) := EvE.var rfl
  have h7 : EvE Gen.prog (idctSt m inb inoff u y v srep) (.var 7) (.int ⟨64,true⟩ srep) := EvE.var rfl
  have hxi : EvE Gen.prog (idctSt m inb inoff u y v srep)
      (.bin .mul (some ⟨32,true⟩) (.var 6) (.const (.int ⟨32,true⟩ 8))) (.int ⟨32,true⟩ (v*8)) :=
    ev_mul_i32_small hv6 (EvE.const _) (by omega) (by omega) (by omega)
  have hidx : EvE Gen.prog (idctSt m inb inoff u y v srep)
      (.bin .add (some ⟨32,true⟩) (.bin .mul (some ⟨32,true⟩) (.var 6) (.const (.int ⟨32,true⟩ 8))) (.var 3))
      (.int ⟨32,true⟩ (v*8+u)) :=
    ev_add_i32_small hxi hv3 (by omega) (by omega) (by omega)
  have hptr : EvE Gen.prog (idctSt m inb inoff u y v srep)
      (.index (.var 0) (.bin .add (some ⟨32,true⟩) (.bin .mul (some ⟨32,true⟩) (.var 6) (.const (.int ⟨32,true⟩ 8))) (.var 3)) 2)
      (.ptr inb (inoff + (v*8+u)*2)) :=
    ev_index_ptr2 hv0 hidx hm (by omega) (by omega)
  have hload : EvE Gen.prog (idctSt m inb inoff u y v srep)
      (.load (.int ⟨16,true⟩) (.index (.var 0) (.bin .add (some ⟨32,true⟩) (.bin .mul (some ⟨32,true⟩) (.var 6) (.const (.int ⟨32,true⟩ 8))) (.var 3)) 2))
      (.int ⟨16,true⟩ (decodeLE ((blk.drop (inoff + (v*8+u)*2)).take 2))) :=
    ev_load_i16_at hptr hm (by omega)
  have hL : EvE Gen.prog (idctSt m inb inoff u y v srep)
      (.cast ⟨64,true⟩ (.load (.int ⟨16,true⟩) (.index (.var 0) (.bin .add (some ⟨32,true⟩) (.bin .mul (some ⟨32,true⟩) (.var 6) (.const (.int ⟨32,true⟩ 8))) (.var 3)) 2)))
      (.int ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (IntTy.toInt ⟨16,true⟩ (decodeLE ((blk.drop (inoff + (v*8+u)*2)).take 2))))) :=
    EvE.cast hload (cast_i16_i64 _)
  have hC : EvE Gen.prog (idctSt m inb inoff u y v srep)
      (.call Gen.fid_ni_jpeg_c [(.var 6)]) (.int ⟨64,true⟩ (jpegC v).toNat) :=
    ev_jpeg_c_var hv6 (by omega)
  have hCos : EvE Gen.prog (idctSt m inb inoff u y v srep)
      (.call Gen.fid_ni_jpeg_cos [(.var 6), (.var 4)]) (.int ⟨64,true⟩ (IntTy.wrap ⟨64,true⟩ (jpegCos v y))) :=
    ev_jpeg_cos_var hv6 hv4 (by omega) (by omega)
  have hD : decodeLE ((blk.drop (inoff + (v*8+u)*2)).take 2) < 65536 :=
    decodeLE_le2_lt _ (by rw [List.length_take]; omega)
  exact ExS.set (idct_acc_core h7 hC hL hCos hD hsrep hslo hshi)


end NANO.C.Proofs
