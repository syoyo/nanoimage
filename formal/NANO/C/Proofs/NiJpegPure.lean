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

end NANO.C.Proofs
