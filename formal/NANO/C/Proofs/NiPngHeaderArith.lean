/-
  Low-level arithmetic and evaluator helpers shared by the PNG header
  epilogue proofs (geometry, Adam7 loop and the 16 stores).
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

@[simp] theorem png_bin_u32_add (a b : Nat) :
    evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (.int ⟨32, false⟩ ((a + b) % 4294967296)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.modulus]

@[simp] theorem png_bin_u32_mul (a b : Nat) :
    evalBin .mul (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (.int ⟨32, false⟩ ((a * b) % 4294967296)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.modulus]

theorem png_bin_u32_shr (a k : Nat) (hk : k < 32) :
    evalBin .shr (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ k)
      = .ok (.int ⟨32, false⟩ (a / 2 ^ k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.modulus, IntTy.toInt,
    IntTy.signed, C.guard, hk]

theorem png_bin_u32_shr3 (a : Nat) :
    evalBin .shr (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ 3)
      = .ok (.int ⟨32, false⟩ (a / 2 ^ 3)) :=
  png_bin_u32_shr a 3 (by decide)

@[simp] theorem png_bin_u64_add (a b : Nat) :
    evalBin .add (some ⟨64, false⟩) (.int ⟨64, false⟩ a) (.int ⟨64, false⟩ b)
      = .ok (.int ⟨64, false⟩ ((a + b) % 18446744073709551616)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.modulus]

@[simp] theorem png_bin_u64_mul (a b : Nat) :
    evalBin .mul (some ⟨64, false⟩) (.int ⟨64, false⟩ a) (.int ⟨64, false⟩ b)
      = .ok (.int ⟨64, false⟩ ((a * b) % 18446744073709551616)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.modulus]

theorem png_bin_u64_shr (a k : Nat) (hk : k < 64) :
    evalBin .shr (some ⟨64, false⟩) (.int ⟨64, false⟩ a) (.int ⟨32, false⟩ k)
      = .ok (.int ⟨64, false⟩ (a / 2 ^ k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.modulus, IntTy.toInt,
    IntTy.signed, C.guard, hk]

theorem png_bin_u64_shr3 (a : Nat) :
    evalBin .shr (some ⟨64, false⟩) (.int ⟨64, false⟩ a) (.int ⟨32, false⟩ 3)
      = .ok (.int ⟨64, false⟩ (a / 2 ^ 3)) :=
  png_bin_u64_shr a 3 (by decide)

theorem png_cast_u64_self {n : Nat} (hn : n < 18446744073709551616) :
    evalCast ⟨64, false⟩ (.int ⟨64, false⟩ n) = .ok (.int ⟨64, false⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hn]

theorem png_cast_u32_self {n : Nat} (hn : n < 4294967296) :
    evalCast ⟨32, false⟩ (.int ⟨32, false⟩ n) = .ok (.int ⟨32, false⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hn]

theorem png_cast_u32_u64 {n : Nat} (hn : n < 4294967296) :
    evalCast ⟨64, false⟩ (.int ⟨32, false⟩ n) = .ok (.int ⟨64, false⟩ n) :=
  u32_u64_cast n hn

theorem png_cast_u32_u8 (n : Nat) :
    evalCast ⟨8, false⟩ (.int ⟨32, false⟩ n) = .ok (.int ⟨8, false⟩ (n % 256)) := by
  simp [evalCast, IntTy.modulus]

theorem png_cast_i32_u8_zero :
    evalCast ⟨8, false⟩ (.int ⟨32, true⟩ 0) = .ok (.int ⟨8, false⟩ 0) := by
  simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.signed]

theorem png_cast_i32_u8_one :
    evalCast ⟨8, false⟩ (.int ⟨32, true⟩ 1) = .ok (.int ⟨8, false⟩ 1) := by
  simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.signed]

theorem png_add_mod_mod (a b M : Nat) : (a + b % M) % M = (a + b) % M := by
  rw [Nat.add_mod, Nat.mod_mod]
  simp [Nat.add_mod]

theorem png_mul_mod_mod (a b M : Nat) : (a * (b % M)) % M = (a * b) % M := by
  rw [Nat.mul_mod, Nat.mod_mod]
  simp [Nat.mul_mod]

theorem pngPassSize_lt {dim start step : Nat} (hd : dim < 4294967296)
    (hsafe : dim - start + step < 4294967296) :
    pngPassSize dim start step < 4294967296 := by
  unfold pngPassSize
  split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  · decide

/-! ### Evaluator wrappers -/

theorem png_ev_u32_add_exact {s : State} {a b : Expr} {n k : Nat}
    (ha : EvE Gen.prog s a (.int ⟨32, false⟩ n))
    (hb : EvE Gen.prog s b (.int ⟨32, false⟩ k))
    (h : n + k < 4294967296) :
    EvE Gen.prog s (.bin .add (some ⟨32, false⟩) a b) (.int ⟨32, false⟩ (n + k)) := by
  refine EvE.bin (v := .int ⟨32, false⟩ (n + k)) ha hb ?_
  rw [png_bin_u32_add, Nat.mod_eq_of_lt h]

theorem png_ev_u32_mul_exact {s : State} {a b : Expr} {n k : Nat}
    (ha : EvE Gen.prog s a (.int ⟨32, false⟩ n))
    (hb : EvE Gen.prog s b (.int ⟨32, false⟩ k))
    (h : n * k < 4294967296) :
    EvE Gen.prog s (.bin .mul (some ⟨32, false⟩) a b) (.int ⟨32, false⟩ (n * k)) := by
  refine EvE.bin (v := .int ⟨32, false⟩ (n * k)) ha hb ?_
  rw [png_bin_u32_mul, Nat.mod_eq_of_lt h]

theorem png_ev_u32_shr3 {s : State} {a : Expr} {n : Nat}
    (ha : EvE Gen.prog s a (.int ⟨32, false⟩ n)) :
    EvE Gen.prog s (.bin .shr (some ⟨32, false⟩) a (.const (.int ⟨32, false⟩ 3)))
      (.int ⟨32, false⟩ (n / 8)) := by
  refine EvE.bin (v := .int ⟨32, false⟩ (n / 8)) ha
    (EvE.const (v := .int ⟨32, false⟩ 3)) ?_
  have h := png_bin_u32_shr3 n
  simpa using h

theorem png_ev_u64_add_exact {s : State} {a b : Expr} {n k : Nat}
    (ha : EvE Gen.prog s a (.int ⟨64, false⟩ n))
    (hb : EvE Gen.prog s b (.int ⟨64, false⟩ k))
    (h : n + k < 18446744073709551616) :
    EvE Gen.prog s (.bin .add (some ⟨64, false⟩) a b) (.int ⟨64, false⟩ (n + k)) := by
  refine EvE.bin (v := .int ⟨64, false⟩ (n + k)) ha hb ?_
  rw [png_bin_u64_add, Nat.mod_eq_of_lt h]

theorem png_ev_u64_add_wrap {s : State} {a b : Expr} {n k : Nat}
    (ha : EvE Gen.prog s a (.int ⟨64, false⟩ n))
    (hb : EvE Gen.prog s b (.int ⟨64, false⟩ k)) :
    EvE Gen.prog s (.bin .add (some ⟨64, false⟩) a b)
      (.int ⟨64, false⟩ ((n + k) % 18446744073709551616)) := by
  refine EvE.bin (v := .int ⟨64, false⟩ ((n + k) % 18446744073709551616)) ha hb ?_
  exact png_bin_u64_add n k

theorem png_ev_u64_mul_exact {s : State} {a b : Expr} {n k : Nat}
    (ha : EvE Gen.prog s a (.int ⟨64, false⟩ n))
    (hb : EvE Gen.prog s b (.int ⟨64, false⟩ k))
    (h : n * k < 18446744073709551616) :
    EvE Gen.prog s (.bin .mul (some ⟨64, false⟩) a b) (.int ⟨64, false⟩ (n * k)) := by
  refine EvE.bin (v := .int ⟨64, false⟩ (n * k)) ha hb ?_
  rw [png_bin_u64_mul, Nat.mod_eq_of_lt h]

theorem png_ev_u64_mul_wrap {s : State} {a b : Expr} {n k : Nat}
    (ha : EvE Gen.prog s a (.int ⟨64, false⟩ n))
    (hb : EvE Gen.prog s b (.int ⟨64, false⟩ k)) :
    EvE Gen.prog s (.bin .mul (some ⟨64, false⟩) a b)
      (.int ⟨64, false⟩ ((n * k) % 18446744073709551616)) := by
  refine EvE.bin (v := .int ⟨64, false⟩ ((n * k) % 18446744073709551616)) ha hb ?_
  exact png_bin_u64_mul n k

theorem png_ev_u64_shr3 {s : State} {a : Expr} {n : Nat}
    (ha : EvE Gen.prog s a (.int ⟨64, false⟩ n)) :
    EvE Gen.prog s (.bin .shr (some ⟨64, false⟩) a (.const (.int ⟨32, false⟩ 3)))
      (.int ⟨64, false⟩ (n / 8)) := by
  refine EvE.bin (v := .int ⟨64, false⟩ (n / 8)) ha
    (EvE.const (v := .int ⟨32, false⟩ 3)) ?_
  have h := png_bin_u64_shr3 n
  simpa using h

theorem png_ev_cast_u32_u64 {s : State} {a : Expr} {n : Nat}
    (ha : EvE Gen.prog s a (.int ⟨32, false⟩ n)) (hn : n < 4294967296) :
    EvE Gen.prog s (.cast ⟨64, false⟩ a) (.int ⟨64, false⟩ n) :=
  EvE.cast (v := .int ⟨64, false⟩ n) ha (png_cast_u32_u64 hn)

theorem png_ev_cast_u64_self {s : State} {a : Expr} {n : Nat}
    (ha : EvE Gen.prog s a (.int ⟨64, false⟩ n)) (hn : n < 18446744073709551616) :
    EvE Gen.prog s (.cast ⟨64, false⟩ a) (.int ⟨64, false⟩ n) :=
  EvE.cast (v := .int ⟨64, false⟩ n) ha (png_cast_u64_self hn)

theorem png_ev_cast_u32_self {s : State} {a : Expr} {n : Nat}
    (ha : EvE Gen.prog s a (.int ⟨32, false⟩ n)) (hn : n < 4294967296) :
    EvE Gen.prog s (.cast ⟨32, false⟩ a) (.int ⟨32, false⟩ n) :=
  EvE.cast (v := .int ⟨32, false⟩ n) ha (png_cast_u32_self hn)

theorem png_ev_u32_ne_true {s : State} {k n c : Nat}
    (h : s.locals k = some (.int ⟨32, false⟩ n)) (hc : n ≠ c) :
    EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.var k) (.const (.int ⟨32, false⟩ c)))
      (boolVal true) := by
  have hb : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.var k) (.const (.int ⟨32, false⟩ c)))
      (boolVal (decide (n ≠ c))) := by
    refine EvE.bin (v := boolVal (decide (n ≠ c)))
      (EvE.var (p := Gen.prog) (s := s) h)
      (EvE.const (p := Gen.prog) (s := s) (v := .int ⟨32, false⟩ c)) ?_
    exact bin_u32_ne n c
  simpa [hc] using hb

theorem png_ev_u32_ne_false {s : State} {k n c : Nat}
    (h : s.locals k = some (.int ⟨32, false⟩ n)) (hc : n = c) :
    EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.var k) (.const (.int ⟨32, false⟩ c)))
      (boolVal false) := by
  have hb : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.var k) (.const (.int ⟨32, false⟩ c)))
      (boolVal (decide (n ≠ c))) := by
    refine EvE.bin (v := boolVal (decide (n ≠ c)))
      (EvE.var (p := Gen.prog) (s := s) h)
      (EvE.const (p := Gen.prog) (s := s) (v := .int ⟨32, false⟩ c)) ?_
    exact bin_u32_ne n c
  simpa [hc] using hb

end NANO.C.Proofs
