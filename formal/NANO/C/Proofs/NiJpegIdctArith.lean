import Mathlib
import NANO.C.Gen
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegPure

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- A uniformly bounded IDCT triple product. -/
theorem idct_prod_bound_general (c i co I : Int)
    (hc1 : -4096 ≤ c) (hc2 : c ≤ 4096)
    (hi1 : -I ≤ i) (hi2 : i ≤ I)
    (hco1 : -4096 ≤ co) (hco2 : co ≤ 4096) :
    -(4096 * I * 4096) ≤ c * i * co ∧ c * i * co ≤ 4096 * I * 4096 := by
  have hx1 : -(4096 * I) ≤ c * i := by nlinarith
  have hx2 : c * i ≤ 4096 * I := by nlinarith
  constructor <;> nlinarith

/-- A uniformly bounded sum of an accumulator and one product. -/
theorem idct_sum_bound_general (sr p S P : Int)
    (hs1 : -S ≤ sr) (hs2 : sr ≤ S)
    (hp1 : -P ≤ p) (hp2 : p ≤ P) :
    -(S + P) ≤ sr + p ∧ sr + p ≤ S + P := by
  constructor <;> omega

/-- The shared two-multiply/add IDCT expression, with an abstract signed input
    value and abstract accumulator bounds. -/
theorem idct_acc_core_general {s : State} {eC eL eCos : Expr} {v y accLocal : Nat}
    {i sr I S : Int}
    (h7 : EvE Gen.prog s (.var accLocal) (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ sr)))
    (hC : EvE Gen.prog s eC (.int ⟨64, true⟩ (jpegC v).toNat))
    (hL : EvE Gen.prog s eL (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ i)))
    (hCos : EvE Gen.prog s eCos (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (jpegCos v y))))
    (hI64 : I ≤ 9223372036854775808)
    (hi1 : -I ≤ i) (hi2 : i ≤ I)
    (hs1 : -S ≤ sr) (hs2 : sr ≤ S)
    (hfit : S + 4096 * I * 4096 ≤ 9223372036854775807) :
    EvE Gen.prog s (.cast ⟨64, true⟩ (.bin .add (some ⟨64, true⟩)
        (.cast ⟨64, true⟩ (.var accLocal))
        (.cast ⟨64, true⟩ (.bin .mul (some ⟨64, true⟩)
          (.bin .mul (some ⟨64, true⟩) eC eL) eCos))))
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
        (sr + jpegC v * i * jpegCos v y))) := by
  have hC0 : 0 ≤ jpegC v := by unfold jpegC; split <;> omega
  have hCb := jpegC_bound v
  have hCob := jpegCos_bound v y
  have hCi : jpegC v < 9223372036854775808 := by omega
  have hCto : IntTy.toInt ⟨64, true⟩ (jpegC v).toNat = jpegC v :=
    toInt_i64_ofNat (jpegC v) hC0 hCi
  have hi64_1 : -9223372036854775808 ≤ i := by omega
  have hi64_2 : i ≤ 9223372036854775807 := by omega
  have hLto : IntTy.toInt ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ i) = i :=
    toInt_wrap_i64 hi64_1 hi64_2
  have hCoto : IntTy.toInt ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (jpegCos v y)) = jpegCos v y :=
    toInt_wrap_i64 (by omega) (by omega)
  have hp := idct_prod_bound_general (jpegC v) i (jpegCos v y) I
    hCb.1 hCb.2 hi1 hi2 hCob.1 hCob.2
  have hci1 : -9223372036854775808 ≤ jpegC v * i := by nlinarith
  have hci2 : jpegC v * i ≤ 9223372036854775807 := by nlinarith
  have hmul1 : EvE Gen.prog s (.bin .mul (some ⟨64, true⟩) eC eL)
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (jpegC v * i))) := by
    have hh := ev_mul_i64 hC hL (by rwa [hCto, hLto]) (by rwa [hCto, hLto])
    rwa [hCto, hLto] at hh
  have hprod1 : -9223372036854775808 ≤ jpegC v * i * jpegCos v y := by omega
  have hprod2 : jpegC v * i * jpegCos v y ≤ 9223372036854775807 := by omega
  have hmul2 : EvE Gen.prog s
      (.bin .mul (some ⟨64, true⟩) (.bin .mul (some ⟨64, true⟩) eC eL) eCos)
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (jpegC v * i * jpegCos v y))) := by
    have hh := ev_mul_i64 hmul1 hCos
      (by rw [toInt_wrap_i64 hci1 hci2, hCoto]; exact hprod1)
      (by rw [toInt_wrap_i64 hci1 hci2, hCoto]; exact hprod2)
    rwa [toInt_wrap_i64 hci1 hci2, hCoto] at hh
  have c7 : EvE Gen.prog s (.cast ⟨64, true⟩ (.var accLocal))
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ sr)) :=
    ev_cast_i64_id h7 (wrap_i64_lt _)
  have c2 : EvE Gen.prog s
      (.cast ⟨64, true⟩ (.bin .mul (some ⟨64, true⟩)
        (.bin .mul (some ⟨64, true⟩) eC eL) eCos))
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (jpegC v * i * jpegCos v y))) :=
    ev_cast_i64_id hmul2 (wrap_i64_lt _)
  have hb1 : -9223372036854775808 ≤
      IntTy.toInt ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ sr) +
      IntTy.toInt ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (jpegC v * i * jpegCos v y)) := by
    rw [toInt_wrap_i64 (by omega) (by omega), toInt_wrap_i64 hprod1 hprod2]
    have hS64 : S ≤ 9223372036854775808 := by omega
    omega
  have hb2 : IntTy.toInt ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ sr) +
      IntTy.toInt ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (jpegC v * i * jpegCos v y)) ≤
      9223372036854775807 := by
    rw [toInt_wrap_i64 (by omega) (by omega), toInt_wrap_i64 hprod1 hprod2]
    have hS64 : S ≤ 9223372036854775808 := by omega
    omega
  have hadd := ev_add_i64 c7 c2 hb1 hb2
  have hfin := ev_cast_i64_id hadd (wrap_i64_lt _)
  rw [toInt_wrap_i64 (by omega) (by omega), toInt_wrap_i64 hprod1 hprod2] at hfin
  exact hfin

/-- Signed int64 right shift by a small constant. -/
theorem bin_i64_shr (n k : Nat) (hk : k < 64) :
    evalBin .shr (some ⟨64, true⟩) (.int ⟨64, true⟩ n) (.int ⟨32, true⟩ k)
      = .ok (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
          (IntTy.toInt ⟨64, true⟩ n / (2 : Int) ^ k))) := by
  have hk' : IntTy.toInt ⟨32, true⟩ k = (k : Int) := toInt_i32_small (by omega)
  have hk2 : (IntTy.toInt ⟨32, true⟩ k).toNat = k := by rw [hk']; omega
  have hk0 : (0 : Int) ≤ k := by omega
  have hk64 : (k : Int) < 64 := by exact_mod_cast hk
  have hg : (decide ((0 : Int) ≤ k) && decide ((k : Int) < 64)) = true := by
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hk0, decide_eq_true hk64⟩
  have hw64 : ((⟨64, true⟩ : IntTy).width : Int) = 64 := rfl
  simp only [evalBin, evalBinInt, binInt, intOf, isPtr, C.guard, hk', hk2, hw64, hg,
    ↓reduceIte, ite_true, ite_false, Int.toNat_natCast, Bool.and_false,
    Bool.false_eq_true, reduceCtorEq, Res.bind_ok, Res.bind_eq, pure, Res.ok, Res.bind]

/-- Signed int64 right shift as an expression. -/
theorem ev_i64_shr {s : State} {a : Expr} {n k : Nat}
    (ha : EvE Gen.prog s a (.int ⟨64, true⟩ n)) (hk : k < 64) :
    EvE Gen.prog s (.bin .shr (some ⟨64, true⟩) a (.const (.int ⟨32, true⟩ k)))
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
        (jpegAshr (IntTy.toInt ⟨64, true⟩ n) k))) := by
  refine EvE.bin ha (EvE.const _) ?_
  rw [bin_i64_shr n k hk]
  rfl

/-- The concrete `((int64_t)1 << 37)` expression. -/
theorem eval_i64_shl_one_37 :
    evalBin .shl (some ⟨64, true⟩) (.int ⟨64, true⟩ 1) (.int ⟨32, true⟩ 37)
      = .ok (.int ⟨64, true⟩ 137438953472) := by
  rfl

/-- Casting a bounded nonnegative int64 value to uint8 is exact. -/
theorem cast_i64_u8_of_bounds (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 255) :
    evalCast ⟨8, false⟩ (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ z))
      = .ok (.int ⟨8, false⟩ z.toNat) := by
  have hz64_1 : -9223372036854775808 ≤ z := by omega
  have hz64_2 : z ≤ 9223372036854775807 := by omega
  rw [evalCast, toInt_wrap_i64 hz64_1 hz64_2]
  have hm : (⟨8, false⟩ : IntTy).modulus = 256 := rfl
  simp only [IntTy.wrap, hm]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

/-- The cast as an expression, for a represented int64 value. -/
theorem ev_cast_i64_u8 {s : State} {a : Expr} {z : Int}
    (ha : EvE Gen.prog s a (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ z)))
    (h0 : 0 ≤ z) (h1 : z ≤ 255) :
    EvE Gen.prog s (.cast ⟨8, false⟩ a) (.int ⟨8, false⟩ z.toNat) :=
  EvE.cast ha (cast_i64_u8_of_bounds z h0 h1)

end NANO.C.Proofs
