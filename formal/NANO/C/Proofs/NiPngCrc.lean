/-
  `ni_png_crc32` refines `NANO.pngCrc32`.

  The C helper keeps `crc` in a `uint32_t`, `i` in a `uint64_t` and `j` in an
  `int32_t`.  All CRC arithmetic is bitwise, so every intermediate stays below
  `2^32` and the unsigned MiniC operations agree exactly with the `Nat`
  transliteration in `NANO.Png`.

  Note on `n`: the index `i` is a `uint64_t`, so for `n >= 2^64` the loop would
  wrap `i` and never terminate.  A well-formed call therefore needs
  `n < 2^64`; this is stated explicitly in the top-level theorem.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Proofs.NiBmpDecode
import NANO.Png

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000000
set_option maxHeartbeats 6000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Nat-side CRC functions (definitionally the spec's `round8`/`step`) -/

def crcBitStep (c : Nat) : Nat :=
  let mask := if Nat.land c 1 = 1 then 0xedb88320 else 0
  Nat.xor (Nat.shiftRight c 1) mask

def crcFold (k c : Nat) : Nat := (List.range k).foldl (fun c _ => crcBitStep c) c

def crcByteStep (c : Nat) (b : UInt8) : Nat := crcFold 8 (Nat.xor c b.toNat)

theorem crcBitStep_eq (c : Nat) :
    crcBitStep c = (c / 2) ^^^ (if c &&& 1 = 1 then 3988292384 else 0) := by
  simp [crcBitStep, Nat.shiftRight_eq_div_pow]

theorem crcBitStep_lt (c : Nat) (hc : c < 4294967296) : crcBitStep c < 4294967296 := by
  rw [crcBitStep_eq]
  exact Nat.xor_lt_two_pow (n := 32)
    (Nat.lt_of_le_of_lt (Nat.div_le_self c 2) hc) (by split <;> omega)

theorem crcFold_succ (k c : Nat) : crcFold (k + 1) c = crcBitStep (crcFold k c) := by
  unfold crcFold
  rw [List.range_succ, List.foldl_append]
  simp

theorem crcFold_comm (k c : Nat) : crcFold k (crcBitStep c) = crcBitStep (crcFold k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
      rw [crcFold_succ, crcFold_succ, ih]

theorem crcFold_lt (k c : Nat) (hc : c < 4294967296) : crcFold k c < 4294967296 := by
  induction k generalizing c with
  | zero => exact hc
  | succ k ih =>
      rw [crcFold_succ, ← crcFold_comm k c]
      exact ih _ (crcBitStep_lt c hc)

theorem crcByteStep_lt (c : Nat) (b : UInt8) (hc : c < 4294967296) :
    crcByteStep c b < 4294967296 := by
  unfold crcByteStep
  exact crcFold_lt 8 _ (by
    have hb : b.toNat < 4294967296 := by have := b.toNat_lt; omega
    exact Nat.xor_lt_two_pow (n := 32) hc hb)

theorem pngCrc32_eq_fold (d : List UInt8) :
    pngCrc32 d = ((d.foldl crcByteStep 4294967295) ^^^ 4294967295) := by
  rfl

theorem foldl_take_succ {α β : Type} (f : β → α → β) (d : List α) (i : Nat) (a : β)
    (hi : i < d.length) :
    (d.take (i + 1)).foldl f a = f ((d.take i).foldl f a) d[i] := by
  rw [List.take_add_one (l := d) (i := i)]
  have hg : d[i]? = some d[i] := List.getElem?_eq_getElem hi
  rw [hg]
  rw [List.foldl_append]
  rfl

theorem getElem_toNat_byteAt (d : List UInt8) (i : Nat) (hi : i < d.length) :
    (d[i]).toNat = byteAt d i := by
  simp [byteAt, List.getD_eq_getElem?_getD, hi]

/-! ### Small evaluation helpers -/

theorem crc_evalCast_u32_u32 (a : Nat) (ha : a < 4294967296) :
    evalCast ⟨32, false⟩ (.int ⟨32, false⟩ a) = .ok (.int ⟨32, false⟩ a) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt ha]

theorem crc_evalCast_u8_u32 (a : Nat) (ha : a < 4294967296) :
    evalCast ⟨32, false⟩ (.int ⟨8, false⟩ a) = .ok (.int ⟨32, false⟩ a) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt ha]

theorem crc_evalCast_u32_i32 (a : Nat) (ha : a < 4294967296) :
    evalCast ⟨32, true⟩ (.int ⟨32, false⟩ a) = .ok (.int ⟨32, true⟩ a) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt ha]

theorem crc_evalCast_i32_id (a : Nat) (ha : a < 2147483648) :
    evalCast ⟨32, true⟩ (.int ⟨32, true⟩ a) = .ok (.int ⟨32, true⟩ a) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (show a < 4294967296 by omega),
    toInt_i32_small ha]

theorem crc_evalCast_u64_id (a : Nat) (ha : a < 18446744073709551616) :
    evalCast ⟨64, false⟩ (.int ⟨64, false⟩ a) = .ok (.int ⟨64, false⟩ a) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt ha]

theorem crc_neg_i32_bit (b : Nat) (hb : b ≤ 1) :
    evalUn .neg ⟨32, true⟩ (.int ⟨32, true⟩ b) =
      .ok (.int ⟨32, true⟩ (if b = 1 then 4294967295 else 0)) := by
  rcases Nat.eq_zero_or_pos b with rfl | hpos
  · norm_num [evalUn, arith, intOf, IntTy.wrap, IntTy.modulus, IntTy.inRange,
      IntTy.toInt, IntTy.minVal, IntTy.maxVal, Res.bind]
  · have hb1 : b = 1 := by omega
    subst b
    norm_num [evalUn, arith, intOf, IntTy.wrap, IntTy.modulus, IntTy.inRange,
      IntTy.toInt, IntTy.minVal, IntTy.maxVal, Res.bind]

theorem crc_mask_cast_i32_u32 (b : Nat) :
    evalCast ⟨32, false⟩ (.int ⟨32, true⟩ (if b = 1 then 4294967295 else 0)) =
      .ok (.int ⟨32, false⟩ (if b = 1 then 4294967295 else 0)) := by
  exact cast_u32_i32 _ (by split <;> omega)

theorem bin_u32_shr_one (a : Nat) :
    evalBin .shr (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ 1) =
      .ok (.int ⟨32, false⟩ (a / 2)) := by
  simp [evalBin, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, isPtr, C.guard]

theorem bin_u32_xor (a b : Nat) :
    evalBin .bxor (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b) =
      .ok (.int ⟨32, false⟩ (a ^^^ b)) := rfl

theorem bin_u32_and (a b : Nat) :
    evalBin .band (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b) =
      .ok (.int ⟨32, false⟩ (a &&& b)) := rfl

theorem band_poly_mask (b : Nat) :
    3988292384 &&& (if b = 1 then 4294967295 else 0) =
      (if b = 1 then 3988292384 else 0) := by
  split <;> norm_num

theorem crc_add_i32_small {s : State} {j : Nat} (hj : j < 8)
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ j)) :
    EvE Gen.prog s
      (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 4)) (.const (.int ⟨32, true⟩ 1)))
      (.int ⟨32, true⟩ (j + 1)) := by
  have hc : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 4)) (.int ⟨32, true⟩ j) :=
    EvE.cast (EvE.var l4) (crc_evalCast_i32_id j (by omega))
  refine EvE.bin hc (EvE.const _) ?_
  rw [bin_i32_add, toInt_i32_small (by omega : j < 2147483648),
    toInt_i32_small (by omega : 1 < 2147483648),
    arith_i32_rng (by omega) (by omega)]
  have hz0 : 0 ≤ (j : Int) + (1 : Int) := by omega
  have hz1 : (j : Int) + 1 < 4294967296 := by omega
  simp only [IntTy.wrap, IntTy.modulus]
  norm_num
  rw [Int.emod_eq_of_lt hz0 hz1]
  norm_num

theorem crc_inc_j {s : State} {j : Nat} (hj : j < 8)
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ j)) :
    ExS Gen.prog s
      (.set 4 (.cast ⟨32, true⟩
        (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 4)) (.const (.int ⟨32, true⟩ 1)))))
      .normal { s with locals := s.locals.upd 4 (.int ⟨32, true⟩ (j + 1)) } :=
  ExS.set (EvE.cast (crc_add_i32_small hj l4) (crc_evalCast_i32_id (j + 1) (by omega)))

theorem crc_inc_i {s : State} {i : Nat} (hi : i + 1 < 18446744073709551616)
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ i)) :
    ExS Gen.prog s
      (.set 3 (.cast ⟨64, false⟩
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.const (.int ⟨64, false⟩ 1)))))
      .normal { s with locals := s.locals.upd 3 (.int ⟨64, false⟩ (i + 1)) } := by
  have hc : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ i) :=
    EvE.cast (EvE.var l3) (crc_evalCast_u64_id i (by omega))
  have ha : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.const (.int ⟨64, false⟩ 1)))
      (.int ⟨64, false⟩ (i + 1)) := by
    refine EvE.bin hc (EvE.const _) ?_
    exact bin_u64_add i 1 hi
  exact ExS.set (EvE.cast ha (crc_evalCast_u64_id (i + 1) hi))

/-! ### The three statement bodies of the generated C helper -/

def crcMaskExpr : Expr :=
  .cast ⟨32, false⟩ (.un .neg ⟨32, true⟩
    (.cast ⟨32, true⟩ (.bin .band (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 1)))))

def crcRoundExpr : Expr :=
  .bin .bxor (some ⟨32, false⟩)
    (.bin .shr (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 1)))
    (.bin .band (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3988292384)) (.var 5))

def crcByteExpr : Expr :=
  .cast ⟨32, false⟩ (.bin .bxor (some ⟨32, false⟩)
    (.cast ⟨32, false⟩ (.var 2))
    (.cast ⟨32, false⟩ (.cast ⟨32, false⟩
      (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))))

theorem crc_mask_evE {s : State} {c : Nat} (hc : c < 4294967296)
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ c)) :
    EvE Gen.prog s crcMaskExpr
      (.int ⟨32, false⟩ (if c &&& 1 = 1 then 4294967295 else 0)) := by
  have hb_lt : c &&& 1 < 2 := by
    simpa using (Nat.and_lt_two_pow c (n := 1) (by decide : 1 < 2 ^ 1))
  have hb_le : c &&& 1 ≤ 1 := by omega
  have hband : EvE Gen.prog s
      (.bin .band (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (c &&& 1)) :=
    EvE.bin (EvE.var l2) (EvE.const _) (by rfl)
  have hcast_i : EvE Gen.prog s
      (.cast ⟨32, true⟩ (.bin .band (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨32, true⟩ (c &&& 1)) :=
    EvE.cast hband (crc_evalCast_u32_i32 _ (by omega))
  have hneg : EvE Gen.prog s
      (.un .neg ⟨32, true⟩
        (.cast ⟨32, true⟩ (.bin .band (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 1)))))
      (.int ⟨32, true⟩ (if c &&& 1 = 1 then 4294967295 else 0)) :=
    EvE.un hcast_i (crc_neg_i32_bit _ hb_le)
  exact EvE.cast hneg (crc_mask_cast_i32_u32 _)

theorem crc_round_evE {s : State} {c mask : Nat} (hc : c < 4294967296)
    (hmask : mask = (if c &&& 1 = 1 then 4294967295 else 0))
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ c))
    (l5 : s.locals 5 = some (.int ⟨32, false⟩ mask)) :
    EvE Gen.prog s crcRoundExpr (.int ⟨32, false⟩ (crcBitStep c)) := by
  have hshr : EvE Gen.prog s
      (.bin .shr (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (c / 2)) :=
    EvE.bin (EvE.var l2) (EvE.const _) (bin_u32_shr_one c)
  have hband : EvE Gen.prog s
      (.bin .band (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3988292384)) (.var 5))
      (.int ⟨32, false⟩ (if c &&& 1 = 1 then 3988292384 else 0)) := by
    refine EvE.bin (EvE.const _) (EvE.var l5) ?_
    rw [bin_u32_and, hmask, band_poly_mask]
  have hx : EvE Gen.prog s crcRoundExpr
      (.int ⟨32, false⟩ ((c / 2) ^^^ (if c &&& 1 = 1 then 3988292384 else 0))) :=
    EvE.bin hshr hband (by rfl)
  simpa [crcBitStep_eq] using hx

/-! ### The inner eight-round loop -/

theorem crc_loop0_exs :
    ∀ (cnt j c : Nat) (s : State), j + cnt = 8 → j ≤ 8 → c < 4294967296 →
      s.locals 2 = some (.int ⟨32, false⟩ c) →
      s.locals 4 = some (.int ⟨32, true⟩ j) →
      ∃ s', ExS Gen.prog s Gen.ni_png_crc32_loop0 .normal s' ∧
        s'.locals 2 = some (.int ⟨32, false⟩ (crcFold cnt c)) ∧
        s'.locals 4 = some (.int ⟨32, true⟩ 8) ∧
        (∀ k, k ≠ 2 → k ≠ 4 → k ≠ 5 → s'.locals k = s.locals k) ∧
        s'.mem = s.mem ∧ s'.ro = s.ro := by
  intro cnt
  induction cnt with
  | zero =>
      intro j c s hcnt hj hc l2 l4
      have hj8 : j = 8 := by omega
      subst j
      have hcond : EvE Gen.prog s
          (.bin .lt (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 8)))
          (boolVal false) := by
        refine EvE.bin (EvE.var l4) (EvE.const _) ?_
        rw [bin_i32_lt]
        simp [toInt_i32_small (by omega : 8 < 2147483648)]
      have hb : ExS Gen.prog s
          (.ite (.bin .lt (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 8)))
            (.seq (.set 5 crcMaskExpr) (.set 2 crcRoundExpr)) .brk) .brk s :=
        ExS.ite hcond (truthy_boolVal false) ExS.brk
      refine ⟨s, ExS.loop_brk hb, ?_, l4, ?_, rfl, rfl⟩
      · simpa [crcFold] using l2
      · intro k hk2 hk4 hk5
        rfl
  | succ cnt ih =>
      intro j c s hcnt hj hc l2 l4
      have hj8 : j < 8 := by omega
      let mask : Nat := if c &&& 1 = 1 then 4294967295 else 0
      have hcond : EvE Gen.prog s
          (.bin .lt (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 8)))
          (boolVal true) := by
        refine EvE.bin (EvE.var l4) (EvE.const _) ?_
        rw [bin_i32_lt]
        simp only [toInt_i32_small (by omega : j < 2147483648),
          toInt_i32_small (by omega : 8 < 2147483648)]
        norm_num
        rw [decide_eq_true_eq.mpr hj8]
      have hmask : ExS Gen.prog s (.set 5 crcMaskExpr) .normal
          { s with locals := s.locals.upd 5 (.int ⟨32, false⟩ mask) } :=
        ExS.set (crc_mask_evE hc l2)
      let s1 : State := { s with locals := s.locals.upd 5 (.int ⟨32, false⟩ mask) }
      have l2_1 : s1.locals 2 = some (.int ⟨32, false⟩ c) := by
        simpa [s1] using l2
      have l5_1 : s1.locals 5 = some (.int ⟨32, false⟩ mask) := by
        simp [s1]
      have hround : ExS Gen.prog s1 (.set 2 crcRoundExpr) .normal
          { s1 with locals := s1.locals.upd 2 (.int ⟨32, false⟩ (crcBitStep c)) } :=
        ExS.set (crc_round_evE hc (by rfl) l2_1 l5_1)
      let s2 : State := { s1 with locals := s1.locals.upd 2 (.int ⟨32, false⟩ (crcBitStep c)) }
      have hb : ExS Gen.prog s
          (.ite (.bin .lt (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 8)))
            (.seq (.set 5 crcMaskExpr) (.set 2 crcRoundExpr)) .brk) .normal s2 :=
        ExS.ite hcond (truthy_boolVal true)
          (by simpa [s1, s2] using ExS.seq hmask hround)
      have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ j) := by
        simpa [s2, s1] using l4
      have hsinc : ExS Gen.prog s2
          (.set 4 (.cast ⟨32, true⟩
            (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 4)) (.const (.int ⟨32, true⟩ 1)))))
          .normal { s2 with locals := s2.locals.upd 4 (.int ⟨32, true⟩ (j + 1)) } :=
        crc_inc_j hj8 l4_2
      let s3 : State := { s2 with locals := s2.locals.upd 4 (.int ⟨32, true⟩ (j + 1)) }
      have l2_3 : s3.locals 2 = some (.int ⟨32, false⟩ (crcBitStep c)) := by
        simp [s3, s2, s1]
      have l4_3 : s3.locals 4 = some (.int ⟨32, true⟩ (j + 1)) := by
        simp [s3]
      obtain ⟨s', hloop, hl2, hl4, hother, hmem, hro⟩ :=
        ih (j + 1) (crcBitStep c) s3 (by omega) (by omega)
          (crcBitStep_lt c hc) l2_3 l4_3
      refine ⟨s', ExS.loop_next hb (Or.inl rfl) hsinc hloop, ?_, hl4, ?_, ?_, ?_⟩
      · rw [crcFold_succ, ← crcFold_comm cnt c]
        exact hl2
      · intro k hk2 hk4 hk5
        rw [hother k hk2 hk4 hk5]
        simp [s3, s2, s1, Locals.upd_ne _ _ hk5, Locals.upd_ne _ _ hk4,
          Locals.upd_ne _ _ hk2]
      · simpa [s3, s2, s1] using hmem
      · simpa [s3, s2, s1] using hro

/-! ### Top-level refinement -/

theorem crc_byte_at_evE {s : State} {bd off i c : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hi : off + i < d.length) (hc : c < 4294967296)
    (l0 : s.locals 0 = some (.ptr bd off))
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ c))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ i)) :
    EvE Gen.prog s crcByteExpr (.int ⟨32, false⟩ (c ^^^ byteAt d (off + i))) := by
  have hidx : EvE Gen.prog s (.index (.var 0) (.var 3) 1) (.ptr bd (off + i)) := by
    refine EvE.index (EvE.var l0) (EvE.var l3) ?_
    simpa [ptrAddN, hm, Nat.le_of_lt hi]
  have hload : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
      (.int ⟨8, false⟩ (byteAt d (off + i))) :=
    EvE.load hidx (load_byte_dyn s.mem bd d hm (off + i) hi)
  have hc1 : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 2)) (.int ⟨32, false⟩ c) :=
    EvE.cast (EvE.var l2) (crc_evalCast_u32_u32 c hc)
  have hb1 : EvE Gen.prog s
      (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
      (.int ⟨32, false⟩ (byteAt d (off + i))) :=
    EvE.cast hload (crc_evalCast_u8_u32 _ (by have := byteAt_lt d (off + i); omega))
  have hb2 : EvE Gen.prog s
      (.cast ⟨32, false⟩ (.cast ⟨32, false⟩
        (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))))
      (.int ⟨32, false⟩ (byteAt d (off + i))) :=
    EvE.cast hb1 (crc_evalCast_u32_u32 _ (by have := byteAt_lt d (off + i); omega))
  exact EvE.cast (EvE.bin hc1 hb2 (by rfl))
    (crc_evalCast_u32_u32 _ (Nat.xor_lt_two_pow (n := 32) hc
      (by have := byteAt_lt d (off + i); omega)))

theorem crc_loop1_at_exs :
    ∀ (cnt i c : Nat) (s : State) (m : Mem) (bd off : Nat) (d : List UInt8) (n : Nat),
      m bd = some d → s.mem bd = some d →
      i + cnt = n → n < 18446744073709551616 → i < 18446744073709551616 →
      off + n ≤ d.length → off + i ≤ d.length → c < 4294967296 →
      c = ((d.drop off).take i).foldl crcByteStep 4294967295 →
      s.locals 0 = some (.ptr bd off) →
      s.locals 1 = some (.int ⟨64, false⟩ n) →
      s.locals 2 = some (.int ⟨32, false⟩ c) →
      s.locals 3 = some (.int ⟨64, false⟩ i) →
      ∃ s', ExS Gen.prog s Gen.ni_png_crc32_loop1 .normal s' ∧
        s'.locals 2 = some (.int ⟨32, false⟩ (((d.drop off).take n).foldl crcByteStep 4294967295)) ∧
        s'.locals 3 = some (.int ⟨64, false⟩ n) ∧
        (∀ k, k ≠ 2 → k ≠ 3 → k ≠ 4 → k ≠ 5 → s'.locals k = s.locals k) ∧
        s'.mem = s.mem ∧ s'.ro = s.ro := by
  intro cnt
  induction cnt with
  | zero =>
      intro i c s m bd off d n hm hs_mem hcnt hn64 hi64 hn_len hi_len hc hc_eq l0 l1 l2 l3
      have hin : i = n := by omega
      subst i
      have hcond : EvE Gen.prog s
          (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1)) (boolVal false) := by
        refine EvE.bin (EvE.var l3) (EvE.var l1) ?_
        rw [bin_u64_lt]
        simp
      have hb : ExS Gen.prog s
          (.ite (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1))
            (.seq (.set 2 crcByteExpr)
              (.seq (.set 4 (.const (.int ⟨32, true⟩ 0))) Gen.ni_png_crc32_loop0))
            .brk) .brk s :=
        ExS.ite hcond (truthy_boolVal false) ExS.brk
      refine ⟨s, ExS.loop_brk hb, ?_, l3, ?_, rfl, rfl⟩
      · simpa [hc_eq] using l2
      · intro k hk2 hk3 hk4 hk5
        rfl
  | succ cnt ih =>
      intro i c s m bd off d n hm hs_mem hcnt hn64 hi64 hn_len hi_len hc hc_eq l0 l1 l2 l3
      have hi_lt_n : i < n := by omega
      have hi_lt_len : off + i < d.length := by omega
      have hi_drop_lt : i < (d.drop off).length := by simp [List.length_drop]; omega
      have hcond : EvE Gen.prog s
          (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1)) (boolVal true) := by
        refine EvE.bin (EvE.var l3) (EvE.var l1) ?_
        rw [bin_u64_lt]
        rw [decide_eq_true_eq.mpr hi_lt_n]
      have hset2 : ExS Gen.prog s (.set 2 crcByteExpr) .normal
          { s with locals := s.locals.upd 2 (.int ⟨32, false⟩ (c ^^^ byteAt d (off + i))) } :=
        ExS.set (crc_byte_at_evE hs_mem hi_lt_len hc l0 l2 l3)
      let s1 : State := { s with locals := s.locals.upd 2 (.int ⟨32, false⟩ (c ^^^ byteAt d (off + i))) }
      have hset4 : ExS Gen.prog s1 (.set 4 (.const (.int ⟨32, true⟩ 0))) .normal
          { s1 with locals := s1.locals.upd 4 (.int ⟨32, true⟩ 0) } :=
        ExS.set (EvE.const _)
      let s2 : State := { s1 with locals := s1.locals.upd 4 (.int ⟨32, true⟩ 0) }
      have l0_2 : s2.locals 0 = some (.ptr bd off) := by simpa [s2, s1] using l0
      have l1_2 : s2.locals 1 = some (.int ⟨64, false⟩ n) := by simpa [s2, s1] using l1
      have l2_2 : s2.locals 2 = some (.int ⟨32, false⟩ (c ^^^ byteAt d (off + i))) := by
        simp [s2, s1]
      have l3_2 : s2.locals 3 = some (.int ⟨64, false⟩ i) := by simpa [s2, s1] using l3
      have j0_2 : s2.locals 4 = some (.int ⟨32, true⟩ 0) := by simp [s2]
      have hxor_lt : c ^^^ byteAt d (off + i) < 4294967296 := by
        exact Nat.xor_lt_two_pow (n := 32) hc (by have := byteAt_lt d (off + i); omega)
      obtain ⟨s3, hloop0, hl2_3, _hl4_3, _hother3, hmem3, hro3⟩ :=
        crc_loop0_exs 8 0 (c ^^^ byteAt d (off + i)) s2 (by omega) (by omega) hxor_lt l2_2 j0_2
      let c' : Nat := crcFold 8 (c ^^^ byteAt d (off + i))
      have hc' : c' < 4294967296 := crcFold_lt 8 _ hxor_lt
      have hc'_eq : c' = ((d.drop off).take (i + 1)).foldl crcByteStep 4294967295 := by
        unfold c'
        rw [hc_eq]
        rw [foldl_take_succ crcByteStep (d.drop off) i 4294967295 hi_drop_lt]
        have hget : (d[off + i]).toNat = byteAt d (off + i) := by
          simp [byteAt, List.getD_eq_getElem?_getD, hi_lt_len]
        simp [crcByteStep, List.getElem_drop, hget]
      have hb : ExS Gen.prog s
          (.ite (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1))
            (.seq (.set 2 crcByteExpr)
              (.seq (.set 4 (.const (.int ⟨32, true⟩ 0))) Gen.ni_png_crc32_loop0))
            .brk) .normal s3 :=
        ExS.ite hcond (truthy_boolVal true)
          (by simpa [s1, s2] using ExS.seq hset2 (ExS.seq hset4 hloop0))
      have l3_3 : s3.locals 3 = some (.int ⟨64, false⟩ i) := by
        rw [_hother3 3 (by omega) (by omega) (by omega)]
        exact l3_2
      have hsinc : ExS Gen.prog s3
          (.set 3 (.cast ⟨64, false⟩
            (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.const (.int ⟨64, false⟩ 1)))))
          .normal { s3 with locals := s3.locals.upd 3 (.int ⟨64, false⟩ (i + 1)) } :=
        crc_inc_i (by omega) l3_3
      let s4 : State := { s3 with locals := s3.locals.upd 3 (.int ⟨64, false⟩ (i + 1)) }
      have l0_4 : s4.locals 0 = some (.ptr bd off) := by
        change s3.locals 0 = some (.ptr bd off)
        rw [_hother3 0 (by omega) (by omega) (by omega)]
        exact l0
      have l1_4 : s4.locals 1 = some (.int ⟨64, false⟩ n) := by
        change s3.locals 1 = some (.int ⟨64, false⟩ n)
        rw [_hother3 1 (by omega) (by omega) (by omega)]
        exact l1
      have l2_4 : s4.locals 2 = some (.int ⟨32, false⟩ c') := by
        simpa [s4, c'] using hl2_3
      have l3_4 : s4.locals 3 = some (.int ⟨64, false⟩ (i + 1)) := by simp [s4]
      have hs4_mem : s4.mem bd = some d := by
        change s3.mem bd = some d
        rw [hmem3]
        exact hs_mem
      obtain ⟨s', hloop, hl2, hl3, hother, hmem', hro'⟩ :=
        ih (i + 1) c' s4 m bd off d n hm hs4_mem (by omega) hn64 (by omega) hn_len (by omega)
          hc' hc'_eq l0_4 l1_4 l2_4 l3_4
      refine ⟨s', ExS.loop_next hb (Or.inl rfl) hsinc hloop, hl2, hl3, ?_, ?_, ?_⟩
      · intro k hk2 hk3 hk4 hk5
        calc
          s'.locals k = s4.locals k := hother k hk2 hk3 hk4 hk5
          _ = s3.locals k := by simp [s4, Locals.upd_ne _ _ hk3]
          _ = s2.locals k := _hother3 k hk2 hk4 hk5
          _ = s1.locals k := by simp [s2, Locals.upd_ne _ _ hk4]
          _ = s.locals k := by simp [s1, Locals.upd_ne _ _ hk2]
      · calc
          s'.mem = s4.mem := hmem'
          _ = s3.mem := rfl
          _ = s2.mem := hmem3
          _ = s.mem := rfl
      · calc
          s'.ro = s4.ro := hro'
          _ = s3.ro := rfl
          _ = s2.ro := hro3
          _ = s.ro := rfl

theorem ni_png_crc32_at_exs (m : Mem) (bd off : Nat) (d : List UInt8) (hm : m bd = some d)
    (n : Nat) (hn : off + n ≤ d.length) (ro : Bool)
    (hn64 : n < 18446744073709551616) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr bd off, .int ⟨64, false⟩ n], m, ro⟩
      Gen.ni_png_crc32.body
      (.ret (some (.int ⟨32, false⟩ (pngCrc32 ((d.drop off).take n))))) s' ∧
      s'.mem = m ∧ s'.ro = ro := by
  let s0 : State := ⟨frameLocals [0, 1] [.ptr bd off, .int ⟨64, false⟩ n], m, ro⟩
  have hset2 : ExS Gen.prog s0
      (.set 2 (.const (.int ⟨32, false⟩ 4294967295))) .normal
      { s0 with locals := s0.locals.upd 2 (.int ⟨32, false⟩ 4294967295) } :=
    ExS.set (EvE.const _)
  let s1 : State := { s0 with locals := s0.locals.upd 2 (.int ⟨32, false⟩ 4294967295) }
  have hset3 : ExS Gen.prog s1
      (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s1 with locals := s1.locals.upd 3 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega)))
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨64, false⟩ 0) }
  have hf0 : ((d.drop off).take 0).foldl crcByteStep 4294967295 = 4294967295 := by rfl
  obtain ⟨s3, hloop, hl2, _hl3, _hother, hmem, hro⟩ :=
    crc_loop1_at_exs n 0 4294967295 s2 m bd off d n hm (by simp [s2, s1, s0, hm])
      (by omega) hn64 (by omega) hn (by omega) (by omega) (by simpa [hf0])
      (by rfl) (by rfl)
      (by simp [s2, s1, s0]) (by rfl)
  have hret : EvE Gen.prog s3
      (.bin .bxor (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 4294967295)))
      (.int ⟨32, false⟩ (pngCrc32 ((d.drop off).take n))) := by
    refine EvE.bin (EvE.var hl2) (EvE.const _) ?_
    rw [bin_u32_xor]
    rw [← pngCrc32_eq_fold]
  refine ⟨s3,
    ExS.seq hset2 (ExS.seq (ExS.seq hset3 hloop) (ExS.ret hret)), ?_, ?_⟩
  · rw [hmem]
  · rw [hro]

theorem ni_png_crc32_exs (m : Mem) (bd : Nat) (d : List UInt8) (hm : m bd = some d)
    (n : Nat) (hn : n ≤ d.length) (ro : Bool)
    (hn64 : n < 18446744073709551616) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr bd 0, .int ⟨64, false⟩ n], m, ro⟩
      Gen.ni_png_crc32.body
      (.ret (some (.int ⟨32, false⟩ (pngCrc32 (d.take n))))) s' ∧
      s'.mem = m ∧ s'.ro = ro := by
  simpa using ni_png_crc32_at_exs m bd 0 d hm n (by simpa using hn) ro hn64

end NANO.C.Proofs
