/-
  Loop refinements for `ni_gif_decode_into` (GIF LZW decoder, fid 28):
  loops 0 (bit accumulator), 1 (dictionary chain), 2 (interlace pass
  advance), and 3 (stack-pop pixel emitter).  Loop 4 (the LZW code loop) is
  refined in `NiGifDecodeTop.lean`.
-/
import NANO.C.Proofs.NiGifDecodeDefs

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ## Small evaluation helpers -/

theorem gif_cast_u8_u32 (n : Nat) (h : n < 256) :
    evalCast ⟨32, false⟩ (.int ⟨8, false⟩ n) = .ok (.int ⟨32, false⟩ n) := by
  have hlt : n < 4294967296 := by omega
  simp [evalCast, IntTy.modulus, IntTy.wrap, Nat.mod_eq_of_lt hlt]

theorem gif_bin_u32_mul (n k : Nat) (h : n * k < 4294967296) :
    evalBin .mul (some ⟨32, false⟩) (.int ⟨32, false⟩ n) (.int ⟨32, false⟩ k) =
      .ok (.int ⟨32, false⟩ (n * k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus,
    Nat.mod_eq_of_lt h]

theorem gif_bin_u32_add (n k : Nat) (h : n + k < 4294967296) :
    evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ n) (.int ⟨32, false⟩ k) =
      .ok (.int ⟨32, false⟩ (n + k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus,
    Nat.mod_eq_of_lt h]

theorem gif_bin_u32_shl (x k : Nat) (hk : k < 32) :
    evalBin .shl (some ⟨32, false⟩) (.int ⟨32, false⟩ x) (.int ⟨32, false⟩ k) =
      .ok (.int ⟨32, false⟩ ((x * 2 ^ k) % 4294967296)) := by
  have hk0 : (0 : Int) ≤ (k : Int) := Int.ofNat_nonneg k
  have hki : (k : Int) < 32 := by exact_mod_cast hk
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, IntTy.toInt,
    C.guard, hk, hk0, hki, Int.ofNat_lt]

theorem gif_bin_u32_ge (n k : Nat) :
    evalBin .ge (some ⟨32, false⟩) (.int ⟨32, false⟩ n) (.int ⟨32, false⟩ k) =
      .ok (boolVal (decide (n ≥ k))) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus]

theorem gif_cast_u16_i32 (n : Nat) (h : n < 65536) :
    evalCast ⟨32, true⟩ (.int ⟨16, false⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (show n < 4294967296 from by omega)]

theorem gif_cast_u16_u32 (n : Nat) (h : n < 65536) :
    evalCast ⟨32, false⟩ (.int ⟨16, false⟩ n) = .ok (.int ⟨32, false⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (show n < 4294967296 from by omega)]

theorem gif_bin_i32_ge_small (n k : Nat) (hn : n < 2147483648)
    (hk : k < 2147483648) :
    evalBin .ge (some ⟨32, true⟩) (.int ⟨32, true⟩ n) (.int ⟨32, true⟩ k) =
      .ok (boolVal (decide (n ≥ k))) := by
  rw [bin_i32_ge]
  have h1 : (⟨32, true⟩ : IntTy).toInt n = (n : Int) := by
    unfold IntTy.toInt
    simp [show (2 : Nat) ^ (32 - 1) = 2147483648 from rfl,
      ite_eq_right (show ¬ (2147483648 ≤ n) from by omega)]
  have h2 : (⟨32, true⟩ : IntTy).toInt k = (k : Int) := by
    unfold IntTy.toInt
    simp [show (2 : Nat) ^ (32 - 1) = 2147483648 from rfl,
      ite_eq_right (show ¬ (2147483648 ≤ k) from by omega)]
  rw [h1, h2]
  simp [decide_eq_true_eq, Int.ofNat_le]

theorem gif_uint8_roundtrip (v : UInt8) : v.toNat.toUInt8 = v := by
  apply UInt8.toBitVec_inj.1
  simp [Nat.toUInt8, UInt8.toBitVec_ofNat, UInt8.toBitVec]

theorem gif_i32_toInt_small (n : Nat) (h : n < 2147483648) :
    (⟨32, true⟩ : IntTy).toInt n = (n : Int) := by
  unfold IntTy.toInt
  simp [show (2 : Nat) ^ (32 - 1) = 2147483648 from rfl,
    ite_eq_right (show ¬ (2147483648 ≤ n) from by omega)]

theorem gif_cast_u8_i32 (n : Nat) (h : n < 256) :
    evalCast ⟨32, true⟩ (.int ⟨8, false⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (show n < 4294967296 from by omega)]

theorem gif_cast_u8_u64 (n : Nat) (h : n < 256) :
    evalCast ⟨64, false⟩ (.int ⟨8, false⟩ n) = .ok (.int ⟨64, false⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (show n < 18446744073709551616 from by omega)]

theorem gif_cast_u32_u8_small (n : Nat) (h : n < 256) :
    evalCast ⟨8, false⟩ (.int ⟨32, false⟩ n) = .ok (.int ⟨8, false⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h]

theorem gif_cast_u64_u64 (n : Nat) (h : n < 18446744073709551616) :
    evalCast ⟨64, false⟩ (.int ⟨64, false⟩ n) = .ok (.int ⟨64, false⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h]

theorem gif_bin_i32_eq_small (n k : Nat) (hn : n < 2147483648)
    (hk : k < 2147483648) :
    evalBin .eq (some ⟨32, true⟩) (.int ⟨32, true⟩ n) (.int ⟨32, true⟩ k) =
      .ok (boolVal (decide (n = k))) := by
  rw [bin_i32_eq, gif_i32_toInt_small n hn, gif_i32_toInt_small k hk]
  simp [Int.ofNat_inj]

theorem gif_bin_i32_ne_small (n k : Nat) (hn : n < 2147483648)
    (hk : k < 2147483648) :
    evalBin .ne (some ⟨32, true⟩) (.int ⟨32, true⟩ n) (.int ⟨32, true⟩ k) =
      .ok (boolVal (decide (n ≠ k))) := by
  rw [bin_i32_ne, gif_i32_toInt_small n hn, gif_i32_toInt_small k hk]
  simp [ne_eq, Int.ofNat_inj]

theorem gif_bin_u32_or (n k : Nat) (h : n ||| k < 4294967296) :
    evalBin .bor (some ⟨32, false⟩) (.int ⟨32, false⟩ n) (.int ⟨32, false⟩ k) =
      .ok (.int ⟨32, false⟩ (n ||| k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus,
    Nat.mod_eq_of_lt h]

private theorem gif_eval_palette_base (s : State) (db coff idx : Nat) (d : List UInt8)
    (h0 : s.locals 0 = some (.ptr db 0))
    (h12 : s.locals 12 = some (.int ⟨64, false⟩ coff))
    (h38 : s.locals 38 = some (.int ⟨8, false⟩ idx))
    (hmD : s.mem db = some d)
    (hidx : idx < 256)
    (hsum : coff + idx * 3 < 18446744073709551616)
    (hpal : coff + idx * 3 + 1 ≤ d.length) :
    EvE Gen.prog s
      (.load (.int ⟨8, false⟩)
        (.index (.var 0)
          (.bin .add (some ⟨64, false⟩) (.var 12)
            (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))) 1))
      (.int ⟨8, false⟩ (byteAt d (coff + idx * 3))) := by
  have hidx64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 38))
      (.int ⟨64, false⟩ idx) :=
    EvE.cast (EvE.var h38) (gif_cast_u8_u64 idx hidx)
  have hc3 : EvE Gen.prog s
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))) (.int ⟨64, false⟩ 3) :=
    EvE.cast (EvE.const _) (u32_u64_cast 3 (by omega))
  have hmul : EvE Gen.prog s
      (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
      (.int ⟨64, false⟩ (idx * 3)) :=
    EvE.bin hidx64 hc3 (bin_u64_mul idx 3 (by omega))
  have hadd : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 12)
        (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
      (.int ⟨64, false⟩ (coff + idx * 3)) :=
    EvE.bin (EvE.var h12) hmul (bin_u64_add coff (idx * 3) hsum)
  have hptr : EvE Gen.prog s
      (.index (.var 0)
        (.bin .add (some ⟨64, false⟩) (.var 12)
          (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))) 1)
      (.ptr db (0 + (coff + idx * 3) * 1)) := by
    refine EvE.index (EvE.var h0) hadd ?_
    change ptrAddN s.mem (.ptr db 0) ((coff + idx * 3) * 1) =
      .ok (.ptr db (0 + (coff + idx * 3) * 1))
    exact ptrAddN_ok hmD (by omega)
  refine EvE.load hptr ?_
  have hbyte : byteAt d (0 + (coff + idx * 3) * 1) = byteAt d (coff + idx * 3) := by
    congr 1; omega
  exact gif_load_u8 s.mem db (0 + (coff + idx * 3) * 1) (byteAt d (coff + idx * 3))
    d hmD (by omega) hbyte

private theorem gif_eval_palette_add (s : State) (db coff idx k : Nat) (d : List UInt8)
    (h0 : s.locals 0 = some (.ptr db 0))
    (h12 : s.locals 12 = some (.int ⟨64, false⟩ coff))
    (h38 : s.locals 38 = some (.int ⟨8, false⟩ idx))
    (hmD : s.mem db = some d)
    (hidx : idx < 256) (hk32 : k < 4294967296)
    (hsum : coff + idx * 3 + k < 18446744073709551616)
    (hpal : coff + idx * 3 + k + 1 ≤ d.length) :
    EvE Gen.prog s
      (.load (.int ⟨8, false⟩)
        (.index (.var 0)
          (.bin .add (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩) (.var 12)
              (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1))
      (.int ⟨8, false⟩ (byteAt d (coff + idx * 3 + k))) := by
  have hidx64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 38))
      (.int ⟨64, false⟩ idx) :=
    EvE.cast (EvE.var h38) (gif_cast_u8_u64 idx hidx)
  have hc3 : EvE Gen.prog s
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))) (.int ⟨64, false⟩ 3) :=
    EvE.cast (EvE.const _) (u32_u64_cast 3 (by omega))
  have hmul : EvE Gen.prog s
      (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
      (.int ⟨64, false⟩ (idx * 3)) :=
    EvE.bin hidx64 hc3 (bin_u64_mul idx 3 (by omega))
  have hbase : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 12)
        (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
      (.int ⟨64, false⟩ (coff + idx * 3)) :=
    EvE.bin (EvE.var h12) hmul
      (bin_u64_add coff (idx * 3) (by omega))
  have hck : EvE Gen.prog s
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))) (.int ⟨64, false⟩ k) :=
    EvE.cast (EvE.const _) (u32_u64_cast k hk32)
  have hadd : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.var 12)
          (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))))
      (.int ⟨64, false⟩ (coff + idx * 3 + k)) :=
    EvE.bin hbase hck (bin_u64_add (coff + idx * 3) k hsum)
  have hptr : EvE Gen.prog s
      (.index (.var 0)
        (.bin .add (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.var 12)
            (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1)
      (.ptr db (0 + (coff + idx * 3 + k) * 1)) := by
    refine EvE.index (EvE.var h0) hadd ?_
    change ptrAddN s.mem (.ptr db 0) ((coff + idx * 3 + k) * 1) =
      .ok (.ptr db (0 + (coff + idx * 3 + k) * 1))
    exact ptrAddN_ok hmD (by omega)
  refine EvE.load hptr ?_
  have hbyte : byteAt d (0 + (coff + idx * 3 + k) * 1) =
      byteAt d (coff + idx * 3 + k) := by
    congr 1; omega
  exact gif_load_u8 s.mem db (0 + (coff + idx * 3 + k) * 1)
    (byteAt d (coff + idx * 3 + k)) d hmD (by omega) hbyte

private theorem gif_eval_alpha (h : GifInfo) (s : State) (idx : Nat)
    (h20 : s.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex))
    (h21 : s.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent))
    (h38 : s.locals 38 = some (.int ⟨8, false⟩ idx))
    (hidx : idx < 256) (htrans : h.transparentIndex < 256)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1) :
    EvE Gen.prog s
      (.cast ⟨8, false⟩
        (.cond
          (.land
            (.bin .ne (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
            (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 38))
              (.cast ⟨32, true⟩ (.var 20))))
          (.const (.int ⟨32, false⟩ 0))
          (.const (.int ⟨32, false⟩ 255))))
      (.int ⟨8, false⟩ (if h.hasTransparent = 1 ∧ idx = h.transparentIndex then 0 else 255)) := by
  have hcast38 : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 38))
      (.int ⟨32, true⟩ idx) :=
    EvE.cast (EvE.var h38) (gif_cast_u8_i32 idx hidx)
  have hcast20 : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 20))
      (.int ⟨32, true⟩ h.transparentIndex) :=
    EvE.cast (EvE.var h20) (gif_cast_u8_i32 h.transparentIndex htrans)
  have hneV : EvE Gen.prog s
      (.bin .ne (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
      (boolVal (decide (h.hasTransparent ≠ 0))) :=
    EvE.bin (EvE.var h21) (EvE.const _)
      (gif_bin_i32_ne_small h.hasTransparent 0 (by omega) (by omega))
  have heqV : EvE Gen.prog s
      (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 38))
        (.cast ⟨32, true⟩ (.var 20)))
      (boolVal (decide (idx = h.transparentIndex))) :=
    EvE.bin hcast38 hcast20
      (gif_bin_i32_eq_small idx h.transparentIndex (by omega) (by omega))
  by_cases hT : h.hasTransparent = 1
  · by_cases hI : idx = h.transparentIndex
    · have hneT : EvE Gen.prog s
          (.bin .ne (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
          (boolVal true) := by simpa [hT] using hneV
      have heqT : EvE Gen.prog s
          (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 38))
            (.cast ⟨32, true⟩ (.var 20))) (boolVal true) := by simpa [hI] using heqV
      have hland : EvE Gen.prog s
          (.land
            (.bin .ne (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
            (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 38))
              (.cast ⟨32, true⟩ (.var 20)))) (boolVal true) :=
        EvE.land_true hneT (truthy_boolVal true) heqT (truthy_boolVal true)
      have hcond : EvE Gen.prog s
          (.cond
            (.land
              (.bin .ne (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
              (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 38))
                (.cast ⟨32, true⟩ (.var 20))))
            (.const (.int ⟨32, false⟩ 0)) (.const (.int ⟨32, false⟩ 255)))
          (.int ⟨32, false⟩ 0) :=
        EvE.cond hland (truthy_boolVal true)
          (by simpa using (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 0)))
      have hcast := EvE.cast hcond (gif_cast_u32_u8_small 0 (by omega))
      simpa [hT, hI] using hcast
    · have hneT : EvE Gen.prog s
          (.bin .ne (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
          (boolVal true) := by simpa [hT] using hneV
      have heqF : EvE Gen.prog s
          (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 38))
            (.cast ⟨32, true⟩ (.var 20))) (boolVal false) := by
        simpa [show decide (idx = h.transparentIndex) = false from decide_eq_false hI] using heqV
      have hland : EvE Gen.prog s
          (.land
            (.bin .ne (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
            (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 38))
              (.cast ⟨32, true⟩ (.var 20)))) (boolVal false) :=
        EvE.land_true hneT (truthy_boolVal true) heqF (truthy_boolVal false)
      have hcond : EvE Gen.prog s
          (.cond
            (.land
              (.bin .ne (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
              (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 38))
                (.cast ⟨32, true⟩ (.var 20))))
            (.const (.int ⟨32, false⟩ 0)) (.const (.int ⟨32, false⟩ 255)))
          (.int ⟨32, false⟩ 255) :=
        EvE.cond hland (truthy_boolVal false)
          (by simpa using (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 255)))
      have hcast := EvE.cast hcond (gif_cast_u32_u8_small 255 (by omega))
      simpa [hT, hI] using hcast
  · have hT0 : h.hasTransparent = 0 := by rcases hhas with h | h <;> omega
    have hneF : EvE Gen.prog s
        (.bin .ne (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
        (boolVal false) := by
      simpa [show decide (h.hasTransparent ≠ 0) = false from decide_eq_false (by omega)] using hneV
    have hland : EvE Gen.prog s
        (.land
          (.bin .ne (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
          (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 38))
            (.cast ⟨32, true⟩ (.var 20)))) (boolVal false) :=
      EvE.land_false hneF (truthy_boolVal false)
    have hcond : EvE Gen.prog s
        (.cond
          (.land
            (.bin .ne (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
            (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 38))
              (.cast ⟨32, true⟩ (.var 20))))
          (.const (.int ⟨32, false⟩ 0)) (.const (.int ⟨32, false⟩ 255)))
        (.int ⟨32, false⟩ 255) :=
      EvE.cond hland (truthy_boolVal false)
        (by simpa using (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 255)))
    have hcast := EvE.cast hcond (gif_cast_u32_u8_small 255 (by omega))
    simpa [hT] using hcast

private theorem gif_emit_store4_exs
    (h : GifInfo) (d outb : List UInt8) (s : State)
    (db ob o idx : Nat)
    (h0 : s.locals 0 = some (.ptr db 0))
    (h4 : s.locals 4 = some (.ptr ob 0))
    (h12 : s.locals 12 = some (.int ⟨64, false⟩ h.colorOffset))
    (h20 : s.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex))
    (h21 : s.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent))
    (h38 : s.locals 38 = some (.int ⟨8, false⟩ idx))
    (h39 : s.locals 39 = some (.int ⟨64, false⟩ o))
    (hmD : s.mem db = some d)
    (hmO : s.mem ob = some outb)
    (hro : s.ro = false)
    (hne : db ≠ ob)
    (hidx : idx < 256)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1)
    (htrans : h.transparentIndex < 256)
    (hcol64 : h.colorOffset + idx * 3 + 3 < 18446744073709551616)
    (hpal : h.colorOffset + idx * 3 + 3 ≤ d.length)
    (ho64 : o + 3 < 18446744073709551616)
    (houtlen : o + 4 ≤ outb.length) :
    ∃ s1 s2 s3 s4,
      ExS Gen.prog s
        (.store (.int ⟨8, false⟩) (.index (.var 4) (.var 39) 1)
          (.load (.int ⟨8, false⟩)
            (.index (.var 0)
              (.bin .add (some ⟨64, false⟩) (.var 12)
                (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
                  (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))) 1))) .normal s1 ∧
      ExS Gen.prog s1
        (.store (.int ⟨8, false⟩)
          (.index (.var 4)
            (.bin .add (some ⟨64, false⟩) (.var 39)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1)
          (.load (.int ⟨8, false⟩)
            (.index (.var 0)
              (.bin .add (some ⟨64, false⟩)
                (.bin .add (some ⟨64, false⟩) (.var 12)
                  (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1))) .normal s2 ∧
      ExS Gen.prog s2
        (.store (.int ⟨8, false⟩)
          (.index (.var 4)
            (.bin .add (some ⟨64, false⟩) (.var 39)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2)))) 1)
          (.load (.int ⟨8, false⟩)
            (.index (.var 0)
              (.bin .add (some ⟨64, false⟩)
                (.bin .add (some ⟨64, false⟩) (.var 12)
                  (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2)))) 1))) .normal s3 ∧
      ExS Gen.prog s3
        (.store (.int ⟨8, false⟩)
          (.index (.var 4)
            (.bin .add (some ⟨64, false⟩) (.var 39)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))) 1)
          (.cast ⟨8, false⟩
            (.cond
              (.land
                (.bin .ne (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
                (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 38))
                  (.cast ⟨32, true⟩ (.var 20))))
              (.const (.int ⟨32, false⟩ 0))
              (.const (.int ⟨32, false⟩ 255))))) .normal s4 ∧
      s4.mem = s.mem.upd ob (write4 outb o (gifPixel d h idx)) ∧
      s4.locals = s.locals ∧ s4.ro = s.ro := by
  let b0 : Nat := byteAt d (h.colorOffset + idx * 3)
  let b1 : Nat := byteAt d (h.colorOffset + idx * 3 + 1)
  let b2 : Nat := byteAt d (h.colorOffset + idx * 3 + 2)
  let al : Nat := if h.hasTransparent = 1 ∧ idx = h.transparentIndex then 0 else 255
  have hb0lt : b0 < 256 := byteAt_lt d _
  have hb1lt : b1 < 256 := byteAt_lt d _
  have hb2lt : b2 < 256 := byteAt_lt d _
  have hallt : al < 256 := by by_cases hh : h.hasTransparent = 1 ∧ idx = h.transparentIndex <;> simp [al, hh]
  -- store 0
  have haddr0 : EvE Gen.prog s (.index (.var 4) (.var 39) 1)
      (.ptr ob (0 + o * 1)) := by
    refine EvE.index (EvE.var h4) (EvE.var h39) ?_
    change ptrAddN s.mem (.ptr ob 0) (o * 1) = .ok (.ptr ob (0 + o * 1))
    exact ptrAddN_ok hmO (by omega)
  have hval0 : EvE Gen.prog s
      (.load (.int ⟨8, false⟩)
        (.index (.var 0)
          (.bin .add (some ⟨64, false⟩) (.var 12)
            (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))) 1))
      (.int ⟨8, false⟩ b0) :=
    gif_eval_palette_base s db h.colorOffset idx d h0 h12 h38 hmD hidx
      (by omega) (by omega)
  have hmem0 :
      store s.mem (.int ⟨8, false⟩) (.ptr ob (0 + o * 1)) (.int ⟨8, false⟩ b0) =
        .ok (s.mem.upd ob (outb.set o b0.toUInt8)) := by
    simpa [Nat.zero_add, Nat.mul_one] using
      (gif_store_u8_set s.mem ob outb hmO o b0 (by omega) hb0lt)
  let s1 : State := { s with mem := s.mem.upd ob (outb.set o b0.toUInt8) }
  have hstore0 : ExS Gen.prog s
      (.store (.int ⟨8, false⟩) (.index (.var 4) (.var 39) 1)
        (.load (.int ⟨8, false⟩)
          (.index (.var 0)
            (.bin .add (some ⟨64, false⟩) (.var 12)
              (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))) 1))) .normal s1 :=
    ExS.store haddr0 hval0 hro hmem0
  have hmD1 : s1.mem db = some d := by simpa [s1, Mem.upd, hne] using hmD
  have hmO1 : s1.mem ob = some (outb.set o b0.toUInt8) := by simp [s1, Mem.upd]
  have hlen0 : (outb.set o b0.toUInt8).length = outb.length := by rw [List.length_set]
  -- store 1
  have hc1 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨64, false⟩ 1) :=
    EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
  have hadd1 : EvE Gen.prog s1
      (.bin .add (some ⟨64, false⟩) (.var 39)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨64, false⟩ (o + 1)) :=
    EvE.bin (EvE.var h39) hc1 (bin_u64_add o 1 (by omega))
  have haddr1 : EvE Gen.prog s1
      (.index (.var 4)
        (.bin .add (some ⟨64, false⟩) (.var 39)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1)
      (.ptr ob (0 + (o + 1) * 1)) := by
    refine EvE.index (EvE.var h4) hadd1 ?_
    change ptrAddN s1.mem (.ptr ob 0) ((o + 1) * 1) =
      .ok (.ptr ob (0 + (o + 1) * 1))
    exact ptrAddN_ok hmO1 (by rw [hlen0]; omega)
  have hval1 : EvE Gen.prog s1
      (.load (.int ⟨8, false⟩)
        (.index (.var 0)
          (.bin .add (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩) (.var 12)
              (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1))
      (.int ⟨8, false⟩ b1) := by
    have h := gif_eval_palette_add s1 db h.colorOffset idx 1 d h0 h12 h38 hmD1 hidx
      (by omega) (by omega) (by omega)
    simpa [b1] using h
  have hmem1 :
      store s1.mem (.int ⟨8, false⟩) (.ptr ob (0 + (o + 1) * 1))
        (.int ⟨8, false⟩ b1) =
        .ok (s1.mem.upd ob ((outb.set o b0.toUInt8).set (o + 1) b1.toUInt8)) := by
    simpa [Nat.zero_add, Nat.mul_one] using
      (gif_store_u8_set s1.mem ob (outb.set o b0.toUInt8) hmO1 (o + 1) b1
        (by rw [hlen0]; omega) hb1lt)
  let s2 : State :=
    { s1 with mem := s1.mem.upd ob ((outb.set o b0.toUInt8).set (o + 1) b1.toUInt8) }
  have hstore1 : ExS Gen.prog s1
      (.store (.int ⟨8, false⟩)
        (.index (.var 4)
          (.bin .add (some ⟨64, false⟩) (.var 39)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1)
        (.load (.int ⟨8, false⟩)
          (.index (.var 0)
            (.bin .add (some ⟨64, false⟩)
              (.bin .add (some ⟨64, false⟩) (.var 12)
                (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
                  (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1))) .normal s2 :=
    ExS.store haddr1 hval1 (by simpa [s1] using hro) hmem1
  have hmD2 : s2.mem db = some d := by simpa [s2, Mem.upd, hne] using hmD1
  have hmO2 : s2.mem ob = some ((outb.set o b0.toUInt8).set (o + 1) b1.toUInt8) := by
    simp [s2, Mem.upd]
  have hlen1 : ((outb.set o b0.toUInt8).set (o + 1) b1.toUInt8).length = outb.length := by
    rw [List.length_set, List.length_set]
  -- store 2
  have hc2 : EvE Gen.prog s2 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2)))
      (.int ⟨64, false⟩ 2) :=
    EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))
  have hadd2 : EvE Gen.prog s2
      (.bin .add (some ⟨64, false⟩) (.var 39)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2))))
      (.int ⟨64, false⟩ (o + 2)) :=
    EvE.bin (EvE.var h39) hc2 (bin_u64_add o 2 (by omega))
  have haddr2 : EvE Gen.prog s2
      (.index (.var 4)
        (.bin .add (some ⟨64, false⟩) (.var 39)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2)))) 1)
      (.ptr ob (0 + (o + 2) * 1)) := by
    refine EvE.index (EvE.var h4) hadd2 ?_
    change ptrAddN s2.mem (.ptr ob 0) ((o + 2) * 1) =
      .ok (.ptr ob (0 + (o + 2) * 1))
    exact ptrAddN_ok hmO2 (by rw [hlen1]; omega)
  have hval2 : EvE Gen.prog s2
      (.load (.int ⟨8, false⟩)
        (.index (.var 0)
          (.bin .add (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩) (.var 12)
              (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2)))) 1))
      (.int ⟨8, false⟩ b2) := by
    have h := gif_eval_palette_add s2 db h.colorOffset idx 2 d h0 h12 h38 hmD2 hidx
      (by omega) (by omega) (by omega)
    simpa [b2] using h
  have hmem2 :
      store s2.mem (.int ⟨8, false⟩) (.ptr ob (0 + (o + 2) * 1))
        (.int ⟨8, false⟩ b2) =
        .ok (s2.mem.upd ob
          (((outb.set o b0.toUInt8).set (o + 1) b1.toUInt8).set (o + 2) b2.toUInt8)) := by
    simpa [Nat.zero_add, Nat.mul_one] using
      (gif_store_u8_set s2.mem ob ((outb.set o b0.toUInt8).set (o + 1) b1.toUInt8) hmO2
        (o + 2) b2 (by rw [hlen1]; omega) hb2lt)
  let s3 : State := { s2 with mem := s2.mem.upd ob (((outb.set o b0.toUInt8).set (o + 1) b1.toUInt8).set (o + 2) b2.toUInt8) }
  have hstore2 : ExS Gen.prog s2
      (.store (.int ⟨8, false⟩)
        (.index (.var 4)
          (.bin .add (some ⟨64, false⟩) (.var 39)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2)))) 1)
        (.load (.int ⟨8, false⟩)
          (.index (.var 0)
            (.bin .add (some ⟨64, false⟩)
              (.bin .add (some ⟨64, false⟩) (.var 12)
                (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38))
                  (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2)))) 1))) .normal s3 :=
    ExS.store haddr2 hval2 (by simpa [s2, s1] using hro) hmem2
  have hmO3 : s3.mem ob = some
      (((outb.set o b0.toUInt8).set (o + 1) b1.toUInt8).set (o + 2) b2.toUInt8) := by
    simp [s3, Mem.upd]
  have hlen2 :
      (((outb.set o b0.toUInt8).set (o + 1) b1.toUInt8).set (o + 2) b2.toUInt8).length =
        outb.length := by
    rw [List.length_set, List.length_set, List.length_set]
  -- store 3 (alpha)
  have hc3 : EvE Gen.prog s3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))
      (.int ⟨64, false⟩ 3) :=
    EvE.cast (EvE.const _) (u32_u64_cast 3 (by omega))
  have hadd3 : EvE Gen.prog s3
      (.bin .add (some ⟨64, false⟩) (.var 39)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
      (.int ⟨64, false⟩ (o + 3)) :=
    EvE.bin (EvE.var h39) hc3 (bin_u64_add o 3 (by omega))
  have haddr3 : EvE Gen.prog s3
      (.index (.var 4)
        (.bin .add (some ⟨64, false⟩) (.var 39)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))) 1)
      (.ptr ob (0 + (o + 3) * 1)) := by
    refine EvE.index (EvE.var h4) hadd3 ?_
    change ptrAddN s3.mem (.ptr ob 0) ((o + 3) * 1) =
      .ok (.ptr ob (0 + (o + 3) * 1))
    exact ptrAddN_ok hmO3 (by rw [hlen2]; omega)
  have hval3 : EvE Gen.prog s3
      (.cast ⟨8, false⟩
        (.cond
          (.land
            (.bin .ne (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
            (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 38))
              (.cast ⟨32, true⟩ (.var 20))))
          (.const (.int ⟨32, false⟩ 0))
          (.const (.int ⟨32, false⟩ 255))))
      (.int ⟨8, false⟩ al) := by
    have h := gif_eval_alpha h s3 idx h20 h21 h38 hidx htrans hhas
    simpa [al] using h
  have hmem3 :
      store s3.mem (.int ⟨8, false⟩) (.ptr ob (0 + (o + 3) * 1))
        (.int ⟨8, false⟩ al) =
        .ok (s3.mem.upd ob
          ((((outb.set o b0.toUInt8).set (o + 1) b1.toUInt8).set
            (o + 2) b2.toUInt8).set (o + 3) al.toUInt8)) := by
    simpa [Nat.zero_add, Nat.mul_one] using
      (gif_store_u8_set s3.mem ob
        ((((outb.set o b0.toUInt8).set (o + 1) b1.toUInt8).set
          (o + 2) b2.toUInt8)) hmO3
        (o + 3) al (by rw [hlen2]; omega) hallt)
  let s4 : State := { s3 with mem := s3.mem.upd ob ((((outb.set o b0.toUInt8).set (o + 1) b1.toUInt8).set (o + 2) b2.toUInt8).set (o + 3) al.toUInt8) }
  have hstore3 : ExS Gen.prog s3
      (.store (.int ⟨8, false⟩)
        (.index (.var 4)
          (.bin .add (some ⟨64, false⟩) (.var 39)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))) 1)
        (.cast ⟨8, false⟩
          (.cond
            (.land
              (.bin .ne (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
              (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 38))
                (.cast ⟨32, true⟩ (.var 20))))
            (.const (.int ⟨32, false⟩ 0))
            (.const (.int ⟨32, false⟩ 255))))) .normal s4 :=
    ExS.store haddr3 hval3 (by simpa [s3, s2, s1] using hro) hmem3
  have hwrite : write4 outb o (gifPixel d h idx) =
      ((((outb.set o b0.toUInt8).set (o + 1) b1.toUInt8).set
        (o + 2) b2.toUInt8).set (o + 3) al.toUInt8) := by
    simp [write4, gifPixel, b0, b1, b2, al]
  have hro4 : s4.ro = s.ro := by simp [s4, s3, s2, s1]
  refine ⟨s1, s2, s3, s4, hstore0, hstore1, hstore2, hstore3, ?_, ?_, hro4⟩
  · simp only [s4, s3, s2, s1, hwrite, Mem.upd]
    funext b
    by_cases hb : b = ob <;> simp [hb]
  · simp [s4, s3, s2, s1]

private theorem gifPassStep_cond_evE (s : State) (pass : Nat)
    (h18 : s.locals 18 = some (.int ⟨32, false⟩ pass)) :
    EvE Gen.prog s
      (.cond
        (.bin .le (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
        (.const (.int ⟨32, false⟩ 8))
        (.cond
          (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
          (.const (.int ⟨32, false⟩ 4))
          (.const (.int ⟨32, false⟩ 2))))
      (.int ⟨32, false⟩ (gifPassStep pass)) := by
  have hvar18 : EvE Gen.prog s (.var 18) (.int ⟨32, false⟩ pass) := EvE.var h18
  by_cases hle : pass ≤ 1
  · have hc : EvE Gen.prog s
        (.bin .le (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
        (boolVal true) := by
      apply EvE.bin hvar18 (EvE.const _)
      rw [bin_u32_le]
      simp [show decide (pass ≤ 1) = true from decide_eq_true hle]
    have hcond : EvE Gen.prog s
        (.cond
          (.bin .le (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
          (.const (.int ⟨32, false⟩ 8))
          (.cond
            (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
            (.const (.int ⟨32, false⟩ 4))
            (.const (.int ⟨32, false⟩ 2))))
        (.int ⟨32, false⟩ 8) :=
      EvE.cond hc (truthy_boolVal true)
        (by simpa using (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 8)))
    simpa [gifPassStep, hle] using hcond
  · have hleF : EvE Gen.prog s
        (.bin .le (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
        (boolVal false) := by
      apply EvE.bin hvar18 (EvE.const _)
      rw [bin_u32_le]
      simp [show decide (pass ≤ 1) = false from decide_eq_false hle]
    by_cases heq : pass = 2
    · have heqT : EvE Gen.prog s
          (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
          (boolVal true) := by
        apply EvE.bin hvar18 (EvE.const _)
        rw [bin_u32_eq]
        simp [heq]
      have hinner : EvE Gen.prog s
          (.cond
            (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
            (.const (.int ⟨32, false⟩ 4))
            (.const (.int ⟨32, false⟩ 2)))
          (.int ⟨32, false⟩ 4) :=
        EvE.cond heqT (truthy_boolVal true)
          (by simpa using (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 4)))
      have hcond : EvE Gen.prog s
          (.cond
            (.bin .le (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
            (.const (.int ⟨32, false⟩ 8))
            (.cond
              (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
              (.const (.int ⟨32, false⟩ 4))
              (.const (.int ⟨32, false⟩ 2))))
          (.int ⟨32, false⟩ 4) :=
        EvE.cond hleF (truthy_boolVal false) hinner
      simpa [gifPassStep, hle, heq] using hcond
    · have heqF : EvE Gen.prog s
          (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
          (boolVal false) := by
        apply EvE.bin hvar18 (EvE.const _)
        rw [bin_u32_eq]
        simp [heq]
      have hinner : EvE Gen.prog s
          (.cond
            (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
            (.const (.int ⟨32, false⟩ 4))
            (.const (.int ⟨32, false⟩ 2)))
          (.int ⟨32, false⟩ 2) :=
        EvE.cond heqF (truthy_boolVal false)
          (by simpa using (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 2)))
      have hcond : EvE Gen.prog s
          (.cond
            (.bin .le (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
            (.const (.int ⟨32, false⟩ 8))
            (.cond
              (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
              (.const (.int ⟨32, false⟩ 4))
              (.const (.int ⟨32, false⟩ 2))))
          (.int ⟨32, false⟩ 2) :=
        EvE.cond hleF (truthy_boolVal false) hinner
      simpa [gifPassStep, hle, heq] using hcond

theorem gif_byteAt_zero_of_ge (data : List UInt8) (j : Nat)
    (hj : data.length ≤ j) : byteAt data j = 0 := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  have hnone : data[j]? = none := List.getElem?_eq_none hj
  simp [hnone]

/-! ## Bit accumulator (`loop0`) -/

/-- The first `i` little-endian data bytes of the bit code window. -/
def gifBitsPrefix (data : List UInt8) (bp : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => gifBitsPrefix data bp i + byteAt data (bp + i) * 2 ^ (8 * i)

theorem gifBitsPrefix_lt (data : List UInt8) (bp i : Nat) :
    gifBitsPrefix data bp i < 2 ^ (8 * i) := by
  induction i with
  | zero => simp [gifBitsPrefix]
  | succ i ih =>
      have hb := byteAt_lt data (bp + i)
      have hle : byteAt data (bp + i) * 2 ^ (8 * i) ≤ 255 * 2 ^ (8 * i) :=
        Nat.mul_le_mul_right _ (by omega)
      have hsum : gifBitsPrefix data bp i +
            byteAt data (bp + i) * 2 ^ (8 * i) <
          2 ^ (8 * i) + 255 * 2 ^ (8 * i) :=
        Nat.add_lt_add_of_lt_of_le ih hle
      have h256 : 2 ^ (8 * i) + 255 * 2 ^ (8 * i) = 256 * 2 ^ (8 * i) := by
        calc
          2 ^ (8 * i) + 255 * 2 ^ (8 * i)
              = 1 * 2 ^ (8 * i) + 255 * 2 ^ (8 * i) := by rw [Nat.one_mul]
          _ = (1 + 255) * 2 ^ (8 * i) := by rw [Nat.add_mul]
          _ = 256 * 2 ^ (8 * i) := rfl
      have hpow : 256 * 2 ^ (8 * i) = 2 ^ (8 * (i + 1)) := by
        show 256 * 2 ^ (8 * i) = 2 ^ (8 * i + 8)
        rw [Nat.pow_add]
        have h8 : (2 : Nat) ^ 8 = 256 := by decide
        rw [h8, Nat.mul_comm]
      show gifBitsPrefix data bp i + byteAt data (bp + i) * 2 ^ (8 * i) <
        2 ^ (8 * (i + 1))
      rw [← hpow, ← h256]
      exact hsum

theorem gifBitsPrefix_three (data : List UInt8) (bp : Nat) :
    gifBitsPrefix data bp 3 =
      byteAt data bp + byteAt data (bp + 1) * 256 +
        byteAt data (bp + 2) * 65536 := by
  simp [gifBitsPrefix]

private theorem gifBitsPrefix_eq_three_of_ge (data : List UInt8) (bp i : Nat)
    (hi : i ≤ 3) (hge : data.length ≤ bp + i) :
    gifBitsPrefix data bp i = gifBitsPrefix data bp 3 := by
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have h0 : byteAt data bp = 0 := gif_byteAt_zero_of_ge data bp (by omega)
    have h1 : byteAt data (bp + 1) = 0 := gif_byteAt_zero_of_ge data (bp + 1) (by omega)
    have h2 : byteAt data (bp + 2) = 0 := gif_byteAt_zero_of_ge data (bp + 2) (by omega)
    simp [gifBitsPrefix, h0, h1, h2]
  · have h1 : byteAt data (bp + 1) = 0 := gif_byteAt_zero_of_ge data (bp + 1) (by omega)
    have h2 : byteAt data (bp + 2) = 0 := gif_byteAt_zero_of_ge data (bp + 2) (by omega)
    simp [gifBitsPrefix, h1, h2]
  · have h2 : byteAt data (bp + 2) = 0 := gif_byteAt_zero_of_ge data (bp + 2) (by omega)
    simp [gifBitsPrefix, h2]
  · rfl

private theorem gifBitsStep_lt (data : List UInt8) (bp i : Nat) :
    byteAt data (bp + i) * 2 ^ (8 * i) < 2 ^ (8 * (i + 1)) := by
  have hle : byteAt data (bp + i) * 2 ^ (8 * i) ≤ 255 * 2 ^ (8 * i) :=
    Nat.mul_le_mul_right _ (by have := byteAt_lt data (bp + i); omega)
  have hpos : 0 < 2 ^ (8 * i) := Nat.pow_pos (by decide)
  have hlt : 255 * 2 ^ (8 * i) < 256 * 2 ^ (8 * i) :=
    Nat.mul_lt_mul_of_pos_right (by decide) hpos
  have hpow : 256 * 2 ^ (8 * i) = 2 ^ (8 * (i + 1)) := by
    show 256 * 2 ^ (8 * i) = 2 ^ (8 * i + 8)
    rw [Nat.pow_add]
    have h8 : (2 : Nat) ^ 8 = 256 := by decide
    rw [h8, Nat.mul_comm]
  rw [← hpow]
  exact Nat.lt_of_le_of_lt hle hlt

/-! ## Loop 0: bit accumulator -/

private theorem ni_gif_decode_loop0_aux :
    ∀ (k i bits db data_size bp : Nat) (data : List UInt8) (s : State),
      i + k = 3 →
      s.mem db = some data → data.length = data_size →
      data_size < 18446744073709551616 →
      bp + 3 < 18446744073709551616 →
      s.locals 1 = some (.ptr db 0) →
      s.locals 2 = some (.int ⟨64, false⟩ data_size) →
      s.locals 34 = some (.int ⟨64, false⟩ bp) →
      s.locals 36 = some (.int ⟨32, false⟩ bits) →
      s.locals 37 = some (.int ⟨32, false⟩ i) →
      bits = gifBitsPrefix data bp i →
      ∃ s', ExS Gen.prog s
          (.loop gifDecodeLoop0Body gifDecodeLoop0Step) .normal s' ∧
        s'.locals 36 = some (.int ⟨32, false⟩ (gifBitsPrefix data bp 3)) ∧
        s'.mem = s.mem ∧ s'.ro = s.ro ∧
        (∀ j, j ≠ 36 → j ≠ 37 → s'.locals j = s.locals j) := by
  intro k
  induction k with
  | zero =>
      intro i bits db data_size bp data s hik hm hlen hdsize hbp hl1 hl2 hl34 hl36 hl37 hbits
      have hi3 : i = 3 := by omega
      have hcond : EvE Gen.prog s
          (.land
            (.bin .lt (some ⟨32, false⟩) (.var 37) (.const (.int ⟨32, false⟩ 3)))
            (.bin .lt (some ⟨64, false⟩)
              (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37)))
              (.var 2))) (boolVal false) := by
        have hlt : EvE Gen.prog s
            (.bin .lt (some ⟨32, false⟩) (.var 37) (.const (.int ⟨32, false⟩ 3)))
            (boolVal false) :=
          EvE.bin (EvE.var hl37) (EvE.const _)
            (by rw [bin_u32_ltu]; simp [hi3])
        exact EvE.land_false hlt (truthy_boolVal false)
      have hbody : ExS Gen.prog s gifDecodeLoop0Body .brk s := by
        dsimp [gifDecodeLoop0Body]
        exact ExS.ite hcond (truthy_boolVal false) ExS.brk
      refine ⟨s, ExS.loop_brk hbody, ?_, rfl, rfl, ?_⟩
      · simpa [hbits, hi3] using hl36
      · intro j _ _; rfl
  | succ k ih =>
      intro i bits db data_size bp data s hik hm hlen hdsize hbp hl1 hl2 hl34 hl36 hl37 hbits
      have hi3 : i ≤ 3 := by omega
      by_cases hboth : i < 3 ∧ bp + i < data_size
      · rcases hboth with ⟨hilt, hbd⟩
        have hwbound : bits < 2 ^ (8 * i) := by rw [hbits]; exact gifBitsPrefix_lt data bp i
        have hw32 : bits < 4294967296 := by
          have hle : 2 ^ (8 * i) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.lt_of_lt_of_le hwbound (by simpa using hle)
        have hlt32 : EvE Gen.prog s
            (.bin .lt (some ⟨32, false⟩) (.var 37) (.const (.int ⟨32, false⟩ 3)))
            (boolVal true) :=
          EvE.bin (EvE.var hl37) (EvE.const _)
            (by rw [bin_u32_ltu]; simp [hilt])
        have hi64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 37))
            (.int ⟨64, false⟩ i) :=
          EvE.cast (EvE.var hl37) (u32_u64_cast i (by omega))
        have hadd : EvE Gen.prog s
            (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37)))
            (.int ⟨64, false⟩ (bp + i)) :=
          EvE.bin (EvE.var hl34) hi64 (bin_u64_add bp i (by omega))
        have hlt64 : EvE Gen.prog s
            (.bin .lt (some ⟨64, false⟩)
              (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37)))
              (.var 2)) (boolVal true) :=
          EvE.bin hadd (EvE.var hl2)
            (by rw [bin_u64_lt]; simp [show bp + i < data_size from hbd])
        have hcond : EvE Gen.prog s
            (.land
              (.bin .lt (some ⟨32, false⟩) (.var 37) (.const (.int ⟨32, false⟩ 3)))
              (.bin .lt (some ⟨64, false⟩)
                (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37)))
                (.var 2))) (boolVal true) :=
          EvE.land_true hlt32 (truthy_boolVal true) hlt64 (truthy_boolVal true)
        -- index/load the byte data[bp+i]
        have hptr : EvE Gen.prog s
            (.index (.var 1)
              (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37))) 1)
            (.ptr db (0 + (bp + i) * 1)) := by
          refine EvE.index (EvE.var hl1) hadd ?_
          change ptrAddN s.mem (.ptr db 0) ((bp + i) * 1) =
            .ok (.ptr db (0 + (bp + i) * 1))
          have hp := ptrAddN_ok hm (by rw [hlen]; omega : 0 + (bp + i) * 1 ≤ data.length)
          simpa using hp
        have hbyteLt := byteAt_lt data (bp + i)
        have hload : EvE Gen.prog s
            (.load (.int ⟨8, false⟩)
              (.index (.var 1)
                (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37))) 1))
            (.int ⟨8, false⟩ (byteAt data (bp + i))) :=
          EvE.load hptr
            (by
              simpa using gif_load_u8 s.mem db (0 + (bp + i) * 1) (byteAt data (bp + i))
                data hm (by rw [hlen]; omega) (by simp))
        have hcastLoad : EvE Gen.prog s
            (.cast ⟨32, false⟩
              (.load (.int ⟨8, false⟩)
                (.index (.var 1)
                  (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37))) 1)))
            (.int ⟨32, false⟩ (byteAt data (bp + i))) :=
          EvE.cast hload (gif_cast_u8_u32 _ hbyteLt)
        have hmul : EvE Gen.prog s
            (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 8)) (.var 37))
            (.int ⟨32, false⟩ (8 * i)) :=
          EvE.bin (EvE.const _) (EvE.var hl37)
            (gif_bin_u32_mul 8 i (by omega))
        have hshiftVal : byteAt data (bp + i) * 2 ^ (8 * i) < 4294967296 := by
          have hlt := gifBitsStep_lt data bp i
          have hle : 2 ^ (8 * (i + 1)) ≤ 2 ^ 32 :=
            Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.lt_of_lt_of_le hlt (by simpa using hle)
        have hshift : EvE Gen.prog s
            (.bin .shl (some ⟨32, false⟩)
              (.cast ⟨32, false⟩
                (.load (.int ⟨8, false⟩)
                  (.index (.var 1)
                    (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37))) 1)))
              (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 8)) (.var 37)))
            (.int ⟨32, false⟩ (byteAt data (bp + i) * 2 ^ (8 * i))) :=
          EvE.bin hcastLoad hmul
            (by
              rw [gif_bin_u32_shl _ (8 * i) (by omega)]
              simp [Nat.mod_eq_of_lt hshiftVal])
        have hcastShift : EvE Gen.prog s
            (.cast ⟨32, false⟩
              (.bin .shl (some ⟨32, false⟩)
                (.cast ⟨32, false⟩
                  (.load (.int ⟨8, false⟩)
                    (.index (.var 1)
                      (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37))) 1)))
                (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 8)) (.var 37))))
            (.int ⟨32, false⟩ (byteAt data (bp + i) * 2 ^ (8 * i))) :=
          EvE.cast hshift (u32_u32_cast _ hshiftVal)
        have hcastBits : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 36))
            (.int ⟨32, false⟩ bits) := by
          have hl36' : s.locals 36 = some (.int ⟨32, false⟩ bits) := hl36
          exact EvE.cast (EvE.var hl36') (u32_u32_cast bits hw32)
        have horVal : bits ||| (byteAt data (bp + i) * 2 ^ (8 * i)) =
            gifBitsPrefix data bp (i + 1) := by
          rw [or_mul_two_pow hwbound, hbits]
          simp [gifBitsPrefix]
        have hor32 : bits ||| (byteAt data (bp + i) * 2 ^ (8 * i)) < 4294967296 := by
          have h1 : bits < 2 ^ (8 * i) := hwbound
          have h2 : 2 ^ (8 * i) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
          have h3 := gifBitsStep_lt data bp i
          have h4 : 2 ^ (8 * (i + 1)) ≤ 2 ^ 24 :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have : bits ||| (byteAt data (bp + i) * 2 ^ (8 * i)) =
              bits + byteAt data (bp + i) * 2 ^ (8 * i) := or_mul_two_pow hwbound
          rw [this]
          omega
        have hor : EvE Gen.prog s
            (.bin .bor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 36))
              (.cast ⟨32, false⟩
                (.bin .shl (some ⟨32, false⟩)
                  (.cast ⟨32, false⟩
                    (.load (.int ⟨8, false⟩)
                      (.index (.var 1)
                        (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37))) 1)))
                  (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 8)) (.var 37)))))
            (.int ⟨32, false⟩ (gifBitsPrefix data bp (i + 1))) := by
          have hb := EvE.bin hcastBits hcastShift
            (gif_bin_u32_or bits (byteAt data (bp + i) * 2 ^ (8 * i)) hor32)
          simpa [horVal] using hb
        have hnew32 : gifBitsPrefix data bp (i + 1) < 4294967296 := by
          have h1 := gifBitsPrefix_lt data bp (i + 1)
          have h2 : 2 ^ (8 * (i + 1)) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.lt_of_lt_of_le h1 (by simpa using h2)
        have hval : EvE Gen.prog s
            (.cast ⟨32, false⟩
              (.bin .bor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 36))
                (.cast ⟨32, false⟩
                  (.bin .shl (some ⟨32, false⟩)
                    (.cast ⟨32, false⟩
                      (.load (.int ⟨8, false⟩)
                        (.index (.var 1)
                          (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37))) 1)))
                    (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 8)) (.var 37))))))
            (.int ⟨32, false⟩ (gifBitsPrefix data bp (i + 1))) :=
          EvE.cast hor (u32_u32_cast _ hnew32)
        let s1 : State :=
          { s with locals := s.locals.upd 36 (.int ⟨32, false⟩ (gifBitsPrefix data bp (i + 1))) }
        have hset36 : ExS Gen.prog s
            (.set 36
              (.cast ⟨32, false⟩
                (.bin .bor (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 36))
                  (.cast ⟨32, false⟩
                    (.bin .shl (some ⟨32, false⟩)
                      (.cast ⟨32, false⟩
                        (.load (.int ⟨8, false⟩)
                          (.index (.var 1)
                            (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37))) 1)))
                      (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 8)) (.var 37)))))))
            .normal s1 :=
          ExS.set (v := .int ⟨32, false⟩ (gifBitsPrefix data bp (i + 1))) hval
        have hbody : ExS Gen.prog s gifDecodeLoop0Body .normal s1 := by
          dsimp [gifDecodeLoop0Body]
          exact ExS.ite hcond (truthy_boolVal true) hset36
        -- loop step: i := i + 1
        have h37_1 : s1.locals 37 = some (.int ⟨32, false⟩ i) :=
          locals_upd_extract 36 (.int ⟨32, false⟩ (gifBitsPrefix data bp (i + 1)))
            37 (by decide) hl37
        have hcasti : EvE Gen.prog s1 (.cast ⟨32, false⟩ (.var 37))
            (.int ⟨32, false⟩ i) :=
          EvE.cast (EvE.var h37_1) (u32_u32_cast i (by omega))
        have hadd1 : EvE Gen.prog s1
            (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 37))
              (.const (.int ⟨32, false⟩ 1))) (.int ⟨32, false⟩ (i + 1)) :=
          EvE.bin hcasti (EvE.const _) (gif_bin_u32_add i 1 (by omega))
        have hstepVal : EvE Gen.prog s1
            (.cast ⟨32, false⟩
              (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 37))
                (.const (.int ⟨32, false⟩ 1))))
            (.int ⟨32, false⟩ (i + 1)) :=
          EvE.cast hadd1 (u32_u32_cast (i + 1) (by omega))
        let s2 : State :=
          { s1 with locals := s1.locals.upd 37 (.int ⟨32, false⟩ (i + 1)) }
        have hstep : ExS Gen.prog s1 gifDecodeLoop0Step .normal s2 :=
          ExS.set (v := .int ⟨32, false⟩ (i + 1)) hstepVal
        have h37_2 : s2.locals 37 = some (.int ⟨32, false⟩ (i + 1)) := by
          simp [s2, Locals.upd]
        have h36_2 : s2.locals 36 =
            some (.int ⟨32, false⟩ (gifBitsPrefix data bp (i + 1))) :=
          locals_upd_extract 37 (.int ⟨32, false⟩ (i + 1)) 36 (by decide)
            (Locals.upd_same s.locals 36 _)
        have h1_2 : s2.locals 1 = some (.ptr db 0) :=
          locals_upd_extract 37 (.int ⟨32, false⟩ (i + 1)) 1 (by decide)
            (locals_upd_extract 36 (.int ⟨32, false⟩ (gifBitsPrefix data bp (i + 1)))
              1 (by decide) hl1)
        have h2_2 : s2.locals 2 = some (.int ⟨64, false⟩ data_size) :=
          locals_upd_extract 37 (.int ⟨32, false⟩ (i + 1)) 2 (by decide)
            (locals_upd_extract 36 (.int ⟨32, false⟩ (gifBitsPrefix data bp (i + 1)))
              2 (by decide) hl2)
        have h34_2 : s2.locals 34 = some (.int ⟨64, false⟩ bp) :=
          locals_upd_extract 37 (.int ⟨32, false⟩ (i + 1)) 34 (by decide)
            (locals_upd_extract 36 (.int ⟨32, false⟩ (gifBitsPrefix data bp (i + 1)))
              34 (by decide) hl34)
        have hmem2 : s2.mem db = some data := by simpa [s2, s1] using hm
        obtain ⟨s', hloop, hres36, hresmem, hresro, hresframe⟩ :=
          ih (i + 1) (gifBitsPrefix data bp (i + 1)) db data_size bp data s2
            (by omega) hmem2 hlen hdsize hbp h1_2 h2_2 h34_2 h36_2 h37_2 rfl
        refine ⟨s', ExS.loop_next hbody (Or.inl rfl) hstep hloop, hres36, ?_, ?_, ?_⟩
        · simpa [s2, s1] using hresmem
        · simpa [s2, s1] using hresro
        · intro j hj36 hj37
          have h := hresframe j hj36 hj37
          have hs2j : s2.locals j = s.locals j := by
            simp [s2, s1, Locals.upd, hj36, hj37]
          rwa [h, hs2j]
      · -- loop exits immediately
        have hi64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 37))
            (.int ⟨64, false⟩ i) :=
          EvE.cast (EvE.var hl37) (u32_u64_cast i (by omega))
        have hadd : EvE Gen.prog s
            (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37)))
            (.int ⟨64, false⟩ (bp + i)) :=
          EvE.bin (EvE.var hl34) hi64 (bin_u64_add bp i (by omega))
        have hcond : EvE Gen.prog s
            (.land
              (.bin .lt (some ⟨32, false⟩) (.var 37) (.const (.int ⟨32, false⟩ 3)))
              (.bin .lt (some ⟨64, false⟩)
                (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37)))
                (.var 2))) (boolVal false) := by
          by_cases hilt : i < 3
          · have hbd : ¬ bp + i < data_size := fun h => hboth ⟨hilt, h⟩
            have hlt32 : EvE Gen.prog s
                (.bin .lt (some ⟨32, false⟩) (.var 37) (.const (.int ⟨32, false⟩ 3)))
                (boolVal true) :=
              EvE.bin (EvE.var hl37) (EvE.const _)
                (by rw [bin_u32_ltu]; simp [hilt])
            have hlt64 : EvE Gen.prog s
                (.bin .lt (some ⟨64, false⟩)
                  (.bin .add (some ⟨64, false⟩) (.var 34) (.cast ⟨64, false⟩ (.var 37)))
                  (.var 2)) (boolVal false) :=
              EvE.bin hadd (EvE.var hl2)
                (by rw [bin_u64_lt]; simp [decide_eq_false hbd])
            exact EvE.land_true hlt32 (truthy_boolVal true) hlt64 (truthy_boolVal false)
          · have hlt32 : EvE Gen.prog s
                (.bin .lt (some ⟨32, false⟩) (.var 37) (.const (.int ⟨32, false⟩ 3)))
                (boolVal false) :=
              EvE.bin (EvE.var hl37) (EvE.const _)
                (by rw [bin_u32_ltu]; simp [hilt])
            exact EvE.land_false hlt32 (truthy_boolVal false)
        have hbody : ExS Gen.prog s gifDecodeLoop0Body .brk s := by
          dsimp [gifDecodeLoop0Body]
          exact ExS.ite hcond (truthy_boolVal false) ExS.brk
        have hpref : gifBitsPrefix data bp i = gifBitsPrefix data bp 3 := by
          by_cases hilt : i < 3
          · have hbd : ¬ bp + i < data_size := fun h => hboth ⟨hilt, h⟩
            have hge : data.length ≤ bp + i := by omega
            exact gifBitsPrefix_eq_three_of_ge data bp i hi3 hge
          · have hi_eq : i = 3 := by omega
            rw [hi_eq]
        refine ⟨s, ExS.loop_brk hbody, ?_, rfl, rfl, ?_⟩
        · simpa [hbits, hpref] using hl36
        · intro j _ _; rfl

theorem ni_gif_decode_into_loop0_exs (db data_size bp bits i : Nat)
    (data : List UInt8) (s : State)
    (hik : i ≤ 3)
    (hm : s.mem db = some data) (hlen : data.length = data_size)
    (hdsize : data_size < 18446744073709551616)
    (hbp : bp + 3 < 18446744073709551616)
    (hl1 : s.locals 1 = some (.ptr db 0))
    (hl2 : s.locals 2 = some (.int ⟨64, false⟩ data_size))
    (hl34 : s.locals 34 = some (.int ⟨64, false⟩ bp))
    (hl36 : s.locals 36 = some (.int ⟨32, false⟩ bits))
    (hl37 : s.locals 37 = some (.int ⟨32, false⟩ i))
    (hbits : bits = gifBitsPrefix data bp i) :
    ∃ s', ExS Gen.prog s Gen.ni_gif_decode_into_loop0 .normal s' ∧
      s'.locals 36 = some (.int ⟨32, false⟩ (gifBitsPrefix data bp 3)) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      (∀ j, j ≠ 36 → j ≠ 37 → s'.locals j = s.locals j) := by
  obtain ⟨s', h, h36, hm', hro', hfr⟩ :=
    ni_gif_decode_loop0_aux (3 - i) i bits db data_size bp data s
      (by omega) hm hlen hdsize hbp hl1 hl2 hl34 hl36 hl37 hbits
  refine ⟨s', ?_, h36, hm', hro', hfr⟩
  rwa [gifDecodeLoop0_eq]

/-! ## Loop 2: interlace pass advance -/

private theorem gifPassStart_cond_evE (p : Nat) (hp : p ≠ 0) (s : State)
    (hl18 : s.locals 18 = some (.int ⟨32, false⟩ p)) :
    EvE Gen.prog s
      (.cond
        (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
        (.const (.int ⟨32, false⟩ 4))
        (.cond
          (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
          (.const (.int ⟨32, false⟩ 2))
          (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨32, false⟩ (gifPassStart p)) := by
  by_cases hp1 : p = 1
  · subst p
    have hc : EvE Gen.prog s
        (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
        (boolVal true) :=
      EvE.bin (EvE.var hl18) (EvE.const _)
        (by rw [bin_u32_eq]; simp)
    have hb : EvE Gen.prog s (if true then (.const (.int ⟨32, false⟩ 4))
        else (.cond (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
          (.const (.int ⟨32, false⟩ 2)) (.const (.int ⟨32, false⟩ 1))))
        (.int ⟨32, false⟩ (gifPassStart 1)) := by
      simpa [gifPassStart] using (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 4))
    exact EvE.cond hc (truthy_boolVal true) hb
  · by_cases hp2 : p = 2
    · subst p
      have hc : EvE Gen.prog s
          (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
          (boolVal false) :=
        EvE.bin (EvE.var hl18) (EvE.const _)
          (by rw [bin_u32_eq]; simp)
      have hc2 : EvE Gen.prog s
          (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
          (boolVal true) :=
        EvE.bin (EvE.var hl18) (EvE.const _)
          (by rw [bin_u32_eq]; simp)
      have hinner : EvE Gen.prog s
          (.cond (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
            (.const (.int ⟨32, false⟩ 2)) (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨32, false⟩ 2) :=
        EvE.cond hc2 (truthy_boolVal true)
          (by simpa using (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 2)))
      have hb : EvE Gen.prog s
          (if false then (.const (.int ⟨32, false⟩ 4)) else
            (.cond (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
              (.const (.int ⟨32, false⟩ 2)) (.const (.int ⟨32, false⟩ 1))))
          (.int ⟨32, false⟩ (gifPassStart 2)) := by
        simpa [gifPassStart] using hinner
      exact EvE.cond hc (truthy_boolVal false) hb
    · have hp3 : gifPassStart p = 1 := by
        unfold gifPassStart
        have h0 : p ≠ 0 := hp
        have h1 : p ≠ 1 := hp1
        have h2 : p ≠ 2 := hp2
        simp [h0, h1, h2]
      have hc : EvE Gen.prog s
          (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
          (boolVal false) :=
        EvE.bin (EvE.var hl18) (EvE.const _)
          (by rw [bin_u32_eq]; simp [hp1])
      have hc2 : EvE Gen.prog s
          (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
          (boolVal false) :=
        EvE.bin (EvE.var hl18) (EvE.const _)
          (by rw [bin_u32_eq]; simp [hp2])
      have hinner : EvE Gen.prog s
          (.cond (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
            (.const (.int ⟨32, false⟩ 2)) (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨32, false⟩ 1) :=
        EvE.cond hc2 (truthy_boolVal false)
          (by simpa using (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 1)))
      have hb : EvE Gen.prog s
          (if false then (.const (.int ⟨32, false⟩ 4)) else
            (.cond (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
              (.const (.int ⟨32, false⟩ 2)) (.const (.int ⟨32, false⟩ 1))))
          (.int ⟨32, false⟩ (gifPassStart p)) := by
        rw [hp3]; simpa using hinner
      exact EvE.cond hc (truthy_boolVal false) hb

private theorem ni_gif_decode_loop2_aux (h : GifInfo) :
    ∀ (n pass y : Nat), 4 - pass ≤ n →
      ∀ (s : State),
        s.locals 15 = some (.int ⟨32, false⟩ h.height) →
        s.locals 17 = some (.int ⟨32, false⟩ y) →
        s.locals 18 = some (.int ⟨32, false⟩ pass) →
        let r := gifPassAdvanceGo h n pass y
        ∃ s', ExS Gen.prog s
            (.loop gifDecodeLoop2Body gifDecodeLoop2Step) .normal s' ∧
          s'.locals 17 = some (.int ⟨32, false⟩ r.2) ∧
          s'.locals 18 = some (.int ⟨32, false⟩ r.1) ∧
          s'.mem = s.mem ∧ s'.ro = s.ro ∧
          (∀ j, j ≠ 17 → j ≠ 18 → s'.locals j = s.locals j) := by
  intro n
  induction n with
  | zero =>
      intro pass y hn s h15 h17 h18
      have hpass : ¬ pass < 4 := by omega
      have hcond : EvE Gen.prog s
          (.land
            (.bin .lt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 4)))
            (.bin .ge (some ⟨32, false⟩) (.var 17) (.var 15)))
          (boolVal false) := by
        have hlt : EvE Gen.prog s
            (.bin .lt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 4)))
            (boolVal false) :=
          EvE.bin (EvE.var h18) (EvE.const _)
            (by rw [bin_u32_ltu]; simp [hpass])
        exact EvE.land_false hlt (truthy_boolVal false)
      have hbody : ExS Gen.prog s gifDecodeLoop2Body .brk s := by
        dsimp [gifDecodeLoop2Body]
        exact ExS.ite hcond (truthy_boolVal false) ExS.brk
      have hr : gifPassAdvanceGo h 0 pass y = (pass, y) := rfl
      refine ⟨s, ExS.loop_brk hbody, ?_, ?_, rfl, rfl, ?_⟩
      · rw [hr]; exact h17
      · rw [hr]; exact h18
      · intro j _ _; rfl
  | succ n ih =>
      intro pass y hn s h15 h17 h18
      dsimp only
      by_cases hcondB : pass < 4 ∧ y ≥ h.height
      · rcases hcondB with ⟨hpass4, hyge⟩
        -- condition evaluates to true
        have hlt : EvE Gen.prog s
            (.bin .lt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 4)))
            (boolVal true) :=
          EvE.bin (EvE.var h18) (EvE.const _)
            (by rw [bin_u32_ltu]; simp [hpass4])
        have hge : EvE Gen.prog s
            (.bin .ge (some ⟨32, false⟩) (.var 17) (.var 15))
            (boolVal true) :=
          EvE.bin (EvE.var h17) (EvE.var h15)
            (by rw [gif_bin_u32_ge]; simp [hyge])
        have hcond : EvE Gen.prog s
            (.land
              (.bin .lt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 4)))
              (.bin .ge (some ⟨32, false⟩) (.var 17) (.var 15)))
            (boolVal true) :=
          EvE.land_true hlt (truthy_boolVal true) hge (truthy_boolVal true)
        -- set 18 = pass + 1
        have hcastPass : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 18))
            (.int ⟨32, false⟩ pass) :=
          EvE.cast (EvE.var h18) (u32_u32_cast pass (by omega))
        have hadd1 : EvE Gen.prog s
            (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 18))
              (.const (.int ⟨32, false⟩ 1))) (.int ⟨32, false⟩ (pass + 1)) :=
          EvE.bin hcastPass (EvE.const _) (gif_bin_u32_add pass 1 (by omega))
        have hpass1Val : EvE Gen.prog s
            (.cast ⟨32, false⟩
              (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 18))
                (.const (.int ⟨32, false⟩ 1)))) (.int ⟨32, false⟩ (pass + 1)) :=
          EvE.cast hadd1 (u32_u32_cast (pass + 1) (by omega))
        let s1 : State :=
          { s with locals := s.locals.upd 18 (.int ⟨32, false⟩ (pass + 1)) }
        have hset18 : ExS Gen.prog s
            (.set 18
              (.cast ⟨32, false⟩
                (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 18))
                  (.const (.int ⟨32, false⟩ 1))))) .normal s1 :=
          ExS.set (v := .int ⟨32, false⟩ (pass + 1)) hpass1Val
        have h18_1 : s1.locals 18 = some (.int ⟨32, false⟩ (pass + 1)) :=
          Locals.upd_same s.locals 18 _
        have h17_1 : s1.locals 17 = some (.int ⟨32, false⟩ y) :=
          locals_upd_extract 18 (.int ⟨32, false⟩ (pass + 1)) 17 (by decide) h17
        have h15_1 : s1.locals 15 = some (.int ⟨32, false⟩ h.height) :=
          locals_upd_extract 18 (.int ⟨32, false⟩ (pass + 1)) 15 (by decide) h15
        -- inner break test (pass + 1 >= 4)
        have hge4 : EvE Gen.prog s1
            (.bin .ge (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 4)))
            (boolVal (decide (pass + 1 ≥ 4))) :=
          EvE.bin (EvE.var h18_1) (EvE.const _)
            (by rw [gif_bin_u32_ge])
        by_cases hp4 : pass + 1 ≥ 4
        · have hge4T : EvE Gen.prog s1
              (.bin .ge (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 4)))
              (boolVal true) := by
            simpa [hp4] using hge4
          have hinner : ExS Gen.prog s1
              (.ite (.bin .ge (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 4)))
                .brk .skip) .brk s1 :=
            ExS.ite hge4T (truthy_boolVal true) ExS.brk
          have hbody : ExS Gen.prog s gifDecodeLoop2Body .brk s1 := by
            dsimp [gifDecodeLoop2Body]
            refine ExS.ite hcond (truthy_boolVal true) ?_
            exact ExS.seq hset18 (ExS.seq_brk hinner)
          have hr : gifPassAdvanceGo h (n + 1) pass y = (pass + 1, y) := by
            simp [gifPassAdvanceGo, hpass4, hyge, hp4]
          refine ⟨s1, ExS.loop_brk hbody, ?_, ?_, rfl, rfl, ?_⟩
          · rw [hr]; exact h17_1
          · rw [hr]; exact h18_1
          · intro j hj17 hj18
            simp [s1, Locals.upd, hj18]
        · have hp4F : ¬ pass + 1 ≥ 4 := hp4
          have hge4F : EvE Gen.prog s1
              (.bin .ge (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 4)))
              (boolVal false) := by
            simpa [hp4F] using hge4
          have hinner : ExS Gen.prog s1
              (.ite (.bin .ge (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 4)))
                .brk .skip) .normal s1 :=
            ExS.ite hge4F (truthy_boolVal false) ExS.skip
          -- set 17 := gifPassStart (pass + 1)
          have hstartVal := gifPassStart_cond_evE (pass + 1) (by omega) s1 h18_1
          let s2 : State := { s1 with locals := s1.locals.upd 17 (.int ⟨32, false⟩ (gifPassStart (pass + 1))) }
          have hset17 : ExS Gen.prog s1
              (.set 17
                (.cond
                  (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
                  (.const (.int ⟨32, false⟩ 4))
                  (.cond
                    (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
                    (.const (.int ⟨32, false⟩ 2))
                    (.const (.int ⟨32, false⟩ 1))))) .normal s2 :=
            ExS.set (v := .int ⟨32, false⟩ (gifPassStart (pass + 1))) hstartVal
          have hbody : ExS Gen.prog s gifDecodeLoop2Body .normal s2 := by
            dsimp [gifDecodeLoop2Body]
            refine ExS.ite hcond (truthy_boolVal true) ?_
            exact ExS.seq hset18 (ExS.seq hinner hset17)
          have h17_2 : s2.locals 17 = some (.int ⟨32, false⟩ (gifPassStart (pass + 1))) :=
            Locals.upd_same s1.locals 17 _
          have h18_2 : s2.locals 18 = some (.int ⟨32, false⟩ (pass + 1)) :=
            locals_upd_extract 17 (.int ⟨32, false⟩ (gifPassStart (pass + 1)))
              18 (by decide) h18_1
          have h15_2 : s2.locals 15 = some (.int ⟨32, false⟩ h.height) :=
            locals_upd_extract 17 (.int ⟨32, false⟩ (gifPassStart (pass + 1)))
              15 (by decide) h15_1
          have hstep : ExS Gen.prog s2 gifDecodeLoop2Step .normal s2 := by
            dsimp [gifDecodeLoop2Step]; exact ExS.skip
          obtain ⟨s', hloop, hres17, hres18, hmem, hro, hframe⟩ :=
            ih (pass + 1) (gifPassStart (pass + 1)) (by omega) s2 h15_2 h17_2 h18_2
          refine ⟨s', ExS.loop_next hbody (Or.inl rfl) hstep hloop, ?_, ?_, ?_, ?_, ?_⟩
          · have hr : gifPassAdvanceGo h (n + 1) pass y =
                gifPassAdvanceGo h n (pass + 1) (gifPassStart (pass + 1)) := by
              simp [gifPassAdvanceGo, hpass4, hyge, hp4]
            rw [hr]; exact hres17
          · have hr : gifPassAdvanceGo h (n + 1) pass y =
                gifPassAdvanceGo h n (pass + 1) (gifPassStart (pass + 1)) := by
              simp [gifPassAdvanceGo, hpass4, hyge, hp4]
            rw [hr]; exact hres18
          · simpa [s2, s1] using hmem
          · simpa [s2, s1] using hro
          · intro j hj17 hj18
            have h := hframe j hj17 hj18
            have hs2j : s2.locals j = s.locals j := by
              simp [s2, s1, Locals.upd, hj17, hj18]
            rwa [h, hs2j]
      · -- condition false: loop exits
        have hcond : EvE Gen.prog s
            (.land
              (.bin .lt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 4)))
              (.bin .ge (some ⟨32, false⟩) (.var 17) (.var 15)))
            (boolVal false) := by
          by_cases hpass4 : pass < 4
          · have hgeF : ¬ y ≥ h.height := fun h => hcondB ⟨hpass4, h⟩
            have hlt : EvE Gen.prog s
                (.bin .lt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 4)))
                (boolVal true) :=
              EvE.bin (EvE.var h18) (EvE.const _)
                (by rw [bin_u32_ltu]; simp [hpass4])
            have hge : EvE Gen.prog s
                (.bin .ge (some ⟨32, false⟩) (.var 17) (.var 15))
                (boolVal false) :=
              EvE.bin (EvE.var h17) (EvE.var h15)
                (by rw [gif_bin_u32_ge]; simp [hgeF])
            exact EvE.land_true hlt (truthy_boolVal true) hge (truthy_boolVal false)
          · have hlt : EvE Gen.prog s
                (.bin .lt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 4)))
                (boolVal false) :=
              EvE.bin (EvE.var h18) (EvE.const _)
                (by rw [bin_u32_ltu]; simp [hpass4])
            exact EvE.land_false hlt (truthy_boolVal false)
        have hbody : ExS Gen.prog s gifDecodeLoop2Body .brk s := by
          dsimp [gifDecodeLoop2Body]
          exact ExS.ite hcond (truthy_boolVal false) ExS.brk
        have hr : gifPassAdvanceGo h (n + 1) pass y = (pass, y) := by
          simp [gifPassAdvanceGo, hcondB]
        refine ⟨s, ExS.loop_brk hbody, ?_, ?_, rfl, rfl, ?_⟩
        · rw [hr]; exact h17
        · rw [hr]; exact h18
        · intro j _ _; rfl

theorem ni_gif_decode_into_loop2_exs (h : GifInfo) (pass y : Nat)
    (s : State)
    (h15 : s.locals 15 = some (.int ⟨32, false⟩ h.height))
    (h17 : s.locals 17 = some (.int ⟨32, false⟩ y))
    (h18 : s.locals 18 = some (.int ⟨32, false⟩ pass)) :
    let r := gifPassAdvanceGo h 4 pass y
    ∃ s', ExS Gen.prog s Gen.ni_gif_decode_into_loop2 .normal s' ∧
      s'.locals 17 = some (.int ⟨32, false⟩ r.2) ∧
      s'.locals 18 = some (.int ⟨32, false⟩ r.1) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      (∀ j, j ≠ 17 → j ≠ 18 → s'.locals j = s.locals j) := by
  obtain ⟨s', h, h17', h18', hm', hro', hfr⟩ :=
    ni_gif_decode_loop2_aux h 4 pass y (by omega) s h15 h17 h18
  refine ⟨s', ?_, h17', h18', hm', hro', hfr⟩
  rwa [gifDecodeLoop2_eq]

/-! ## Loop 1: dictionary chain walk -/

private theorem ni_gif_decode_loop1_aux
    (pref : List Nat) (suffix : List UInt8) (nextCode cle : Nat)
    (pblk sblk : List UInt8) (dpp dsp stp : Nat)
    (hpm : GifPrefixMem pblk pref) (hsm : GifSuffixMem sblk suffix)
    (hplen : pref.length = nextCode) (hslen : suffix.length = nextCode)
    (hchain : ∀ j, cle ≤ j → j < pref.length → pref.getD j 0 < j)
    (hcle : cle < 65536) (hnext : nextCode < 65536)
    (hne_ps : dpp ≠ stp) (hne_ss : dsp ≠ stp) :
    ∀ (fuel code : Nat) (stkblk stk : List UInt8) (s : State)
      (stk' : List UInt8) (base : Nat),
      code < 65536 →
      s.mem dpp = some pblk →
      s.mem dsp = some sblk →
      s.mem stp = some stkblk →
      GifStackMem stkblk stk →
      s.locals 6 = some (.ptr dpp 0) →
      s.locals 7 = some (.ptr dsp 0) →
      s.locals 8 = some (.ptr stp 0) →
      s.locals 23 = some (.int ⟨16, false⟩ cle) →
      s.locals 25 = some (.int ⟨16, false⟩ nextCode) →
      s.locals 30 = some (.int ⟨16, false⟩ code) →
      s.locals 32 = some (.int ⟨64, false⟩ stk.length) →
      s.ro = false →
      gifWalk pref suffix nextCode cle fuel code stk = .ok (stk', base) →
      ∃ s', ExS Gen.prog s (.loop gifDecodeLoop1Body gifDecodeLoop1Step) .normal s' ∧
        s'.locals 30 = some (.int ⟨16, false⟩ base) ∧
        s'.locals 32 = some (.int ⟨64, false⟩ stk'.length) ∧
        s'.mem dpp = some pblk ∧ s'.mem dsp = some sblk ∧
        ∃ stkBlk', s'.mem stp = some stkBlk' ∧ GifStackMem stkBlk' stk' ∧
          s'.ro = s.ro ∧
          (∀ b, b ≠ stp → s'.mem b = s.mem b) ∧
          (∀ j, j ≠ 30 → j ≠ 32 → s'.locals j = s.locals j) := by
  intro fuel
  induction fuel with
  | zero =>
      intro code stkblk stk s stk' base hcode hmP hmS hmT hstack hl6 hl7 hl8 hl23 hl25 hl30 hl32 hro hwalk
      simp [gifWalk] at hwalk
  | succ fuel ih =>
      intro code stkblk stk s stk' base hcode hmP hmS hmT hstack hl6 hl7 hl8 hl23 hl25 hl30 hl32 hro hwalk
      by_cases hgecle : cle ≤ code
      · -- loop continues: the successful walk implies both guards are false
        have hguard : ¬ (nextCode ≤ code ∨ 4096 ≤ stk.length) := by
          intro hg
          simp [gifWalk, hgecle, hg] at hwalk
        have hcode_lt_next : code < nextCode := by omega
        have hstk_lt : stk.length < 4096 := by omega
        have hcode_stk : code < 4096 := by
          have hnext_le : nextCode ≤ 4096 := by
            have := hpm.2.1
            omega
          omega
        have hp_read := hpm.2.2 code (by omega : code < pref.length)
        let pval : Nat := pref.getD code 0
        have hpval : pval < 65536 := hp_read.2
        have hpslice : (pblk.drop (2 * code)).take 2 = encodeLE 2 pval := hp_read.1
        have hpchain : pval < code := hchain code hgecle (by omega : code < pref.length)
        let sb : UInt8 := suffix.getD code 0
        let sv : Nat := sb.toNat
        have hsv_lt : sv < 256 := UInt8.toNat_lt sb
        have hsbyte : byteAt sblk code = sv := by
          have h := hsm.2.2 code (by omega : code < suffix.length)
          simpa [sb, sv] using h
        -- recursive walk state
        have hwalk_step := hwalk
        simp only [gifWalk] at hwalk_step
        rw [if_pos hgecle] at hwalk_step
        rw [if_neg hguard] at hwalk_step
        have hwalk_rec :
            gifWalk pref suffix nextCode cle fuel pval (sb :: stk) = .ok (stk', base) := by
          simpa [pval, sb] using hwalk_step
        -- evaluate loop condition
        have hc30 : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 30))
            (.int ⟨32, true⟩ code) :=
          EvE.cast (EvE.var hl30) (gif_cast_u16_i32 code hcode)
        have hc23 : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 23))
            (.int ⟨32, true⟩ cle) :=
          EvE.cast (EvE.var hl23) (gif_cast_u16_i32 cle hcle)
        have hcond : EvE Gen.prog s
            (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
              (.cast ⟨32, true⟩ (.var 23))) (boolVal true) := by
          apply EvE.bin hc30 hc23
          rw [gif_bin_i32_ge_small code cle (by omega) (by omega)]
          simp [show decide (code ≥ cle) = true from decide_eq_true hgecle]
        -- guard false
        have hc25 : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 25))
            (.int ⟨32, true⟩ nextCode) :=
          EvE.cast (EvE.var hl25) (gif_cast_u16_i32 nextCode hnext)
        have hguard1 : EvE Gen.prog s
            (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
              (.cast ⟨32, true⟩ (.var 25))) (boolVal false) := by
          apply EvE.bin hc30 hc25
          rw [gif_bin_i32_ge_small code nextCode (by omega) (by omega)]
          simp [show decide (code ≥ nextCode) = false from decide_eq_false (by omega)]
        have hconst4096 : EvE Gen.prog s (.const (.int ⟨32, false⟩ 4096))
            (.int ⟨32, false⟩ 4096) := EvE.const _
        have hcast4096 : EvE Gen.prog s
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4096)))
            (.int ⟨64, false⟩ 4096) :=
          EvE.cast hconst4096 (u32_u64_cast 4096 (by omega))
        have hguard2 : EvE Gen.prog s
            (.bin .ge (some ⟨64, false⟩) (.var 32)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4096)))) (boolVal false) := by
          apply EvE.bin (EvE.var hl32) hcast4096
          rw [bin_u64_ge]
          simp [show decide (stk.length ≥ 4096) = false from decide_eq_false (by omega)]
        have hguardFalse : EvE Gen.prog s
            (.lor
              (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
                (.cast ⟨32, true⟩ (.var 25)))
              (.bin .ge (some ⟨64, false⟩) (.var 32)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4096))))) (boolVal false) :=
          EvE.lor_false hguard1 (truthy_boolVal false) hguard2 (truthy_boolVal false)
        have hguardIte : ExS Gen.prog s
            (.ite
              (.lor
                (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
                  (.cast ⟨32, true⟩ (.var 25)))
                (.bin .ge (some ⟨64, false⟩) (.var 32)
                  (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4096)))))
              (.ret (some (.const (.int ⟨32, true⟩ 15)))) .skip) .normal s :=
          ExS.ite hguardFalse (truthy_boolVal false) ExS.skip
        -- store the suffix byte on the stack
        have haddr8 : EvE Gen.prog s (.index (.var 8) (.var 32) 1)
            (.ptr stp (0 + stk.length * 1)) := by
          refine EvE.index (EvE.var hl8) (EvE.var hl32) ?_
          change ptrAddN s.mem (.ptr stp 0) (stk.length * 1) =
            .ok (.ptr stp (0 + stk.length * 1))
          exact ptrAddN_ok hmT (by have h := hstack.1; simp [gifStackSize] at h; omega)
        have haddr7 : EvE Gen.prog s (.index (.var 7) (.var 30) 1)
            (.ptr dsp (0 + code * 1)) := by
          refine EvE.index (EvE.var hl7) (EvE.var hl30) ?_
          change ptrAddN s.mem (.ptr dsp 0) (code * 1) =
            .ok (.ptr dsp (0 + code * 1))
          exact ptrAddN_ok hmS (by have h := hsm.1; simp [gifSuffixSize] at h; omega)
        have hloadSuf : EvE Gen.prog s
            (.load (.int ⟨8, false⟩) (.index (.var 7) (.var 30) 1))
            (.int ⟨8, false⟩ sv) := by
          refine EvE.load haddr7 ?_
          have hbyte : byteAt sblk (0 + code * 1) = sv := by
            simpa [Nat.zero_add, Nat.mul_one] using hsbyte
          exact gif_load_u8 s.mem dsp (0 + code * 1) sv sblk hmS
            (by have h := hsm.1; simp [gifSuffixSize] at h; omega) hbyte
        let newStackBlk : List UInt8 :=
          stkblk.take stk.length ++ encodeLE 1 sv ++ stkblk.drop (stk.length + 1)
        have hstoreMem :
            store s.mem (.int ⟨8, false⟩) (.ptr stp (0 + stk.length * 1))
              (.int ⟨8, false⟩ sv) = .ok (s.mem.upd stp newStackBlk) := by
          have h := gif_store_u8 s.mem stp stkblk hmT (0 + stk.length * 1) sv
            (by have hh := hstack.1; simp [gifStackSize] at hh; omega) hsv_lt
          simpa [newStackBlk, Nat.zero_add, Nat.mul_one] using h
        let s1 : State := { s with mem := s.mem.upd stp newStackBlk }
        have hstore : ExS Gen.prog s
            (.store (.int ⟨8, false⟩) (.index (.var 8) (.var 32) 1)
              (.load (.int ⟨8, false⟩) (.index (.var 7) (.var 30) 1))) .normal s1 :=
          ExS.store haddr8 hloadSuf hro hstoreMem
        -- stack_size := stack_size + 1
        have hl32_1 : s1.locals 32 = some (.int ⟨64, false⟩ stk.length) := hl32
        have hc1c : EvE Gen.prog s1 (.const (.int ⟨32, false⟩ 1)) (.int ⟨32, false⟩ 1) :=
          EvE.const _
        have hc1cast : EvE Gen.prog s1
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))) (.int ⟨64, false⟩ 1) :=
          EvE.cast hc1c (u32_u64_cast 1 (by omega))
        have hadd32 : EvE Gen.prog s1
            (.bin .add (some ⟨64, false⟩) (.var 32)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
            (.int ⟨64, false⟩ (stk.length + 1)) :=
          EvE.bin (EvE.var hl32_1) hc1cast
            (bin_u64_add stk.length 1 (by have := hstack.2.1; omega))
        let s2 : State := { s1 with locals := s1.locals.upd 32 (.int ⟨64, false⟩ (stk.length + 1)) }
        have hset32 : ExS Gen.prog s1
            (.set 32 (.bin .add (some ⟨64, false⟩) (.var 32)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))) .normal s2 :=
          ExS.set hadd32
        -- code := dict_prefix[code]
        have hmP2 : s2.mem dpp = some pblk := by
          have h1 : s1.mem dpp = some pblk := by
            simpa [s1, Mem.upd, hne_ps] using hmP
          simpa [s2, s1] using h1
        have hl6_2 : s2.locals 6 = some (.ptr dpp 0) := by
          simpa [s2, s1, Locals.upd] using hl6
        have hl30_2 : s2.locals 30 = some (.int ⟨16, false⟩ code) := by
          simpa [s2, s1, Locals.upd] using hl30
        have haddr6 : EvE Gen.prog s2 (.index (.var 6) (.var 30) 2)
            (.ptr dpp (0 + code * 2)) := by
          refine EvE.index (EvE.var hl6_2) (EvE.var hl30_2) ?_
          change ptrAddN s2.mem (.ptr dpp 0) (code * 2) =
            .ok (.ptr dpp (0 + code * 2))
          exact ptrAddN_ok hmP2 (by have h := hpm.1; simp [gifPrefixSize] at h; omega)
        have hloadPref : EvE Gen.prog s2
            (.load (.int ⟨16, false⟩) (.index (.var 6) (.var 30) 2))
            (.int ⟨16, false⟩ pval) := by
          refine EvE.load haddr6 ?_
          have hslice : (pblk.drop (0 + code * 2)).take 2 = encodeLE 2 pval := by
            have harith : 0 + code * 2 = 2 * code := by omega
            rw [harith]
            simpa [pval] using hpslice
          exact gif_load_u16 s2.mem dpp (0 + code * 2) pval pblk hmP2
            (by have h := hpm.1; simp [gifPrefixSize] at h; omega) hslice hpval
        let s3 : State := { s2 with locals := s2.locals.upd 30 (.int ⟨16, false⟩ pval) }
        have hset30 : ExS Gen.prog s2
            (.set 30 (.load (.int ⟨16, false⟩) (.index (.var 6) (.var 30) 2))) .normal s3 :=
          ExS.set hloadPref
        have hbody : ExS Gen.prog s gifDecodeLoop1Body .normal s3 := by
          dsimp [gifDecodeLoop1Body]
          refine ExS.ite hcond (truthy_boolVal true) ?_
          refine ExS.seq hguardIte ?_
          refine ExS.seq hstore ?_
          exact ExS.seq hset32 hset30
        -- state facts for the recursive call
        have hmP3 : s3.mem dpp = some pblk := by simpa [s3, s2] using hmP2
        have hmS3 : s3.mem dsp = some sblk := by
          have h1 : s1.mem dsp = some sblk := by
            simpa [s1, Mem.upd, hne_ss] using hmS
          have h2 : s2.mem dsp = some sblk := by simpa [s2, s1] using h1
          simpa [s3, s2] using h2
        have hmT3 : s3.mem stp = some newStackBlk := by
          have h1 : s1.mem stp = some newStackBlk := by simp [s1, Mem.upd]
          have h2 : s2.mem stp = some newStackBlk := by simpa [s2, s1] using h1
          simpa [s3, s2] using h2
        have hl6_3 : s3.locals 6 = some (.ptr dpp 0) := by
          simpa [s3, s2, s1, Locals.upd] using hl6
        have hl7_3 : s3.locals 7 = some (.ptr dsp 0) := by
          simpa [s3, s2, s1, Locals.upd] using hl7
        have hl8_3 : s3.locals 8 = some (.ptr stp 0) := by
          simpa [s3, s2, s1, Locals.upd] using hl8
        have hl23_3 : s3.locals 23 = some (.int ⟨16, false⟩ cle) := by
          simpa [s3, s2, s1, Locals.upd] using hl23
        have hl25_3 : s3.locals 25 = some (.int ⟨16, false⟩ nextCode) := by
          simpa [s3, s2, s1, Locals.upd] using hl25
        have hl30_3 : s3.locals 30 = some (.int ⟨16, false⟩ pval) := by
          simpa [s3] using (Locals.upd_same s2.locals 30 (.int ⟨16, false⟩ pval))
        have hl32_3 : s3.locals 32 = some (.int ⟨64, false⟩ (stk.length + 1)) := by
          simpa [s3, s2, s1, Locals.upd] using hl32
        have hstackPush0 := gifStackMem_push stkblk stk sv stk.length hstack rfl hstk_lt hsv_lt
        have hsvround : sv.toUInt8 = sb := by
          dsimp [sv, sb]
          exact gif_uint8_roundtrip (suffix.getD code 0)
        have hstackPush : GifStackMem newStackBlk (sb :: stk) := by
          rw [← hsvround]
          exact hstackPush0
        have hro3 : s3.ro = false := by simpa [s3, s2, s1] using hro
        obtain ⟨s', hloop, h30f, h32f, hmPf, hmSf, stkBlkF, hmTf, hstackF, hrof, hmemf, hfrf⟩ :=
          ih pval newStackBlk (sb :: stk) s3 stk' base hpval hmP3 hmS3 hmT3 hstackPush
            hl6_3 hl7_3 hl8_3 hl23_3 hl25_3 hl30_3 hl32_3 hro3 hwalk_rec
        refine ⟨s', ExS.loop_next hbody (Or.inl rfl) ExS.skip hloop, h30f, h32f,
          hmPf, hmSf, stkBlkF, hmTf, hstackF, ?_, ?_, ?_⟩
        · simpa [s3, s2, s1] using hrof
        · intro b hb
          rw [hmemf b hb]
          simpa [s3, s2, s1, Mem.upd, hb] using hmemf b hb
        · intro j hj30 hj32
          have h := hfrf j hj30 hj32
          simpa [s3, s2, s1, Locals.upd, hj30, hj32] using h
      · -- code below the clear code: loop exits normally
        have hlt : code < cle := by omega
        have hwalk_ok : (Except.ok (stk, code) : Except Nat (List UInt8 × Nat)) = Except.ok (stk', base) := by
          have h := hwalk
          simp only [gifWalk] at h
          rw [if_neg hgecle] at h
          exact h
        have hpair := hwalk_ok
        simp only [Except.ok.injEq, Prod.mk.injEq] at hpair
        obtain ⟨hstk_eq, hbase_eq⟩ := hpair
        have hstk's : stk' = stk := hstk_eq.symm
        have hbase' : base = code := hbase_eq.symm
        subst stk'
        subst base
        have hc30 : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 30))
            (.int ⟨32, true⟩ code) :=
          EvE.cast (EvE.var hl30) (gif_cast_u16_i32 code hcode)
        have hc23 : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 23))
            (.int ⟨32, true⟩ cle) :=
          EvE.cast (EvE.var hl23) (gif_cast_u16_i32 cle hcle)
        have hcondFalse : EvE Gen.prog s
            (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
              (.cast ⟨32, true⟩ (.var 23))) (boolVal false) := by
          apply EvE.bin hc30 hc23
          rw [gif_bin_i32_ge_small code cle (by omega) (by omega)]
          simp [show decide (code ≥ cle) = false from decide_eq_false (by omega)]
        have hbody : ExS Gen.prog s gifDecodeLoop1Body .brk s := by
          dsimp [gifDecodeLoop1Body]
          exact ExS.ite hcondFalse (truthy_boolVal false) ExS.brk
        refine ⟨s, ExS.loop_brk hbody, hl30, hl32, hmP, hmS, stkblk, hmT, hstack, rfl, ?_, ?_⟩
        · intro b _; rfl
        · intro j _ _; rfl

theorem ni_gif_decode_into_loop1_exs
    (pref : List Nat) (suffix : List UInt8) (nextCode cle : Nat)
    (pblk sblk stkblk : List UInt8) (dpp dsp stp : Nat)
    (fuel code : Nat) (stk stk' : List UInt8) (base : Nat) (s : State)
    (hcode : code < 65536)
    (hpm : GifPrefixMem pblk pref) (hsm : GifSuffixMem sblk suffix)
    (hplen : pref.length = nextCode) (hslen : suffix.length = nextCode)
    (hchain : ∀ j, cle ≤ j → j < pref.length → pref.getD j 0 < j)
    (hcle : cle < 65536) (hnext : nextCode < 65536)
    (hne_ps : dpp ≠ stp) (hne_ss : dsp ≠ stp)
    (hmP : s.mem dpp = some pblk) (hmS : s.mem dsp = some sblk) (hmT : s.mem stp = some stkblk)
    (hstack : GifStackMem stkblk stk)
    (hl6 : s.locals 6 = some (.ptr dpp 0))
    (hl7 : s.locals 7 = some (.ptr dsp 0))
    (hl8 : s.locals 8 = some (.ptr stp 0))
    (hl23 : s.locals 23 = some (.int ⟨16, false⟩ cle))
    (hl25 : s.locals 25 = some (.int ⟨16, false⟩ nextCode))
    (hl30 : s.locals 30 = some (.int ⟨16, false⟩ code))
    (hl32 : s.locals 32 = some (.int ⟨64, false⟩ stk.length))
    (hro : s.ro = false)
    (hwalk : gifWalk pref suffix nextCode cle fuel code stk = .ok (stk', base)) :
    ∃ s', ExS Gen.prog s Gen.ni_gif_decode_into_loop1 .normal s' ∧
      s'.locals 30 = some (.int ⟨16, false⟩ base) ∧
      s'.locals 32 = some (.int ⟨64, false⟩ stk'.length) ∧
      s'.mem dpp = some pblk ∧ s'.mem dsp = some sblk ∧
      ∃ stkBlk', s'.mem stp = some stkBlk' ∧ GifStackMem stkBlk' stk' ∧
        s'.ro = s.ro ∧
        (∀ b, b ≠ stp → s'.mem b = s.mem b) ∧
        (∀ j, j ≠ 30 → j ≠ 32 → s'.locals j = s.locals j) := by
  obtain ⟨s', h, h30, h32, hmP', hmS', stkBlk', hmT', hstack', hro', hmem', hfr'⟩ :=
    ni_gif_decode_loop1_aux pref suffix nextCode cle pblk sblk dpp dsp stp
      hpm hsm hplen hslen hchain hcle hnext hne_ps hne_ss
      fuel code stkblk stk s stk' base hcode hmP hmS hmT hstack
      hl6 hl7 hl8 hl23 hl25 hl30 hl32 hro hwalk
  refine ⟨s', ?_, h30, h32, hmP', hmS', stkBlk', hmT', hstack', hro', hmem', hfr'⟩
  rwa [gifDecodeLoop1_eq]

/-! ## Loop 3: stack-pop pixel emitter -/

private theorem gifLoop3_overflow_exs
    (stp emLen N : Nat) (idx : UInt8) (rest : List UInt8)
    (stkblk : List UInt8) (s : State)
    (hfull : N ≤ emLen)
    (hmT : s.mem stp = some stkblk)
    (hstack : GifStackMem stkblk (idx :: rest))
    (h8 : s.locals 8 = some (.ptr stp 0))
    (h9 : s.locals 9 = some (.int ⟨64, false⟩ emLen))
    (h11 : s.locals 11 = some (.int ⟨64, false⟩ N))
    (h32 : s.locals 32 = some (.int ⟨64, false⟩ (rest.length + 1))) :
    ∃ s', ExS Gen.prog s Gen.ni_gif_decode_into_loop3
      (.ret (some (.int ⟨32, true⟩ 17))) s' := by
  have hpop := gifStackMem_pop stkblk idx rest hstack
  obtain ⟨hstackRest, hidxbyte⟩ := hpop
  have hidx256 : idx.toNat < 256 := UInt8.toNat_lt idx
  have hLstk : stkblk.length = 4096 := by simpa [gifStackSize] using hstackRest.1
  have hRL1 : rest.length + 1 ≤ 4096 := by
    have := hstack.2.1
    simp at this
    omega
  have hc0 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))
      (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega))
  have hcondTrue : EvE Gen.prog s
      (.bin .gt (some ⟨64, false⟩) (.var 32)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (boolVal true) := by
    apply EvE.bin (EvE.var h32) hc0
    rw [bin_u64_gt]
    simp
  have hc1_64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨64, false⟩ 1) :=
    EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
  have hsub32 : EvE Gen.prog s
      (.bin .sub (some ⟨64, false⟩) (.var 32)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨64, false⟩ rest.length) := by
    apply EvE.bin (EvE.var h32) hc1_64
    have h := bin_u64_sub (rest.length + 1) 1 (by omega)
    simpa using h
  let sA : State := { s with locals := s.locals.upd 32 (.int ⟨64, false⟩ rest.length) }
  have hset32 : ExS Gen.prog s
      (.set 32 (.bin .sub (some ⟨64, false⟩) (.var 32)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))) .normal sA :=
    ExS.set hsub32
  have h32A : sA.locals 32 = some (.int ⟨64, false⟩ rest.length) := by
    simpa [sA] using (Locals.upd_same s.locals 32 (.int ⟨64, false⟩ rest.length))
  have h8A : sA.locals 8 = some (.ptr stp 0) := h8
  have haddrStk : EvE Gen.prog sA (.index (.var 8) (.var 32) 1)
      (.ptr stp (0 + rest.length * 1)) := by
    refine EvE.index (EvE.var h8A) (EvE.var h32A) ?_
    change ptrAddN sA.mem (.ptr stp 0) (rest.length * 1) =
      .ok (.ptr stp (0 + rest.length * 1))
    exact ptrAddN_ok hmT (by omega)
  have hloadStk : EvE Gen.prog sA
      (.load (.int ⟨8, false⟩) (.index (.var 8) (.var 32) 1))
      (.int ⟨8, false⟩ idx.toNat) := by
    refine EvE.load haddrStk ?_
    have hbyte : byteAt stkblk (0 + rest.length * 1) = idx.toNat := by
      simpa [Nat.zero_add, Nat.mul_one] using hidxbyte
    exact gif_load_u8 sA.mem stp (0 + rest.length * 1) idx.toNat stkblk hmT
      (by have := hLstk; omega) hbyte
  let sB : State := { sA with locals := sA.locals.upd 38 (.int ⟨8, false⟩ idx.toNat) }
  have hset38 : ExS Gen.prog sA
      (.set 38 (.load (.int ⟨8, false⟩) (.index (.var 8) (.var 32) 1)))
      .normal sB :=
    ExS.set hloadStk
  have h9B : sB.locals 9 = some (.int ⟨64, false⟩ emLen) := by
    simpa [sB, sA, Locals.upd] using h9
  have h11B : sB.locals 11 = some (.int ⟨64, false⟩ N) := by
    simpa [sB, sA, Locals.upd] using h11
  have hchkOut : EvE Gen.prog sB
      (.bin .ge (some ⟨64, false⟩) (.var 9) (.var 11)) (boolVal true) := by
    apply EvE.bin (EvE.var h9B) (EvE.var h11B)
    rw [bin_u64_ge]
    simp [show decide (emLen ≥ N) = true from decide_eq_true hfull]
  have hiteOut : ExS Gen.prog sB
      (.ite (.bin .ge (some ⟨64, false⟩) (.var 9) (.var 11))
        (.ret (some (.const (.int ⟨32, true⟩ 17)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 17))) sB :=
    ExS.ite hchkOut (truthy_boolVal true)
      (ExS.ret (EvE.const (p := Gen.prog) (s := sB) (.int ⟨32, true⟩ 17)))
  have hbody : ExS Gen.prog s gifDecodeLoop3Body
      (.ret (some (.int ⟨32, true⟩ 17))) sB := by
    dsimp only [gifDecodeLoop3Body, Gen.ni_gif_decode_into_loop3]
    refine ExS.ite hcondTrue (truthy_boolVal true) ?_
    refine ExS.seq hset32 ?_
    refine ExS.seq hset38 ?_
    exact ExS.seq_ret hiteOut
  refine ⟨sB, ?_⟩
  rw [gifDecodeLoop3_eq]
  exact ExS.loop_ret hbody

private theorem gifLoop3_palette_exs
    (h : GifInfo) (stp : Nat) (idx : UInt8) (rest : List UInt8)
    (em : List Nat) (stkblk : List UInt8) (s : State)
    (hw : 0 < h.width)
    (hk : em.length < h.width * h.height)
    (hbad : h.colorEntries ≤ idx.toNat)
    (hmT : s.mem stp = some stkblk)
    (hstack : GifStackMem stkblk (idx :: rest))
    (h8 : s.locals 8 = some (.ptr stp 0))
    (h9 : s.locals 9 = some (.int ⟨64, false⟩ em.length))
    (h11 : s.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)))
    (h13 : s.locals 13 = some (.int ⟨64, false⟩ h.colorEntries))
    (h15 : s.locals 15 = some (.int ⟨32, false⟩ h.height))
    (h17 : s.locals 17 = some (.int ⟨32, false⟩
      (gifCursorRunS h em.length ⟨0, 0, 0⟩).2.y))
    (h32 : s.locals 32 = some (.int ⟨64, false⟩ (rest.length + 1))) :
    ∃ s', ExS Gen.prog s Gen.ni_gif_decode_into_loop3
      (.ret (some (.int ⟨32, true⟩ 14))) s' := by
  have hpop := gifStackMem_pop stkblk idx rest hstack
  obtain ⟨hstackRest, hidxbyte⟩ := hpop
  have hidx256 : idx.toNat < 256 := UInt8.toNat_lt idx
  have hLstk : stkblk.length = 4096 := by simpa [gifStackSize] using hstackRest.1
  have hRL1 : rest.length + 1 ≤ 4096 := by
    have := hstack.2.1
    simp at this
    omega
  have hc0 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))
      (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega))
  have hcondTrue : EvE Gen.prog s
      (.bin .gt (some ⟨64, false⟩) (.var 32)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (boolVal true) := by
    apply EvE.bin (EvE.var h32) hc0
    rw [bin_u64_gt]
    simp
  have hc1_64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨64, false⟩ 1) :=
    EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
  have hsub32 : EvE Gen.prog s
      (.bin .sub (some ⟨64, false⟩) (.var 32)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨64, false⟩ rest.length) := by
    apply EvE.bin (EvE.var h32) hc1_64
    have h := bin_u64_sub (rest.length + 1) 1 (by omega)
    simpa using h
  let sA : State := { s with locals := s.locals.upd 32 (.int ⟨64, false⟩ rest.length) }
  have hset32 : ExS Gen.prog s
      (.set 32 (.bin .sub (some ⟨64, false⟩) (.var 32)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))) .normal sA :=
    ExS.set hsub32
  have h32A : sA.locals 32 = some (.int ⟨64, false⟩ rest.length) := by
    simpa [sA] using (Locals.upd_same s.locals 32 (.int ⟨64, false⟩ rest.length))
  have h8A : sA.locals 8 = some (.ptr stp 0) := h8
  have haddrStk : EvE Gen.prog sA (.index (.var 8) (.var 32) 1)
      (.ptr stp (0 + rest.length * 1)) := by
    refine EvE.index (EvE.var h8A) (EvE.var h32A) ?_
    change ptrAddN sA.mem (.ptr stp 0) (rest.length * 1) =
      .ok (.ptr stp (0 + rest.length * 1))
    exact ptrAddN_ok hmT (by omega)
  have hloadStk : EvE Gen.prog sA
      (.load (.int ⟨8, false⟩) (.index (.var 8) (.var 32) 1))
      (.int ⟨8, false⟩ idx.toNat) := by
    refine EvE.load haddrStk ?_
    have hbyte : byteAt stkblk (0 + rest.length * 1) = idx.toNat := by
      simpa [Nat.zero_add, Nat.mul_one] using hidxbyte
    exact gif_load_u8 sA.mem stp (0 + rest.length * 1) idx.toNat stkblk hmT
      (by have := hLstk; omega) hbyte
  let sB : State := { sA with locals := sA.locals.upd 38 (.int ⟨8, false⟩ idx.toNat) }
  have hset38 : ExS Gen.prog sA
      (.set 38 (.load (.int ⟨8, false⟩) (.index (.var 8) (.var 32) 1)))
      .normal sB :=
    ExS.set hloadStk
  have h9B : sB.locals 9 = some (.int ⟨64, false⟩ em.length) := by
    simpa [sB, sA, Locals.upd] using h9
  have h11B : sB.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)) := by
    simpa [sB, sA, Locals.upd] using h11
  have hchkOut : EvE Gen.prog sB
      (.bin .ge (some ⟨64, false⟩) (.var 9) (.var 11)) (boolVal false) := by
    apply EvE.bin (EvE.var h9B) (EvE.var h11B)
    rw [bin_u64_ge]
    simp [show decide (em.length ≥ h.width * h.height) = false from
      decide_eq_false (by omega)]
  have hiteOut : ExS Gen.prog sB
      (.ite (.bin .ge (some ⟨64, false⟩) (.var 9) (.var 11))
        (.ret (some (.const (.int ⟨32, true⟩ 17)))) .skip) .normal sB :=
    ExS.ite hchkOut (truthy_boolVal false) ExS.skip
  have h15B : sB.locals 15 = some (.int ⟨32, false⟩ h.height) := by
    simpa [sB, sA, Locals.upd] using h15
  have h17B : sB.locals 17 = some (.int ⟨32, false⟩
      (gifCursorRunS h em.length ⟨0, 0, 0⟩).2.y) := by
    simpa [sB, sA, Locals.upd] using h17
  have hcy : (gifCursorRunS h em.length ⟨0, 0, 0⟩).2.y < h.height :=
    (gifCursorRunS_bounds h hw em.length hk).2
  have hchkY : EvE Gen.prog sB
      (.bin .ge (some ⟨32, false⟩) (.var 17) (.var 15)) (boolVal false) := by
    apply EvE.bin (EvE.var h17B) (EvE.var h15B)
    rw [gif_bin_u32_ge]
    simp [show decide ((gifCursorRunS h em.length ⟨0, 0, 0⟩).2.y ≥ h.height) = false from
      decide_eq_false (by omega)]
  have hiteY : ExS Gen.prog sB
      (.ite (.bin .ge (some ⟨32, false⟩) (.var 17) (.var 15))
        (.ret (some (.const (.int ⟨32, true⟩ 17)))) .skip) .normal sB :=
    ExS.ite hchkY (truthy_boolVal false) ExS.skip
  have h38B : sB.locals 38 = some (.int ⟨8, false⟩ idx.toNat) := by
    simpa [sB] using (Locals.upd_same sA.locals 38 (.int ⟨8, false⟩ idx.toNat))
  have h13B : sB.locals 13 = some (.int ⟨64, false⟩ h.colorEntries) := by
    simpa [sB, sA, Locals.upd] using h13
  have hcast38_64 : EvE Gen.prog sB (.cast ⟨64, false⟩ (.var 38))
      (.int ⟨64, false⟩ idx.toNat) :=
    EvE.cast (EvE.var h38B) (gif_cast_u8_u64 idx.toNat hidx256)
  have hchkIdx : EvE Gen.prog sB
      (.bin .ge (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38)) (.var 13))
      (boolVal true) := by
    apply EvE.bin hcast38_64 (EvE.var h13B)
    rw [bin_u64_ge]
    simp [show decide (idx.toNat ≥ h.colorEntries) = true from decide_eq_true hbad]
  have hiteIdx : ExS Gen.prog sB
      (.ite (.bin .ge (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38)) (.var 13))
        (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 14))) sB :=
    ExS.ite hchkIdx (truthy_boolVal true)
      (ExS.ret (EvE.const (p := Gen.prog) (s := sB) (.int ⟨32, true⟩ 14)))
  have hbody : ExS Gen.prog s gifDecodeLoop3Body
      (.ret (some (.int ⟨32, true⟩ 14))) sB := by
    dsimp only [gifDecodeLoop3Body, Gen.ni_gif_decode_into_loop3]
    refine ExS.ite hcondTrue (truthy_boolVal true) ?_
    refine ExS.seq hset32 ?_
    refine ExS.seq hset38 ?_
    refine ExS.seq hiteOut ?_
    refine ExS.seq hiteY ?_
    exact ExS.seq_ret hiteIdx
  refine ⟨sB, ?_⟩
  rw [gifDecodeLoop3_eq]
  exact ExS.loop_ret hbody

theorem ni_gif_decode_into_loop3_exs
    (h : GifInfo) (d : List UInt8) (db outp stp : Nat)
    (hw : 0 < h.width)
    (houtSize : h.outputSize = 4 * (h.width * h.height))
    (hinter : h.interlaced = 0 ∨ h.interlaced = 1)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1)
    (htrans : h.transparentIndex < 256)
    (hwidth : h.width < 65536) (hheight : h.height < 65536)
    (hcol64 : h.colorOffset + h.colorEntries * 3 < 18446744073709551616)
    (hcolpal : h.colorOffset + h.colorEntries * 3 ≤ d.length)
    (hne_do : db ≠ outp) (hne_so : stp ≠ outp)
    (full : List UInt8) (em : List Nat) (outb stkblk : List UInt8) (s : State)
    (houtb : outb = gifPixels d h em)
    (hem : em.length ≤ h.width * h.height)
    (hmD : s.mem db = some d)
    (hmO : s.mem outp = some outb)
    (hmT : s.mem stp = some stkblk)
    (hstack : GifStackMem stkblk full)
    (hro : s.ro = false)
    (h0 : s.locals 0 = some (.ptr db 0))
    (h4 : s.locals 4 = some (.ptr outp 0))
    (h8 : s.locals 8 = some (.ptr stp 0))
    (h9 : s.locals 9 = some (.int ⟨64, false⟩ em.length))
    (h11 : s.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)))
    (h12 : s.locals 12 = some (.int ⟨64, false⟩ h.colorOffset))
    (h13 : s.locals 13 = some (.int ⟨64, false⟩ h.colorEntries))
    (h14 : s.locals 14 = some (.int ⟨32, false⟩ h.width))
    (h15 : s.locals 15 = some (.int ⟨32, false⟩ h.height))
    (h16 : s.locals 16 = some (.int ⟨32, false⟩
      (gifCursorRunS h em.length ⟨0, 0, 0⟩).2.x))
    (h17 : s.locals 17 = some (.int ⟨32, false⟩
      (gifCursorRunS h em.length ⟨0, 0, 0⟩).2.y))
    (h18 : s.locals 18 = some (.int ⟨32, false⟩
      (gifCursorRunS h em.length ⟨0, 0, 0⟩).2.pass))
    (h20 : s.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex))
    (h21 : s.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent))
    (h22 : s.locals 22 = some (.int ⟨32, true⟩ h.interlaced))
    (h32 : s.locals 32 = some (.int ⟨64, false⟩ full.length)) :
      ((em.length + full.length ≤ h.width * h.height →
          (∀ idx ∈ full, idx.toNat < h.colorEntries) →
          ∃ s', ExS Gen.prog s Gen.ni_gif_decode_into_loop3 .normal s' ∧
            s'.locals 9 = some (.int ⟨64, false⟩ (em.length + full.length)) ∧
            s'.locals 16 = some (.int ⟨32, false⟩
              (gifCursorRunS h (em.length + full.length) ⟨0, 0, 0⟩).2.x) ∧
            s'.locals 17 = some (.int ⟨32, false⟩
              (gifCursorRunS h (em.length + full.length) ⟨0, 0, 0⟩).2.y) ∧
            s'.locals 18 = some (.int ⟨32, false⟩
              (gifCursorRunS h (em.length + full.length) ⟨0, 0, 0⟩).2.pass) ∧
            s'.locals 32 = some (.int ⟨64, false⟩ 0) ∧
            s'.mem outp = some (gifPixels d h (em ++ full.map (fun b => b.toNat))) ∧
            s'.mem db = some d ∧ s'.mem stp = some stkblk ∧
            s'.ro = s.ro ∧
            (∀ b, b ≠ outp → s'.mem b = s.mem b) ∧
            (∀ j, j ≠ 9 → j ≠ 16 → j ≠ 17 → j ≠ 18 → j ≠ 32 → j ≠ 38 → j ≠ 39 →
              j ≠ 40 → s'.locals j = s.locals j)) ∧
       ((∃ idx ∈ full.take (h.width * h.height - em.length),
            h.colorEntries ≤ idx.toNat) →
          ∃ s', ExS Gen.prog s Gen.ni_gif_decode_into_loop3
            (.ret (some (.int ⟨32, true⟩ 14))) s') ∧
       ((h.width * h.height - em.length < full.length ∧
            (∀ idx ∈ full.take (h.width * h.height - em.length),
              idx.toNat < h.colorEntries)) →
          ∃ s', ExS Gen.prog s Gen.ni_gif_decode_into_loop3
            (.ret (some (.int ⟨32, true⟩ 17))) s')) := by
  induction full generalizing em outb stkblk s with
  | nil =>
      have h32z : s.locals 32 = some (.int ⟨64, false⟩ 0) := by simpa using h32
      have hc0 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))
          (.int ⟨64, false⟩ 0) :=
        EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega))
      have hcondFalse : EvE Gen.prog s
          (.bin .gt (some ⟨64, false⟩) (.var 32)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (boolVal false) := by
        apply EvE.bin (EvE.var h32z) hc0
        rw [bin_u64_gt]
        simp
      have hbody : ExS Gen.prog s gifDecodeLoop3Body .brk s := by
        dsimp only [gifDecodeLoop3Body, Gen.ni_gif_decode_into_loop3]
        exact ExS.ite hcondFalse (truthy_boolVal false) ExS.brk
      have houtbs : s.mem outp = some (gifPixels d h em) := by
        rw [← houtb]; exact hmO
      refine ⟨?_, ?_, ?_⟩
      · intro hcap hfullok
        refine ⟨s, ?_, by simpa using h9, ?_, ?_, ?_, h32z, ?_, hmD, hmT, rfl, ?_, ?_⟩
        · rw [gifDecodeLoop3_eq]
          exact ExS.loop_brk hbody
        · simpa using h16
        · simpa using h17
        · simpa using h18
        · simpa using houtbs
        · intro b _; rfl
        · intro j _ _ _ _ _ _ _ _; rfl
      · intro hbad
        rcases hbad with ⟨idx, hidx, _⟩
        simp at hidx
      · intro h17
        simp at h17
  | cons idx rest ih =>
  by_cases hmain : em.length < h.width * h.height ∧ idx.toNat < h.colorEntries
  case neg =>
    by_cases hlt : em.length < h.width * h.height
    · have hidxbad : ¬ idx.toNat < h.colorEntries := fun hok => hmain ⟨hlt, hok⟩
      refine ⟨?_, ?_, ?_⟩
      · intro hcap hfullok
        exact absurd (hfullok idx (by simp)) hidxbad
      · intro _
        exact gifLoop3_palette_exs h stp idx rest em stkblk s hw hlt
          (by omega) hmT hstack h8 h9 h11 h13 h15 h17 h32
      · intro ⟨_, hvalid⟩
        have hmem : idx ∈ (idx :: rest).take (h.width * h.height - em.length) := by
          obtain ⟨kk, hkk⟩ : ∃ kk, h.width * h.height - em.length = kk + 1 :=
            ⟨h.width * h.height - em.length - 1, by omega⟩
          rw [hkk, List.take_succ_cons]
          simp
        exact absurd (hvalid idx hmem) hidxbad
    · have hemN : em.length = h.width * h.height := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro hcap hfullok
        simp at hcap
        omega
      · intro hbad
        rcases hbad with ⟨b, hb, _⟩
        simp [hemN] at hb
      · intro _
        exact gifLoop3_overflow_exs stp em.length (h.width * h.height) idx rest
          stkblk s (by omega) hmT hstack h8 h9 h11 h32
  case pos =>
      have hk : em.length < h.width * h.height := hmain.1
      have hfullok_idx : idx.toNat < h.colorEntries := hmain.2
      have hidx256 : idx.toNat < 256 := UInt8.toNat_lt idx
      have hpop := gifStackMem_pop stkblk idx rest hstack
      obtain ⟨hstackRest, hidxbyte⟩ := hpop
      have hLstk : stkblk.length = 4096 := by simpa [gifStackSize] using hstackRest.1
      have hRLstk : rest.length ≤ 4096 := by
        have := hstack.2.1
        simp at this
        omega
      have hRLstk1 : rest.length + 1 ≤ 4096 := by
        have := hstack.2.1
        simp at this
        omega
      let c : GifCursor := (gifCursorRunS h em.length ⟨0, 0, 0⟩).2
      have h16c : s.locals 16 = some (.int ⟨32, false⟩ c.x) := h16
      have h17c : s.locals 17 = some (.int ⟨32, false⟩ c.y) := h17
      have h18c : s.locals 18 = some (.int ⟨32, false⟩ c.pass) := h18
      have hcb := gifCursorRunS_bounds h hw em.length hk
      have hcx : c.x < h.width := hcb.1
      have hcy : c.y < h.height := hcb.2
      have hNlt : h.width * h.height < 4294967296 := by
        have hwle : h.width ≤ 65535 := by omega
        have hhle : h.height ≤ 65535 := by omega
        calc h.width * h.height ≤ 65535 * 65535 := Nat.mul_le_mul hwle hhle
          _ < 4294967296 := by decide
      -- loop condition: stack_size > 0
      have hc0 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))
          (.int ⟨64, false⟩ 0) :=
        EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega))
      have hcondTrue : EvE Gen.prog s
          (.bin .gt (some ⟨64, false⟩) (.var 32)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (boolVal true) := by
        apply EvE.bin (EvE.var h32) hc0
        rw [bin_u64_gt]
        simp
      -- stack_size := stack_size - 1
      have hc1_64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨64, false⟩ 1) :=
        EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
      have hsub32 : EvE Gen.prog s
          (.bin .sub (some ⟨64, false⟩) (.var 32)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
          (.int ⟨64, false⟩ rest.length) := by
        apply EvE.bin (EvE.var h32) hc1_64
        have h := bin_u64_sub (rest.length + 1) 1 (by omega)
        simpa using h
      let sA : State := { s with locals := s.locals.upd 32 (.int ⟨64, false⟩ rest.length) }
      have hset32 : ExS Gen.prog s
          (.set 32 (.bin .sub (some ⟨64, false⟩) (.var 32)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))) .normal sA :=
        ExS.set hsub32
      have h32A : sA.locals 32 = some (.int ⟨64, false⟩ rest.length) := by
        simpa [sA] using (Locals.upd_same s.locals 32 (.int ⟨64, false⟩ rest.length))
      have h8A : sA.locals 8 = some (.ptr stp 0) := h8
      have haddrStk : EvE Gen.prog sA (.index (.var 8) (.var 32) 1)
          (.ptr stp (0 + rest.length * 1)) := by
        refine EvE.index (EvE.var h8A) (EvE.var h32A) ?_
        change ptrAddN sA.mem (.ptr stp 0) (rest.length * 1) =
          .ok (.ptr stp (0 + rest.length * 1))
        exact ptrAddN_ok hmT (by omega)
      have hloadStk : EvE Gen.prog sA
          (.load (.int ⟨8, false⟩) (.index (.var 8) (.var 32) 1))
          (.int ⟨8, false⟩ idx.toNat) := by
        refine EvE.load haddrStk ?_
        have hbyte : byteAt stkblk (0 + rest.length * 1) = idx.toNat := by
          simpa [Nat.zero_add, Nat.mul_one] using hidxbyte
        exact gif_load_u8 sA.mem stp (0 + rest.length * 1) idx.toNat stkblk hmT
          (by omega) hbyte
      let sB : State := { sA with locals := sA.locals.upd 38 (.int ⟨8, false⟩ idx.toNat) }
      have hset38 : ExS Gen.prog sA
          (.set 38 (.load (.int ⟨8, false⟩) (.index (.var 8) (.var 32) 1)))
          .normal sB :=
        ExS.set hloadStk
      have h38B : sB.locals 38 = some (.int ⟨8, false⟩ idx.toNat) := by
        simpa [sB] using (Locals.upd_same sA.locals 38 (.int ⟨8, false⟩ idx.toNat))
      have h0B : sB.locals 0 = some (.ptr db 0) := by simpa [sB, sA, Locals.upd] using h0
      have h4B : sB.locals 4 = some (.ptr outp 0) := by simpa [sB, sA, Locals.upd] using h4
      have h8B : sB.locals 8 = some (.ptr stp 0) := by simpa [sB, sA, Locals.upd] using h8
      have h9B : sB.locals 9 = some (.int ⟨64, false⟩ em.length) := by
        simpa [sB, sA, Locals.upd] using h9
      have h11B : sB.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)) := by
        simpa [sB, sA, Locals.upd] using h11
      have h12B : sB.locals 12 = some (.int ⟨64, false⟩ h.colorOffset) := by
        simpa [sB, sA, Locals.upd] using h12
      have h13B : sB.locals 13 = some (.int ⟨64, false⟩ h.colorEntries) := by
        simpa [sB, sA, Locals.upd] using h13
      have h14B : sB.locals 14 = some (.int ⟨32, false⟩ h.width) := by
        simpa [sB, sA, Locals.upd] using h14
      have h15B : sB.locals 15 = some (.int ⟨32, false⟩ h.height) := by
        simpa [sB, sA, Locals.upd] using h15
      have h16B : sB.locals 16 = some (.int ⟨32, false⟩ c.x) := by
        simpa [sB, sA, Locals.upd] using h16c
      have h17B : sB.locals 17 = some (.int ⟨32, false⟩ c.y) := by
        simpa [sB, sA, Locals.upd] using h17c
      have h18B : sB.locals 18 = some (.int ⟨32, false⟩ c.pass) := by
        simpa [sB, sA, Locals.upd] using h18c
      have h20B : sB.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex) := by
        simpa [sB, sA, Locals.upd] using h20
      have h21B : sB.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent) := by
        simpa [sB, sA, Locals.upd] using h21
      have h22B : sB.locals 22 = some (.int ⟨32, true⟩ h.interlaced) := by
        simpa [sB, sA, Locals.upd] using h22
      have hmDB : sB.mem db = some d := hmD
      have hmOB : sB.mem outp = some outb := hmO
      have hmTB : sB.mem stp = some stkblk := hmT
      -- three success guards
      have hchkOut : EvE Gen.prog sB
          (.bin .ge (some ⟨64, false⟩) (.var 9) (.var 11)) (boolVal false) := by
        apply EvE.bin (EvE.var h9B) (EvE.var h11B)
        rw [bin_u64_ge]
        simp [show decide (em.length ≥ h.width * h.height) = false from
          decide_eq_false (by omega)]
      have hiteOut : ExS Gen.prog sB
          (.ite (.bin .ge (some ⟨64, false⟩) (.var 9) (.var 11))
            (.ret (some (.const (.int ⟨32, true⟩ 17)))) .skip) .normal sB :=
        ExS.ite hchkOut (truthy_boolVal false) ExS.skip
      have hchkY : EvE Gen.prog sB
          (.bin .ge (some ⟨32, false⟩) (.var 17) (.var 15)) (boolVal false) := by
        apply EvE.bin (EvE.var h17B) (EvE.var h15B)
        rw [gif_bin_u32_ge]
        simp [show decide (c.y ≥ h.height) = false from decide_eq_false (by omega)]
      have hiteY : ExS Gen.prog sB
          (.ite (.bin .ge (some ⟨32, false⟩) (.var 17) (.var 15))
            (.ret (some (.const (.int ⟨32, true⟩ 17)))) .skip) .normal sB :=
        ExS.ite hchkY (truthy_boolVal false) ExS.skip
      have hcast38_64 : EvE Gen.prog sB (.cast ⟨64, false⟩ (.var 38))
          (.int ⟨64, false⟩ idx.toNat) :=
        EvE.cast (EvE.var h38B) (gif_cast_u8_u64 idx.toNat hidx256)
      have hchkIdx : EvE Gen.prog sB
          (.bin .ge (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38)) (.var 13))
          (boolVal false) := by
        apply EvE.bin hcast38_64 (EvE.var h13B)
        rw [bin_u64_ge]
        simp [show decide (idx.toNat ≥ h.colorEntries) = false from
          decide_eq_false (by omega)]
      have hiteIdx : ExS Gen.prog sB
          (.ite (.bin .ge (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 38)) (.var 13))
            (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip) .normal sB :=
        ExS.ite hchkIdx (truthy_boolVal false) ExS.skip
      -- destination byte offset o = (y*width + x)*4
      have hy64 : EvE Gen.prog sB (.cast ⟨64, false⟩ (.var 17))
          (.int ⟨64, false⟩ c.y) :=
        EvE.cast (EvE.var h17B) (u32_u64_cast c.y (by omega))
      have hw64 : EvE Gen.prog sB (.cast ⟨64, false⟩ (.var 14))
          (.int ⟨64, false⟩ h.width) :=
        EvE.cast (EvE.var h14B) (u32_u64_cast h.width (by omega))
      have hmulYW : EvE Gen.prog sB
          (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 17))
            (.cast ⟨64, false⟩ (.var 14)))
          (.int ⟨64, false⟩ (c.y * h.width)) :=
        EvE.bin hy64 hw64 (bin_u64_mul c.y h.width (by
          have h1 : c.y ≤ 65535 := by omega
          have h2 : h.width ≤ 65535 := by omega
          calc c.y * h.width ≤ 65535 * 65535 := Nat.mul_le_mul h1 h2
            _ < 18446744073709551616 := by decide))
      have hx64 : EvE Gen.prog sB (.cast ⟨64, false⟩ (.var 16))
          (.int ⟨64, false⟩ c.x) :=
        EvE.cast (EvE.var h16B) (u32_u64_cast c.x (by omega))
      have haddYX : EvE Gen.prog sB
          (.bin .add (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 17))
              (.cast ⟨64, false⟩ (.var 14)))
            (.cast ⟨64, false⟩ (.var 16)))
          (.int ⟨64, false⟩ (c.y * h.width + c.x)) :=
        EvE.bin hmulYW hx64 (bin_u64_add (c.y * h.width) c.x (by
          have h1 : c.y * h.width ≤ 65535 * 65535 :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2 : 65535 * 65535 < 18446744073709551616 := by decide
          omega))
      have hc4 : EvE Gen.prog sB
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))) (.int ⟨64, false⟩ 4) :=
        EvE.cast (EvE.const _) (u32_u64_cast 4 (by omega))
      let o : Nat := (c.y * h.width + c.x) * 4
      have hmul4 : EvE Gen.prog sB
          (.bin .mul (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩)
              (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 17))
                (.cast ⟨64, false⟩ (.var 14)))
              (.cast ⟨64, false⟩ (.var 16)))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
          (.int ⟨64, false⟩ o) := by
        apply EvE.bin haddYX hc4
        have hdest : c.y * h.width + c.x < h.width * h.height := by
          have hd := gifScanOrder_getD_lt h em.length hk
          rw [gifScanOrder_getD_cursor h hw em.length hk] at hd
          exact hd
        have hmul := bin_u64_mul (c.y * h.width + c.x) 4 (by
          have h1 : c.y * h.width + c.x < 4294967296 := by
            have hN := hNlt
            omega
          omega)
        simpa [o] using hmul
      let sC : State := { sB with locals := sB.locals.upd 39 (.int ⟨64, false⟩ o) }
      have hset39 : ExS Gen.prog sB
          (.set 39 (.bin .mul (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩)
              (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 17))
                (.cast ⟨64, false⟩ (.var 14)))
              (.cast ⟨64, false⟩ (.var 16)))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))) .normal sC :=
        ExS.set hmul4
      have h39C : sC.locals 39 = some (.int ⟨64, false⟩ o) := by
        simpa [sC] using (Locals.upd_same sB.locals 39 (.int ⟨64, false⟩ o))
      have h0C : sC.locals 0 = some (.ptr db 0) := by simpa [sC, sB, sA, Locals.upd] using h0
      have h4C : sC.locals 4 = some (.ptr outp 0) := by simpa [sC, sB, sA, Locals.upd] using h4
      have h12C : sC.locals 12 = some (.int ⟨64, false⟩ h.colorOffset) := by
        simpa [sC, sB, sA, Locals.upd] using h12
      have h20C : sC.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex) := by
        simpa [sC, sB, sA, Locals.upd] using h20
      have h21C : sC.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent) := by
        simpa [sC, sB, sA, Locals.upd] using h21
      have h38C : sC.locals 38 = some (.int ⟨8, false⟩ idx.toNat) := by
        simpa [sC, sB, sA, Locals.upd] using h38B
      have hmDC : sC.mem db = some d := hmDB
      have hmOC : sC.mem outp = some outb := hmOB
      have hroC : sC.ro = false := hro
      have houtbLen : outb.length = h.outputSize := by
        rw [houtb]
        exact gifPixels_length d h em
      have hdestlt : c.y * h.width + c.x < h.width * h.height := by
        have hd := gifScanOrder_getD_lt h em.length hk
        rw [gifScanOrder_getD_cursor h hw em.length hk] at hd
        exact hd
      have ho4 : o + 4 ≤ outb.length := by
        have hle : c.y * h.width + c.x + 1 ≤ h.width * h.height := by omega
        have hmul := Nat.mul_le_mul_left 4 hle
        have hcomm : (c.y * h.width + c.x + 1) * 4 = 4 * (c.y * h.width + c.x + 1) :=
          Nat.mul_comm _ _
        have ho : o + 4 = (c.y * h.width + c.x + 1) * 4 := by simp [o]; omega
        rw [ho, houtbLen, houtSize, hcomm]
        exact hmul
      have ho64 : o + 3 < 18446744073709551616 := by
        have h1 := ho4
        rw [houtbLen, houtSize] at h1
        have h2 : 4 * (h.width * h.height) < 18446744073709551616 := by
          have := hNlt; omega
        omega
      have hcolid64 : h.colorOffset + idx.toNat * 3 + 3 < 18446744073709551616 := by
        have := hcol64; omega
      have hcolidpal : h.colorOffset + idx.toNat * 3 + 3 ≤ d.length := by
        have := hcolpal; omega
      -- four output stores
      obtain ⟨sD1, sD2, sD3, sD, hstore0, hstore1, hstore2, hstore3,
        hmemD4, hlocD4, hroD4⟩ :=
        gif_emit_store4_exs h d outb sC db outp o idx.toNat
          h0C h4C h12C h20C h21C h38C h39C hmDC hmOC hroC hne_do hidx256 hhas htrans
          hcolid64 hcolidpal ho64 ho4
      -- new output buffer equals gifPixels for em ++ [idx]
      let newOutb : List UInt8 := gifPixels d h (em ++ [idx.toNat])
      have hdi : (gifScanOrder h).getD em.length 0 = c.y * h.width + c.x :=
        gifScanOrder_getD_cursor h hw em.length hk
      have hnewEq : write4 outb o (gifPixel d h idx.toNat) = newOutb := by
        have ho' : o = (gifScanOrder h).getD em.length 0 * 4 := by rw [hdi]
        have hkL : em.length < (gifScanOrder h).length := by
          rw [gifScanOrder_length]; exact hk
        rw [ho', houtb]
        exact (gifPixels_snoc d h em idx.toNat hkL).symm
      have hmOutD : sD.mem outp = some newOutb := by
        rw [hmemD4]
        simp [Mem.upd, hnewEq]
      have hmDD : sD.mem db = some d := by
        rw [hmemD4]
        simpa [Mem.upd, hne_do] using hmDC
      have hmTD : sD.mem stp = some stkblk := by
        rw [hmemD4]
        simpa [Mem.upd, hne_so] using hmT
      -- state facts after the stores
      have hroDs : sD.ro = false := by rw [hroD4]; exact hroC
      have h0D : sD.locals 0 = some (.ptr db 0) := by rw [hlocD4]; exact h0C
      have h4D : sD.locals 4 = some (.ptr outp 0) := by rw [hlocD4]; exact h4C
      have h8D : sD.locals 8 = some (.ptr stp 0) := by
        rw [hlocD4]; simpa [sC, sB, sA, Locals.upd] using h8
      have h9D : sD.locals 9 = some (.int ⟨64, false⟩ em.length) := by
        rw [hlocD4]; simpa [sC, sB, sA, Locals.upd] using h9
      have h11D : sD.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)) := by
        rw [hlocD4]; simpa [sC, sB, sA, Locals.upd] using h11
      have h12D : sD.locals 12 = some (.int ⟨64, false⟩ h.colorOffset) := by
        rw [hlocD4]; exact h12C
      have h13D : sD.locals 13 = some (.int ⟨64, false⟩ h.colorEntries) := by
        rw [hlocD4]; simpa [sC, sB, sA, Locals.upd] using h13
      have h14D : sD.locals 14 = some (.int ⟨32, false⟩ h.width) := by
        rw [hlocD4]; simpa [sC, sB, sA, Locals.upd] using h14
      have h15D : sD.locals 15 = some (.int ⟨32, false⟩ h.height) := by
        rw [hlocD4]; simpa [sC, sB, sA, Locals.upd] using h15
      have h16D : sD.locals 16 = some (.int ⟨32, false⟩ c.x) := by
        rw [hlocD4]; simpa [sC, sB, sA, Locals.upd] using h16c
      have h17D : sD.locals 17 = some (.int ⟨32, false⟩ c.y) := by
        rw [hlocD4]; simpa [sC, sB, sA, Locals.upd] using h17c
      have h18D : sD.locals 18 = some (.int ⟨32, false⟩ c.pass) := by
        rw [hlocD4]; simpa [sC, sB, sA, Locals.upd] using h18c
      have h20D : sD.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex) := by
        rw [hlocD4]; exact h20C
      have h21D : sD.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent) := by
        rw [hlocD4]; exact h21C
      have h22D : sD.locals 22 = some (.int ⟨32, true⟩ h.interlaced) := by
        rw [hlocD4]; simpa [sC, sB, sA, Locals.upd] using h22
      have h32D : sD.locals 32 = some (.int ⟨64, false⟩ rest.length) := by
        rw [hlocD4]; simpa [sC, sB, sA, Locals.upd] using h32A
      -- out_pos := out_pos + 1
      have h9c64 : EvE Gen.prog sD (.cast ⟨64, false⟩ (.var 9))
          (.int ⟨64, false⟩ em.length) :=
        EvE.cast (EvE.var h9D)
          (gif_cast_u64_u64 em.length (by have := hNlt; omega))
      have h9add : EvE Gen.prog sD
          (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9))
            (.const (.int ⟨64, false⟩ 1))) (.int ⟨64, false⟩ (em.length + 1)) :=
        EvE.bin h9c64 (EvE.const _)
          (bin_u64_add em.length 1 (by have := hNlt; omega))
      have h9cast : EvE Gen.prog sD
          (.cast ⟨64, false⟩
            (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9))
              (.const (.int ⟨64, false⟩ 1)))) (.int ⟨64, false⟩ (em.length + 1)) :=
        EvE.cast h9add
          (gif_cast_u64_u64 (em.length + 1) (by have := hNlt; omega))
      let sE : State := { sD with locals := sD.locals.upd 9 (.int ⟨64, false⟩ (em.length + 1)) }
      have hset9 : ExS Gen.prog sD
          (.set 9 (.cast ⟨64, false⟩
            (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9))
              (.const (.int ⟨64, false⟩ 1))))) .normal sE :=
        ExS.set h9cast
      have hroE : sE.ro = false := by simpa [sE] using hroDs
      have h9E : sE.locals 9 = some (.int ⟨64, false⟩ (em.length + 1)) := by
        simpa [sE] using (Locals.upd_same sD.locals 9 (.int ⟨64, false⟩ (em.length + 1)))
      have h0E : sE.locals 0 = some (.ptr db 0) := by simpa [sE, Locals.upd] using h0D
      have h4E : sE.locals 4 = some (.ptr outp 0) := by simpa [sE, Locals.upd] using h4D
      have h8E : sE.locals 8 = some (.ptr stp 0) := by simpa [sE, Locals.upd] using h8D
      have h11E : sE.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)) := by
        simpa [sE, Locals.upd] using h11D
      have h12E : sE.locals 12 = some (.int ⟨64, false⟩ h.colorOffset) := by
        simpa [sE, Locals.upd] using h12D
      have h13E : sE.locals 13 = some (.int ⟨64, false⟩ h.colorEntries) := by
        simpa [sE, Locals.upd] using h13D
      have h14E : sE.locals 14 = some (.int ⟨32, false⟩ h.width) := by
        simpa [sE, Locals.upd] using h14D
      have h15E : sE.locals 15 = some (.int ⟨32, false⟩ h.height) := by
        simpa [sE, Locals.upd] using h15D
      have h16E : sE.locals 16 = some (.int ⟨32, false⟩ c.x) := by
        simpa [sE, Locals.upd] using h16D
      have h17E : sE.locals 17 = some (.int ⟨32, false⟩ c.y) := by
        simpa [sE, Locals.upd] using h17D
      have h18E : sE.locals 18 = some (.int ⟨32, false⟩ c.pass) := by
        simpa [sE, Locals.upd] using h18D
      have h20E : sE.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex) := by
        simpa [sE, Locals.upd] using h20D
      have h21E : sE.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent) := by
        simpa [sE, Locals.upd] using h21D
      have h22E : sE.locals 22 = some (.int ⟨32, true⟩ h.interlaced) := by
        simpa [sE, Locals.upd] using h22D
      have h32E : sE.locals 32 = some (.int ⟨64, false⟩ rest.length) := by
        simpa [sE, Locals.upd] using h32D
      -- x := x + 1
      have hxcast : EvE Gen.prog sE (.cast ⟨32, false⟩ (.var 16))
          (.int ⟨32, false⟩ c.x) :=
        EvE.cast (EvE.var h16E) (u32_u32_cast c.x (by omega))
      have hxadd : EvE Gen.prog sE
          (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 16))
            (.const (.int ⟨32, false⟩ 1))) (.int ⟨32, false⟩ (c.x + 1)) :=
        EvE.bin hxcast (EvE.const _)
          (gif_bin_u32_add c.x 1 (by omega))
      have hxcast2 : EvE Gen.prog sE
          (.cast ⟨32, false⟩
            (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 16))
              (.const (.int ⟨32, false⟩ 1)))) (.int ⟨32, false⟩ (c.x + 1)) :=
        EvE.cast hxadd (u32_u32_cast (c.x + 1) (by omega))
      let sF : State := { sE with locals := sE.locals.upd 16 (.int ⟨32, false⟩ (c.x + 1)) }
      have hset16 : ExS Gen.prog sE
          (.set 16 (.cast ⟨32, false⟩
            (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 16))
              (.const (.int ⟨32, false⟩ 1))))) .normal sF :=
        ExS.set hxcast2
      have h16F : sF.locals 16 = some (.int ⟨32, false⟩ (c.x + 1)) := by
        simpa [sF] using (Locals.upd_same sE.locals 16 (.int ⟨32, false⟩ (c.x + 1)))
      have h17F : sF.locals 17 = some (.int ⟨32, false⟩ c.y) := by
        simpa [sF, Locals.upd] using h17E
      have h18F : sF.locals 18 = some (.int ⟨32, false⟩ c.pass) := by
        simpa [sF, Locals.upd] using h18E
      have h32F : sF.locals 32 = some (.int ⟨64, false⟩ rest.length) := by
        simpa [sF, Locals.upd] using h32E
      have h14F : sF.locals 14 = some (.int ⟨32, false⟩ h.width) := by
        simpa [sF, Locals.upd] using h14E
      have hroF : sF.ro = false := by simpa [sF] using hroE
      -- final state after cursor advance
      have hcur : ∃ sCur, ExS Gen.prog sF
          (.ite (.bin .ge (some ⟨32, false⟩) (.var 16) (.var 14))
            (.seq (.set 16 (.const (.int ⟨32, false⟩ 0)))
              (.ite (.bin .ne (some ⟨32, true⟩) (.var 22) (.const (.int ⟨32, true⟩ 0)))
                (.seq (.set 40 (.cond
                    (.bin .le (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
                    (.const (.int ⟨32, false⟩ 8))
                    (.cond
                      (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
                      (.const (.int ⟨32, false⟩ 4))
                      (.const (.int ⟨32, false⟩ 2)))))
                  (.seq (.set 17 (.cast ⟨32, false⟩
                      (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                        (.cast ⟨32, false⟩ (.var 40)))))
                    Gen.ni_gif_decode_into_loop2))
                (.set 17 (.cast ⟨32, false⟩
                  (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                    (.const (.int ⟨32, false⟩ 1)))))))
            .skip) .normal sCur ∧
          sCur.locals 16 = some (.int ⟨32, false⟩
            (gifCursorRunS h (em.length + 1) ⟨0, 0, 0⟩).2.x) ∧
          sCur.locals 17 = some (.int ⟨32, false⟩
            (gifCursorRunS h (em.length + 1) ⟨0, 0, 0⟩).2.y) ∧
          sCur.locals 18 = some (.int ⟨32, false⟩
            (gifCursorRunS h (em.length + 1) ⟨0, 0, 0⟩).2.pass) ∧
          sCur.mem = sF.mem ∧ sCur.ro = sF.ro ∧
          (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 18 → j ≠ 40 → sCur.locals j = sF.locals j) := by
        have hc'eq : (gifCursorRunS h (em.length + 1) ⟨0, 0, 0⟩).2 =
            gifCursorStep h c := gifCursorRunS_final_succ h em.length ⟨0, 0, 0⟩
        by_cases hcont : c.x + 1 < h.width
        · -- no row wrap
          have hcondX : EvE Gen.prog sF
              (.bin .ge (some ⟨32, false⟩) (.var 16) (.var 14)) (boolVal false) := by
            apply EvE.bin (EvE.var h16F) (EvE.var h14F)
            rw [gif_bin_u32_ge]
            simp [show decide (c.x + 1 ≥ h.width) = false from
              decide_eq_false (by omega)]
          have hiteX : ExS Gen.prog sF
              (.ite (.bin .ge (some ⟨32, false⟩) (.var 16) (.var 14))
                (.seq (.set 16 (.const (.int ⟨32, false⟩ 0)))
                  (.ite (.bin .ne (some ⟨32, true⟩) (.var 22) (.const (.int ⟨32, true⟩ 0)))
                    (.seq (.set 40 (.cond
                        (.bin .le (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
                        (.const (.int ⟨32, false⟩ 8))
                        (.cond
                          (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
                          (.const (.int ⟨32, false⟩ 4))
                          (.const (.int ⟨32, false⟩ 2)))))
                      (.seq (.set 17 (.cast ⟨32, false⟩
                          (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                            (.cast ⟨32, false⟩ (.var 40)))))
                        Gen.ni_gif_decode_into_loop2))
                    (.set 17 (.cast ⟨32, false⟩
                      (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                        (.const (.int ⟨32, false⟩ 1)))))))
                .skip) .normal sF :=
            ExS.ite hcondX (truthy_boolVal false) ExS.skip
          have hstep : gifCursorStep h c = ⟨c.x + 1, c.y, c.pass⟩ := by
            simp [gifCursorStep, hcont]
          refine ⟨sF, hiteX, ?_, ?_, ?_, rfl, rfl, ?_⟩
          · rw [hc'eq, hstep]; exact h16F
          · rw [hc'eq, hstep]; exact h17F
          · rw [hc'eq, hstep]; exact h18F
          · intro j _ _ _ _; rfl
        · -- row wrap: x := 0, then interlaced branch
          have hxeq : c.x + 1 = h.width := by omega
          have hcondX : EvE Gen.prog sF
              (.bin .ge (some ⟨32, false⟩) (.var 16) (.var 14)) (boolVal true) := by
            apply EvE.bin (EvE.var h16F) (EvE.var h14F)
            rw [gif_bin_u32_ge]
            simp [hxeq]
          have haddZero : EvE Gen.prog sF (.const (.int ⟨32, false⟩ 0))
              (.int ⟨32, false⟩ 0) := EvE.const _
          let sG : State := { sF with locals := sF.locals.upd 16 (.int ⟨32, false⟩ 0) }
          have hset16z : ExS Gen.prog sF (.set 16 (.const (.int ⟨32, false⟩ 0)))
              .normal sG := ExS.set haddZero
          have h16G : sG.locals 16 = some (.int ⟨32, false⟩ 0) := by
            simpa [sG] using (Locals.upd_same sF.locals 16 (.int ⟨32, false⟩ 0))
          have h17G : sG.locals 17 = some (.int ⟨32, false⟩ c.y) := by
            simpa [sG, Locals.upd] using h17F
          have h18G : sG.locals 18 = some (.int ⟨32, false⟩ c.pass) := by
            simpa [sG, Locals.upd] using h18F
          have h20G : sG.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex) := by
            simpa [sG, sF, Locals.upd] using h20E
          have h21G : sG.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent) := by
            simpa [sG, sF, Locals.upd] using h21E
          have h22G : sG.locals 22 = some (.int ⟨32, true⟩ h.interlaced) := by
            simpa [sG, sF, Locals.upd] using h22E
          have h15G : sG.locals 15 = some (.int ⟨32, false⟩ h.height) := by
            simpa [sG, sF, Locals.upd] using h15E
          have hroG : sG.ro = false := by simpa [sG] using hroF
          have hrow : ∃ sR, ExS Gen.prog sG
              (.ite (.bin .ne (some ⟨32, true⟩) (.var 22) (.const (.int ⟨32, true⟩ 0)))
                (.seq (.set 40 (.cond
                    (.bin .le (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
                    (.const (.int ⟨32, false⟩ 8))
                    (.cond
                      (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
                      (.const (.int ⟨32, false⟩ 4))
                      (.const (.int ⟨32, false⟩ 2)))))
                  (.seq (.set 17 (.cast ⟨32, false⟩
                      (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                        (.cast ⟨32, false⟩ (.var 40)))))
                    Gen.ni_gif_decode_into_loop2))
                (.set 17 (.cast ⟨32, false⟩
                  (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                    (.const (.int ⟨32, false⟩ 1)))))) .normal sR ∧
              sR.locals 17 = some (.int ⟨32, false⟩ (gifRowAdvance h c.pass c.y).2) ∧
              sR.locals 18 = some (.int ⟨32, false⟩ (gifRowAdvance h c.pass c.y).1) ∧
              sR.locals 16 = some (.int ⟨32, false⟩ 0) ∧
              sR.mem = sG.mem ∧ sR.ro = sG.ro ∧
              (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 18 → j ≠ 40 → sR.locals j = sG.locals j) := by
            rcases hinter with hi0 | hi1
            · -- non-interlaced
              have hneFalse : EvE Gen.prog sG
                  (.bin .ne (some ⟨32, true⟩) (.var 22) (.const (.int ⟨32, true⟩ 0)))
                  (boolVal false) := by
                apply EvE.bin (EvE.var h22G) (EvE.const _)
                rw [gif_bin_i32_ne_small h.interlaced 0 (by omega) (by omega)]
                simp [hi0]
              have hcastY : EvE Gen.prog sG (.cast ⟨32, false⟩ (.var 17))
                  (.int ⟨32, false⟩ c.y) :=
                EvE.cast (EvE.var h17G) (u32_u32_cast c.y (by omega))
              have hyadd : EvE Gen.prog sG
                  (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                    (.const (.int ⟨32, false⟩ 1))) (.int ⟨32, false⟩ (c.y + 1)) :=
                EvE.bin hcastY (EvE.const _) (gif_bin_u32_add c.y 1 (by omega))
              have hycast : EvE Gen.prog sG
                  (.cast ⟨32, false⟩
                    (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                      (.const (.int ⟨32, false⟩ 1)))) (.int ⟨32, false⟩ (c.y + 1)) :=
                EvE.cast hyadd (u32_u32_cast (c.y + 1) (by omega))
              let sN : State := { sG with locals := sG.locals.upd 17 (.int ⟨32, false⟩ (c.y + 1)) }
              have hset17 : ExS Gen.prog sG
                  (.set 17 (.cast ⟨32, false⟩
                    (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                      (.const (.int ⟨32, false⟩ 1))))) .normal sN :=
                ExS.set hycast
              have hneIte : ExS Gen.prog sG
                  (.ite (.bin .ne (some ⟨32, true⟩) (.var 22) (.const (.int ⟨32, true⟩ 0)))
                    (.seq (.set 40 (.cond
                        (.bin .le (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
                        (.const (.int ⟨32, false⟩ 8))
                        (.cond
                          (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
                          (.const (.int ⟨32, false⟩ 4))
                          (.const (.int ⟨32, false⟩ 2)))))
                      (.seq (.set 17 (.cast ⟨32, false⟩
                          (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                            (.cast ⟨32, false⟩ (.var 40)))))
                        Gen.ni_gif_decode_into_loop2))
                    (.set 17 (.cast ⟨32, false⟩
                      (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                        (.const (.int ⟨32, false⟩ 1)))))) .normal sN :=
                ExS.ite hneFalse (truthy_boolVal false) hset17
              have h17N : sN.locals 17 = some (.int ⟨32, false⟩ (c.y + 1)) := by
                simpa [sN] using (Locals.upd_same sG.locals 17 (.int ⟨32, false⟩ (c.y + 1)))
              have h18N : sN.locals 18 = some (.int ⟨32, false⟩ c.pass) := by
                simpa [sN, Locals.upd] using h18G
              have h16N : sN.locals 16 = some (.int ⟨32, false⟩ 0) := by
                simpa [sN, Locals.upd] using h16G
              have hrowadv : gifRowAdvance h c.pass c.y = (c.pass, c.y + 1) := by
                simp [gifRowAdvance, hi0]
              refine ⟨sN, hneIte, ?_, ?_, h16N, rfl, ?_, ?_⟩
              · rw [hrowadv]; exact h17N
              · rw [hrowadv]; exact h18N
              · simpa [sN] using hroG
              · intro j hj16 hj17 hj18 hj40
                have := Locals.upd_ne sG.locals (.int ⟨32, false⟩ (c.y + 1)) (i := 17) (j := j) hj17
                simpa [sN, gifRowAdvance, hi0] using this.trans rfl
            · -- interlaced
              have hneTrue : EvE Gen.prog sG
                  (.bin .ne (some ⟨32, true⟩) (.var 22) (.const (.int ⟨32, true⟩ 0)))
                  (boolVal true) := by
                apply EvE.bin (EvE.var h22G) (EvE.const _)
                rw [gif_bin_i32_ne_small h.interlaced 0 (by omega) (by omega)]
                simp [hi1]
              have hpassEvE := gifPassStep_cond_evE sG c.pass h18G
              let sH1 : State :=
                { sG with locals := sG.locals.upd 40 (.int ⟨32, false⟩ (gifPassStep c.pass)) }
              have hset40 : ExS Gen.prog sG
                  (.set 40 (.cond
                    (.bin .le (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
                    (.const (.int ⟨32, false⟩ 8))
                    (.cond
                      (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
                      (.const (.int ⟨32, false⟩ 4))
                      (.const (.int ⟨32, false⟩ 2))))) .normal sH1 :=
                ExS.set hpassEvE
              have h40H1 : sH1.locals 40 = some (.int ⟨32, false⟩ (gifPassStep c.pass)) := by
                simpa [sH1] using (Locals.upd_same sG.locals 40 (.int ⟨32, false⟩ (gifPassStep c.pass)))
              have h17H1 : sH1.locals 17 = some (.int ⟨32, false⟩ c.y) := by
                simpa [sH1, Locals.upd] using h17G
              have h18H1 : sH1.locals 18 = some (.int ⟨32, false⟩ c.pass) := by
                simpa [sH1, Locals.upd] using h18G
              have h15H1 : sH1.locals 15 = some (.int ⟨32, false⟩ h.height) := by
                simpa [sH1, Locals.upd] using h15G
              have hcastY : EvE Gen.prog sH1 (.cast ⟨32, false⟩ (.var 17))
                  (.int ⟨32, false⟩ c.y) :=
                EvE.cast (EvE.var h17H1) (u32_u32_cast c.y (by omega))
              have hstep_le : gifPassStep c.pass ≤ 8 := by
                unfold gifPassStep
                split
                · omega
                · split <;> omega
              have hstep_lt : gifPassStep c.pass < 4294967296 := by omega
              have hyadd_lt : c.y + gifPassStep c.pass < 4294967296 := by omega
              have hcastStep : EvE Gen.prog sH1 (.cast ⟨32, false⟩ (.var 40))
                  (.int ⟨32, false⟩ (gifPassStep c.pass)) :=
                EvE.cast (EvE.var h40H1)
                  (u32_u32_cast (gifPassStep c.pass) hstep_lt)
              have haddY : EvE Gen.prog sH1
                  (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                    (.cast ⟨32, false⟩ (.var 40)))
                  (.int ⟨32, false⟩ (c.y + gifPassStep c.pass)) :=
                EvE.bin hcastY hcastStep
                  (gif_bin_u32_add c.y (gifPassStep c.pass) hyadd_lt)
              have hycast : EvE Gen.prog sH1
                  (.cast ⟨32, false⟩
                    (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                      (.cast ⟨32, false⟩ (.var 40))))
                  (.int ⟨32, false⟩ (c.y + gifPassStep c.pass)) :=
                EvE.cast haddY (u32_u32_cast (c.y + gifPassStep c.pass) hyadd_lt)
              let sH2 : State :=
                { sH1 with locals := sH1.locals.upd 17 (.int ⟨32, false⟩ (c.y + gifPassStep c.pass)) }
              have hset17 : ExS Gen.prog sH1
                  (.set 17 (.cast ⟨32, false⟩
                    (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                      (.cast ⟨32, false⟩ (.var 40))))) .normal sH2 :=
                ExS.set hycast
              have h17H2 : sH2.locals 17 = some (.int ⟨32, false⟩ (c.y + gifPassStep c.pass)) := by
                simpa [sH2] using
                  (Locals.upd_same sH1.locals 17 (.int ⟨32, false⟩ (c.y + gifPassStep c.pass)))
              have h18H2 : sH2.locals 18 = some (.int ⟨32, false⟩ c.pass) := by
                simpa [sH2, Locals.upd] using h18H1
              have h15H2 : sH2.locals 15 = some (.int ⟨32, false⟩ h.height) := by
                simpa [sH2, Locals.upd] using h15H1
              obtain ⟨sH3, hloop2, h17H3, h18H3, hmH3, hroH3, hfrH3⟩ :=
                ni_gif_decode_into_loop2_exs h c.pass (c.y + gifPassStep c.pass) sH2
                  h15H2 h17H2 h18H2
              let r := gifPassAdvanceGo h 4 c.pass (c.y + gifPassStep c.pass)
              have hr : r = gifRowAdvance h c.pass c.y := by
                simp [r, gifRowAdvance, hi1, gifPassAdvance]
              have h16H3 : sH3.locals 16 = some (.int ⟨32, false⟩ 0) := by
                have hfr := hfrH3 16 (by decide) (by decide)
                simpa [sH2, sH1, Locals.upd] using hfr.trans h16G
              have hbranch : ExS Gen.prog sG
                  (.seq (.set 40 (.cond
                      (.bin .le (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
                      (.const (.int ⟨32, false⟩ 8))
                      (.cond
                        (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
                        (.const (.int ⟨32, false⟩ 4))
                        (.const (.int ⟨32, false⟩ 2)))))
                    (.seq (.set 17 (.cast ⟨32, false⟩
                        (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                          (.cast ⟨32, false⟩ (.var 40)))))
                      Gen.ni_gif_decode_into_loop2)) .normal sH3 :=
                ExS.seq hset40 (ExS.seq hset17 hloop2)
              have hneIte : ExS Gen.prog sG
                  (.ite (.bin .ne (some ⟨32, true⟩) (.var 22) (.const (.int ⟨32, true⟩ 0)))
                    (.seq (.set 40 (.cond
                        (.bin .le (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
                        (.const (.int ⟨32, false⟩ 8))
                        (.cond
                          (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
                          (.const (.int ⟨32, false⟩ 4))
                          (.const (.int ⟨32, false⟩ 2)))))
                      (.seq (.set 17 (.cast ⟨32, false⟩
                          (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                            (.cast ⟨32, false⟩ (.var 40)))))
                        Gen.ni_gif_decode_into_loop2))
                    (.set 17 (.cast ⟨32, false⟩
                      (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                        (.const (.int ⟨32, false⟩ 1)))))) .normal sH3 :=
                ExS.ite hneTrue (truthy_boolVal true) hbranch
              have hmemH3 : sH3.mem = sG.mem := by simpa [sH2, sH1] using hmH3
              have hroH3' : sH3.ro = sG.ro := by simpa [sH2, sH1] using hroH3
              refine ⟨sH3, hneIte, ?_, ?_, h16H3, hmemH3, hroH3', ?_⟩
              · rw [← hr]; exact h17H3
              · rw [← hr]; exact h18H3
              · intro j hj16 hj17 hj18 hj40
                have hS3S2 : sH3.locals j = sH2.locals j := hfrH3 j hj17 hj18
                have hS2S1 : sH2.locals j = sH1.locals j := by
                  simp [sH2, Locals.upd, hj17]
                have hS1G : sH1.locals j = sG.locals j := by
                  simp [sH1, Locals.upd, hj40]
                exact (hS3S2.trans hS2S1).trans hS1G
          obtain ⟨sR, hrowEx, h17R, h18R, h16R, hmR, hroR, hfrR⟩ := hrow
          have hiteX : ExS Gen.prog sF
              (.ite (.bin .ge (some ⟨32, false⟩) (.var 16) (.var 14))
                (.seq (.set 16 (.const (.int ⟨32, false⟩ 0)))
                  (.ite (.bin .ne (some ⟨32, true⟩) (.var 22) (.const (.int ⟨32, true⟩ 0)))
                    (.seq (.set 40 (.cond
                        (.bin .le (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 1)))
                        (.const (.int ⟨32, false⟩ 8))
                        (.cond
                          (.bin .eq (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 2)))
                          (.const (.int ⟨32, false⟩ 4))
                          (.const (.int ⟨32, false⟩ 2)))))
                      (.seq (.set 17 (.cast ⟨32, false⟩
                          (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                            (.cast ⟨32, false⟩ (.var 40)))))
                        Gen.ni_gif_decode_into_loop2))
                    (.set 17 (.cast ⟨32, false⟩
                      (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17))
                        (.const (.int ⟨32, false⟩ 1)))))))
                .skip) .normal sR :=
            ExS.ite hcondX (truthy_boolVal true) (ExS.seq hset16z hrowEx)
          have hstep : gifCursorStep h c =
              { x := 0, y := (gifRowAdvance h c.pass c.y).2, pass := (gifRowAdvance h c.pass c.y).1 } := by
            simp [gifCursorStep, hcont]
          refine ⟨sR, hiteX, ?_, ?_, ?_, hmR, ?_, ?_⟩
          · rw [hc'eq, hstep]; exact h16R
          · rw [hc'eq, hstep]; exact h17R
          · rw [hc'eq, hstep]; exact h18R
          · simpa [sG] using hroR
          · intro j hj16 hj17 hj18 hj40
            have hf := hfrR j hj16 hj17 hj18 hj40
            have hf2 : sR.locals j = sF.locals j := by
              have h1 : sR.locals j = sG.locals j := hf
              have h2 : sG.locals j = sF.locals j := by
                simpa [sG, Locals.upd, hj16] using (Locals.upd_ne sF.locals (.int ⟨32, false⟩ 0) (i := 16) (j := j) hj16)
              exact h1.trans h2
            exact hf2
      obtain ⟨sCur, hcurEx, h16Cur, h17Cur, h18Cur, hmCur, hroCur, hfrCur⟩ := hcur
      -- combine the loop body
      let sAfter : State := sCur
      have hbody : ExS Gen.prog s gifDecodeLoop3Body .normal sCur := by
        dsimp only [gifDecodeLoop3Body, Gen.ni_gif_decode_into_loop3]
        refine ExS.ite hcondTrue (truthy_boolVal true) ?_
        refine ExS.seq hset32 ?_
        refine ExS.seq hset38 ?_
        refine ExS.seq hiteOut ?_
        refine ExS.seq hiteY ?_
        refine ExS.seq hiteIdx ?_
        refine ExS.seq hset39 ?_
        refine ExS.seq hstore0 ?_
        refine ExS.seq hstore1 ?_
        refine ExS.seq hstore2 ?_
        refine ExS.seq hstore3 ?_
        refine ExS.seq hset9 ?_
        refine ExS.seq hset16 ?_
        exact hcurEx
      -- recursive call on the remaining stack
      have hmDF : sF.mem db = some d := by simpa [sF] using hmDD
      have hmOF : sF.mem outp = some newOutb := by simpa [sF] using hmOutD
      have hmTF : sF.mem stp = some stkblk := by simpa [sF] using hmTD
      have hmDCur : sCur.mem db = some d := by rw [hmCur]; exact hmDF
      have hmOCur : sCur.mem outp = some newOutb := by rw [hmCur]; exact hmOF
      have hmTCur : sCur.mem stp = some stkblk := by rw [hmCur]; exact hmTF
      have hroCur' : sCur.ro = false := hroCur.trans hroF
      have h0F : sF.locals 0 = some (.ptr db 0) := by simpa [sF, Locals.upd] using h0E
      have h4F : sF.locals 4 = some (.ptr outp 0) := by simpa [sF, Locals.upd] using h4E
      have h8F : sF.locals 8 = some (.ptr stp 0) := by simpa [sF, Locals.upd] using h8E
      have h11F : sF.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)) := by
        simpa [sF, Locals.upd] using h11E
      have h12F : sF.locals 12 = some (.int ⟨64, false⟩ h.colorOffset) := by
        simpa [sF, Locals.upd] using h12E
      have h13F : sF.locals 13 = some (.int ⟨64, false⟩ h.colorEntries) := by
        simpa [sF, Locals.upd] using h13E
      have h15F : sF.locals 15 = some (.int ⟨32, false⟩ h.height) := by
        simpa [sF, Locals.upd] using h15E
      have h20F : sF.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex) := by
        simpa [sF, Locals.upd] using h20E
      have h21F : sF.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent) := by
        simpa [sF, Locals.upd] using h21E
      have h22F : sF.locals 22 = some (.int ⟨32, true⟩ h.interlaced) := by
        simpa [sF, Locals.upd] using h22E
      have h9F : sF.locals 9 = some (.int ⟨64, false⟩ (em.length + 1)) := by
        simpa [sF, Locals.upd] using h9E
      have h0Cur : sCur.locals 0 = some (.ptr db 0) :=
        (hfrCur 0 (by decide) (by decide) (by decide) (by decide)).trans h0F
      have h4Cur : sCur.locals 4 = some (.ptr outp 0) :=
        (hfrCur 4 (by decide) (by decide) (by decide) (by decide)).trans h4F
      have h8Cur : sCur.locals 8 = some (.ptr stp 0) :=
        (hfrCur 8 (by decide) (by decide) (by decide) (by decide)).trans h8F
      have h9Cur : sCur.locals 9 = some (.int ⟨64, false⟩ (em ++ [idx.toNat]).length) := by
        have h := (hfrCur 9 (by decide) (by decide) (by decide) (by decide)).trans h9F
        simpa [List.length_append] using h
      have h11Cur : sCur.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)) :=
        (hfrCur 11 (by decide) (by decide) (by decide) (by decide)).trans h11F
      have h12Cur : sCur.locals 12 = some (.int ⟨64, false⟩ h.colorOffset) :=
        (hfrCur 12 (by decide) (by decide) (by decide) (by decide)).trans h12F
      have h13Cur : sCur.locals 13 = some (.int ⟨64, false⟩ h.colorEntries) :=
        (hfrCur 13 (by decide) (by decide) (by decide) (by decide)).trans h13F
      have h14Cur : sCur.locals 14 = some (.int ⟨32, false⟩ h.width) :=
        (hfrCur 14 (by decide) (by decide) (by decide) (by decide)).trans h14F
      have h15Cur : sCur.locals 15 = some (.int ⟨32, false⟩ h.height) :=
        (hfrCur 15 (by decide) (by decide) (by decide) (by decide)).trans h15F
      have h20Cur : sCur.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex) :=
        (hfrCur 20 (by decide) (by decide) (by decide) (by decide)).trans h20F
      have h21Cur : sCur.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent) :=
        (hfrCur 21 (by decide) (by decide) (by decide) (by decide)).trans h21F
      have h22Cur : sCur.locals 22 = some (.int ⟨32, true⟩ h.interlaced) :=
        (hfrCur 22 (by decide) (by decide) (by decide) (by decide)).trans h22F
      have h32Cur : sCur.locals 32 = some (.int ⟨64, false⟩ rest.length) :=
        (hfrCur 32 (by decide) (by decide) (by decide) (by decide)).trans h32F
      have h16Cur' : sCur.locals 16 = some (.int ⟨32, false⟩
          (gifCursorRunS h (em ++ [idx.toNat]).length ⟨0, 0, 0⟩).2.x) := by
        simpa [List.length_append] using h16Cur
      have h17Cur' : sCur.locals 17 = some (.int ⟨32, false⟩
          (gifCursorRunS h (em ++ [idx.toNat]).length ⟨0, 0, 0⟩).2.y) := by
        simpa [List.length_append] using h17Cur
      have h18Cur' : sCur.locals 18 = some (.int ⟨32, false⟩
          (gifCursorRunS h (em ++ [idx.toNat]).length ⟨0, 0, 0⟩).2.pass) := by
        simpa [List.length_append] using h18Cur
      have hres := ih (em ++ [idx.toNat]) newOutb stkblk sCur rfl
        (by simp [List.length_append]; omega)
        hmDCur hmOCur hmTCur hstackRest hroCur'
        h0Cur h4Cur h8Cur h9Cur h11Cur h12Cur h13Cur h14Cur h15Cur
        h16Cur' h17Cur' h18Cur' h20Cur h21Cur h22Cur h32Cur
      have hWrapErr : ∀ (e : Nat),
          (∃ s2, ExS Gen.prog sCur Gen.ni_gif_decode_into_loop3
            (.ret (some (.int ⟨32, true⟩ e))) s2) →
          ∃ s', ExS Gen.prog s Gen.ni_gif_decode_into_loop3
            (.ret (some (.int ⟨32, true⟩ e))) s' := by
        intro e hloop
        rcases hloop with ⟨s2, hloopRest⟩
        have hl : ExS Gen.prog sCur
            (.loop gifDecodeLoop3Body gifDecodeLoop3Step)
            (.ret (some (.int ⟨32, true⟩ e))) s2 := by
          rw [← gifDecodeLoop3_eq]
          exact hloopRest
        exact ⟨s2, by rw [gifDecodeLoop3_eq]; exact ExS.loop_next hbody (Or.inl rfl) ExS.skip hl⟩
      have hSuccess : em.length + (idx :: rest).length ≤ h.width * h.height →
          (∀ b ∈ idx :: rest, b.toNat < h.colorEntries) →
          ∃ s', ExS Gen.prog s Gen.ni_gif_decode_into_loop3 .normal s' ∧
            s'.locals 9 = some (.int ⟨64, false⟩ (em.length + (idx :: rest).length)) ∧
            s'.locals 16 = some (.int ⟨32, false⟩
              (gifCursorRunS h (em.length + (idx :: rest).length) ⟨0, 0, 0⟩).2.x) ∧
            s'.locals 17 = some (.int ⟨32, false⟩
              (gifCursorRunS h (em.length + (idx :: rest).length) ⟨0, 0, 0⟩).2.y) ∧
            s'.locals 18 = some (.int ⟨32, false⟩
              (gifCursorRunS h (em.length + (idx :: rest).length) ⟨0, 0, 0⟩).2.pass) ∧
            s'.locals 32 = some (.int ⟨64, false⟩ 0) ∧
            s'.mem outp = some (gifPixels d h (em ++ (idx :: rest).map (fun b => b.toNat))) ∧
            s'.mem db = some d ∧ s'.mem stp = some stkblk ∧
            s'.ro = s.ro ∧
            (∀ b, b ≠ outp → s'.mem b = s.mem b) ∧
            (∀ j, j ≠ 9 → j ≠ 16 → j ≠ 17 → j ≠ 18 → j ≠ 32 → j ≠ 38 → j ≠ 39 →
              j ≠ 40 → s'.locals j = s.locals j) := by
        intro hcap hfullok
        have hcapNext : (em ++ [idx.toNat]).length + rest.length ≤ h.width * h.height := by
          simp [List.length_append] at hcap ⊢
          omega
        have hrestok : ∀ b ∈ rest, b.toNat < h.colorEntries := by
          intro b hb
          exact hfullok b (by simp [hb])
        obtain ⟨s', hloopRest, h9f, h16f, h17f, h18f, h32f, hmOf, hmDf, hmTf, hrof, hmemf, hfrf⟩ :=
          hres.1 hcapNext hrestok
        have hloopRest' : ExS Gen.prog sCur
            (.loop gifDecodeLoop3Body gifDecodeLoop3Step) .normal s' := by
          rw [← gifDecodeLoop3_eq]
          exact hloopRest
        have hfinalLoop : ExS Gen.prog s Gen.ni_gif_decode_into_loop3 .normal s' := by
          rw [gifDecodeLoop3_eq]
          exact ExS.loop_next hbody (Or.inl rfl) ExS.skip hloopRest'
        have houtFinal :
            s'.mem outp = some (gifPixels d h (em ++ (idx :: rest).map (fun b => b.toNat))) := by
          have heq : (em ++ [idx.toNat]) ++ rest.map (fun b => b.toNat) =
              em ++ (idx :: rest).map (fun b => b.toNat) := by simp [List.append_assoc]
          rw [← heq]
          exact hmOf
        have hlenN : (em ++ [idx.toNat]).length + rest.length =
            em.length + (idx :: rest).length := by simp [List.length_append]; omega
        have h9Final :
            s'.locals 9 = some (.int ⟨64, false⟩ (em.length + (idx :: rest).length)) := by
          rw [hlenN] at h9f
          exact h9f
        have h16Final :
            s'.locals 16 = some (.int ⟨32, false⟩
              (gifCursorRunS h (em.length + (idx :: rest).length) ⟨0, 0, 0⟩).2.x) := by
          rw [hlenN] at h16f
          exact h16f
        have h17Final :
            s'.locals 17 = some (.int ⟨32, false⟩
              (gifCursorRunS h (em.length + (idx :: rest).length) ⟨0, 0, 0⟩).2.y) := by
          rw [hlenN] at h17f
          exact h17f
        have h18Final :
            s'.locals 18 = some (.int ⟨32, false⟩
              (gifCursorRunS h (em.length + (idx :: rest).length) ⟨0, 0, 0⟩).2.pass) := by
          rw [hlenN] at h18f
          exact h18f
        have hrof' : s'.ro = s.ro := hrof.trans (hroCur'.trans hro.symm)
        have hframeD : ∀ b, b ≠ outp → sD.mem b = s.mem b := by
          intro b hb
          rw [hmemD4]
          simp [sC, sB, sA, Mem.upd, hb]
        have hframeF : ∀ b, b ≠ outp → sF.mem b = s.mem b := by
          intro b hb
          simpa [sF, sE] using hframeD b hb
        have hframeCur : ∀ b, b ≠ outp → sCur.mem b = s.mem b := by
          intro b hb
          rw [hmCur]
          exact hframeF b hb
        have hframe' : ∀ b, b ≠ outp → s'.mem b = s.mem b := by
          intro b hb
          rw [hmemf b hb]
          exact hframeCur b hb
        refine ⟨s', hfinalLoop, h9Final, h16Final, h17Final, h18Final, h32f,
          houtFinal, hmDf, hmTf, hrof', hframe', ?_⟩
        intro j hj9 hj16 hj17 hj18 hj32 hj38 hj39 hj40
        have hf := hfrf j hj9 hj16 hj17 hj18 hj32 hj38 hj39 hj40
        have hcurFrame : sCur.locals j = sF.locals j :=
          hfrCur j hj16 hj17 hj18 hj40
        have hbodyFrame : sF.locals j = s.locals j := by
          have hset16ne : sF.locals j = sE.locals j := by
            simpa [sF, Locals.upd, hj16] using
              (Locals.upd_ne sE.locals (.int ⟨32, false⟩ (c.x + 1)) (i := 16) (j := j) hj16)
          have hset9ne : sE.locals j = sD.locals j := by
            simpa [sE, Locals.upd, hj9] using
              (Locals.upd_ne sD.locals (.int ⟨64, false⟩ (em.length + 1)) (i := 9) (j := j) hj9)
          have hloc : sD.locals j = sC.locals j := by
            rw [hlocD4]
          have hset39ne : sC.locals j = sB.locals j := by
            simpa [sC, Locals.upd, hj39] using
              (Locals.upd_ne sB.locals (.int ⟨64, false⟩ o) (i := 39) (j := j) hj39)
          have hset38ne : sB.locals j = sA.locals j := by
            simpa [sB, Locals.upd, hj38] using
              (Locals.upd_ne sA.locals (.int ⟨8, false⟩ idx.toNat) (i := 38) (j := j) hj38)
          have hset32ne : sA.locals j = s.locals j := by
            simpa [sA, Locals.upd, hj32] using
              (Locals.upd_ne s.locals (.int ⟨64, false⟩ rest.length) (i := 32) (j := j) hj32)
          exact hset16ne.trans (hset9ne.trans (hloc.trans (hset39ne.trans (hset38ne.trans hset32ne))))
        exact hf.trans (hcurFrame.trans hbodyFrame)
      have hErr14 : (∃ b ∈ (idx :: rest).take (h.width * h.height - em.length),
            h.colorEntries ≤ b.toNat) →
          ∃ s', ExS Gen.prog s Gen.ni_gif_decode_into_loop3
            (.ret (some (.int ⟨32, true⟩ 14))) s' := by
        intro hbad
        obtain ⟨kk, hkk⟩ : ∃ kk, h.width * h.height - em.length = kk + 1 :=
          ⟨h.width * h.height - em.length - 1, by omega⟩
        rcases hbad with ⟨b, hb, hbge⟩
        rw [hkk, List.take_succ_cons] at hb
        have hbne : b ≠ idx := by
          intro hbi
          rw [hbi] at hbge
          omega
        have hbrest : b ∈ rest.take kk := by
          rcases (List.mem_cons.mp hb) with heq | hrest
          · exact absurd heq hbne
          · exact hrest
        have hkt : h.width * h.height - (em ++ [idx.toNat]).length = kk := by
          simp [List.length_append]
          omega
        exact hWrapErr 14 (hres.2.1 ⟨b, by rw [hkt]; exact hbrest, hbge⟩)
      have hErr17 : (h.width * h.height - em.length < (idx :: rest).length ∧
            (∀ b ∈ (idx :: rest).take (h.width * h.height - em.length),
              b.toNat < h.colorEntries)) →
          ∃ s', ExS Gen.prog s Gen.ni_gif_decode_into_loop3
            (.ret (some (.int ⟨32, true⟩ 17))) s' := by
        rintro ⟨hlen, hvalid⟩
        obtain ⟨kk, hkk⟩ : ∃ kk, h.width * h.height - em.length = kk + 1 :=
          ⟨h.width * h.height - em.length - 1, by omega⟩
        have hrestlen : h.width * h.height - (em ++ [idx.toNat]).length < rest.length := by
          have hlen' : h.width * h.height - em.length < rest.length + 1 := by
            simpa using hlen
          have hkt : h.width * h.height - (em ++ [idx.toNat]).length =
              h.width * h.height - em.length - 1 := by
            simp [List.length_append]
            omega
          omega
        have hrestvalid : ∀ b ∈ rest.take (h.width * h.height - (em ++ [idx.toNat]).length),
            b.toNat < h.colorEntries := by
          intro b hb
          apply hvalid b
          rw [hkk, List.take_succ_cons]
          exact List.mem_cons.mpr (Or.inr (by
            have hkt : h.width * h.height - (em ++ [idx.toNat]).length = kk := by
              simp [List.length_append]
              omega
            rwa [hkt] at hb))
        exact hWrapErr 17 (hres.2.2 ⟨hrestlen, hrestvalid⟩)
      exact ⟨hSuccess, hErr14, hErr17⟩

end NANO.C.Proofs
