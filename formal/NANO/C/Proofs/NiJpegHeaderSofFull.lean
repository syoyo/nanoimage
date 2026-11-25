/-
  Full refinement of the generated SOF0 segment helper `ni_jpeg_header_sof`
  (fid 50) against the SOF0 branch of `jpegSeg` / `jpegHeaderSt`.

  This file is additive: `NiJpegHeaderSof.lean` (the gate lemmas) stays
  untouched.  It proves the prologue stores, the component loop, the final
  stores, and composes them into `ni_jpeg_header_sof_full_exs`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderSof

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

abbrev sfU8 : IntTy := ⟨8, false⟩
abbrev sfU16 : IntTy := ⟨16, false⟩
abbrev sfU32 : IntTy := ⟨32, false⟩
abbrev sfU64 : IntTy := ⟨64, false⟩
abbrev sfI32 : IntTy := ⟨32, true⟩

/-! ### Small evaluation helpers -/

theorem sf_cast_u8_i32 {n : Nat} (hn : n < 256) :
    evalCast sfI32 (.int sfU8 n) = .ok (.int sfI32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

theorem sf_cast_u8_u32 {n : Nat} (hn : n < 256) :
    evalCast sfU32 (.int sfU8 n) = .ok (.int sfU32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

theorem sf_cast_u16_u32 {n : Nat} (hn : n < 65536) :
    evalCast sfU32 (.int sfU16 n) = .ok (.int sfU32 n) := u16_u32_cast n hn

theorem sf_cast_u32_u8 {n : Nat} (hn : n < 256) :
    evalCast sfU8 (.int sfU32 n) = .ok (.int sfU8 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hn]

theorem sf_cast_one_u8 :
    evalCast sfU8 (.int sfU32 1) = .ok (.int sfU8 1) := by
  rw [evalCast]
  simp [IntTy.modulus, Nat.mod_eq_of_lt (by omega : 1 < 256)]

theorem sf_bin_u32_add (n k : Nat) (h : n + k < 4294967296) :
    evalBin .add (some sfU32) (.int sfU32 n) (.int sfU32 k) = .ok (.int sfU32 (n + k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, h]

theorem sf_bin_u32_mul (n k : Nat) (h : n * k < 4294967296) :
    evalBin .mul (some sfU32) (.int sfU32 n) (.int sfU32 k) = .ok (.int sfU32 (n * k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, h]

theorem sf_bin_u32_gt (n k : Nat) :
    evalBin .gt (some sfU32) (.int sfU32 n) (.int sfU32 k) = .ok (boolVal (decide (n > k))) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, boolVal]

theorem sf_and15 (x : Nat) : x &&& 15 = x % 16 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 4
  simpa using this

theorem sf_band_u32_15 (x : Nat) (hx : x < 256) :
    evalBin .band (some sfU32) (.int sfU32 x) (.int sfU32 15) = .ok (.int sfU32 (x % 16)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, sf_and15,
    Nat.mod_eq_of_lt (by omega : x < 4294967296)]

theorem sf_shr_i32_4 (x : Nat) (hx : x < 256) :
    evalBin .shr (some sfI32) (.int sfI32 x) (.int sfU32 4) = .ok (.int sfI32 (x / 16)) := by
  change evalBin .shr (some sfI32) (.int sfI32 x) (.int sfI32 4) = .ok (.int sfI32 (x / 16))
  exact bin_shr_i32 (by omega : x < 2147483648) (by omega : 4 < 32)

theorem sf_i32_add_one_u8 (i : Nat) (hi : i + 1 < 256) :
    evalBin .add (some sfI32) (.int sfI32 i) (.int sfI32 1) = .ok (.int sfI32 (i + 1)) := by
  rw [bin_i32_add]
  simp only [toInt_i32_small (by omega : i < 2147483648),
    toInt_i32_small (by omega : 1 < 2147483648), Int.natCast_one]
  change arith IntTy.i32 ((i : Int) + 1) = .ok (.int IntTy.i32 (i + 1))
  rw [arith_i32_small (by omega : 0 ≤ ((i : Int) + 1)) (by omega : (i : Int) + 1 < 2147483648)]
  have hc : ((i : Int) + 1) = ((i + 1 : Nat) : Int) := by omega
  rw [hc, wrap_i32_ofNat (by omega : i + 1 < 2147483648)]

theorem sf_field (s : State) (ip off : Nat) (blk : List UInt8)
    (hl1 : s.locals 1 = some (.ptr ip 0)) (hinfo : s.mem ip = some blk)
    (h : off ≤ blk.length) : EvE Gen.prog s (.field (.var 1) off) (.ptr ip off) := by
  exact EvE.field (EvE.var hl1) (by
    simp [ptrAddN, hinfo, ite_eq_left_iff]
    omega)

theorem sf_index_bytes (s : State) (bd off k : Nat) (d : List UInt8)
    (hl0 : s.locals 0 = some (.ptr bd 0)) (hl2 : s.locals 2 = some (.int sfU64 off))
    (hm : s.mem bd = some d) (hk : off + k ≤ d.length) (hk32 : k < 4294967296)
    (hk64 : off + k < 18446744073709551616) :
    EvE Gen.prog s (.index (.var 0) (.bin .add (some sfU64) (.var 2)
      (.cast sfU64 (.const (.int sfU32 k)))) 1) (.ptr bd (off + k)) := by
  have hc : EvE Gen.prog s (.cast sfU64 (.const (.int sfU32 k))) (.int sfU64 k) :=
    EvE.cast (EvE.const _) (u32_u64_cast k hk32)
  have ha : EvE Gen.prog s (.bin .add (some sfU64) (.var 2)
      (.cast sfU64 (.const (.int sfU32 k)))) (.int sfU64 (off + k)) :=
    EvE.bin (EvE.var hl2) hc (by rw [bin_u64_add off k]; omega)
  refine EvE.index (EvE.var hl0) ha ?_
  simp [ptrAddN, hm, ite_eq_left_iff]
  omega

/-! ### Info-block patches -/

/-- A one-byte splice, as used by `jbrPatch`/`jhStoreU8`. -/
def sfSet (blk : List UInt8) (off v : Nat) : List UInt8 :=
  jbrPatch blk off (encodeLE 1 v)

theorem sfSet_length (blk : List UInt8) (off v : Nat) (h : off + 1 ≤ blk.length) :
    (sfSet blk off v).length = blk.length := by
  rw [sfSet, jbrPatch]
  simp [encodeLE_length, List.length_take, List.length_drop, Nat.min_eq_left (by omega : off ≤ blk.length)]
  omega

theorem sfSet_at (blk : List UInt8) (off v : Nat) (h : off ≤ blk.length) (hv : v < 256) :
    ((sfSet blk off v).drop off).take 1 = [v.toUInt8] := by
  simp [sfSet, jbrPatch, encodeLE, Nat.mod_eq_of_lt hv, Nat.min_eq_left h]

theorem sfSet_before (buf : List UInt8) (off k n v : Nat)
    (hoff : off ≤ buf.length) (h : k + n ≤ off) :
    ((sfSet buf off v).drop k).take n = (buf.drop k).take n := by
  rw [sfSet, jbrPatch]
  have htake : (buf.take off).length = off := by simp [Nat.min_eq_left hoff]
  rw [List.drop_append]
  rw [List.drop_append]
  rw [List.drop_take]
  have hlen1 : n ≤ (List.take (off - k) (List.drop k buf)).length := by
    simp only [List.length_take, List.length_drop]
    omega
  have hlen2 : n ≤ (List.take (off - k) (List.drop k buf) ++
      List.drop (k - (buf.take off).length) (encodeLE 1 v)).length := by
    simp only [List.length_append]
    omega
  rw [List.take_append_of_le_length hlen2]
  rw [List.take_append_of_le_length hlen1]
  rw [List.take_take]
  have hm : min n (off - k) = n := by omega
  rw [hm]

theorem sfSet_after (buf : List UInt8) (off k n v : Nat)
    (hoff : off + 1 ≤ buf.length) (h : off + 1 ≤ k) :
    ((sfSet buf off v).drop k).take n = (buf.drop k).take n := by
  rw [sfSet, jbrPatch]
  have htake : (buf.take off).length = off := by simp [Nat.min_eq_left (by omega : off ≤ buf.length)]
  rw [List.drop_append]
  rw [List.drop_append]
  rw [htake]
  rw [show (buf.take off).drop k = [] by
    apply List.drop_eq_nil_of_le
    rw [List.length_take]
    omega]
  rw [show (encodeLE 1 v).drop (k - off) = [] by
    have : k - off ≥ 1 := by omega
    simp [this]]
  simp only [List.nil_append]
  rw [show (List.take off buf ++ encodeLE 1 v).length = off + 1 by simp [encodeLE_length, htake]]
  rw [List.drop_drop]
  rw [encodeLE_length]
  rw [show off + 1 + (k - (off + 1)) = k by omega]

/-! ### Generic patch helpers -/

theorem sfPatch_length (buf : List UInt8) (off : Nat) (bs : List UInt8)
    (h : off + bs.length ≤ buf.length) :
    (jbrPatch buf off bs).length = buf.length := by
  rw [jbrPatch]
  simp [List.length_take, List.length_drop, Nat.min_eq_left (by omega : off ≤ buf.length)]
  omega

theorem sfPatch_before (buf : List UInt8) (off : Nat) (bs : List UInt8) (k n : Nat)
    (hoff : off ≤ buf.length) (h : k + n ≤ off) :
    ((jbrPatch buf off bs).drop k).take n = (buf.drop k).take n := by
  rw [jbrPatch]
  have htake : (buf.take off).length = off := by simp [Nat.min_eq_left hoff]
  rw [List.drop_append]
  rw [List.drop_append]
  rw [List.drop_take]
  have hlen1 : n ≤ (List.take (off - k) (List.drop k buf)).length := by
    simp only [List.length_take, List.length_drop]
    omega
  have hlen2 : n ≤ (List.take (off - k) (List.drop k buf) ++
      List.drop (k - (buf.take off).length) bs).length := by
    simp only [List.length_append]
    omega
  rw [List.take_append_of_le_length hlen2]
  rw [List.take_append_of_le_length hlen1]
  rw [List.take_take]
  have hm : min n (off - k) = n := by omega
  rw [hm]

theorem sfPatch_after (buf : List UInt8) (off : Nat) (bs : List UInt8) (k n : Nat)
    (hoff : off + bs.length ≤ buf.length) (h : off + bs.length ≤ k) :
    ((jbrPatch buf off bs).drop k).take n = (buf.drop k).take n := by
  rw [jbrPatch]
  have htake : (buf.take off).length = off := by simp [Nat.min_eq_left (by omega : off ≤ buf.length)]
  rw [List.drop_append]
  rw [List.drop_append]
  rw [htake]
  rw [show (buf.take off).drop k = [] by
    apply List.drop_eq_nil_of_le
    rw [List.length_take]
    omega]
  rw [show bs.drop (k - off) = [] by
    apply List.drop_eq_nil_of_le
    omega]
  simp only [List.nil_append]
  rw [show (buf.take off ++ bs).length = off + bs.length by simp [htake]]
  rw [List.drop_drop]
  rw [show off + bs.length + (k - (off + bs.length)) = k by omega]

theorem sf_mem_upd_upd (m : Mem) (b : Nat) (a c : List UInt8) :
    (m.upd b a).upd b c = m.upd b c := by
  funext b'
  by_cases hb : b' = b <;> simp [Mem.upd, hb]

theorem sf_mem_upd_self (m : Mem) (b : Nat) (blk : List UInt8) (h : m b = some blk) :
    m.upd b blk = m := by
  funext b'
  by_cases hb : b' = b
  · subst b'
    simp [Mem.upd, h]
  · simp [Mem.upd, hb]

theorem sf_cast_i32_u8 {n : Nat} (hn : n < 256) :
    evalCast sfU8 (.int sfI32 n) = .ok (.int sfU8 n) := by
  have hmod : ((n : Int) % 256) = (n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt,
    toInt_i32_small (by omega : n < 2147483648),
    show ¬ 2147483648 ≤ n from by omega, hmod]

/-! ### Statement aliases for the generated loop -/

def sfCond : Expr := .bin .lt (some sfI32) (.cast sfI32 (.var 4))
  (.cast sfI32 (.load (.int sfU8) (.field (.var 1) 22)))

def sfAddrExpr (k : Nat) : Expr :=
  .index (.var 0) (.bin .add (some sfU64)
    (.bin .add (some sfU64) (.var 2) (.cast sfU64 (Expr.const (.int sfU32 k))))
    (.cast sfU64 (.bin .mul (some sfU32) (.cast sfU32 (.var 4))
      (Expr.const (.int sfU32 3))))) 1

theorem sf_addrE (s : State) (bd dstart i k : Nat) (d : List UInt8)
    (hl0 : s.locals 0 = some (.ptr bd 0)) (hl2 : s.locals 2 = some (.int sfU64 dstart))
    (hl4 : s.locals 4 = some (.int sfU8 i)) (hm : s.mem bd = some d)
    (hi8 : i < 256) (hk32 : k < 4294967296)
    (hk : dstart + k + i * 3 ≤ d.length)
    (hk64 : dstart + k + i * 3 < 18446744073709551616) :
    EvE Gen.prog s (sfAddrExpr k) (.ptr bd (dstart + k + i * 3)) := by
  have hcK : EvE Gen.prog s (.cast sfU64 (Expr.const (.int sfU32 k))) (.int sfU64 k) :=
    EvE.cast (EvE.const _) (u32_u64_cast k hk32)
  have ha1 : EvE Gen.prog s (.bin .add (some sfU64) (.var 2)
      (.cast sfU64 (Expr.const (.int sfU32 k)))) (.int sfU64 (dstart + k)) :=
    EvE.bin (EvE.var hl2) hcK (by rw [bin_u64_add dstart k]; omega)
  have hc4 : EvE Gen.prog s (.cast sfU32 (.var 4)) (.int sfU32 i) :=
    EvE.cast (EvE.var hl4) (sf_cast_u8_u32 hi8)
  have hmul : EvE Gen.prog s (.bin .mul (some sfU32) (.cast sfU32 (.var 4))
      (Expr.const (.int sfU32 3))) (.int sfU32 (i * 3)) :=
    EvE.bin hc4 (EvE.const _) (sf_bin_u32_mul i 3 (by omega))
  have hcM : EvE Gen.prog s (.cast sfU64 (.bin .mul (some sfU32) (.cast sfU32 (.var 4))
      (Expr.const (.int sfU32 3)))) (.int sfU64 (i * 3)) :=
    EvE.cast hmul (u32_u64_cast (i * 3) (by omega))
  have ha2 : EvE Gen.prog s (.bin .add (some sfU64)
      (.bin .add (some sfU64) (.var 2) (.cast sfU64 (Expr.const (.int sfU32 k))))
      (.cast sfU64 (.bin .mul (some sfU32) (.cast sfU32 (.var 4))
        (Expr.const (.int sfU32 3))))) (.int sfU64 (dstart + k + i * 3)) :=
    EvE.bin ha1 hcM (by rw [bin_u64_add (dstart + k) (i * 3)]; omega)
  refine EvE.index (EvE.var hl0) ha2 ?_
  simp [ptrAddN, hm, ite_eq_left_iff]
  omega


def sfCompPatch (blk : List UInt8) (i id h v q : Nat) : List UInt8 :=
  sfSet (sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v) (32 + i) q

def sfCompsFrom (blk : List UInt8) (c : Nat) (id h v q : Nat → Nat) : List UInt8 :=
  (List.range c).foldl (fun b i => sfCompPatch b i (id i) (h i) (v i) (q i)) blk

theorem sfCompsFrom_succ (blk : List UInt8) (c : Nat) (id h v q : Nat → Nat) :
    sfCompsFrom blk (c + 1) id h v q =
      sfCompPatch (sfCompsFrom blk c id h v q) c (id c) (h c) (v c) (q c) := by
  simp [sfCompsFrom, List.range_succ, List.foldl_append]

theorem sfCompPatch_length (blk : List UInt8) (i id h v q : Nat)
    (hlen : blk.length = 3328) (hi : i < 3) :
    (sfCompPatch blk i id h v q).length = 3328 := by
  dsimp [sfCompPatch]
  have h1 : (sfSet blk (23 + i) id).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen]; omega)]
    exact hlen
  have h2 : (sfSet (sfSet blk (23 + i) id) (26 + i) h).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [h1]; omega)]
    exact h1
  have h3 : (sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [h2]; omega)]
    exact h2
  rw [sfSet_length _ _ _ (by rw [h3]; omega)]
  exact h3

theorem sfCompsFrom_length (blk : List UInt8) (c : Nat) (id h v q : Nat → Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 3) :
    (sfCompsFrom blk c id h v q).length = 3328 := by
  induction c with
  | zero => simpa [sfCompsFrom] using hlen
  | succ c ih =>
      rw [sfCompsFrom_succ]
      exact sfCompPatch_length _ c _ _ _ _ (ih (by omega)) (by omega)

/-! The component-loop body, spelled out as a statement alias. -/

def sfLoopBody : Stmt :=
  .seq (.store (.int sfU8) (.index (.field (.var 1) 23) (.var 4) 1)
      (.load (.int sfU8) (sfAddrExpr 6)))
  (.seq (.store (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)
      (.cast sfU8 (.bin .shr (some sfI32) (.cast sfI32 (.load (.int sfU8) (sfAddrExpr 7)))
        (Expr.const (.int sfU32 4)))))
  (.seq (.store (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)
      (.cast sfU8 (.bin .band (some sfU32) (.cast sfU32 (.load (.int sfU8) (sfAddrExpr 7)))
        (Expr.const (.int sfU32 15)))))
  (.seq (.store (.int sfU8) (.index (.field (.var 1) 32) (.var 4) 1)
      (.load (.int sfU8) (sfAddrExpr 8)))
  (.seq (.ite (.lor (.lor (.lor (.lor
      (.bin .gt (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 32) (.var 4) 1)))
        (Expr.const (.int sfU32 3)))
      (.bin .eq (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)))
        (Expr.const (.int sfU32 0))))
      (.bin .eq (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)))
        (Expr.const (.int sfU32 0))))
      (.bin .gt (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)))
        (Expr.const (.int sfU32 2))))
      (.bin .gt (some sfU32) (.cast sfU32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)))
        (Expr.const (.int sfU32 2))))
      (.ret (some (Expr.const (.int sfI32 24)))) .skip)
  (.seq (.ite (.bin .gt (some sfI32) (.cast sfI32 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1)))
      (.cast sfI32 (.var 5))) (.set 5 (.load (.int sfU8) (.index (.field (.var 1) 26) (.var 4) 1))) .skip)
    (.ite (.bin .gt (some sfI32) (.cast sfI32 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1)))
      (.cast sfI32 (.var 6))) (.set 6 (.load (.int sfU8) (.index (.field (.var 1) 29) (.var 4) 1))) .skip))))))

def sfLoopStep : Stmt :=
  .set 4 (.cast sfU8 (.bin .add (some sfI32) (.cast sfI32 (.var 4))
    (Expr.const (.int sfI32 1))))

theorem sf_loop_eq :
    Gen.ni_jpeg_header_sof_loop0 = .loop (.ite sfCond sfLoopBody .brk) sfLoopStep := by
  rfl

end NANO.C.Proofs
