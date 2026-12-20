/-
  Shared low-level helpers for the PNG raw-decode refinement (M5).
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiPngUnfilter
import NANO.C.Proofs.NiPngHeaderInv
import NANO.C.Proofs.NiPngInfoBlock
import NANO.C.Proofs.NiPngHeaderArith
import NANO.C.Proofs.NiJpegHeaderSpec

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 10000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Byte-list / patch helpers -/

/-- Shifting the starting counter of `patchAux` to `base+i`. -/
theorem pdr_patchAux_shift (d : List UInt8) (base i : Nat) (acc : List UInt8) :
    patchAux d base i acc = patchAux d (base + i) 0 acc := by
  induction acc generalizing d base i with
  | nil => rfl
  | cons a as ih =>
    change patchAux (d.set (base + i) a) base (i + 1) as =
      patchAux (d.set (base + i) a) (base + i) 1 as
    rw [ih (d.set (base + i) a) base (i + 1)]
    rw [ih (d.set (base + i) a) (base + i) 1]
    have hpos : base + (i + 1) = (base + i) + 1 := by omega
    rw [hpos]

/-- One step of `patch` equals `patch` on the tail with a bumped base. -/
theorem pdr_patch_cons (d : List UInt8) (base : Nat) (a : UInt8) (as : List UInt8) :
    patch d base (a :: as) = patch (d.set base a) (base + 1) as := by
  unfold patch
  change patchAux (d.set base a) base 1 as = patchAux (d.set base a) (base + 1) 0 as
  rw [pdr_patchAux_shift (d.set base a) base 1 as]

/-- One-byte splice equals `List.set` on in-range positions. -/
theorem pdr_jbrPatch_one (buf : List UInt8) (off v : Nat) (h : off < buf.length) (hv : v < 256) :
    jbrPatch buf off (encodeLE 1 v) = buf.set off v.toUInt8 := by
  unfold jbrPatch
  have henc : encodeLE 1 v = [v.toUInt8] := by
    simp [encodeLE, Nat.mod_eq_of_lt hv]
  rw [henc]
  simp only [List.length_singleton]
  have hset := set_eq_take_cons_drop buf off v.toUInt8 h
  rw [hset]
  simp [List.append_assoc]

/-- `pngSetBytes` on an in-range span equals `patch`. -/
theorem pdr_pngSetBytes_eq_patch (buf : List UInt8) (off : Nat) (bs : List UInt8)
    (h : off + bs.length ≤ buf.length) :
    pngSetBytes buf off bs = patch buf off bs := by
  induction bs generalizing buf off with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons] at h
    have hsetlen : (buf.set off a).length = buf.length := List.length_set ..
    have h' : (off + 1) + as.length ≤ (buf.set off a).length := by
      rw [hsetlen]; omega
    rw [pngSetBytes, ih (buf.set off a) (off + 1) h']
    rw [pdr_patch_cons]

theorem pdr_pngSetBytes_length (buf : List UInt8) (off : Nat) (bs : List UInt8) :
    (pngSetBytes buf off bs).length = buf.length := by
  induction bs generalizing buf off with
  | nil => rfl
  | cons a as ih =>
    simp only [pngSetBytes]
    rw [ih, List.length_set]

theorem pdr_pngSetBytes_append (buf : List UInt8) (off : Nat) (bs1 bs2 : List UInt8) :
    pngSetBytes buf off (bs1 ++ bs2) =
      pngSetBytes (pngSetBytes buf off bs1) (off + bs1.length) bs2 := by
  induction bs1 generalizing buf off with
  | nil => simp [pngSetBytes]
  | cons a as ih =>
    simp only [List.cons_append, pngSetBytes, List.length_cons]
    rw [ih (buf.set off a) (off + 1)]
    congr 1
    omega


/-! ### Basic arithmetic/cast evaluation helpers -/

theorem pdr_bin_u32_lt (a b : Nat) :
    evalBin .lt (some u32) (.int u32 a) (.int u32 b) = .ok (boolVal (decide (a < b))) := rfl

theorem pdr_bin_u32_ge (a b : Nat) :
    evalBin .ge (some u32) (.int u32 a) (.int u32 b) = .ok (boolVal (decide (a ≥ b))) := rfl

theorem pdr_bin_u32_eq (a b : Nat) :
    evalBin .eq (some u32) (.int u32 a) (.int u32 b) = .ok (boolVal (decide (a = b))) := rfl

theorem pdr_bin_u32_ne (a b : Nat) :
    evalBin .ne (some u32) (.int u32 a) (.int u32 b) = .ok (boolVal (decide (a ≠ b))) := rfl

theorem pdr_bin_u32_add (a b : Nat) :
    evalBin .add (some u32) (.int u32 a) (.int u32 b) =
      .ok (.int u32 ((a + b) % 4294967296)) := rfl

theorem pdr_bin_u32_mul (a b : Nat) :
    evalBin .mul (some u32) (.int u32 a) (.int u32 b) =
      .ok (.int u32 ((a * b) % 4294967296)) := rfl

theorem pdr_bin_u32_sub (a b : Nat) :
    evalBin .sub (some u32) (.int u32 a) (.int u32 b) =
      .ok (.int u32 (if b ≤ a then a - b else a + 4294967296 - b)) := rfl

theorem pdr_bin_u32_div (a b : Nat) :
    evalBin .div (some u32) (.int u32 a) (.int u32 b) =
      (if b = 0 then .ub else .ok (.int u32 (a / b))) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq]

theorem pdr_bin_u32_shr (a k : Nat) (hk : k < 32) :
    evalBin .shr (some u32) (.int u32 a) (.int u32 k) =
      .ok (.int u32 (a / 2 ^ k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.modulus, IntTy.toInt,
    IntTy.signed, C.guard, hk]

theorem pdr_bin_u64_add (a b : Nat) :
    evalBin .add (some u64) (.int u64 a) (.int u64 b) =
      .ok (.int u64 ((a + b) % 18446744073709551616)) := rfl

theorem pdr_bin_u64_mul (a b : Nat) :
    evalBin .mul (some u64) (.int u64 a) (.int u64 b) =
      .ok (.int u64 ((a * b) % 18446744073709551616)) := rfl

theorem pdr_bin_u64_lt (a b : Nat) :
    evalBin .lt (some u64) (.int u64 a) (.int u64 b) = .ok (boolVal (decide (a < b))) := rfl

theorem pdr_bin_u64_ge (a b : Nat) :
    evalBin .ge (some u64) (.int u64 a) (.int u64 b) = .ok (boolVal (decide (a ≥ b))) := rfl

theorem pdr_bin_u64_eq (a b : Nat) :
    evalBin .eq (some u64) (.int u64 a) (.int u64 b) = .ok (boolVal (decide (a = b))) := rfl

theorem pdr_bin_u64_ne (a b : Nat) :
    evalBin .ne (some u64) (.int u64 a) (.int u64 b) = .ok (boolVal (decide (a ≠ b))) := rfl

theorem pdr_bin_u64_sub (a b : Nat) (hb : b ≤ a) :
    evalBin .sub (some u64) (.int u64 a) (.int u64 b) = .ok (.int u64 (a - b)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, hb]

theorem pdr_bin_u64_shr (a k : Nat) (hk : k < 64) :
    evalBin .shr (some u64) (.int u64 a) (.int u32 k) =
      .ok (.int u64 (a / 2 ^ k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.modulus, IntTy.toInt,
    IntTy.signed, C.guard, hk]

theorem pdr_cast_u8_u32 (n : Nat) (hn : n < 256) :
    evalCast u32 (.int u8 n) = .ok (.int u32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (show n < 4294967296 by omega)]

theorem pdr_cast_u8_u64 (n : Nat) (hn : n < 256) :
    evalCast u64 (.int u8 n) = .ok (.int u64 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega)]

theorem pdr_cast_u32_u8 (n : Nat) :
    evalCast u8 (.int u32 n) = .ok (.int u8 (n % 256)) := by
  simp [evalCast, IntTy.modulus]

theorem pdr_cast_u32_self (n : Nat) (hn : n < 4294967296) :
    evalCast u32 (.int u32 n) = .ok (.int u32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hn]

theorem pdr_cast_u64_self (n : Nat) (hn : n < 18446744073709551616) :
    evalCast u64 (.int u64 n) = .ok (.int u64 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hn]

theorem pdr_cast_i32_u8 (n : Nat) (hn : n < 256) :
    evalCast u8 (.int i32 n) = .ok (.int u8 n) := by
  simp [evalCast, IntTy.modulus, IntTy.toInt, IntTy.signed, show ¬ (2147483648 ≤ n) by omega,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show n < 4294967296 by omega)]

theorem pdr_cast_u8_i32 (n : Nat) (hn : n < 256) :
    evalCast i32 (.int u8 n) = .ok (.int i32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (show n < 4294967296 by omega)]

theorem pdr_cast_u32_i32 (n : Nat) (hn : n < 256) :
    evalCast i32 (.int u32 n) = .ok (.int i32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (show n < 4294967296 by omega)]

theorem pdr_bin_i32_eq (a b : Nat) (ha : a < 256) (hb : b < 256) :
    evalBin .eq (some i32) (.int i32 a) (.int i32 b) = .ok (boolVal (decide (a = b))) := by
  have ha' : IntTy.toInt i32 a = (a : Int) := toInt_i32_small (show a < 2147483648 by omega)
  have hb' : IntTy.toInt i32 b = (b : Int) := toInt_i32_small (show b < 2147483648 by omega)
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, ha', hb']

theorem pdr_bin_i32_ne (a b : Nat) (ha : a < 256) (hb : b < 256) :
    evalBin .ne (some i32) (.int i32 a) (.int i32 b) = .ok (boolVal (decide (a ≠ b))) := by
  have ha' : IntTy.toInt i32 a = (a : Int) := toInt_i32_small (show a < 2147483648 by omega)
  have hb' : IntTy.toInt i32 b = (b : Int) := toInt_i32_small (show b < 2147483648 by omega)
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, ha', hb']

/-! ### Pointer / load helpers -/

theorem pdr_ev_index_u64 {s : State} {base idx : Expr} {b o i elem : Nat} {blk : List UInt8}
    (hm : s.mem b = some blk)
    (hb : EvE Gen.prog s base (.ptr b o))
    (hi : EvE Gen.prog s idx (.int u64 i))
    (hbound : o + i * elem ≤ blk.length) :
    EvE Gen.prog s (.index base idx elem) (.ptr b (o + i * elem)) := by
  refine EvE.index hb hi ?_
  simp [IntTy.u64, ptrAddN, hm, hbound]

theorem pdr_ev_index_u32_cast_u64 {s : State} {base idx : Expr} {b o i elem : Nat} {blk : List UInt8}
    (hm : s.mem b = some blk)
    (hb : EvE Gen.prog s base (.ptr b o))
    (hi : EvE Gen.prog s idx (.int u32 i))
    (hi64 : i < 4294967296)
    (hbound : o + i * elem ≤ blk.length) :
    EvE Gen.prog s (.index base (.cast u64 idx) elem) (.ptr b (o + i * elem)) := by
  have hcast : EvE Gen.prog s (.cast u64 idx) (.int u64 i) :=
    EvE.cast hi (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega)])
  exact pdr_ev_index_u64 (elem := elem) hm hb hcast hbound

theorem pdr_ev_field {s : State} {base : Expr} {b o off : Nat} {blk : List UInt8}
    (hm : s.mem b = some blk)
    (hb : EvE Gen.prog s base (.ptr b o))
    (hbound : o + off ≤ blk.length) :
    EvE Gen.prog s (.field base off) (.ptr b (o + off)) := by
  refine EvE.field hb ?_
  simp [ptrAddN, hm, hbound]

theorem pdr_ev_load_u8_at {s : State} {addr : Expr} {b o : Nat} {d : List UInt8}
    (hm : s.mem b = some d)
    (ha : EvE Gen.prog s addr (.ptr b o))
    (ho : o < d.length) :
    EvE Gen.prog s (.load (.int u8) addr) (.int u8 (byteAt d o)) := by
  refine EvE.load ha ?_
  simp [load, readBytes, hm, Ty.size, IntTy.bytes, show o + 1 ≤ d.length by omega,
    decodeLE_take_one_drop d o ho]

theorem pdr_ev_load_u32_at {s : State} {addr : Expr} {b o v : Nat} {d : List UInt8}
    (hm : s.mem b = some d)
    (ha : EvE Gen.prog s addr (.ptr b o))
    (hs : (d.drop o).take 4 = encodeLE 4 v)
    (ho : o + 4 ≤ d.length) (hv : v < 4294967296) :
    EvE Gen.prog s (.load (.int u32) addr) (.int u32 v) := by
  refine EvE.load ha ?_
  exact jhLoadU32 hm hs ho hv

theorem pdr_ev_load_u64_at {s : State} {addr : Expr} {b o v : Nat} {d : List UInt8}
    (hm : s.mem b = some d)
    (ha : EvE Gen.prog s addr (.ptr b o))
    (hs : (d.drop o).take 8 = encodeLE 8 v)
    (ho : o + 8 ≤ d.length) (hv : v < 18446744073709551616) :
    EvE Gen.prog s (.load (.int u64) addr) (.int u64 v) := by
  refine EvE.load ha ?_
  simp [load, readBytes, hm, Ty.size, IntTy.bytes, show o + 8 ≤ d.length by omega,
    hs, decodeLE_encodeLE, Nat.mod_eq_of_lt hv]

theorem pdr_toUInt8_byteAt {d : List UInt8} {o : Nat} (h : o < d.length) :
    (byteAt d o).toUInt8 = d.getD o 0 := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  apply UInt8.toNat_inj.mp
  simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _)]

theorem pdr_byteAt_drop_take (d : List UInt8) (off len i : Nat) (hi : i < len) :
    byteAt ((d.drop off).take len) i = byteAt d (off + i) := by
  unfold byteAt
  rw [getD_drop_take d off len i hi]

/-! ### Interior-pointer `ni_read_packed_bits` -/

theorem pdr_ni_read_packed_bits_exs (m : Mem) (ob base : Nat) (d : List UInt8) (hm : m ob = some d)
    (p bd len : Nat) (hp : p < 2 ^ 32) (hbd : bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8)
    (hin : p * bd / 8 < len) (hbase : base + len ≤ d.length) (ro : Bool) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr ob base, .int u64 p, .int u8 bd], m, ro⟩
      Gen.ni_read_packed_bits.body
      (.ret (some (.int u32 (packedBits ((d.drop base).take len) p bd)))) s' := by
  let row : List UInt8 := (d.drop base).take len
  have hrowlen : row.length = len := by
    simp [row, List.length_take, List.length_drop]
    omega
  have hbyte_eq (i : Nat) (hi : i < len) : byteAt d (base + i) = byteAt row i :=
    (pdr_byteAt_drop_take d base len i hi).symm
  let s0 : State := ⟨frameLocals [0, 1, 2] [.ptr ob base, .int u64 p, .int u8 bd], m, ro⟩
  have hsb := packed_shift_bounds p bd hbd
  have hbdv : bd < 256 := by rcases hbd with rfl | rfl | rfl | rfl <;> omega
  have hbi : p * bd < 2 ^ 64 := by
    rcases hbd with rfl | rfl | rfl | rfl <;> omega
  have e1 : EvE Gen.prog s0 (.var 1) (.int u64 p) := EvE.var rfl
  have e2 : EvE Gen.prog s0 (.var 2) (.int u8 bd) := EvE.var rfl
  have ecast2 : EvE Gen.prog s0 (.cast u64 (.var 2)) (.int u64 bd) :=
    EvE.cast e2 (pdr_cast_u8_u64 bd hbdv)
  have hbi' : p * bd < 18446744073709551616 := by
    have hpw : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    omega
  have hmul : EvE Gen.prog s0 (.bin .mul (some u64) (.var 1) (.cast u64 (.var 2))) (.int u64 (p * bd)) :=
    EvE.bin e1 ecast2 (by
      rw [pdr_bin_u64_mul, Nat.mod_eq_of_lt hbi'])
  let s1 : State := {s0 with locals := s0.locals.upd 3 (.int u64 (p * bd))}
  have e3 : EvE Gen.prog s1 (.var 3) (.int u64 (p * bd)) := EvE.var (by simp [s1])
  have hv4 : EvE Gen.prog s1 (.bin .shr (some u64) (.var 3) (.const (.int u32 3))) (.int u64 (p * bd / 8)) :=
    EvE.bin e3 (EvE.const _) (by
      rw [pdr_bin_u64_shr _ 3 (by decide)]
      simp)
  let s2 : State := {s1 with locals := s1.locals.upd 4 (.int u64 (p * bd / 8))}
  have e4 : EvE Gen.prog s2 (.var 4) (.int u64 (p * bd / 8)) := EvE.var (by simp [s2])
  have e2' : EvE Gen.prog s2 (.var 2) (.int u8 bd) := EvE.var rfl
  have e3' : EvE Gen.prog s2 (.var 3) (.int u64 (p * bd)) := EvE.var (by simp [s2, s1])
  have ecast32 : EvE Gen.prog s2 (.cast u32 (.var 2)) (.int u32 bd) :=
    EvE.cast e2' (pdr_cast_u8_u32 bd hbdv)
  have hsub8 : EvE Gen.prog s2 (.bin .sub (some u32) (.const (.int u32 8)) (.cast u32 (.var 2)))
      (.int u32 (8 - bd)) :=
    EvE.bin (EvE.const _) ecast32 (by
      rw [pdr_bin_u32_sub, if_pos (by omega)])
  have hcast64 : EvE Gen.prog s2 (.cast u64 (.bin .sub (some u32) (.const (.int u32 8)) (.cast u32 (.var 2))))
      (.int u64 (8 - bd)) :=
    EvE.cast hsub8 (u32_u64_cast (8 - bd) (by omega))
  have hband : EvE Gen.prog s2 (.bin .band (some u64) (.var 3) (.cast u64 (.const (.int u32 7))))
      (.int u64 ((p * bd) % 8)) :=
    EvE.bin e3' (EvE.cast (v := .int u64 7) (EvE.const (v := .int u32 7)) (u32_u64_cast 7 (by decide)))
      (by simp [evalBin, evalBinInt, binInt, intOf, IntTy.u64, isPtr, ptrEq, and_seven])
  have hsub64 : EvE Gen.prog s2 (.bin .sub (some u64)
      (.cast u64 (.bin .sub (some u32) (.const (.int u32 8)) (.cast u32 (.var 2))))
      (.bin .band (some u64) (.var 3) (.cast u64 (.const (.int u32 7)))))
      (.int u64 (8 - bd - (p * bd) % 8)) := by
    refine EvE.bin hcast64 hband ?_
    rw [pdr_bin_u64_sub _ _ (by omega)]
  have hsh : EvE Gen.prog s2 (.cast u8 (.bin .sub (some u64)
      (.cast u64 (.bin .sub (some u32) (.const (.int u32 8)) (.cast u32 (.var 2))))
      (.bin .band (some u64) (.var 3) (.cast u64 (.const (.int u32 7))))))
      (.int u8 (8 - bd - (p * bd) % 8)) :=
    EvE.cast hsub64 (by simp [evalCast, IntTy.u64, IntTy.u8, IntTy.modulus,
      Nat.mod_eq_of_lt (show 8 - bd - (p * bd) % 8 < 256 by omega)])
  let s3 : State := {s2 with locals := s2.locals.upd 5 (.int u8 (8 - bd - (p * bd) % 8))}
  have e2s : EvE Gen.prog s3 (.var 2) (.int u8 bd) := EvE.var rfl
  have hbd8 : bd ≤ 8 := by omega
  have hp2 : 2 ^ bd ≤ 256 := pow2_le256 hbd8
  have hi32 : EvE Gen.prog s3 (.cast ⟨32, true⟩ (.var 2)) (.int ⟨32, true⟩ bd) :=
    EvE.cast e2s (by simp [evalCast, IntTy.u8, show (⟨32, true⟩ : IntTy).modulus = 4294967296 from rfl,
      Nat.mod_eq_of_lt (show bd < 4294967296 by omega), toInt_i32_small (show bd < 2147483648 by omega),
      IntTy.toInt, wrap_i32_ofNat (show bd < 2147483648 by omega)])
  have hshl : EvE Gen.prog s3 (.bin .shl (some u32) (.const (.int u32 1)) (.cast ⟨32, true⟩ (.var 2)))
      (.int u32 (2 ^ bd)) :=
    EvE.bin (EvE.const _) hi32 (by simp [evalBin, evalBinInt, binInt, intOf, IntTy.u32, isPtr, ptrEq, C.guard,
      toInt_i32_small (show bd < 2147483648 by omega), show bd < 32 by omega,
      show (⟨32, false⟩ : IntTy).modulus = 4294967296 from rfl, show (⟨32, false⟩ : IntTy).modulus = 4294967296 from rfl,
      show (bd : Int) < 32 by omega, Int.ofNat_lt.mpr (show bd < 32 by omega),
      show (2 : Nat) ^ bd < 4294967296 by omega, Nat.mod_eq_of_lt (show 2 ^ bd < 4294967296 by omega)])
  have hmk1 : EvE Gen.prog s3 (.bin .sub (some u32)
      (.bin .shl (some u32) (.const (.int u32 1)) (.cast ⟨32, true⟩ (.var 2)))
      (.const (.int u32 1))) (.int u32 (2 ^ bd - 1)) :=
    EvE.bin hshl (EvE.const _) (by
      rw [pdr_bin_u32_sub, if_pos (by have := Nat.one_le_two_pow (n := bd); omega)])
  have hmk : EvE Gen.prog s3 (.cast u8 (.bin .sub (some u32)
      (.bin .shl (some u32) (.const (.int u32 1)) (.cast ⟨32, true⟩ (.var 2)))
      (.const (.int u32 1)))) (.int u8 (2 ^ bd - 1)) :=
    EvE.cast hmk1 (by simp [evalCast, IntTy.u32, IntTy.u8, IntTy.modulus,
      Nat.mod_eq_of_lt (show 2 ^ bd - 1 < 256 by omega)])
  let s4 : State := {s3 with locals := s3.locals.upd 6 (.int u8 (2 ^ bd - 1))}
  have hm4 : s4.mem ob = some d := hm
  have e0 : EvE Gen.prog s4 (.var 0) (.ptr ob base) := EvE.var rfl
  have e4' : EvE Gen.prog s4 (.var 4) (.int u64 (p * bd / 8)) := EvE.var rfl
  have e5' : EvE Gen.prog s4 (.var 5) (.int u8 (8 - bd - (p * bd) % 8)) := EvE.var rfl
  have e6' : EvE Gen.prog s4 (.var 6) (.int u8 (2 ^ bd - 1)) := EvE.var rfl
  have hidx : EvE Gen.prog s4 (.index (.var 0) (.var 4) 1) (.ptr ob (base + p * bd / 8)) := by
    simpa using pdr_ev_index_u64 (elem := 1) hm4 e0 e4' (by rw [Nat.mul_one]; omega)
  have hload0 : EvE Gen.prog s4 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 4) 1))
      (.int ⟨8, false⟩ (byteAt d (base + p * bd / 8))) :=
    pdr_ev_load_u8_at hm4 hidx (by omega)
  have hload : EvE Gen.prog s4 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 4) 1))
      (.int ⟨8, false⟩ (byteAt row (p * bd / 8))) := by
    have hbe := hbyte_eq (p * bd / 8) hin
    simpa [hbe] using hload0
  have hbyte_lt : byteAt row (p * bd / 8) < 256 := byteAt_lt row _
  have hcb : EvE Gen.prog s4 (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 4) 1)))
      (.int ⟨32, true⟩ (byteAt row (p * bd / 8))) :=
    EvE.cast hload (by simp [evalCast, IntTy.u8, show (⟨32, true⟩ : IntTy).modulus = 4294967296 from rfl,
      toInt_i32_small (show byteAt row (p * bd / 8) < 2147483648 by omega),
      Nat.mod_eq_of_lt (show byteAt row (p * bd / 8) < 4294967296 by omega), IntTy.toInt])
  have hcs : EvE Gen.prog s4 (.cast ⟨32, true⟩ (.var 5)) (.int ⟨32, true⟩ (8 - bd - (p * bd) % 8)) :=
    EvE.cast e5' (by simp [evalCast, IntTy.u8, show (⟨32, true⟩ : IntTy).modulus = 4294967296 from rfl,
      toInt_i32_small (show 8 - bd - (p * bd) % 8 < 2147483648 by omega),
      Nat.mod_eq_of_lt (show 8 - bd - (p * bd) % 8 < 4294967296 by omega), IntTy.toInt])
  have hcm : EvE Gen.prog s4 (.cast ⟨32, true⟩ (.var 6)) (.int ⟨32, true⟩ (2 ^ bd - 1)) :=
    EvE.cast e6' (by simp [evalCast, IntTy.u8, show (⟨32, true⟩ : IntTy).modulus = 4294967296 from rfl,
      toInt_i32_small (show 2 ^ bd - 1 < 2147483648 by omega),
      Nat.mod_eq_of_lt (show 2 ^ bd - 1 < 4294967296 by omega), IntTy.toInt])
  have hdiv_lt : byteAt row (p * bd / 8) / 2 ^ (8 - bd - (p * bd) % 8) < 2147483648 :=
    div_pow_lt_231 hbyte_lt
  have hshr : EvE Gen.prog s4 (.bin .shr (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 4) 1)))
      (.cast ⟨32, true⟩ (.var 5)))
      (.int ⟨32, true⟩ (byteAt row (p * bd / 8) / 2 ^ (8 - bd - (p * bd) % 8))) :=
    EvE.bin hcb hcs (bin_shr_i32 (show byteAt row (p * bd / 8) < 2147483648 by omega) (by omega))
  have hmod_lt : byteAt row (p * bd / 8) / 2 ^ (8 - bd - (p * bd) % 8) % 2 ^ bd < 256 :=
    mod_pow_lt_256 hp2
  have hband : EvE Gen.prog s4 (.bin .band (some ⟨32, true⟩)
      (.bin .shr (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 4) 1)))
        (.cast ⟨32, true⟩ (.var 5)))
      (.cast ⟨32, true⟩ (.var 6)))
      (.int ⟨32, true⟩ (byteAt row (p * bd / 8) / 2 ^ (8 - bd - (p * bd) % 8) % 2 ^ bd)) :=
    EvE.bin hshr hcm (by
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, C.guard,
        show (⟨32, true⟩ : IntTy).modulus = 4294967296 from rfl,
        hdiv_lt, hmod_lt, int_div_two_pow, int_mod_two_pow,
        wrap_i32_ofNat (show byteAt row (p * bd / 8) / 2 ^ (8 - bd - (p * bd) % 8) % 2 ^ bd < 2147483648 by omega),
        Nat.and_two_pow_sub_one_eq_mod])
  have hmod_lt' : byteAt row (p * bd / 8) / 2 ^ (8 - bd - (p * bd) % 8) % 2 ^ bd < 2147483648 :=
    Nat.lt_of_lt_of_le hmod_lt (by omega)
  have hfinal : EvE Gen.prog s4 (.cast ⟨32, false⟩ (.bin .band (some ⟨32, true⟩)
      (.bin .shr (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 4) 1)))
        (.cast ⟨32, true⟩ (.var 5)))
      (.cast ⟨32, true⟩ (.var 6))))
      (.int ⟨32, false⟩ (packedBits row p bd)) :=
    EvE.cast hband (by
      change Res.ok (Val.int ⟨32, false⟩ (IntTy.wrap ⟨32, false⟩
        (IntTy.toInt ⟨32, true⟩ (byteAt row (p * bd / 8) / 2 ^ (8 - bd - (p * bd) % 8) % 2 ^ bd))))
        = Res.ok (Val.int ⟨32, false⟩ (packedBits row p bd))
      rw [toInt_i32_small hmod_lt', wrap_u32_small hmod_lt']
      unfold packedBits
      rw [Nat.and_two_pow_sub_one_eq_mod])
  refine ⟨s4, ?_⟩
  exact ExS.seq (ExS.set hmul) (ExS.seq (ExS.set hv4) (ExS.seq (ExS.set hsh)
    (ExS.seq (ExS.set hmk) (ExS.ret hfinal))))

/-! ### Interior-pointer `ni_scale_to_8bit` -/

theorem pdr_ni_scale_to_8bit_exs_ok (m : Mem) (ob off : Nat) (blk : List UInt8)
    (hm : m ob = some blk) (ho : off < blk.length) (hbl : blk.length < 2 ^ 64)
    (v bd : Nat) (hv : v < 2 ^ 32) (hb1 : 1 ≤ bd) (hb8 : bd ≤ 8) :
    ∃ s', ExS Gen.prog ⟨frameLocals [0, 1, 2] [.int u32 v, .int u8 bd, .ptr ob off], m, false⟩
        Gen.ni_scale_to_8bit.body (.ret (some (.int i32 1))) s' ∧
      s'.mem = m.upd ob (blk.set off (((scaleTo8 v bd).getD 0).toUInt8)) := by
  have hp2 : 2 ^ bd ≤ 256 := pow2_le256 hb8
  have hp1 : 1 ≤ 2 ^ bd := Nat.one_le_two_pow
  have hp2' : 2 ≤ 2 ^ bd := by
    have := Nat.pow_le_pow_right (show 2 > 0 by decide) hb1
    simpa using this
  let s0 : State := ⟨frameLocals [0, 1, 2] [.int u32 v, .int u8 bd, .ptr ob off], m, false⟩
  have e0 : EvE Gen.prog s0 (.var 0) (.int u32 v) := EvE.var rfl
  have e1 : EvE Gen.prog s0 (.var 1) (.int u8 bd) := EvE.var rfl
  have e2 : EvE Gen.prog s0 (.var 2) (.ptr ob off) := EvE.var rfl
  have c1 : EvE Gen.prog s0 (.cast u32 (.var 1)) (.int u32 bd) :=
    EvE.cast e1 (pdr_cast_u8_u32 bd (by omega))
  have c0 : EvE Gen.prog s0 (.const (.int u32 0)) (.int u32 0) := EvE.const _
  have c8 : EvE Gen.prog s0 (.const (.int u32 8)) (.int u32 8) := EvE.const _
  have eq0 : EvE Gen.prog s0 (.bin .eq (some u32) (.cast u32 (.var 1)) (.const (.int u32 0)))
      (boolVal (decide (bd = 0))) :=
    EvE.bin c1 c0 (by rw [pdr_bin_u32_eq])
  have gt8 : EvE Gen.prog s0 (.bin .gt (some u32) (.cast u32 (.var 1)) (.const (.int u32 8)))
      (boolVal (decide (bd > 8))) :=
    EvE.bin c1 c8 (by simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.u32, boolVal])
  have eqnull : EvE Gen.prog s0 (.bin .eq none (.var 2) (.const .null)) (boolVal false) :=
    EvE.bin e2 (EvE.const _) (by simp [evalBin, isPtr, ptrEq, boolVal])
  have hbd0 : decide (bd = 0) = false := decide_eq_false (by omega)
  have hgt8f : decide (bd > 8) = false := decide_eq_false (by omega)
  have eqA : EvE Gen.prog s0 (.lor (.bin .eq (some u32) (.cast u32 (.var 1)) (.const (.int u32 0)))
      (.bin .gt (some u32) (.cast u32 (.var 1)) (.const (.int u32 8)))) (boolVal false) :=
    EvE.lor_false eq0 (by rw [hbd0]; rfl) gt8 (by rw [hgt8f]; rfl)
  have cond : EvE Gen.prog s0 (.lor (.lor (.bin .eq (some u32) (.cast u32 (.var 1)) (.const (.int u32 0)))
      (.bin .gt (some u32) (.cast u32 (.var 1)) (.const (.int u32 8))))
      (.bin .eq none (.var 2) (.const .null))) (boolVal false) :=
    EvE.lor_false eqA (by rfl) eqnull (by rfl)
  have htf : truthy (boolVal false) = .ok false := rfl
  have hi32 : EvE Gen.prog s0 (.cast ⟨32, true⟩ (.var 1)) (.int ⟨32, true⟩ bd) :=
    EvE.cast e1 (by simp [evalCast, IntTy.u8, show (⟨32, true⟩ : IntTy).modulus = 4294967296 from rfl,
      toInt_i32_small (show bd < 2147483648 by omega), wrap_i32_ofNat (show bd < 2147483648 by omega),
      Nat.mod_eq_of_lt (show bd < 4294967296 by omega)])
  have hshl : EvE Gen.prog s0 (.bin .shl (some u32) (.const (.int u32 1)) (.cast ⟨32, true⟩ (.var 1)))
      (.int u32 (2 ^ bd)) :=
    EvE.bin (EvE.const _) hi32 (by simp [evalBin, evalBinInt, binInt, intOf, IntTy.u32, isPtr, ptrEq, C.guard,
      toInt_i32_small (show bd < 2147483648 by omega), show bd < 32 by omega,
      show (⟨32, false⟩ : IntTy).modulus = 4294967296 from rfl, show (⟨32, false⟩ : IntTy).modulus = 4294967296 from rfl,
      show (bd : Int) < 32 by omega, Int.ofNat_lt.mpr (show bd < 32 by omega),
      show (2 : Nat) ^ bd < 4294967296 by omega, Nat.mod_eq_of_lt (show 2 ^ bd < 4294967296 by omega)])
  have hset3v : EvE Gen.prog s0 (.bin .sub (some u32)
      (.bin .shl (some u32) (.const (.int u32 1)) (.cast ⟨32, true⟩ (.var 1)))
      (.const (.int u32 1))) (.int u32 (2 ^ bd - 1)) :=
    EvE.bin hshl (EvE.const _) (by
      rw [pdr_bin_u32_sub, if_pos (by omega)])
  let s1 : State := {s0 with locals := s0.locals.upd 3 (.int u32 (2 ^ bd - 1))}
  have f0 : EvE Gen.prog s1 (.var 0) (.int u32 v) := EvE.var rfl
  have f3 : EvE Gen.prog s1 (.var 3) (.int u32 (2 ^ bd - 1)) := EvE.var rfl
  have f2 : EvE Gen.prog s1 (.var 2) (.ptr ob off) := EvE.var rfl
  have hmul : EvE Gen.prog s1 (.bin .mul (some u32) (.var 0) (.const (.int u32 255)))
      (.int u32 (v * 255 % 4294967296)) :=
    EvE.bin f0 (EvE.const _) (by rw [pdr_bin_u32_mul])
  have hhalf : EvE Gen.prog s1 (.bin .div (some u32) (.var 3) (.const (.int u32 2)))
      (.int u32 ((2 ^ bd - 1) / 2)) :=
    EvE.bin f3 (EvE.const _) (by rw [pdr_bin_u32_div]; simp)
  have hsum : EvE Gen.prog s1 (.bin .add (some u32) (.bin .mul (some u32) (.var 0) (.const (.int u32 255)))
      (.bin .div (some u32) (.var 3) (.const (.int u32 2))))
      (.int u32 ((v * 255 % 4294967296 + (2 ^ bd - 1) / 2) % 4294967296)) :=
    EvE.bin hmul hhalf (by rw [pdr_bin_u32_add])
  have hquot : EvE Gen.prog s1 (.bin .div (some u32)
      (.bin .add (some u32) (.bin .mul (some u32) (.var 0) (.const (.int u32 255)))
      (.bin .div (some u32) (.var 3) (.const (.int u32 2)))) (.var 3))
      (.int u32 ((v * 255 % 4294967296 + (2 ^ bd - 1) / 2) % 4294967296 / (2 ^ bd - 1))) :=
    EvE.bin hsum f3 (by
      rw [pdr_bin_u32_div]
      rw [if_neg (by have := Nat.one_le_two_pow (n := bd); omega)])
  let Xb : Nat := (v * 255 % 4294967296 + (2 ^ bd - 1) / 2) % 4294967296 / (2 ^ bd - 1) % 256
  have hcastb : EvE Gen.prog s1 (.cast u8 (.bin .div (some u32)
      (.bin .add (some u32) (.bin .mul (some u32) (.var 0) (.const (.int u32 255)))
      (.bin .div (some u32) (.var 3) (.const (.int u32 2)))) (.var 3)))
      (.int u8 Xb) := by
    have hq := hquot
    have hx : (v * 255 % 4294967296 + (2 ^ bd - 1) / 2) % 4294967296 / (2 ^ bd - 1) % 256 = Xb := rfl
    rw [← hx]
    exact EvE.cast hq (pdr_cast_u32_u8 _)
  have hXb : Xb < 256 := Nat.mod_lt _ (by decide)
  have hv' : v < 4294967296 := by simpa using hv
  have hbo : (decide (bd = 0) || decide (bd > 8)) = false := by
    simp [show bd ≠ 0 by omega, show ¬ bd > 8 by omega]
  have hspec : scaleTo8 v bd = some Xb := by
    unfold scaleTo8 Xb
    simp only [hbo, Bool.false_eq_true, if_false, Nat.mod_eq_of_lt hv']
  have hmem : store s1.mem (.int u8) (.ptr ob off) (.int u8 Xb) = .ok (m.upd ob (blk.set off Xb.toUInt8)) := by
    have hstore := jhStoreU8 (m := m) (b := ob) (off := off) (v := Xb) (blk := blk) hm (by omega) hXb
    have hpatch : jbrPatch blk off (encodeLE 1 Xb) = blk.set off Xb.toUInt8 :=
      pdr_jbrPatch_one blk off Xb ho hXb
    have : s1.mem = m := rfl
    rw [this, ← hpatch]
    exact hstore
  refine ⟨{s1 with mem := m.upd ob (blk.set off Xb.toUInt8)}, ?_, ?_⟩
  · exact ExS.seq (ExS.ite cond htf ExS.skip)
      (ExS.seq (ExS.set hset3v) (ExS.seq (ExS.store f2 hcastb rfl hmem) (ExS.ret (EvE.const _))))
  · show (m.upd ob (blk.set off Xb.toUInt8)) =
      m.upd ob (blk.set off (((scaleTo8 v bd).getD 0).toUInt8))
    rw [hspec]
    simp

/-! ### EvE combinator wrappers for decode arithmetic -/

theorem pdr_ev_u32_add_exact {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int u32 x)) (hb : EvE Gen.prog s b (.int u32 y))
    (h : x + y < 4294967296) :
    EvE Gen.prog s (.bin .add (some u32) a b) (.int u32 (x + y)) :=
  EvE.bin ha hb (by rw [pdr_bin_u32_add, Nat.mod_eq_of_lt h])

theorem pdr_ev_u32_mul_exact {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int u32 x)) (hb : EvE Gen.prog s b (.int u32 y))
    (h : x * y < 4294967296) :
    EvE Gen.prog s (.bin .mul (some u32) a b) (.int u32 (x * y)) :=
  EvE.bin ha hb (by rw [pdr_bin_u32_mul, Nat.mod_eq_of_lt h])

theorem pdr_ev_u32_add_wrap {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int u32 x)) (hb : EvE Gen.prog s b (.int u32 y)) :
    EvE Gen.prog s (.bin .add (some u32) a b) (.int u32 ((x + y) % 4294967296)) :=
  EvE.bin ha hb (by rw [pdr_bin_u32_add])

theorem pdr_ev_u32_mul_wrap {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int u32 x)) (hb : EvE Gen.prog s b (.int u32 y)) :
    EvE Gen.prog s (.bin .mul (some u32) a b) (.int u32 ((x * y) % 4294967296)) :=
  EvE.bin ha hb (by rw [pdr_bin_u32_mul])

theorem pdr_ev_u32_sub_exact {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int u32 x)) (hb : EvE Gen.prog s b (.int u32 y))
    (h : y ≤ x) :
    EvE Gen.prog s (.bin .sub (some u32) a b) (.int u32 (x - y)) :=
  EvE.bin ha hb (by rw [pdr_bin_u32_sub, if_pos h])

theorem pdr_ev_u32_shr3 {s : State} {a : Expr} {x : Nat}
    (ha : EvE Gen.prog s a (.int u32 x)) :
    EvE Gen.prog s (.bin .shr (some u32) a (.const (.int u32 3))) (.int u32 (x / 8)) :=
  EvE.bin ha (EvE.const _) (by rw [pdr_bin_u32_shr _ 3 (by decide)]; simp)

theorem pdr_ev_u64_cast_u32 {s : State} {a : Expr} {x : Nat}
    (ha : EvE Gen.prog s a (.int u32 x)) (hx : x < 4294967296) :
    EvE Gen.prog s (.cast u64 a) (.int u64 x) :=
  EvE.cast ha (u32_u64_cast x hx)

theorem pdr_ev_u64_add_exact {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int u64 x)) (hb : EvE Gen.prog s b (.int u64 y))
    (h : x + y < 18446744073709551616) :
    EvE Gen.prog s (.bin .add (some u64) a b) (.int u64 (x + y)) :=
  EvE.bin ha hb (by rw [pdr_bin_u64_add, Nat.mod_eq_of_lt h])

theorem pdr_ev_u64_mul_exact {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int u64 x)) (hb : EvE Gen.prog s b (.int u64 y))
    (h : x * y < 18446744073709551616) :
    EvE Gen.prog s (.bin .mul (some u64) a b) (.int u64 (x * y)) :=
  EvE.bin ha hb (by rw [pdr_bin_u64_mul, Nat.mod_eq_of_lt h])

theorem pdr_ev_u64_sub_exact {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int u64 x)) (hb : EvE Gen.prog s b (.int u64 y))
    (h : y ≤ x) :
    EvE Gen.prog s (.bin .sub (some u64) a b) (.int u64 (x - y)) :=
  EvE.bin ha hb (by rw [pdr_bin_u64_sub _ _ h])

theorem pdr_ev_u64_shr3 {s : State} {a : Expr} {x : Nat}
    (ha : EvE Gen.prog s a (.int u64 x)) :
    EvE Gen.prog s (.bin .shr (some u64) a (.const (.int u32 3))) (.int u64 (x / 8)) :=
  EvE.bin ha (EvE.const _) (by rw [pdr_bin_u64_shr _ 3 (by decide)]; simp)

theorem pdr_ev_u32_eq_true {s : State} {k x c : Nat}
    (h : s.locals k = some (.int u32 x)) (hc : x = c) :
    EvE Gen.prog s (.bin .eq (some u32) (.var k) (.const (.int u32 c))) (boolVal true) := by
  refine EvE.bin (EvE.var h) (EvE.const _) ?_
  rw [pdr_bin_u32_eq, decide_eq_true hc]

theorem pdr_ev_u32_eq_false {s : State} {k x c : Nat}
    (h : s.locals k = some (.int u32 x)) (hc : x ≠ c) :
    EvE Gen.prog s (.bin .eq (some u32) (.var k) (.const (.int u32 c))) (boolVal false) := by
  refine EvE.bin (EvE.var h) (EvE.const _) ?_
  rw [pdr_bin_u32_eq, decide_eq_false hc]

theorem pdr_ev_u32_ne_true {s : State} {k x c : Nat}
    (h : s.locals k = some (.int u32 x)) (hc : x ≠ c) :
    EvE Gen.prog s (.bin .ne (some u32) (.var k) (.const (.int u32 c))) (boolVal true) := by
  refine EvE.bin (EvE.var h) (EvE.const _) ?_
  rw [pdr_bin_u32_ne, decide_eq_true hc]

theorem pdr_ev_u32_ne_false {s : State} {k x c : Nat}
    (h : s.locals k = some (.int u32 x)) (hc : x = c) :
    EvE Gen.prog s (.bin .ne (some u32) (.var k) (.const (.int u32 c))) (boolVal false) := by
  refine EvE.bin (EvE.var h) (EvE.const _) ?_
  rw [pdr_bin_u32_ne, decide_eq_false (by omega)]

theorem pdr_ev_u32_lt_true {s : State} {k x c : Nat}
    (h : s.locals k = some (.int u32 x)) (hc : x < c) :
    EvE Gen.prog s (.bin .lt (some u32) (.var k) (.const (.int u32 c))) (boolVal true) := by
  refine EvE.bin (EvE.var h) (EvE.const _) ?_
  rw [pdr_bin_u32_lt, decide_eq_true hc]

theorem pdr_ev_u32_lt_false {s : State} {k x c : Nat}
    (h : s.locals k = some (.int u32 x)) (hc : ¬ x < c) :
    EvE Gen.prog s (.bin .lt (some u32) (.var k) (.const (.int u32 c))) (boolVal false) := by
  refine EvE.bin (EvE.var h) (EvE.const _) ?_
  rw [pdr_bin_u32_lt, decide_eq_false hc]

theorem pdr_ev_u32_ge_true {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int u32 x)) (hb : EvE Gen.prog s b (.int u32 y))
    (h : x ≥ y) :
    EvE Gen.prog s (.bin .ge (some u32) a b) (boolVal true) := by
  refine EvE.bin ha hb ?_
  rw [pdr_bin_u32_ge, decide_eq_true h]

theorem pdr_ev_u32_ge_false {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int u32 x)) (hb : EvE Gen.prog s b (.int u32 y))
    (h : ¬ x ≥ y) :
    EvE Gen.prog s (.bin .ge (some u32) a b) (boolVal false) := by
  refine EvE.bin ha hb ?_
  rw [pdr_bin_u32_ge, decide_eq_false h]

theorem pdr_ev_i32_ne_zero_true {s : State} {k x : Nat}
    (h : s.locals k = some (.int i32 x)) (hx : x < 256) (hc : x ≠ 0) :
    EvE Gen.prog s (.bin .ne (some i32) (.var k) (.const (.int i32 0))) (boolVal true) := by
  have hb : evalBin .ne (some i32) (.int i32 x) (.int i32 0) =
      .ok (boolVal (decide (x ≠ 0))) := pdr_bin_i32_ne x 0 hx (by decide)
  refine EvE.bin (EvE.var h) (EvE.const _) ?_
  simpa [hc] using hb

theorem pdr_ev_i32_ne_zero_false {s : State} {k x : Nat}
    (h : s.locals k = some (.int i32 x)) (hx : x < 256) (hc : x = 0) :
    EvE Gen.prog s (.bin .ne (some i32) (.var k) (.const (.int i32 0))) (boolVal false) := by
  have hb : evalBin .ne (some i32) (.int i32 x) (.int i32 0) =
      .ok (boolVal (decide (x ≠ 0))) := pdr_bin_i32_ne x 0 hx (by decide)
  refine EvE.bin (EvE.var h) (EvE.const _) ?_
  simpa [hc] using hb

theorem pdr_ev_u64_eq_false {s : State} {k x c : Nat}
    (h : s.locals k = some (.int u64 x)) (hc : x ≠ c) :
    EvE Gen.prog s (.bin .eq (some u64) (.var k) (.const (.int u64 c))) (boolVal false) := by
  refine EvE.bin (EvE.var h) (EvE.const _) ?_
  rw [pdr_bin_u64_eq, decide_eq_false hc]

theorem pdr_ev_u64_eq_true {s : State} {k x c : Nat}
    (h : s.locals k = some (.int u64 x)) (hc : x = c) :
    EvE Gen.prog s (.bin .eq (some u64) (.var k) (.const (.int u64 c))) (boolVal true) := by
  refine EvE.bin (EvE.var h) (EvE.const _) ?_
  rw [pdr_bin_u64_eq, decide_eq_true hc]

end NANO.C.Proofs
