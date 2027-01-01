/-
  Huffman min/max/pointer build loop (`ni_jpeg_header_dht_loop2`).

  The loop walks `i = 1 .. 16`, reads `bits[i-1]` from the already filled
  `huff_bits` row, and writes `huff_min`, `huff_max`, `huff_ptr` for that row.
  The invariant is expressed with a Nat mirror `dhtBuildNat` of
  `NANO.jpegBuildHuff`; a final lemma connects the two.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiPngUnfilter
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderDht
import NANO.C.Proofs.NiJpegHeaderDhtLoop

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

abbrev dhtU16 : IntTy := ⟨16, false⟩
abbrev dhtI16 : IntTy := ⟨16, true⟩

/-- Nat mirror of one `jpegBuildHuff` step (`ptr` stores the i16 bit pattern). -/
def dhtStepArrays (bb code k : Nat) (mn mx ptr : List Nat) (i : Nat) :
    Nat × Nat × List Nat × List Nat × List Nat :=
  if bb = 0 then (code * 2, k, mn.set i 0, mx.set i 65535, ptr.set i 65535)
  else ((code + bb) * 2, k + bb, mn.set i code, mx.set i (code + bb - 1), ptr.set i k)

/-- Nat mirror of the canonical Huffman table build. -/
def dhtBuildNat (bits : List Nat) : Nat → Nat → Nat → Nat →
    List Nat → List Nat → List Nat → List Nat × List Nat × List Nat
  | 0, _, _, _, mn, mx, ptr => (mn, mx, ptr)
  | n + 1, i, code, k, mn, mx, ptr =>
      let bb := bits.getD (i - 1) 0
      let (code', k', mn', mx', ptr') := dhtStepArrays bb code k mn mx ptr i
      dhtBuildNat bits n (i + 1) code' k' mn' mx' ptr'

def dhtPtrInt (n : Nat) : Int := IntTy.toInt IntTy.i16 (IntTy.wrap IntTy.i16 n)

/-! ### Statement aliases -/

def dhtMinCond : Expr := .bin .le (some dhtI32) (.var 9) (.const (.int dhtI32 16))

def dhtBitsPrevExpr : Expr :=
  .index (.index (.field (.var 1) 303) (.var 10) 16)
    (.bin .sub (some dhtI32) (.var 9) (.const (.int dhtI32 1))) 1

def dhtBitsPrevLoad : Expr := .load (.int dhtU8) dhtBitsPrevExpr

def dhtMinExpr : Expr :=
  .index (.index (.field (.var 1) 2480) (.var 10) 34) (.var 9) 2
def dhtMaxExpr : Expr :=
  .index (.index (.field (.var 1) 2752) (.var 10) 36) (.var 9) 2
def dhtPtrExpr : Expr :=
  .index (.index (.field (.var 1) 3040) (.var 10) 34) (.var 9) 2

def dhtStoreMinZero : Stmt :=
  .store (.int dhtU16) dhtMinExpr (.cast dhtU16 (.const (.int dhtU32 0)))
def dhtStoreMaxZero : Stmt :=
  .store (.int dhtU16) dhtMaxExpr (.cast dhtU16 (.const (.int dhtU32 65535)))
def dhtStorePtrZero : Stmt :=
  .store (.int dhtI16) dhtPtrExpr
    (.cast dhtI16 (.un .neg dhtI32 (.const (.int dhtI32 1))))

def dhtStorePtrNz : Stmt := .store (.int dhtI16) dhtPtrExpr (.cast dhtI16 (.var 12))
def dhtStoreMinNz : Stmt := .store (.int dhtU16) dhtMinExpr (.cast dhtU16 (.var 11))
def dhtSetCodeAdd1 : Stmt :=
  .set 11 (.cast dhtI32 (.bin .add (some dhtI32) (.cast dhtI32 (.var 11))
    (.cast dhtI32 (.bin .sub (some dhtI32)
      (.cast dhtI32 dhtBitsPrevLoad) (.const (.int dhtI32 1))))))
def dhtStoreMaxNz : Stmt := .store (.int dhtU16) dhtMaxExpr (.cast dhtU16 (.var 11))
def dhtSetCodeInc : Stmt :=
  .set 11 (.cast dhtI32 (.bin .add (some dhtI32) (.cast dhtI32 (.var 11))
    (.const (.int dhtI32 1))))
def dhtSetKAdd : Stmt :=
  .set 12 (.cast dhtU32 (.bin .add (some dhtU32) (.cast dhtU32 (.var 12))
    (.cast dhtU32 (.cast dhtU32 dhtBitsPrevLoad))))
def dhtShlCodeExpr : Expr :=
  .bin .shl (some dhtI32) (.cast dhtI32 (.var 11)) (.const (.int dhtI32 1))

def dhtShlCode : Stmt := .set 11 (.cast dhtI32 dhtShlCodeExpr)

/-- The exact body, built from the same pieces as the generated definition. -/
def dhtMinThenZero : Stmt :=
  .seq dhtStoreMinZero (.seq dhtStoreMaxZero dhtStorePtrZero)

def dhtMinThenNonzero : Stmt :=
  .seq dhtStorePtrNz (.seq dhtStoreMinNz (.seq dhtSetCodeAdd1
    (.seq dhtStoreMaxNz (.seq dhtSetCodeInc dhtSetKAdd))))

def dhtMinInner : Stmt :=
  .ite (.bin .eq (some dhtU32) (.cast dhtU32 dhtBitsPrevLoad) (.const (.int dhtU32 0)))
    dhtMinThenZero dhtMinThenNonzero

def dhtMinBody : Stmt :=
  .ite dhtMinCond (.seq dhtMinInner dhtShlCode) .brk

def dhtMinLoop : Stmt := .loop dhtMinBody dhtStep

theorem dhtMinLoop_eq : dhtMinLoop = Gen.ni_jpeg_header_dht_loop2 := rfl

def dhtMinAddr (idx i : Nat) : Nat := 2480 + idx * 34 + i * 2
def dhtMaxAddr (idx i : Nat) : Nat := 2752 + idx * 36 + i * 2
def dhtPtrAddr (idx i : Nat) : Nat := 3040 + idx * 34 + i * 2

def dhtWriteRow (blk : List UInt8) (a b c mn mx pt : Nat) : List UInt8 :=
  let b1 := (blk.set a ((mn % 256).toUInt8)).set (a + 1) ((mn / 256).toUInt8)
  let b2 := (b1.set b ((mx % 256).toUInt8)).set (b + 1) ((mx / 256).toUInt8)
  (b2.set c ((pt % 256).toUInt8)).set (c + 1) ((pt / 256).toUInt8)

/-! ### Low-level helpers -/

private theorem dht_encodeLE2_set (blk : List UInt8) (off v : Nat)
    (h : off + 2 ≤ blk.length) (hv : v < 65536) :
    jbrPatch blk off (encodeLE 2 v) =
      (blk.set off ((v % 256).toUInt8)).set (off + 1) ((v / 256).toUInt8) := by
  have hmod : (v / 256) % 256 = v / 256 := Nat.mod_eq_of_lt (by omega)
  have hset2 := set_eq_take_cons_drop (blk.set off ((v % 256).toUInt8)) (off + 1)
      ((v / 256).toUInt8) (by simp [List.length_set]; omega)
  rw [hset2]
  rw [set_eq_take_cons_drop blk off ((v % 256).toUInt8) (by omega)]
  simp [jbrPatch, encodeLE, hmod, List.take_append, List.drop_append,
    Nat.min_eq_left (by omega : off ≤ blk.length)]
  have h2 : off + 1 + 1 = off + 2 := by omega
  rw [h2]
  simp [List.take_take]

private theorem dht_store2_set (t : IntTy) (ht : t.bytes = 2)
    (m : Mem) (b off v : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 2 ≤ blk.length) (hv : v < 65536) :
    store m (.int t) (.ptr b off) (.int t v) =
      .ok (m.upd b ((blk.set off ((v % 256).toUInt8)).set (off + 1) ((v / 256).toUInt8))) := by
  simp [store, writeBytes, hm, ht, encodeLE_length, ho]
  rw [show List.take off blk ++ (encodeLE 2 v ++ List.drop (off + 2) blk) =
      jbrPatch blk off (encodeLE 2 v) by simp [jbrPatch, ← List.append_assoc]]
  rw [dht_encodeLE2_set blk off v ho hv]

private theorem dht_set_byteAt_eq (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j = base) :
    byteAt (blk.set base v) j = v.toNat := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_pos (by omega)]
  rfl

private theorem dht_set_byteAt_ne (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j ≠ base) :
    byteAt (blk.set base v) j = byteAt blk j := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_neg (by omega)]
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hj]

private theorem dht_set2_byteAt_ne (blk : List UInt8) (off j v : Nat)
    (hj : j < blk.length) (hne : j ≠ off ∧ j ≠ off + 1) :
    byteAt ((blk.set off ((v % 256).toUInt8)).set (off + 1) ((v / 256).toUInt8)) j = byteAt blk j := by
  rw [dht_set_byteAt_ne (blk := blk.set off ((v % 256).toUInt8)) (base := off + 1)
    (j := j) (v := (v / 256).toUInt8) (by simpa [List.length_set] using hj) (by omega)]
  rw [dht_set_byteAt_ne (blk := blk) (base := off) (j := j)
    (v := (v % 256).toUInt8) hj hne.1]

private theorem dht_set2_comm (blk : List UInt8) (a b va vb : Nat)
    (h1 : a ≠ b) (h2 : a ≠ b + 1) (h3 : a + 1 ≠ b) (h4 : a + 1 ≠ b + 1) :
    (((blk.set a ((va % 256).toUInt8)).set (a + 1) ((va / 256).toUInt8)).set b
        ((vb % 256).toUInt8)).set (b + 1) ((vb / 256).toUInt8) =
    (((blk.set b ((vb % 256).toUInt8)).set (b + 1) ((vb / 256).toUInt8)).set a
        ((va % 256).toUInt8)).set (a + 1) ((va / 256).toUInt8) := by
  have h1' : b ≠ a := by omega
  have h2' : b + 1 ≠ a := by omega
  have h3' : b ≠ a + 1 := by omega
  have h4' : b + 1 ≠ a + 1 := by omega
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_set]
  by_cases hja : j = a
  · subst j; simp [h1, h2, h3, h4, h1', h2', h3', h4']
  · by_cases hja1 : j = a + 1
    · subst j; simp [h1, h2, h3, h4, h1', h2', h3', h4']
    · by_cases hjb : j = b
      · subst j; simp [h1, h2, h3, h4, h1', h2', h3', h4']
      · by_cases hjb1 : j = b + 1
        · subst j; simp [h1, h2, h3, h4, h1', h2', h3', h4']
        · have hja' : a ≠ j := by omega
          have hja1' : a + 1 ≠ j := by omega
          have hjb' : b ≠ j := by omega
          have hjb1' : b + 1 ≠ j := by omega
          simp [hja, hja1, hjb, hjb1, h1, h2, h3, h4, h1', h2', h3', h4',
            hja', hja1', hjb', hjb1']

private theorem dht_field2_index {s : State} {ip idx i base stride : Nat} {blk : List UInt8}
    (hm : s.mem ip = some blk) (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl10 : s.locals 10 = some (.int dhtU8 idx))
    (hl9 : s.locals 9 = some (.int dhtI32 i))
    (hlen : blk.length = 3328)
    (hcap : base + idx * stride + i * 2 ≤ 3328) :
    EvE Gen.prog s
      (.index (.index (.field (.var 1) base) (.var 10) stride) (.var 9) 2)
      (.ptr ip (base + idx * stride + i * 2)) := by
  have hf : EvE Gen.prog s (.field (.var 1) base) (.ptr ip base) :=
    EvE.field (EvE.var hl1) (by simp [ptrAddN, hm]; omega)
  have hd : EvE Gen.prog s (.var 10) (.int dhtU8 idx) := EvE.var hl10
  have hiE : EvE Gen.prog s (.var 9) (.int dhtI32 i) := EvE.var hl9
  have hidxE : EvE Gen.prog s
      (.index (.field (.var 1) base) (.var 10) stride) (.ptr ip (base + idx * stride)) := by
    refine EvE.index hf hd ?_
    simp [ptrAddN, hm]
    omega
  refine EvE.index hidxE hiE ?_
  simp only [IntTy.signed, Bool.true_eq, if_true]
  rw [toInt_i32_small (by omega : i < 2147483648)]
  have hcond : 0 ≤ (base + idx * stride : Int) + (i : Int) * 2 ∧
      (base + idx * stride : Int) + (i : Int) * 2 ≤ (blk.length : Int) := by
    rw [hlen]
    omega
  simp [ptrAdd, hm]
  rw [if_pos hcond]
  apply congrArg (fun v : Val => Res.ok v)
  apply congrArg (fun off : Nat => Val.ptr ip off)
  omega

private theorem dht_sub_one_i32 {i : Nat} (hi : 1 ≤ i) (hi31 : i < 2147483648) :
    evalBin .sub (some dhtI32) (.int dhtI32 i) (.int dhtI32 1)
      = .ok (.int dhtI32 (i - 1)) := by
  rw [bin_i32_sub]
  rw [toInt_i32_small hi31, toInt_i32_small (by omega : 1 < 2147483648)]
  change arith IntTy.i32 ((i : Int) - 1) = .ok (.int IntTy.i32 (i - 1))
  rw [arith_i32_small (by omega : 0 ≤ (i : Int) - 1)
    (by omega : (i : Int) - 1 < 2147483648)]
  have ht : ((i - 1 : Nat) : Int) = (i : Int) - 1 := by omega
  rw [← ht]
  apply congrArg (fun v : Val => Res.ok v)
  apply congrArg (fun n => Val.int dhtI32 n)
  change (i - 1) % 4294967296 = i - 1
  omega

private theorem dht_bits_prev_load {s : State} {ip idx i : Nat} {blk : List UInt8}
    (hm : s.mem ip = some blk) (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl10 : s.locals 10 = some (.int dhtU8 idx))
    (hl9 : s.locals 9 = some (.int dhtI32 i))
    (hlen : blk.length = 3328) (hidx : idx < 8) (hi : 1 ≤ i) (hi16 : i ≤ 16) :
    EvE Gen.prog s dhtBitsPrevLoad (.int dhtU8 (byteAt blk (dhtBitsAddr idx (i - 1)))) := by
  have hi31 : i < 2147483648 := by omega
  have hfield : EvE Gen.prog s (.field (.var 1) 303) (.ptr ip 303) :=
    EvE.field (EvE.var hl1) (by simp [ptrAddN, hm]; omega)
  have hd : EvE Gen.prog s (.var 10) (.int dhtU8 idx) := EvE.var hl10
  have hidxE : EvE Gen.prog s
      (.index (.field (.var 1) 303) (.var 10) 16) (.ptr ip (303 + idx * 16)) := by
    refine EvE.index hfield hd ?_
    simp [ptrAddN, hm]
    omega
  have hsub : EvE Gen.prog s
      (.bin .sub (some dhtI32) (.var 9) (.const (.int dhtI32 1))) (.int dhtI32 (i - 1)) :=
    EvE.bin (EvE.var hl9) (EvE.const _) (dht_sub_one_i32 hi hi31)
  have hptr : EvE Gen.prog s dhtBitsPrevExpr (.ptr ip (dhtBitsAddr idx (i - 1))) := by
    dsimp [dhtBitsPrevExpr]
    refine EvE.index hidxE hsub ?_
    simp only [IntTy.signed, Bool.true_eq, if_true]
    rw [toInt_i32_small (by omega : i - 1 < 2147483648)]
    have hcond : 0 ≤ (303 + idx * 16 : Int) + ((i - 1 : Nat) : Int) ∧
        (303 + idx * 16 : Int) + ((i - 1 : Nat) : Int) ≤ (blk.length : Int) := by
      rw [hlen]
      omega
    simp [ptrAdd, hm]
    rw [if_pos hcond]
    simp [dhtBitsAddr]
    omega
  exact EvE.load hptr (load_u8_at s.mem ip (dhtBitsAddr idx (i - 1)) blk hm (by
    simp [dhtBitsAddr, hlen]; omega))

private theorem dht_cast_i32_i32 {n : Nat} (hn : n < 2147483648) :
    evalCast dhtI32 (.int dhtI32 n) = .ok (.int dhtI32 n) := by
  simp [evalCast, IntTy.modulus, toInt_i32_small hn, wrap_i32_ofNat hn,
    Nat.mod_eq_of_lt (by omega : n < 4294967296)]

private theorem dht_cast_u8_u32 {n : Nat} (hn : n < 256) :
    evalCast dhtU32 (.int dhtU8 n) = .ok (.int dhtU32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

private theorem dht_cast_u8_i32 {n : Nat} (hn : n < 256) :
    evalCast dhtI32 (.int dhtU8 n) = .ok (.int dhtI32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296),
    wrap_i32_ofNat (by omega : n < 2147483648)]

private theorem dht_cast_i32_u16 {n : Nat} (hn : n < 65536) :
    evalCast dhtU16 (.int dhtI32 n) = .ok (.int dhtU16 n) := by
  simp [evalCast, IntTy.modulus, toInt_i32_small (by omega : n < 2147483648),
    Nat.mod_eq_of_lt (by omega : n < 4294967296), Nat.mod_eq_of_lt hn]

private theorem dht_cast_u32_u16 {n : Nat} (hn : n < 65536) :
    evalCast dhtU16 (.int dhtU32 n) = .ok (.int dhtU16 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296),
    Nat.mod_eq_of_lt hn]

private theorem dht_cast_u32_i16 {n : Nat} (hn : n < 32768) :
    evalCast dhtI16 (.int dhtU32 n) = .ok (.int dhtI16 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296),
    Nat.mod_eq_of_lt (by omega : n < 65536)]

private theorem dht_cast_i32_i16 {n : Nat} (hn : n < 32768) :
    evalCast dhtI16 (.int dhtI32 n) = .ok (.int dhtI16 n) := by
  simp [evalCast, IntTy.modulus, toInt_i32_small (by omega : n < 2147483648),
    Nat.mod_eq_of_lt (by omega : n < 4294967296),
    Nat.mod_eq_of_lt (by omega : n < 65536)]

private theorem dht_eval_neg_one_i32 :
    evalUn .neg dhtI32 (.int dhtI32 1) = .ok (.int dhtI32 (IntTy.wrap dhtI32 (-1))) := by
  rw [show evalUn .neg dhtI32 (.int dhtI32 1) =
      arith dhtI32 (-(IntTy.toInt dhtI32 1)) by simp [evalUn, intOf]]
  rw [toInt_i32_small (by omega : 1 < 2147483648)]
  change arith (⟨32, true⟩ : IntTy) (-1) =
    Res.ok (Val.int (⟨32, true⟩ : IntTy) (IntTy.wrap (⟨32, true⟩ : IntTy) (-1)))
  rw [arith_i32_rng (by omega : -2147483648 ≤ -(1 : Int)) (by omega : -(1 : Int) ≤ 2147483647)]

private theorem dht_neg_one_i16 :
    evalCast dhtI16 (.int dhtI32 (IntTy.wrap dhtI32 (-1))) = .ok (.int dhtI16 65535) := by
  simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]

private theorem dht_bin_i32_add3 {a b : Nat} (ha : a < 2147483648) (hb : b < 2147483648)
    (hsum : a + b < 2147483648) :
    evalBin .add (some dhtI32) (.int dhtI32 a) (.int dhtI32 b) = .ok (.int dhtI32 (a + b)) := by
  rw [bin_i32_add]
  rw [toInt_i32_small ha, toInt_i32_small hb]
  change arith IntTy.i32 ((a : Int) + b) = .ok (.int IntTy.i32 (a + b))
  rw [arith_i32_small (by omega : 0 ≤ (a : Int) + b) (by omega : (a : Int) + b < 2147483648)]
  rw [← Int.natCast_add]
  apply congrArg (fun v : Val => Res.ok v)
  apply congrArg (fun n => Val.int dhtI32 n)
  change IntTy.wrap IntTy.i32 ((a + b : Nat) : Int) = a + b
  exact wrap_i32_ofNat hsum

private theorem dht_bin_u32_add2 {a b : Nat} (h : a + b < 4294967296) :
    evalBin .add (some dhtU32) (.int dhtU32 a) (.int dhtU32 b) = .ok (.int dhtU32 (a + b)) := by
  exact bin_u32_add a b h

private theorem dht_bin_i32_shl1 {a : Nat} (h : a * 2 < 2147483648) :
    evalBin .shl (some dhtI32) (.int dhtI32 a) (.int dhtI32 1) = .ok (.int dhtI32 (a * 2)) := by
  have ha : IntTy.toInt dhtI32 a = (a : Int) := toInt_i32_small (by omega)
  have h1 : IntTy.toInt dhtI32 1 = (1 : Int) := toInt_i32_small (by omega)
  have hif : (if 2147483648 ≤ a then (a : Int) - 4294967296 else (a : Int)) = (a : Int) := by omega
  have hif2 : (if 2147483648 ≤ a then ((a : Int) - 4294967296) * 2 else (a : Int) * 2) =
      ((a * 2 : Nat) : Int) := by omega
  rw [show evalBin .shl (some dhtI32) (.int dhtI32 a) (.int dhtI32 1) =
      evalBinInt .shl dhtI32 (.int dhtI32 a) (.int dhtI32 1) from rfl]
  rw [show evalBinInt .shl dhtI32 (.int dhtI32 a) (.int dhtI32 1) =
      (if (a : Int) < 0 then .ub else arith dhtI32 ((a : Int) * 2)) by
    simp [evalBinInt, binInt, intOf, isPtr, C.guard, ha, h1, hif]]
  rw [if_neg (by omega : ¬ (a : Int) < 0)]
  rw [show (a : Int) * 2 = ((a * 2 : Nat) : Int) by omega]
  change arith IntTy.i32 ((a * 2 : Nat) : Int) = .ok (.int IntTy.i32 (a * 2))
  rw [arith_i32_small (by omega : 0 ≤ ((a * 2 : Nat) : Int))
    (by omega : ((a * 2 : Nat) : Int) < 2147483648)]
  apply congrArg (fun v : Val => Res.ok v)
  apply congrArg (fun n => Val.int dhtI32 n)
  simpa [IntTy.i32] using (wrap_i32_ofNat h)

/-- One full loop-2 iteration: three row stores plus the code/k updates. -/
theorem dht_min_body_step (s : State) (ip i idx code k bb : Nat) (blk : List UInt8)
    (bits mn mx ptr : List Nat)
    (hmnlen : mn.length = 17) (hmxlen : mx.length = 17) (hptrlen : ptr.length = 17)
    (hlen : blk.length = 3328)
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl9 : s.locals 9 = some (.int dhtI32 i))
    (hl10 : s.locals 10 = some (.int dhtU8 idx))
    (hl11 : s.locals 11 = some (.int dhtI32 code))
    (hl12 : s.locals 12 = some (.int dhtU32 k))
    (hro : s.ro = false) (hinfo : s.mem ip = some blk)
    (hidx : idx < 8) (hi1 : 1 ≤ i) (hi16 : i ≤ 16)
    (hbb : bb = bits.getD (i - 1) 0)
    (hbbmem : byteAt blk (dhtBitsAddr idx (i - 1)) = bb)
    (hcode31 : code < 2147483648) (hk32 : k < 4294967296)
    (hcode16 : code < 65536) (hk16 : k < 32768)
    (hcodebb16 : code + bb < 65536)
    (hcode2 : code * 2 < 2147483648)
    (hcodebb2 : (code + bb) * 2 < 2147483648)
    (hkbb : k + bb < 4294967296) :
    let (code', k', mn', mx', ptr') := dhtStepArrays bb code k mn mx ptr i
    ExS Gen.prog s dhtMinBody .normal
      { s with
          mem := (s.mem.upd ip (dhtWriteRow blk (dhtMinAddr idx i) (dhtMaxAddr idx i)
            (dhtPtrAddr idx i) (mn'.getD i 0) (mx'.getD i 0) (ptr'.getD i 0))),
          locals := (s.locals.upd 11 (.int dhtI32 code')).upd 12 (.int dhtU32 k') } := by
  dsimp only
  let hbbNat : Nat := bb
  have hbb_lt : bb < 256 := by
    have := byteAt_lt blk (dhtBitsAddr idx (i - 1))
    rw [hbbmem] at this
    exact this
  have hbitsE : EvE Gen.prog s dhtBitsPrevLoad (.int dhtU8 bb) := by
    have hraw := dht_bits_prev_load (s := s) (ip := ip) (idx := idx) (i := i) (blk := blk)
      hinfo hl1 hl10 hl9 hlen hidx hi1 hi16
    simpa [hbbmem] using hraw
  have hcastBB : EvE Gen.prog s (.cast dhtU32 dhtBitsPrevLoad) (.int dhtU32 bb) :=
    EvE.cast hbitsE (dht_cast_u8_u32 hbb_lt)
  have hcondLe : EvE Gen.prog s dhtMinCond (boolVal true) := by
    refine EvE.bin (EvE.var hl9) (EvE.const _) ?_
    rw [bin_i32_le, toInt_i32_small (by omega : i < 2147483648),
      toInt_i32_small (by omega : 16 < 2147483648)]
    simp [show (i : Int) ≤ 16 from by omega]
  let aMn : Nat := dhtMinAddr idx i
  let aMx : Nat := dhtMaxAddr idx i
  let aPt : Nat := dhtPtrAddr idx i
  have hcapMn : 2480 + idx * 34 + i * 2 ≤ 3328 := by omega
  have hcapMx : 2752 + idx * 36 + i * 2 ≤ 3328 := by omega
  have hcapPt : 3040 + idx * 34 + i * 2 ≤ 3328 := by omega
  have hoffMn : aMn + 2 ≤ blk.length := by simp [aMn, dhtMinAddr, hlen]; omega
  have hoffMx : aMx + 2 ≤ blk.length := by simp [aMx, dhtMaxAddr, hlen]; omega
  have hoffPt : aPt + 2 ≤ blk.length := by simp [aPt, dhtPtrAddr, hlen]; omega
  have hAddrMn : EvE Gen.prog s dhtMinExpr (.ptr ip aMn) := by
    simpa [dhtMinExpr, dhtMinAddr, aMn] using
      (dht_field2_index (s := s) (ip := ip) (idx := idx) (i := i) (base := 2480) (stride := 34)
        (blk := blk) hinfo hl1 hl10 hl9 hlen hcapMn)
  have hAddrMx : EvE Gen.prog s dhtMaxExpr (.ptr ip aMx) := by
    simpa [dhtMaxExpr, dhtMaxAddr, aMx] using
      (dht_field2_index (s := s) (ip := ip) (idx := idx) (i := i) (base := 2752) (stride := 36)
        (blk := blk) hinfo hl1 hl10 hl9 hlen hcapMx)
  have hAddrPt : EvE Gen.prog s dhtPtrExpr (.ptr ip aPt) := by
    simpa [dhtPtrExpr, dhtPtrAddr, aPt] using
      (dht_field2_index (s := s) (ip := ip) (idx := idx) (i := i) (base := 3040) (stride := 34)
        (blk := blk) hinfo hl1 hl10 hl9 hlen hcapPt)
  by_cases hbb0 : bb = 0
  · have hCond : EvE Gen.prog s
        (.bin .eq (some dhtU32) (.cast dhtU32 dhtBitsPrevLoad) (.const (.int dhtU32 0)))
        (boolVal true) := by
      refine EvE.bin hcastBB (EvE.const _) ?_
      rw [bin_u32_eq]
      simp [hbb0]
    have hv0 : EvE Gen.prog s (.cast dhtU16 (.const (.int dhtU32 0))) (.int dhtU16 0) :=
      EvE.cast (EvE.const _) (dht_cast_u32_u16 (n := 0) (by omega))
    have hvF : EvE Gen.prog s (.cast dhtU16 (.const (.int dhtU32 65535))) (.int dhtU16 65535) :=
      EvE.cast (EvE.const _) (dht_cast_u32_u16 (n := 65535) (by omega))
    have hvNegUn : EvE Gen.prog s
        (.un .neg dhtI32 (.const (.int dhtI32 1))) (.int dhtI32 (IntTy.wrap dhtI32 (-1))) :=
      EvE.un (EvE.const (.int dhtI32 1)) dht_eval_neg_one_i32
    have hvNeg : EvE Gen.prog s
        (.cast dhtI16 (.un .neg dhtI32 (.const (.int dhtI32 1)))) (.int dhtI16 65535) :=
      EvE.cast hvNegUn dht_neg_one_i16
    have hsmemMn : store s.mem (.int dhtU16) (.ptr ip aMn) (.int dhtU16 0) =
        .ok (s.mem.upd ip ((blk.set aMn (0 % 256).toUInt8).set (aMn + 1) (0 / 256).toUInt8)) := by
      simpa using dht_store2_set dhtU16 rfl s.mem ip aMn 0 blk hinfo hoffMn (by omega)
    have hstMn : ExS Gen.prog s dhtStoreMinZero .normal
        { s with mem := s.mem.upd ip ((blk.set aMn (0 % 256).toUInt8).set (aMn + 1) (0 / 256).toUInt8) } := by
      dsimp [dhtStoreMinZero]
      exact ExS.store (p := Gen.prog) (s := s) (ty := .int dhtU16) (a := dhtMinExpr)
        (e := .cast dhtU16 (.const (.int dhtU32 0))) (pa := .ptr ip aMn) (v := .int dhtU16 0)
        (m' := s.mem.upd ip ((blk.set aMn (0 % 256).toUInt8).set (aMn + 1) (0 / 256).toUInt8))
        hAddrMn hv0 hro hsmemMn
    let blkA : List UInt8 := (blk.set aMn (0 % 256).toUInt8).set (aMn + 1) (0 / 256).toUInt8
    let sA := { s with mem := s.mem.upd ip blkA }
    have hinfoA : sA.mem ip = some blkA := by simp [sA, Mem.upd]
    have hlenA : blkA.length = 3328 := by simp [blkA, hlen]
    have hoffMxA : aMx + 2 ≤ blkA.length := by simpa [blkA, dhtMinAddr, dhtMaxAddr] using hoffMx
    have hAddrMxA : EvE Gen.prog sA dhtMaxExpr (.ptr ip aMx) := by
      simpa [dhtMaxExpr, dhtMaxAddr, aMx] using
        (dht_field2_index (s := sA) (ip := ip) (idx := idx) (i := i) (base := 2752) (stride := 36)
          (blk := blkA) hinfoA (by simpa [sA] using hl1) (by simpa [sA] using hl10)
          (by simpa [sA] using hl9) hlenA hcapMx)
    let blkBZ : List UInt8 := (blkA.set aMx (65535 % 256).toUInt8).set (aMx + 1) (65535 / 256).toUInt8
    have hsmemMx : store sA.mem (.int dhtU16) (.ptr ip aMx) (.int dhtU16 65535) =
        .ok (sA.mem.upd ip blkBZ) := by
      simpa [blkBZ] using dht_store2_set dhtU16 rfl sA.mem ip aMx 65535 blkA hinfoA hoffMxA (by omega)
    have hstMx : ExS Gen.prog sA dhtStoreMaxZero .normal { sA with mem := sA.mem.upd ip blkBZ } := by
      dsimp [dhtStoreMaxZero]
      exact ExS.store (p := Gen.prog) (s := sA) (ty := .int dhtU16) (a := dhtMaxExpr)
        (e := .cast dhtU16 (.const (.int dhtU32 65535))) (pa := .ptr ip aMx) (v := .int dhtU16 65535)
        (m' := sA.mem.upd ip blkBZ) hAddrMxA
        (EvE.cast (EvE.const _) (dht_cast_u32_u16 (n := 65535) (by omega)))
        (by simpa [sA] using hro) hsmemMx
    let sB := { sA with mem := sA.mem.upd ip blkBZ }
    have hinfoB : sB.mem ip = some blkBZ := by simp [sB, Mem.upd]
    have hlenBZ : blkBZ.length = 3328 := by simp [blkBZ, hlenA]
    have hoffPtB : aPt + 2 ≤ blkBZ.length := by simpa [blkBZ, blkA] using hoffPt
    have hAddrPtB : EvE Gen.prog sB dhtPtrExpr (.ptr ip aPt) := by
      simpa [dhtPtrExpr, dhtPtrAddr, aPt] using
        (dht_field2_index (s := sB) (ip := ip) (idx := idx) (i := i) (base := 3040) (stride := 34)
          (blk := blkBZ) hinfoB (by simpa [sB, sA] using hl1) (by simpa [sB, sA] using hl10)
          (by simpa [sB, sA] using hl9) hlenBZ hcapPt)
    let blkCZ : List UInt8 := (blkBZ.set aPt (65535 % 256).toUInt8).set (aPt + 1) (65535 / 256).toUInt8
    have hsmemPt : store sB.mem (.int dhtI16) (.ptr ip aPt) (.int dhtI16 65535) =
        .ok (sB.mem.upd ip blkCZ) := by
      simpa [blkCZ] using dht_store2_set dhtI16 rfl sB.mem ip aPt 65535 blkBZ hinfoB hoffPtB (by omega)
    have hstPt : ExS Gen.prog sB dhtStorePtrZero .normal { sB with mem := sB.mem.upd ip blkCZ } := by
      dsimp [dhtStorePtrZero]
      exact ExS.store (p := Gen.prog) (s := sB) (ty := .int dhtI16) (a := dhtPtrExpr)
        (e := .cast dhtI16 (.un .neg dhtI32 (.const (.int dhtI32 1)))) (pa := .ptr ip aPt)
        (v := .int dhtI16 65535) (m' := sB.mem.upd ip blkCZ)
        hAddrPtB
        (EvE.cast (EvE.un (EvE.const (.int dhtI32 1)) dht_eval_neg_one_i32) dht_neg_one_i16)
        (by simpa [sB, sA] using hro) hsmemPt
    let sC := { sB with mem := sB.mem.upd ip blkCZ }
    have hzero : ExS Gen.prog s dhtMinThenZero .normal sC := by
      dsimp [dhtMinThenZero]
      exact ExS.seq (p := Gen.prog) (s := s) (a := dhtStoreMinZero)
        (b := .seq dhtStoreMaxZero dhtStorePtrZero) (s1 := sA) (r := .normal) (s2 := sC)
        hstMn (ExS.seq (p := Gen.prog) (s := sA) (a := dhtStoreMaxZero) (b := dhtStorePtrZero)
          (s1 := sB) (r := .normal) (s2 := sC) hstMx hstPt)
    -- code << 1
    have hcI : EvE Gen.prog sC (.cast dhtI32 (.var 11)) (.int dhtI32 code) :=
      EvE.cast (EvE.var (by simpa [sC, sB, sA] using hl11)) (dht_cast_i32_i32 hcode31)
    have hshl : EvE Gen.prog sC
        (.bin .shl (some dhtI32) (.cast dhtI32 (.var 11)) (.const (.int dhtI32 1)))
        (.int dhtI32 (code * 2)) := EvE.bin hcI (EvE.const _) (dht_bin_i32_shl1 hcode2)
    have hshlE : EvE Gen.prog sC (.cast dhtI32 dhtShlCodeExpr) (.int dhtI32 (code * 2)) :=
      EvE.cast hshl (dht_cast_i32_i32 (by omega))
    have hShl : ExS Gen.prog sC dhtShlCode .normal
        { sC with locals := sC.locals.upd 11 (.int dhtI32 (code * 2)) } := by
      dsimp [dhtShlCode]
      exact ExS.set hshlE
    -- assemble
    have hInner : ExS Gen.prog s dhtMinInner .normal sC := by
      dsimp [dhtMinInner]
      exact ExS.ite (p := Gen.prog) (s := s)
        (c := .bin .eq (some dhtU32) (.cast dhtU32 dhtBitsPrevLoad) (.const (.int dhtU32 0)))
        (a := dhtMinThenZero) (b := dhtMinThenNonzero) (vc := boolVal true) (bc := true)
        (r := .normal) (s' := sC) hCond (truthy_boolVal true) hzero
    dsimp [dhtMinBody]
    have hThen : ExS Gen.prog s (.seq dhtMinInner dhtShlCode) .normal
        { sC with locals := sC.locals.upd 11 (.int dhtI32 (code * 2)) } :=
      ExS.seq (p := Gen.prog) (s := s) (a := dhtMinInner) (b := dhtShlCode)
        (s1 := sC) (r := .normal) (s2 := { sC with locals := sC.locals.upd 11 (.int dhtI32 (code * 2)) })
        hInner hShl
    have hstep : ExS Gen.prog s dhtMinBody .normal
        { sC with locals := sC.locals.upd 11 (.int dhtI32 (code * 2)) } :=
      ExS.ite (p := Gen.prog) (s := s) (c := dhtMinCond) (a := .seq dhtMinInner dhtShlCode) (b := .brk)
        (vc := boolVal true) (bc := true) (r := .normal)
        (s' := { sC with locals := sC.locals.upd 11 (.int dhtI32 (code * 2)) })
        hcondLe (truthy_boolVal true) hThen
    simp only [dhtStepArrays, hbb0, ↓reduceIte]
    rw [show (s.locals.upd 11 (.int dhtI32 (code * 2))).upd 12 (.int dhtU32 k) =
        s.locals.upd 11 (.int dhtI32 (code * 2)) by
      funext j
      by_cases h11' : j = 11
      · subst j; simp [Locals.upd]
      · by_cases h12' : j = 12
        · subst j; simp [Locals.upd, hl12]
        · simp [Locals.upd, h11', h12']]
    simpa [dhtMinBody, sC, sB, sA, blkCZ, blkBZ, blkA, dhtStepArrays, hbb0, dhtWriteRow,
      dhtMinAddr, dhtMaxAddr, dhtPtrAddr, aMn, aMx, aPt, List.getElem?_set,
      List.getD_eq_getElem?_getD, hmnlen, hmxlen, hptrlen, (by omega : i < 17),
      Locals.upd, hl9, hl10, hl11, hl12] using hstep
  · -- nonzero branch
    have hbbpos : 0 < bb := by omega
    have hi17 : i < 17 := by omega
    have hCond : EvE Gen.prog s
        (.bin .eq (some dhtU32) (.cast dhtU32 dhtBitsPrevLoad) (.const (.int dhtU32 0)))
        (boolVal false) := by
      refine EvE.bin hcastBB (EvE.const _) ?_
      rw [bin_u32_eq]
      simp [hbb0]
    have hvPt : EvE Gen.prog s (.cast dhtI16 (.var 12)) (.int dhtI16 k) :=
      EvE.cast (EvE.var hl12) (dht_cast_u32_i16 hk16)
    have hsmemPt : store s.mem (.int dhtI16) (.ptr ip aPt) (.int dhtI16 k) =
        .ok (s.mem.upd ip ((blk.set aPt ((k % 256).toUInt8)).set (aPt + 1) ((k / 256).toUInt8))) := by
      simpa using dht_store2_set dhtI16 rfl s.mem ip aPt k blk hinfo hoffPt (by omega)
    have hstPt : ExS Gen.prog s dhtStorePtrNz .normal
        { s with mem := s.mem.upd ip ((blk.set aPt ((k % 256).toUInt8)).set (aPt + 1) ((k / 256).toUInt8)) } := by
      dsimp [dhtStorePtrNz]
      exact ExS.store (p := Gen.prog) (s := s) (ty := .int dhtI16) (a := dhtPtrExpr)
        (e := .cast dhtI16 (.var 12)) (pa := .ptr ip aPt) (v := .int dhtI16 k)
        (m' := s.mem.upd ip ((blk.set aPt ((k % 256).toUInt8)).set (aPt + 1) ((k / 256).toUInt8)))
        hAddrPt hvPt hro hsmemPt
    let blkA' : List UInt8 := (blk.set aPt ((k % 256).toUInt8)).set (aPt + 1) ((k / 256).toUInt8)
    let sA := { s with mem := s.mem.upd ip blkA' }
    have hinfoA : sA.mem ip = some blkA' := by simp [sA, Mem.upd]
    have hlenA' : blkA'.length = 3328 := by simp [blkA', hlen]
    have hoffMnA : aMn + 2 ≤ blkA'.length := by simpa [blkA'] using hoffMn
    have hAddrMnA : EvE Gen.prog sA dhtMinExpr (.ptr ip aMn) := by
      simpa [dhtMinExpr, dhtMinAddr, aMn] using
        (dht_field2_index (s := sA) (ip := ip) (idx := idx) (i := i) (base := 2480) (stride := 34)
          (blk := blkA') hinfoA (by simpa [sA] using hl1) (by simpa [sA] using hl10)
          (by simpa [sA] using hl9) hlenA' hcapMn)
    have hvCode : EvE Gen.prog sA (.cast dhtU16 (.var 11)) (.int dhtU16 code) :=
      EvE.cast (EvE.var (by simpa [sA] using hl11)) (dht_cast_i32_u16 hcode16)
    let blkB : List UInt8 := (blkA'.set aMn ((code % 256).toUInt8)).set (aMn + 1) ((code / 256).toUInt8)
    have hsmemMn : store sA.mem (.int dhtU16) (.ptr ip aMn) (.int dhtU16 code) =
        .ok (sA.mem.upd ip blkB) := by
      simpa [blkB] using dht_store2_set dhtU16 rfl sA.mem ip aMn code blkA' hinfoA hoffMnA (by omega)
    have hstMn : ExS Gen.prog sA dhtStoreMinNz .normal
        { sA with mem := sA.mem.upd ip blkB } := by
      dsimp [dhtStoreMinNz]
      exact ExS.store (p := Gen.prog) (s := sA) (ty := .int dhtU16) (a := dhtMinExpr)
        (e := .cast dhtU16 (.var 11)) (pa := .ptr ip aMn) (v := .int dhtU16 code)
        (m' := sA.mem.upd ip blkB) hAddrMnA hvCode (by simpa [sA] using hro) hsmemMn
    let sB := { sA with mem := sA.mem.upd ip blkB }
    have hbitsBbyte : byteAt blkB (dhtBitsAddr idx (i - 1)) = bb := by
      dsimp [blkB]
      rw [dht_set2_byteAt_ne blkA' aMn (dhtBitsAddr idx (i - 1)) code
        (by simp [blkA', dhtBitsAddr, hlen]; omega) (by simp [aMn, dhtMinAddr, dhtBitsAddr]; omega)]
      dsimp [blkA']
      rw [dht_set2_byteAt_ne blk aPt (dhtBitsAddr idx (i - 1)) k
        (by simp [dhtBitsAddr, hlen]; omega) (by simp [aPt, dhtPtrAddr, dhtBitsAddr]; omega)]
      exact hbbmem
    have hbitsOn : ∀ (sX : State), sX.mem ip = some blkB →
        sX.locals 1 = some (.ptr ip 0) → sX.locals 10 = some (.int dhtU8 idx) →
        sX.locals 9 = some (.int dhtI32 i) →
        EvE Gen.prog sX dhtBitsPrevLoad (.int dhtU8 bb) := by
      intro sX hX hl1X hl10X hl9X
      have hb := dht_bits_prev_load (s := sX) (ip := ip) (idx := idx) (i := i) (blk := blkB)
        hX hl1X hl10X hl9X (by simp [blkB, blkA', hlen]) hidx hi1 hi16
      simpa [hbitsBbyte] using hb
    have hbitsB : EvE Gen.prog sB dhtBitsPrevLoad (.int dhtU8 bb) :=
      hbitsOn sB (by simp [sB, sA, blkB, Mem.upd]) (by simpa [sB, sA] using hl1)
        (by simpa [sB, sA] using hl10) (by simpa [sB, sA] using hl9)
    have hcastBBB : EvE Gen.prog sB (.cast dhtI32 dhtBitsPrevLoad) (.int dhtI32 bb) :=
      EvE.cast hbitsB (dht_cast_u8_i32 hbb_lt)
    have hsubBBraw : EvE Gen.prog sB
        (.bin .sub (some dhtI32) (.cast dhtI32 dhtBitsPrevLoad) (.const (.int dhtI32 1)))
        (.int dhtI32 (bb - 1)) :=
      EvE.bin hcastBBB (EvE.const _) (dht_sub_one_i32 hbbpos (by omega))
    have hsubBB : EvE Gen.prog sB
        (.cast dhtI32 (.bin .sub (some dhtI32) (.cast dhtI32 dhtBitsPrevLoad)
          (.const (.int dhtI32 1)))) (.int dhtI32 (bb - 1)) :=
      EvE.cast hsubBBraw (dht_cast_i32_i32 (by omega))
    have hcB : EvE Gen.prog sB (.cast dhtI32 (.var 11)) (.int dhtI32 code) :=
      EvE.cast (EvE.var (by simpa [sB, sA] using hl11)) (dht_cast_i32_i32 hcode31)
    have hadd1 : EvE Gen.prog sB
        (.bin .add (some dhtI32) (.cast dhtI32 (.var 11))
          (.cast dhtI32 (.bin .sub (some dhtI32) (.cast dhtI32 dhtBitsPrevLoad)
            (.const (.int dhtI32 1))))) (.int dhtI32 (code + (bb - 1))) := by
      refine EvE.bin hcB hsubBB ?_
      exact dht_bin_i32_add3 hcode31 (by omega) (by omega)
    have hset1E : EvE Gen.prog sB
        (.cast dhtI32 (.bin .add (some dhtI32) (.cast dhtI32 (.var 11))
          (.cast dhtI32 (.bin .sub (some dhtI32) (.cast dhtI32 dhtBitsPrevLoad)
            (.const (.int dhtI32 1)))))) (.int dhtI32 (code + bb - 1)) := by
      simpa [Nat.add_sub_assoc hbbpos] using EvE.cast hadd1 (dht_cast_i32_i32 (by omega))
    have hset1 : ExS Gen.prog sB dhtSetCodeAdd1 .normal
        { sB with locals := sB.locals.upd 11 (.int dhtI32 (code + bb - 1)) } := by
      dsimp [dhtSetCodeAdd1]
      exact ExS.set hset1E
    let sC := { sB with locals := sB.locals.upd 11 (.int dhtI32 (code + bb - 1)) }
    have hinfoC : sC.mem ip = some blkB := by simpa [sC] using (show sB.mem ip = some blkB by simp [sB, sA, blkB, Mem.upd])
    have hAddrMxC : EvE Gen.prog sC dhtMaxExpr (.ptr ip aMx) := by
      simpa [dhtMaxExpr, dhtMaxAddr, aMx] using
        (dht_field2_index (s := sC) (ip := ip) (idx := idx) (i := i) (base := 2752) (stride := 36)
          (blk := blkB) hinfoC (by simpa [sC, sB, sA] using hl1)
          (by simpa [sC, sB, sA] using hl10) (by simpa [sC, sB, sA] using hl9)
          (by simp [blkB, blkA', hlen]) hcapMx)
    have hvMxE : EvE Gen.prog sC (.cast dhtU16 (.var 11)) (.int dhtU16 (code + bb - 1)) :=
      EvE.cast (EvE.var (by simpa [sC] using (show sB.locals 11 = some (.int dhtI32 (code + bb - 1)) by simp [sB]))) (dht_cast_i32_u16 (by omega))
    let blkC' : List UInt8 := (blkB.set aMx ((code + bb - 1) % 256).toUInt8).set (aMx + 1) ((code + bb - 1) / 256).toUInt8
    have hoffMxB : aMx + 2 ≤ blkB.length := by simpa [blkB, blkA'] using hoffMx
    have hsmemMx : store sC.mem (.int dhtU16) (.ptr ip aMx) (.int dhtU16 (code + bb - 1)) =
        .ok (sC.mem.upd ip blkC') := by
      simpa [blkC'] using dht_store2_set dhtU16 rfl sC.mem ip aMx (code + bb - 1) blkB hinfoC hoffMxB (by omega)
    have hstMx : ExS Gen.prog sC dhtStoreMaxNz .normal
        { sC with mem := sC.mem.upd ip blkC' } := by
      dsimp [dhtStoreMaxNz]
      exact ExS.store (p := Gen.prog) (s := sC) (ty := .int dhtU16) (a := dhtMaxExpr)
        (e := .cast dhtU16 (.var 11)) (pa := .ptr ip aMx) (v := .int dhtU16 (code + bb - 1))
        (m' := sC.mem.upd ip blkC') hAddrMxC hvMxE (by simpa [sC, sB, sA] using hro) hsmemMx
    let sD := { sC with mem := sC.mem.upd ip blkC' }
    have hcD : EvE Gen.prog sD (.cast dhtI32 (.var 11)) (.int dhtI32 (code + bb - 1)) :=
      EvE.cast (EvE.var (by simp [sD, sC])) (dht_cast_i32_i32 (by omega))
    have hadd2 : EvE Gen.prog sD
        (.bin .add (some dhtI32) (.cast dhtI32 (.var 11)) (.const (.int dhtI32 1)))
        (.int dhtI32 (code + bb)) :=
      EvE.bin hcD (EvE.const _) (by
        have h := dht_bin_i32_add3 (a := code + bb - 1) (b := 1)
          (by omega) (by omega) (by omega)
        simpa [show code + bb - 1 + 1 = code + bb by omega] using h)
    have hset2 : ExS Gen.prog sD dhtSetCodeInc .normal
        { sD with locals := sD.locals.upd 11 (.int dhtI32 (code + bb)) } := by
      dsimp [dhtSetCodeInc]
      exact ExS.set (EvE.cast hadd2 (dht_cast_i32_i32 (by omega)))
    let sE := { sD with locals := sD.locals.upd 11 (.int dhtI32 (code + bb)) }
    have hcE : EvE Gen.prog sE (.cast dhtU32 (.var 12)) (.int dhtU32 k) :=
      EvE.cast (EvE.var (by simpa [sE, sD, sC, sB, sA] using hl12)) (u32_u32_cast k (by omega))
    have hbitsCbyte : byteAt blkC' (dhtBitsAddr idx (i - 1)) = bb := by
      dsimp [blkC']
      rw [dht_set2_byteAt_ne blkB aMx (dhtBitsAddr idx (i - 1)) (code + bb - 1)
        (by simp [blkB, blkA', dhtBitsAddr, hlen]; omega)
        (by simp [aMx, dhtMaxAddr, dhtBitsAddr]; omega)]
      exact hbitsBbyte
    have hbitsOnC : ∀ (sX : State), sX.mem ip = some blkC' →
        sX.locals 1 = some (.ptr ip 0) → sX.locals 10 = some (.int dhtU8 idx) →
        sX.locals 9 = some (.int dhtI32 i) →
        EvE Gen.prog sX dhtBitsPrevLoad (.int dhtU8 bb) := by
      intro sX hX hl1X hl10X hl9X
      have hb := dht_bits_prev_load (s := sX) (ip := ip) (idx := idx) (i := i) (blk := blkC')
        hX hl1X hl10X hl9X (by simp [blkC', blkB, blkA', hlen]) hidx hi1 hi16
      simpa [hbitsCbyte] using hb
    have hbbE : EvE Gen.prog sE (.cast dhtU32 (.cast dhtU32 dhtBitsPrevLoad)) (.int dhtU32 bb) :=
      EvE.cast (EvE.cast (hbitsOnC sE (by simp [sE, sD, sC]) (by simpa [sE, sD, sC, sB, sA] using hl1)
        (by simpa [sE, sD, sC, sB, sA] using hl10) (by simpa [sE, sD, sC, sB, sA] using hl9))
        (dht_cast_u8_u32 hbb_lt)) (u32_u32_cast bb (by omega))
    have hkadd : EvE Gen.prog sE
        (.bin .add (some dhtU32) (.cast dhtU32 (.var 12))
          (.cast dhtU32 (.cast dhtU32 dhtBitsPrevLoad))) (.int dhtU32 (k + bb)) :=
      EvE.bin hcE hbbE (dht_bin_u32_add2 hkbb)
    have hsetK : ExS Gen.prog sE dhtSetKAdd .normal
        { sE with locals := sE.locals.upd 12 (.int dhtU32 (k + bb)) } := by
      dsimp [dhtSetKAdd]
      exact ExS.set (EvE.cast hkadd (u32_u32_cast (k + bb) (by omega)))
    let sF := { sE with locals := sE.locals.upd 12 (.int dhtU32 (k + bb)) }
    have hcF : EvE Gen.prog sF (.cast dhtI32 (.var 11)) (.int dhtI32 (code + bb)) :=
      EvE.cast (EvE.var (by simp [sF, sE])) (dht_cast_i32_i32 (by omega))
    have hshlF : EvE Gen.prog sF dhtShlCodeExpr (.int dhtI32 ((code + bb) * 2)) :=
      EvE.bin hcF (EvE.const _) (dht_bin_i32_shl1 hcodebb2)
    have hshlFE : EvE Gen.prog sF (.cast dhtI32 dhtShlCodeExpr) (.int dhtI32 ((code + bb) * 2)) :=
      EvE.cast hshlF (dht_cast_i32_i32 (by omega))
    have hShlF : ExS Gen.prog sF dhtShlCode .normal
        { sF with locals := sF.locals.upd 11 (.int dhtI32 ((code + bb) * 2)) } :=
      ExS.set hshlFE
    have hnzInner : ExS Gen.prog s dhtMinThenNonzero .normal sF := by
      dsimp [dhtMinThenNonzero]
      exact ExS.seq (p := Gen.prog) (s := s) (a := dhtStorePtrNz)
        (b := .seq dhtStoreMinNz (.seq dhtSetCodeAdd1
          (.seq dhtStoreMaxNz (.seq dhtSetCodeInc dhtSetKAdd))))
        (s1 := sA) (r := .normal) (s2 := sF) hstPt
        (ExS.seq (p := Gen.prog) (s := sA) (a := dhtStoreMinNz)
          (b := .seq dhtSetCodeAdd1 (.seq dhtStoreMaxNz (.seq dhtSetCodeInc dhtSetKAdd)))
          (s1 := sB) (r := .normal) (s2 := sF) hstMn
          (ExS.seq (p := Gen.prog) (s := sB) (a := dhtSetCodeAdd1)
            (b := .seq dhtStoreMaxNz (.seq dhtSetCodeInc dhtSetKAdd))
            (s1 := sC) (r := .normal) (s2 := sF) hset1
            (ExS.seq (p := Gen.prog) (s := sC) (a := dhtStoreMaxNz)
              (b := .seq dhtSetCodeInc dhtSetKAdd)
              (s1 := sD) (r := .normal) (s2 := sF) hstMx
              (ExS.seq (p := Gen.prog) (s := sD) (a := dhtSetCodeInc) (b := dhtSetKAdd)
                (s1 := sE) (r := .normal) (s2 := sF) hset2 hsetK))))
    have hNZ : ExS Gen.prog s dhtMinInner .normal sF := by
      dsimp [dhtMinInner]
      exact ExS.ite (p := Gen.prog) (s := s)
        (c := .bin .eq (some dhtU32) (.cast dhtU32 dhtBitsPrevLoad) (.const (.int dhtU32 0)))
        (a := dhtMinThenZero) (b := dhtMinThenNonzero) (vc := boolVal false) (bc := false)
        (r := .normal) (s' := sF) hCond (truthy_boolVal false) hnzInner
    have hThenF : ExS Gen.prog s (.seq dhtMinInner dhtShlCode) .normal
        { sF with locals := sF.locals.upd 11 (.int dhtI32 ((code + bb) * 2)) } :=
      ExS.seq (p := Gen.prog) (s := s) (a := dhtMinInner) (b := dhtShlCode)
        (s1 := sF) (r := .normal)
        (s2 := { sF with locals := sF.locals.upd 11 (.int dhtI32 ((code + bb) * 2)) })
        hNZ hShlF
    have hstepF : ExS Gen.prog s dhtMinBody .normal
        { sF with locals := sF.locals.upd 11 (.int dhtI32 ((code + bb) * 2)) } :=
      ExS.ite (p := Gen.prog) (s := s) (c := dhtMinCond)
        (a := .seq dhtMinInner dhtShlCode) (b := .brk)
        (vc := boolVal true) (bc := true) (r := .normal)
        (s' := { sF with locals := sF.locals.upd 11 (.int dhtI32 ((code + bb) * 2)) })
        hcondLe (truthy_boolVal true) hThenF
    simp only [dhtStepArrays, hbb0, ↓reduceIte]
    have hblkN : blkC' = dhtWriteRow blk aMn aMx aPt code (code + bb - 1) k := by
      dsimp [blkC', blkB, blkA', dhtWriteRow]
      have hs1 := dht_set2_comm blk aPt aMn k code
        (by simp [aPt, dhtPtrAddr, aMn, dhtMinAddr] <;> omega)
        (by simp [aPt, dhtPtrAddr, aMn, dhtMinAddr] <;> omega)
        (by simp [aPt, dhtPtrAddr, aMn, dhtMinAddr] <;> omega)
        (by simp [aPt, dhtPtrAddr, aMn, dhtMinAddr] <;> omega)
      have hs2 := dht_set2_comm
        ((blk.set aMn ((code % 256).toUInt8)).set (aMn + 1) ((code / 256).toUInt8))
        aPt aMx k (code + bb - 1)
        (by simp [aPt, dhtPtrAddr, aMx, dhtMaxAddr] <;> omega)
        (by simp [aPt, dhtPtrAddr, aMx, dhtMaxAddr] <;> omega)
        (by simp [aPt, dhtPtrAddr, aMx, dhtMaxAddr] <;> omega)
        (by simp [aPt, dhtPtrAddr, aMx, dhtMaxAddr] <;> omega)
      rw [hs1, hs2]
    rw [show (s.locals.upd 11 (.int dhtI32 ((code + bb) * 2))).upd 12 (.int dhtU32 (k + bb)) =
        ((s.locals.upd 11 (.int dhtI32 (code + bb))).upd 12 (.int dhtU32 (k + bb))).upd 11
          (.int dhtI32 ((code + bb) * 2)) by
      funext j
      by_cases h11' : j = 11
      · subst j; simp [Locals.upd]
      · by_cases h12' : j = 12
        · subst j; simp [Locals.upd]
        · simp [Locals.upd, h11', h12']]
    simpa [dhtMinBody, sF, sE, sD, sC, sB, sA, blkB, blkC', blkA', dhtStepArrays, hbb0, dhtWriteRow,
      Nat.add_sub_assoc hbbpos, dhtMinAddr, dhtMaxAddr, dhtPtrAddr, aMn, aMx, aPt,
      hmnlen, hmxlen, hptrlen, List.getElem?_set, List.getD_eq_getElem?_getD,
      Locals.upd, hi17, hblkN] using hstepF


/-! ### Fuel induction for the min/max build loop -/

/-- Block after writing Huffman rows `1 .. i` for table `idx`. -/
def dhtWriteRows (blk : List UInt8) (idx i : Nat)
    (mn mx ptr : List Nat) : List UInt8 :=
  (List.range i).foldl (fun b j =>
    let j1 := j + 1
    dhtWriteRow b (dhtMinAddr idx j1) (dhtMaxAddr idx j1) (dhtPtrAddr idx j1)
      (mn.getD j1 0) (mx.getD j1 0) (ptr.getD j1 0)) blk

private theorem dhtWriteRow_length (blk : List UInt8) (a b c mn mx pt : Nat) :
    (dhtWriteRow blk a b c mn mx pt).length = blk.length := by
  simp [dhtWriteRow]

private theorem dhtWriteRows_length (blk : List UInt8) (idx n : Nat)
    (mn mx ptr : List Nat) : (dhtWriteRows blk idx n mn mx ptr).length = blk.length := by
  induction n with
  | zero => simp [dhtWriteRows]
  | succ n ih =>
      rw [show dhtWriteRows blk idx (n + 1) mn mx ptr =
        dhtWriteRow (dhtWriteRows blk idx n mn mx ptr)
          (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
          (mn.getD (n + 1) 0) (mx.getD (n + 1) 0) (ptr.getD (n + 1) 0) by
        simp [dhtWriteRows, List.range_succ]]
      simp [dhtWriteRow_length, ih]

private theorem dhtWriteRows_succ (blk : List UInt8) (idx n : Nat)
    (mn mx ptr : List Nat) :
    dhtWriteRows blk idx (n + 1) mn mx ptr =
      dhtWriteRow (dhtWriteRows blk idx n mn mx ptr)
        (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
        (mn.getD (n + 1) 0) (mx.getD (n + 1) 0) (ptr.getD (n + 1) 0) := by
  simp [dhtWriteRows, List.range_succ]

private theorem dhtWriteRows_eq_of_prefix (blk : List UInt8) (idx n : Nat)
    (mn mx ptr mn' mx' ptr' : List Nat)
    (h : ∀ j, j ≤ n → mn.getD j 0 = mn'.getD j 0 ∧ mx.getD j 0 = mx'.getD j 0 ∧
      ptr.getD j 0 = ptr'.getD j 0) :
    dhtWriteRows blk idx n mn mx ptr = dhtWriteRows blk idx n mn' mx' ptr' := by
  induction n with
  | zero => simp [dhtWriteRows]
  | succ n ih =>
      rw [dhtWriteRows_succ, dhtWriteRows_succ]
      rw [ih (fun j hj => h j (by omega))]
      have hv := h (n + 1) (by omega)
      rw [hv.1, hv.2.1, hv.2.2]

private theorem dht_write_row_bits_ne (blk : List UInt8) (idx i j : Nat)
    (hidx : idx < 8) (hi : i ≤ 16) (hj : j < 16) (hlen : blk.length = 3328)
    (mn mx pt : Nat) :
    byteAt (dhtWriteRow blk (dhtMinAddr idx i) (dhtMaxAddr idx i) (dhtPtrAddr idx i) mn mx pt)
      (dhtBitsAddr idx j) = byteAt blk (dhtBitsAddr idx j) := by
  dsimp [dhtWriteRow]
  repeat' rw [dht_set_byteAt_ne (blk := _) (base := _) (j := dhtBitsAddr idx j)
    (v := _) (by simp [dhtBitsAddr, hlen]; omega)
    (by simp [dhtBitsAddr, dhtMinAddr, dhtMaxAddr, dhtPtrAddr]; omega)]

private theorem dht_write_rows_bits (blk0 : List UInt8) (idx n j : Nat)
    (mn mx ptr : List Nat) (hidx : idx < 8) (hn : n ≤ 16) (hj : j < 16)
    (hlen : blk0.length = 3328) :
    byteAt (dhtWriteRows blk0 idx n mn mx ptr) (dhtBitsAddr idx j) =
      byteAt blk0 (dhtBitsAddr idx j) := by
  induction n with
  | zero => simp [dhtWriteRows]
  | succ n ih =>
      rw [show dhtWriteRows blk0 idx (n + 1) mn mx ptr =
        dhtWriteRow (dhtWriteRows blk0 idx n mn mx ptr)
          (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
          (mn.getD (n + 1) 0) (mx.getD (n + 1) 0) (ptr.getD (n + 1) 0) by
        simp [dhtWriteRows, List.range_succ]]
      rw [dht_write_row_bits_ne _ idx (n + 1) j hidx (by omega) hj
        (by simpa [dhtWriteRows_length] using hlen)
        (mn.getD (n + 1) 0) (mx.getD (n + 1) 0) (ptr.getD (n + 1) 0)]
      exact ih (by omega)

/-- Bundled invariant; `s` and `blk` are fields so the induction hypothesis is
    stated for an arbitrary starting state and block. -/
structure DhtMinInv (m : Mem) (bd ip off p idx : Nat) (d : List UInt8)
    (bits : List Nat) (blkOrig : List UInt8) (i code k f : Nat)
    (mn mx ptr mnF mxF ptrF : List Nat) where
  s : State
  blk : List UInt8
  hro : s.ro = false
  hl0 : s.locals 0 = some (.ptr bd 0)
  hl1 : s.locals 1 = some (.ptr ip 0)
  hl2 : s.locals 2 = some (.int dhtU64 off)
  hl4 : s.locals 4 = some (.int dhtU64 p)
  hl9 : s.locals 9 = some (.int dhtI32 i)
  hl10 : s.locals 10 = some (.int dhtU8 idx)
  hl11 : s.locals 11 = some (.int dhtI32 code)
  hl12 : s.locals 12 = some (.int dhtU32 k)
  hmem : ∀ j, j ≠ ip → s.mem j = m j
  hinfo : s.mem ip = some blk
  hlen : blk.length = 3328
  hbitsMem : ∀ j, j < 16 → byteAt blk (dhtBitsAddr idx j) = bits.getD j 0
  hblk : blk = dhtWriteRows blkOrig idx (i - 1) mn mx ptr
  hmnlen : mn.length = 17
  hmxlen : mx.length = 17
  hptrlen : ptr.length = 17
  hcode16 : i ≤ 16 → code ≤ 65535
  hk8 : k ≤ 256
  hbuild : dhtBuildNat bits f i code k mn mx ptr = (mnF, mxF, ptrF)

theorem dht_min_loop_exs (m : Mem) (bd ip off p pBits idx : Nat) (d : List UInt8)
    (bits : List Nat) (blkOrig : List UInt8)
    (hmd : m bd = some d)
    (hlen_d : d.length < 18446744073709551616)
    (hsrc : off + p + 16 ≤ d.length)
    (hoffpi : off + p + 16 < 18446744073709551616)
    (hidx : idx < 8) (hbdne : bd ≠ ip)
    (hbitsSrc : ∀ j, j < 16 → bits.getD j 0 = byteAt d (off + pBits + j))
    (hbitsLt : ∀ j, j < 16 → bits.getD j 0 < 256)
    (hbound : ∀ (c kk bb : Nat), c ≤ 65535 → kk ≤ 256 → bb < 256 →
      c + bb ≤ 65535 ∧ (c + bb) * 2 ≤ 65535 ∧ c * 2 ≤ 65535 ∧ kk + bb ≤ 256)
    (hlenOrig : blkOrig.length = 3328)
    (i code k f : Nat) (hif : i + f = 17) (hi1 : 1 ≤ i) (hi17 : i ≤ 17)
    (mn mx ptr mnF mxF ptrF : List Nat)
    (inv : DhtMinInv m bd ip off p idx d bits blkOrig i code k f mn mx ptr mnF mxF ptrF) :
    ∃ s' codeF kF, ExS Gen.prog inv.s Gen.ni_jpeg_header_dht_loop2 .normal s' ∧
      s'.locals 9 = some (.int dhtI32 17) ∧
      s'.locals 11 = some (.int dhtI32 codeF) ∧
      s'.locals 12 = some (.int dhtU32 kF) ∧
      s'.mem ip = some (dhtWriteRows blkOrig idx 16 mnF mxF ptrF) ∧
      (∀ j, j ≠ ip → s'.mem j = m j) := by
  induction f generalizing i code k mn mx ptr with
  | zero =>
      have hi17eq : i = 17 := by omega
      subst i
      have hEq : (mn, mx, ptr) = (mnF, mxF, ptrF) := by
        simpa [dhtBuildNat] using inv.hbuild
      rcases hEq with ⟨rfl, rfl, rfl⟩
      have hcF : EvE Gen.prog inv.s dhtMinCond (boolVal false) := by
        refine EvE.bin (EvE.var inv.hl9) (EvE.const _) ?_
        rw [bin_i32_le, toInt_i32_small (by omega : 17 < 2147483648),
          toInt_i32_small (by omega : 16 < 2147483648)]
        simp
      have hBodyF : ExS Gen.prog inv.s dhtMinBody .brk inv.s := by
        dsimp [dhtMinBody]
        exact ExS.ite (p := Gen.prog) (s := inv.s) (c := dhtMinCond)
          (a := .seq dhtMinInner dhtShlCode) (b := .brk)
          (vc := boolVal false) (bc := false) (r := .brk) (s' := inv.s)
          hcF (truthy_boolVal false) ExS.brk
      refine ⟨inv.s, code, k, ?_, inv.hl9, inv.hl11, inv.hl12, ?_, inv.hmem⟩
      · change ExS Gen.prog inv.s dhtMinLoop .normal inv.s
        exact ExS.loop_brk (p := Gen.prog) (s := inv.s) (body := dhtMinBody)
          (step := dhtStep) (s1 := inv.s) hBodyF
      · simpa [DhtMinInv.hblk inv] using inv.hinfo
  | succ f ih =>
      have hi16' : i ≤ 16 := by omega
      have hbb_lt : (bits.getD (i - 1) 0) < 256 := hbitsLt (i - 1) (by omega)
      have hbnd := hbound code k (bits.getD (i - 1) 0) (inv.hcode16 hi16') inv.hk8 hbb_lt
      have hb1 : code + (bits.getD (i - 1) 0) ≤ 65535 := hbnd.1
      have hb2 : (code + (bits.getD (i - 1) 0)) * 2 ≤ 65535 := hbnd.2.1
      have hb3 : code * 2 ≤ 65535 := hbnd.2.2.1
      have hb4 : k + (bits.getD (i - 1) 0) ≤ 256 := hbnd.2.2.2
      have hbSum : code + (bits.getD (i - 1) 0) < 65536 := by omega
      have hbMul : (code + (bits.getD (i - 1) 0)) * 2 < 2147483648 := by omega
      have hbK : k + (bits.getD (i - 1) 0) < 4294967296 := by omega
      have hcode2 : code * 2 < 2147483648 := by omega
      have hbbmem : byteAt inv.blk (dhtBitsAddr idx (i - 1)) = (bits.getD (i - 1) 0) :=
        inv.hbitsMem (i - 1) (by omega)
      have hstep := dht_min_body_step inv.s ip i idx code k (bits.getD (i - 1) 0) inv.blk bits mn mx ptr
        inv.hmnlen inv.hmxlen inv.hptrlen inv.hlen inv.hl1 inv.hl9 inv.hl10
        inv.hl11 inv.hl12 inv.hro inv.hinfo hidx hi1 hi16' (by rfl) hbbmem
        (by omega) (by omega) (by omega) (by omega) hbSum hcode2 hbMul hbK
      let code' : Nat := (dhtStepArrays (bits.getD (i - 1) 0) code k mn mx ptr i).1
      let k' : Nat := (dhtStepArrays (bits.getD (i - 1) 0) code k mn mx ptr i).2.1
      let mn' : List Nat := (dhtStepArrays (bits.getD (i - 1) 0) code k mn mx ptr i).2.2.1
      let mx' : List Nat := (dhtStepArrays (bits.getD (i - 1) 0) code k mn mx ptr i).2.2.2.1
      let ptr' : List Nat := (dhtStepArrays (bits.getD (i - 1) 0) code k mn mx ptr i).2.2.2.2
      let blk1 : List UInt8 := dhtWriteRow inv.blk (dhtMinAddr idx i) (dhtMaxAddr idx i)
        (dhtPtrAddr idx i) (mn'.getD i 0) (mx'.getD i 0) (ptr'.getD i 0)
      let s1 : State := State.mk
        ((inv.s.locals.upd 11 (.int dhtI32 code')).upd 12 (.int dhtU32 k'))
        (inv.s.mem.upd ip blk1) inv.s.ro
      have hstep1 : ExS Gen.prog inv.s dhtMinBody .normal s1 := by
        simpa [s1, blk1, code', k', mn', mx', ptr', dhtStepArrays] using hstep
      have hl9_1 : s1.locals 9 = some (.int dhtI32 i) := by simpa [s1] using inv.hl9
      let s2 : State := { s1 with locals := s1.locals.upd 9 (.int dhtI32 (i + 1)) }
      have hNext : ExS Gen.prog s1 dhtStep .normal s2 := by
        dsimp [s2]
        exact dht_count_loop_next s1 i hl9_1 (by omega)
      have hpref : dhtWriteRows blkOrig idx (i - 1) mn mx ptr =
          dhtWriteRows blkOrig idx (i - 1) mn' mx' ptr' := by
        apply dhtWriteRows_eq_of_prefix
        intro j hj
        have hji : j ≠ i := by omega
        have hij : i ≠ j := by omega
        by_cases h0 : bits[i - 1]?.getD 0 = 0 <;>
          simp [mn', mx', ptr', dhtStepArrays, h0, List.getD_eq_getElem?_getD,
            List.getElem?_set, hji, hij, inv.hmnlen, inv.hmxlen, inv.hptrlen]
      have hrows : dhtWriteRows blkOrig idx i mn' mx' ptr' = blk1 := by
        rw [show i = (i - 1) + 1 by omega, dhtWriteRows_succ]
        rw [← hpref, ← inv.hblk]
        dsimp [blk1]
        rw [show i - 1 + 1 = i by omega]
      have hbits1 : ∀ j, j < 16 → byteAt blk1 (dhtBitsAddr idx j) = bits.getD j 0 := by
        intro j hj
        rw [show byteAt blk1 (dhtBitsAddr idx j) = byteAt inv.blk (dhtBitsAddr idx j) by
          dsimp [blk1]
          exact dht_write_row_bits_ne inv.blk idx i j hidx (by omega) hj inv.hlen
            (mn'.getD i 0) (mx'.getD i 0) (ptr'.getD i 0)]
        exact inv.hbitsMem j hj
      have hbuild' : dhtBuildNat bits f (i + 1) code' k' mn' mx' ptr' = (mnF, mxF, ptrF) := by
        simpa [dhtBuildNat, dhtStepArrays, code', k', mn', mx', ptr'] using inv.hbuild
      have hcode16' : code' ≤ 65535 := by
        by_cases h0 : bits[i - 1]?.getD 0 = 0
        · simpa [code', dhtStepArrays, h0] using hb3
        · simpa [code', dhtStepArrays, h0] using hb2
      have hk8' : k' ≤ 256 := by
        by_cases h0 : bits[i - 1]?.getD 0 = 0
        · simpa [k', dhtStepArrays, h0] using inv.hk8
        · simpa [k', dhtStepArrays, h0] using hb4
      let inv2 : DhtMinInv m bd ip off p idx d bits blkOrig (i + 1) code' k' f
          mn' mx' ptr' mnF mxF ptrF :=
        { s := s2, blk := blk1
          hro := by simpa [s2, s1] using inv.hro
          hl0 := by simpa [s2, s1] using inv.hl0
          hl1 := by simpa [s2, s1] using inv.hl1
          hl2 := by simpa [s2, s1] using inv.hl2
          hl4 := by simpa [s2, s1] using inv.hl4
          hl9 := by simp [s2, s1]
          hl10 := by simpa [s2, s1] using inv.hl10
          hl11 := by simpa [s2, s1]
          hl12 := by simpa [s2, s1]
          hmem := by intro j hj; simp [s2, s1, Mem.upd, hj, inv.hmem j hj]
          hinfo := by simp [s2, s1, Mem.upd]
          hlen := by simp [blk1, dhtWriteRow_length, inv.hlen]
          hbitsMem := hbits1
          hblk := by simpa using hrows.symm
          hmnlen := by by_cases h0 : bits[i - 1]?.getD 0 = 0 <;> simp [mn', dhtStepArrays, h0, inv.hmnlen]
          hmxlen := by by_cases h0 : bits[i - 1]?.getD 0 = 0 <;> simp [mx', dhtStepArrays, h0, inv.hmxlen]
          hptrlen := by by_cases h0 : bits[i - 1]?.getD 0 = 0 <;> simp [ptr', dhtStepArrays, h0, inv.hptrlen]
          hcode16 := fun _ => hcode16'
          hk8 := hk8'
          hbuild := hbuild' }
      obtain ⟨sf, codeF, kF, hsf, hlf9, hlf11, hlf12, hfin, hmemF⟩ :=
        ih (i := i + 1) (code := code') (k := k') (mn := mn') (mx := mx') (ptr := ptr')
          (inv := inv2) (by omega) (by omega) (by omega)
      refine ⟨sf, codeF, kF, ?_, hlf9, hlf11, hlf12, hfin, hmemF⟩
      change ExS Gen.prog inv.s dhtMinLoop .normal sf
      exact ExS.loop_next (p := Gen.prog) (s := inv.s) (body := dhtMinBody) (step := dhtStep)
        (s1 := s1) (s2 := s2) (r := .normal) (o := .normal)
        hstep1 (Or.inl rfl) hNext
          (by change ExS Gen.prog inv2.s dhtMinLoop .normal sf
              simpa [dhtMinLoop_eq, inv2] using hsf)

end NANO.C.Proofs
