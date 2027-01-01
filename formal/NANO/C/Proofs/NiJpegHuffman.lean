/-
  Refinement of `ni_jpeg_decode_huffman` (fid 41) against `NANO.jpegHuffDecode`.
  The info block's Huffman arrays are tied to the spec tables built by
  `jpegBuildHuff` through the hypotheses `HuffInfoHyp`; the header build itself
  is not proved here.  The decode loop is proved by induction on the remaining
  spec fuel, calling the already proved `ni_jpeg_br_get_bits_exs` for each bit.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegBrGetBits
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 6000000
namespace NANO.C.Proofs
open NANO NANO.C
/-! ## Canonical tables and wrap helpers -/
/-- The table stored at `tbl` in the info block.  An unbuilt table (`have_huff`
    false) is represented by all-zero entries, matching the zero-initialised
    info block. -/
def huffTables (st : JpegSt) (tbl : Nat) : List Int × List Int × List Int :=
  if st.haveHuff.getD tbl false then
    jpegBuildHuff (st.huffBits.getD tbl []) (st.huffVals.getD tbl [])
  else
    (List.replicate 17 0, List.replicate 17 0, List.replicate 17 0)
theorem toInt_wrap_i16 {z : Int} (h1 : -32768 ≤ z) (h2 : z ≤ 32767) :
    IntTy.toInt IntTy.i16 (IntTy.wrap IntTy.i16 z) = z := by
  change IntTy.toInt (⟨16, true⟩ : IntTy) (IntTy.wrap (⟨16, true⟩ : IntTy) z) = z
  have hm : (⟨16, true⟩ : IntTy).modulus = 65536 := rfl
  have hw : (⟨16, true⟩ : IntTy).width = 16 := rfl
  have h15 : ((2 : Nat) ^ (16 - 1) : Nat) = 32768 := rfl
  unfold IntTy.toInt IntTy.wrap
  rw [hm, hw, show (⟨16, true⟩ : IntTy).signed = true from rfl]
  simp only [true_and]
  split
  · rename_i hc
    rw [show ((2 : Nat) ^ (16 - 1) : Nat) = 32768 from rfl] at hc
    omega
  · omega
theorem cast_i16_i32 (z : Int) (h1 : -32768 ≤ z) (h2 : z ≤ 32767) :
    evalCast IntTy.i32 (.int IntTy.i16 (IntTy.wrap IntTy.i16 z)) =
      .ok (.int IntTy.i32 (IntTy.wrap IntTy.i32 z)) := by
  have ht : IntTy.toInt (⟨16, true⟩ : IntTy) (IntTy.wrap (⟨16, true⟩ : IntTy) z) = z := by
    simpa [IntTy.i16] using (toInt_wrap_i16 h1 h2)
  change evalCast (⟨32, true⟩ : IntTy) (.int (⟨16, true⟩ : IntTy) (IntTy.wrap (⟨16, true⟩ : IntTy) z)) =
    .ok (.int (⟨32, true⟩ : IntTy) (IntTy.wrap (⟨32, true⟩ : IntTy) z))
  simp only [evalCast, IntTy.signed]
  rw [ht]
  simp only [if_true]
theorem cast_u32_i32_small (n : Nat) (h : n < 2147483648) :
    evalCast IntTy.i32 (.int IntTy.u32 n) = .ok (.int IntTy.i32 n) := by
  change evalCast (⟨32, true⟩ : IntTy) (.int ⟨32, false⟩ n) = .ok (.int ⟨32, true⟩ n)
  unfold evalCast IntTy.wrap IntTy.toInt IntTy.modulus IntTy.width
  simp [IntTy.signed, show n < 4294967296 by omega,
    Nat.mod_eq_of_lt (by omega : n < 4294967296)]
theorem toInt_wrap_i32_small {z : Int} (h1 : -2147483648 ≤ z) (h2 : z ≤ 2147483647) :
    IntTy.toInt IntTy.i32 (IntTy.wrap IntTy.i32 z) = z :=
  toInt_wrap_i32 h1 h2
theorem cast_u16_u32_small (n : Nat) (h : n < 65536) :
    evalCast IntTy.u32 (.int IntTy.u16 n) = .ok (.int IntTy.u32 n) := by
  change evalCast (⟨32, false⟩ : IntTy) (.int ⟨16, false⟩ n) = .ok (.int ⟨32, false⟩ n)
  unfold evalCast IntTy.modulus IntTy.width
  simp [IntTy.signed, Nat.mod_eq_of_lt (by omega : n < 4294967296)]
theorem bin_u32_shl_by_one (n : Nat) (h : n * 2 < 4294967296) :
    evalBin .shl (some IntTy.u32) (.int IntTy.u32 n) (.int IntTy.u32 1) =
      .ok (.int IntTy.u32 (n * 2)) := by
  change evalBin .shl (some (⟨32, false⟩ : IntTy)) (.int ⟨32, false⟩ n) (.int ⟨32, false⟩ 1) =
    .ok (.int ⟨32, false⟩ (n * 2))
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, IntTy.toInt, IntTy.width,
    C.guard, Nat.mod_eq_of_lt h]
theorem bin_u32_bor_bit (code bit : Nat) (hbit : bit < 2) :
    evalBin .bor (some IntTy.u32) (.int IntTy.u32 (code * 2)) (.int IntTy.u32 bit) =
      .ok (.int IntTy.u32 (code * 2 + bit)) := by
  change evalBin .bor (some (⟨32, false⟩ : IntTy)) (.int ⟨32, false⟩ (code * 2)) (.int ⟨32, false⟩ bit) =
    .ok (.int ⟨32, false⟩ (code * 2 + bit))
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus]
  have h := or_mul_two_pow (a := bit) (b := code) (k := 1) hbit
  rw [Nat.lor_comm]
  rw [show code * 2 ^ 1 = code * 2 by norm_num] at h
  rw [h]
  omega
/-! ## Statement aliases for the generated decode loop -/
def dhInvalid : Expr :=
  .lor (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
    (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 7))))
    (.bin .eq (some IntTy.u32)
      (.cast IntTy.u32 (.load (.int IntTy.u8) (.index (.field (.var 1) 295) (.var 2) 1)))
      (.const (.int IntTy.u32 0)))
def dhRet0 : Stmt := .ret (some (.const (.int IntTy.i32 0)))
def dhRet1 : Stmt := .ret (some (.const (.int IntTy.i32 1)))
def dhGuard : Expr := .bin .le (some IntTy.i32) (.var 4) (.const (.int IntTy.i32 16))
def dhCall : Stmt := .call (some 5) 40 [(.var 0), (.const (.int IntTy.u32 1))]
def dhOkZero : Expr := .bin .eq (some IntTy.i32) (.var 5) (.const (.int IntTy.i32 0))
def dhSetBit : Stmt := .set 6 (.load (.int IntTy.u32) (.field (.var 0) 36))
def dhCodeExpr : Expr :=
  .bin .bor (some IntTy.u32) (.bin .shl (some IntTy.u32) (.var 3) (.const (.int IntTy.u32 1)))
    (.var 6)
def dhSetCode : Stmt := .set 3 dhCodeExpr
def dhPtrAddr : Expr :=
  .index (.index (.field (.var 1) 3040) (.var 2) 34) (.var 4) 2
def dhMinAddr : Expr :=
  .index (.index (.field (.var 1) 2480) (.var 2) 34) (.var 4) 2
def dhMaxAddr : Expr :=
  .index (.index (.field (.var 1) 2752) (.var 2) 36) (.var 4) 2
def dhValAddr : Expr :=
  .index (.index (.field (.var 1) 431) (.var 2) 256) (.var 7) 1
def dhPtrNeg : Expr :=
  .bin .lt (some IntTy.i32) (.cast IntTy.i32 (.load (.int IntTy.i16) dhPtrAddr))
    (.const (.int IntTy.i32 0))
def dhInRange : Expr :=
  .land (.bin .ge (some IntTy.u32) (.var 3)
      (.cast IntTy.u32 (.load (.int IntTy.u16) dhMinAddr)))
    (.bin .le (some IntTy.u32) (.var 3)
      (.cast IntTy.u32 (.load (.int IntTy.u16) dhMaxAddr)))
def dhSetIdx : Expr :=
  .bin .add (some IntTy.i32) (.cast IntTy.i32 (.load (.int IntTy.i16) dhPtrAddr))
    (.cast IntTy.i32 (.bin .sub (some IntTy.u32) (.var 3)
      (.cast IntTy.u32 (.load (.int IntTy.u16) dhMinAddr))))
def dhStoreSym : Stmt := .store (.int IntTy.u8) (.field (.var 0) 40) (.load (.int IntTy.u8) dhValAddr)
def dhStep : Stmt :=
  .seq dhSetBit (.seq dhSetCode (.seq (.ite dhPtrNeg .cont .skip)
    (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip)))
def dhLoopBody : Stmt :=
  .ite dhGuard (.seq dhCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep)) .brk
def dhLoopStep : Stmt :=
  .set 4 (.cast IntTy.i32 (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 4))
    (.const (.int IntTy.i32 1))))
def dhLoop : Stmt := .loop dhLoopBody dhLoopStep
def dhBody : Stmt :=
  .seq (.set 3 (.const (.int IntTy.u32 0)))
    (.seq (.ite dhInvalid dhRet0 .skip)
      (.seq (.seq (.set 4 (.const (.int IntTy.i32 1))) dhLoop) dhRet0))
theorem dhLoop_eq : dhLoop = Gen.ni_jpeg_decode_huffman_loop0 := rfl
theorem dhBody_eq : dhBody = Gen.ni_jpeg_decode_huffman.body := rfl
/-! ## Hypotheses tying the info block to the spec tables -/
structure HuffInfoHyp (m : Mem) (infoPtr : Nat) (st : JpegSt) (tbl : Nat) : Prop where
  blk : ∃ infoBlk : List UInt8, m infoPtr = some infoBlk ∧ 3328 ≤ infoBlk.length
  haveHuff : load m (.int IntTy.u8) (.ptr infoPtr (295 + tbl)) =
    .ok (.int IntTy.u8 (if st.haveHuff.getD tbl false then 1 else 0))
  ptrRange : ∀ i, i ≤ 16 → -32768 ≤ (huffTables st tbl).2.2.getD i (-1) ∧
    (huffTables st tbl).2.2.getD i (-1) ≤ 32767
  ptr : ∀ i, i ≤ 16 →
    load m (.int IntTy.i16) (.ptr infoPtr (3040 + tbl * 34 + i * 2)) =
      .ok (.int IntTy.i16 (IntTy.wrap IntTy.i16 ((huffTables st tbl).2.2.getD i (-1))))
  mnNonneg : ∀ i, i ≤ 16 → 0 ≤ (huffTables st tbl).1.getD i 0
  mnUpper : ∀ i, i ≤ 16 → (huffTables st tbl).1.getD i 0 < 65536
  mn : ∀ i, i ≤ 16 →
    load m (.int IntTy.u16) (.ptr infoPtr (2480 + tbl * 34 + i * 2)) =
      .ok (.int IntTy.u16 ((huffTables st tbl).1.getD i 0).toNat)
  mxNonneg : ∀ i, i ≤ 16 → 0 ≤ (huffTables st tbl).2.1.getD i 0
  mxUpper : ∀ i, i ≤ 16 → (huffTables st tbl).2.1.getD i 0 < 65536
  mx : ∀ i, i ≤ 16 →
    load m (.int IntTy.u16) (.ptr infoPtr (2752 + tbl * 36 + i * 2)) =
      .ok (.int IntTy.u16 ((huffTables st tbl).2.1.getD i 0).toNat)
  valsLen256 : (st.huffVals.getD tbl []).length ≤ 256
  valsByte : ∀ j, j < (st.huffVals.getD tbl []).length →
    (st.huffVals.getD tbl []).getD j 0 < 256
  vals : ∀ j, j < (st.huffVals.getD tbl []).length →
    load m (.int IntTy.u8) (.ptr infoPtr (431 + tbl * 256 + j)) =
      .ok (.int IntTy.u8 ((st.huffVals.getD tbl []).getD j 0))
  idxBound : ∀ i, i ≤ 16 → 0 ≤ (huffTables st tbl).2.2.getD i (-1) →
    (((huffTables st tbl).2.2.getD i (-1) +
       ((huffTables st tbl).2.1.getD i 0 - (huffTables st tbl).1.getD i 0)).toNat) <
      (st.huffVals.getD tbl []).length
/-! ## Address and load evaluation helpers -/
theorem huffInfoHyp_preserve (hH : HuffInfoHyp m infoPtr st tbl) (m' : Mem)
    (brPtr : Nat) (hne : infoPtr ≠ brPtr) (hmem : ∀ j, j ≠ brPtr → m' j = m j) :
    HuffInfoHyp m' infoPtr st tbl := by
  obtain ⟨infoBlk, hblk, hlen⟩ := hH.blk
  exact {
    blk := ⟨infoBlk, by rw [hmem infoPtr hne]; exact hblk, hlen⟩
    haveHuff := by simpa [load, readBytes, hmem infoPtr hne] using hH.haveHuff
    ptrRange := hH.ptrRange
    ptr := fun i hi => by simpa [load, readBytes, hmem infoPtr hne] using hH.ptr i hi
    mnNonneg := hH.mnNonneg
    mnUpper := hH.mnUpper
    mn := fun i hi => by simpa [load, readBytes, hmem infoPtr hne] using hH.mn i hi
    mxNonneg := hH.mxNonneg
    mxUpper := hH.mxUpper
    mx := fun i hi => by simpa [load, readBytes, hmem infoPtr hne] using hH.mx i hi
    valsLen256 := hH.valsLen256
    valsByte := hH.valsByte
    vals := fun j hj => by simpa [load, readBytes, hmem infoPtr hne] using hH.vals j hj
    idxBound := hH.idxBound }
theorem ptrAdd_index_int (m : Mem) (b off i elem : Nat) (blk : List UInt8)
    (hm : m b = some blk) (h : off + i * elem ≤ blk.length) :
    ptrAdd m (.ptr b off) ((i * elem : Nat) : Int) = .ok (.ptr b (off + i * elem)) := by
  simp only [ptrAdd, hm]
  rw [if_pos (by constructor <;> omega)]
  congr 1
theorem ptrAdd_i32_index (m : Mem) (b off i elem : Nat) (blk : List UInt8)
    (hm : m b = some blk) (hi : i < 2147483648)
    (h : off + i * elem ≤ blk.length) :
    ptrAdd m (.ptr b off) (IntTy.toInt IntTy.i32 i * (elem : Int)) = .ok (.ptr b (off + i * elem)) := by
  have ht : IntTy.toInt (⟨32, true⟩ : IntTy) i = (i : Int) := toInt_i32_small hi
  change ptrAdd m (.ptr b off) (IntTy.toInt (⟨32, true⟩ : IntTy) i * (elem : Int)) =
    .ok (.ptr b (off + i * elem))
  rw [ht]
  simpa [Nat.cast_mul] using (ptrAdd_index_int m b off i elem blk hm h)
theorem eval_info_have (s : State) (infoPtr tbl : Nat) (st : JpegSt)
    (hH : HuffInfoHyp s.mem infoPtr st tbl)
    (hl1 : s.locals 1 = some (.ptr infoPtr 0))
    (hl2 : s.locals 2 = some (.int IntTy.i32 tbl))
    (htbl : tbl ≤ 7) :
    EvE Gen.prog s
      (.load (.int IntTy.u8) (.index (.field (.var 1) 295) (.var 2) 1))
      (.int IntTy.u8 (if st.haveHuff.getD tbl false then 1 else 0)) := by
  obtain ⟨infoBlk, hinfo, hinfoLen⟩ := hH.blk
  have hf : EvE Gen.prog s (.field (.var 1) 295) (.ptr infoPtr 295) :=
    EvE.field (EvE.var hl1) (ptrAddN_ok hinfo (by omega))
  have hidx : EvE Gen.prog s (.index (.field (.var 1) 295) (.var 2) 1)
      (.ptr infoPtr (295 + tbl)) := by
    refine EvE.index hf (EvE.var hl2) ?_
    simp [IntTy.i32, IntTy.signed]
    simpa [IntTy.i32] using
      (ptrAdd_i32_index s.mem infoPtr 295 tbl 1 infoBlk hinfo (by omega) (by omega))
  exact EvE.load hidx hH.haveHuff
theorem eval_info_ptr (s : State) (infoPtr tbl i : Nat) (st : JpegSt)
    (hH : HuffInfoHyp s.mem infoPtr st tbl)
    (hl1 : s.locals 1 = some (.ptr infoPtr 0))
    (hl2 : s.locals 2 = some (.int IntTy.i32 tbl))
    (hl4 : s.locals 4 = some (.int IntTy.i32 i))
    (htbl : tbl ≤ 7) (hi : i ≤ 16) :
    EvE Gen.prog s (.load (.int IntTy.i16) dhPtrAddr)
      (.int IntTy.i16 (IntTy.wrap IntTy.i16 ((huffTables st tbl).2.2.getD i (-1)))) := by
  obtain ⟨infoBlk, hinfo, hinfoLen⟩ := hH.blk
  have hf : EvE Gen.prog s (.field (.var 1) 3040) (.ptr infoPtr 3040) :=
    EvE.field (EvE.var hl1) (ptrAddN_ok hinfo (by omega))
  have hidx1 : EvE Gen.prog s (.index (.field (.var 1) 3040) (.var 2) 34)
      (.ptr infoPtr (3040 + tbl * 34)) := by
    refine EvE.index hf (EvE.var hl2) ?_
    simp [IntTy.i32, IntTy.signed]
    exact ptrAdd_i32_index s.mem infoPtr 3040 tbl 34 infoBlk hinfo (by omega) (by omega)
  have hidx2 : EvE Gen.prog s dhPtrAddr
      (.ptr infoPtr (3040 + tbl * 34 + i * 2)) := by
    unfold dhPtrAddr
    refine EvE.index hidx1 (EvE.var hl4) ?_
    simp [IntTy.i32, IntTy.signed]
    exact ptrAdd_i32_index s.mem infoPtr (3040 + tbl * 34) i 2 infoBlk hinfo (by omega) (by omega)
  exact EvE.load hidx2 (hH.ptr i hi)
theorem eval_info_min (s : State) (infoPtr tbl i : Nat) (st : JpegSt)
    (hH : HuffInfoHyp s.mem infoPtr st tbl)
    (hl1 : s.locals 1 = some (.ptr infoPtr 0))
    (hl2 : s.locals 2 = some (.int IntTy.i32 tbl))
    (hl4 : s.locals 4 = some (.int IntTy.i32 i))
    (htbl : tbl ≤ 7) (hi : i ≤ 16) :
    EvE Gen.prog s (.load (.int IntTy.u16) dhMinAddr)
      (.int IntTy.u16 ((huffTables st tbl).1.getD i 0).toNat) := by
  obtain ⟨infoBlk, hinfo, hinfoLen⟩ := hH.blk
  have hf : EvE Gen.prog s (.field (.var 1) 2480) (.ptr infoPtr 2480) :=
    EvE.field (EvE.var hl1) (ptrAddN_ok hinfo (by omega))
  have hidx1 : EvE Gen.prog s (.index (.field (.var 1) 2480) (.var 2) 34)
      (.ptr infoPtr (2480 + tbl * 34)) := by
    refine EvE.index hf (EvE.var hl2) ?_
    simp [IntTy.i32, IntTy.signed]
    exact ptrAdd_i32_index s.mem infoPtr 2480 tbl 34 infoBlk hinfo (by omega) (by omega)
  have hidx2 : EvE Gen.prog s dhMinAddr
      (.ptr infoPtr (2480 + tbl * 34 + i * 2)) := by
    unfold dhMinAddr
    refine EvE.index hidx1 (EvE.var hl4) ?_
    simp [IntTy.i32, IntTy.signed]
    exact ptrAdd_i32_index s.mem infoPtr (2480 + tbl * 34) i 2 infoBlk hinfo (by omega) (by omega)
  exact EvE.load hidx2 (hH.mn i hi)
theorem eval_info_max (s : State) (infoPtr tbl i : Nat) (st : JpegSt)
    (hH : HuffInfoHyp s.mem infoPtr st tbl)
    (hl1 : s.locals 1 = some (.ptr infoPtr 0))
    (hl2 : s.locals 2 = some (.int IntTy.i32 tbl))
    (hl4 : s.locals 4 = some (.int IntTy.i32 i))
    (htbl : tbl ≤ 7) (hi : i ≤ 16) :
    EvE Gen.prog s (.load (.int IntTy.u16) dhMaxAddr)
      (.int IntTy.u16 ((huffTables st tbl).2.1.getD i 0).toNat) := by
  obtain ⟨infoBlk, hinfo, hinfoLen⟩ := hH.blk
  have hf : EvE Gen.prog s (.field (.var 1) 2752) (.ptr infoPtr 2752) :=
    EvE.field (EvE.var hl1) (ptrAddN_ok hinfo (by omega))
  have hidx1 : EvE Gen.prog s (.index (.field (.var 1) 2752) (.var 2) 36)
      (.ptr infoPtr (2752 + tbl * 36)) := by
    refine EvE.index hf (EvE.var hl2) ?_
    simp [IntTy.i32, IntTy.signed]
    exact ptrAdd_i32_index s.mem infoPtr 2752 tbl 36 infoBlk hinfo (by omega) (by omega)
  have hidx2 : EvE Gen.prog s dhMaxAddr
      (.ptr infoPtr (2752 + tbl * 36 + i * 2)) := by
    unfold dhMaxAddr
    refine EvE.index hidx1 (EvE.var hl4) ?_
    simp [IntTy.i32, IntTy.signed]
    exact ptrAdd_i32_index s.mem infoPtr (2752 + tbl * 36) i 2 infoBlk hinfo (by omega) (by omega)
  exact EvE.load hidx2 (hH.mx i hi)
theorem eval_info_val (s : State) (infoPtr tbl idx : Nat) (st : JpegSt)
    (hH : HuffInfoHyp s.mem infoPtr st tbl)
    (hl1 : s.locals 1 = some (.ptr infoPtr 0))
    (hl2 : s.locals 2 = some (.int IntTy.i32 tbl))
    (hl7 : s.locals 7 = some (.int IntTy.i32 idx))
    (htbl : tbl ≤ 7) (hidx : idx < (st.huffVals.getD tbl []).length) :
    EvE Gen.prog s (.load (.int IntTy.u8) dhValAddr) (.int IntTy.u8 ((st.huffVals.getD tbl []).getD idx 0)) := by
  obtain ⟨infoBlk, hinfo, hinfoLen⟩ := hH.blk
  have hidx256 : idx < 256 := lt_of_lt_of_le hidx hH.valsLen256
  have hf : EvE Gen.prog s (.field (.var 1) 431) (.ptr infoPtr 431) :=
    EvE.field (EvE.var hl1) (ptrAddN_ok hinfo (by omega))
  have hidx1 : EvE Gen.prog s (.index (.field (.var 1) 431) (.var 2) 256)
      (.ptr infoPtr (431 + tbl * 256)) := by
    refine EvE.index hf (EvE.var hl2) ?_
    simp [IntTy.i32, IntTy.signed]
    exact ptrAdd_i32_index s.mem infoPtr 431 tbl 256 infoBlk hinfo (by omega) (by omega)
  have hidx2 : EvE Gen.prog s dhValAddr (.ptr infoPtr (431 + tbl * 256 + idx)) := by
    unfold dhValAddr
    refine EvE.index hidx1 (EvE.var hl7) ?_
    simp [IntTy.i32, IntTy.signed]
    simpa [IntTy.i32] using
      (ptrAdd_i32_index s.mem infoPtr (431 + tbl * 256) idx 1 infoBlk hinfo (by omega) (by omega))
  exact EvE.load hidx2 (hH.vals idx hidx)
/-! ## Spec bridges and invariant helpers -/
theorem jpegHuffDecode_eq_go (ent : List UInt8) (esize : Nat) (st : JpegSt)
    (tbl : Nat) (br : JBr) :
    jpegHuffDecode ent esize st tbl br =
      if tbl > 7 ∨ st.haveHuff.getD tbl false = false then none
      else
        let vals := st.huffVals.getD tbl []
        let t := jpegBuildHuff (st.huffBits.getD tbl []) vals
        jpegHuffDecode.go ent esize vals t.1 t.2.1 t.2.2 16 1 0 br := by
  rfl
theorem jpegGetBits_one_bit_lt (ent : List UInt8) (esize : Nat) (br : JBr)
    (v : Nat) (br' : JBr) (h : jpegGetBits ent esize 1 br = some (v, br')) : v < 2 := by
  unfold jpegGetBits at h
  simp only [show ¬(1 = 0 ∨ 1 > 16) by omega, ↓reduceIte] at h
  cases hf : jpegBrFill ent esize 1 br with
  | none => simp [hf] at h
  | some brf =>
      simp [hf] at h
      rcases h with ⟨hv, hbr⟩
      rw [← hv]
      exact Nat.mod_lt _ (by norm_num)
theorem bb_lt_of_hnw (bb bc : Nat)
    (hnw : (bb + 1) * 2 ^ (8 * brSteps 1 bc) ≤ 4294967296) : bb < 4294967296 := by
  have hle : bb + 1 ≤ (bb + 1) * 2 ^ (8 * brSteps 1 bc) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  exact Nat.lt_of_succ_le (le_trans hle hnw)
theorem huff_hnw_step (bb bc : Nat) (hge : 1 ≤ bc)
    (hnw : (bb + 1) * 2 ^ (8 * brSteps 1 bc) ≤ 4294967296) :
    (let bc' := bc - 1
     let bb' := if bc' = 0 then 0 else bb % 2 ^ bc'
     (bb' + 1) * 2 ^ (8 * brSteps 1 bc') ≤ 4294967296) := by
  dsimp
  by_cases hz : bc - 1 = 0
  · have hbc1 : bc = 1 := by omega
    subst bc
    norm_num [brSteps]
  · have hbc2 : 2 ≤ bc := by omega
    have hs1 : brSteps 1 bc = 0 := by unfold brSteps; omega
    have hs2 : brSteps 1 (bc - 1) = 0 := by unfold brSteps; omega
    rw [hs1] at hnw
    norm_num at hnw
    simp [hz, hs2]
    have hmod : bb % 2 ^ (bc - 1) ≤ bb := Nat.mod_le _ _
    omega
theorem code_step_lt (code bit i : Nat) (h : code < 2 ^ (i - 1))
    (hi1 : 1 ≤ i) (hi : i ≤ 16) (hbit : bit < 2) : code * 2 + bit < 2 ^ ((i + 1) - 1) := by
  have hp : 2 ^ ((i + 1) - 1) = 2 ^ (i - 1) * 2 := by
    have hieq : (i + 1) - 1 = (i - 1) + 1 := by omega
    rw [hieq, pow_succ]
  rw [hp]
  nlinarith
structure HuffInv (s : State) (brPtr infoPtr bd : Nat) (ent : List UInt8) (esize : Nat)
    (st : JpegSt) (tbl : Nat) (br0 : JBr)
    (bp bb bc saw val sym i code k : Nat) (tail : List UInt8) : Prop where
  loc0 : s.locals 0 = some (.ptr brPtr 0)
  loc1 : s.locals 1 = some (.ptr infoPtr 0)
  loc2 : s.locals 2 = some (.int IntTy.i32 tbl)
  loc3 : s.locals 3 = some (.int IntTy.u32 code)
  loc4 : s.locals 4 = some (.int IntTy.i32 i)
  mbr : s.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail)
  ro : s.ro = false
  hbp : bp ≤ esize
  hnw : (bb + 1) * 2 ^ (8 * brSteps 1 bc) ≤ 4294967296
  hbc32 : bc ≤ 31
  hval : val < 4294967296
  hsym : sym < 256
  codeLt : code < 2 ^ (i - 1)
  fuel : k = 17 - i
  spec : jpegHuffDecode.go ent esize (st.huffVals.getD tbl [])
      (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
      16 1 0 br0 =
    jpegHuffDecode.go ent esize (st.huffVals.getD tbl [])
      (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
      k i (code : Int) ⟨bp, bb, bc⟩
/-! ## Local expression helpers -/
theorem bin_u32_ge (n k : Nat) :
    evalBin .ge (some IntTy.u32) (.int IntTy.u32 n) (.int IntTy.u32 k) =
      .ok (boolVal (decide (n ≥ k))) := by
  change evalBin .ge (some (⟨32, false⟩ : IntTy)) (.int ⟨32, false⟩ n) (.int ⟨32, false⟩ k) =
    .ok (boolVal (decide (n ≥ k)))
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus]
theorem eval_value_field (s : State) (brPtr bd esize bp bb bc saw val sym : Nat)
    (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hval : val < 4294967296) :
    EvE Gen.prog s (.load (.int IntTy.u32) (.field (.var 0) 36)) (.int IntTy.u32 val) := by
  have hf : EvE Gen.prog s (.field (.var 0) 36) (.ptr brPtr 36) :=
    EvE.field (EvE.var hl0) (ptrAddN_ok hm (by simp [jbrBlockV] <;> omega))
  have hs : ((jbrBlockV bd esize bp bb bc saw val sym tail).drop 36).take 4 = encodeLE 4 val :=
    jbrBlockV_slice_val bd esize bp bb bc saw val sym tail
  exact EvE.load hf (load_u32_at s.mem brPtr 36 val _ hm (by simp [jbrBlockV] <;> omega) hs hval)
theorem eval_code_update (s : State) (code bit : Nat)
    (hl3 : s.locals 3 = some (.int IntTy.u32 code))
    (hl6 : s.locals 6 = some (.int IntTy.u32 bit))
    (hbit : bit < 2) (hbound : code * 2 < 4294967296) :
    EvE Gen.prog s dhCodeExpr (.int IntTy.u32 (code * 2 + bit)) := by
  unfold dhCodeExpr
  have hshl : EvE Gen.prog s
      (.bin .shl (some IntTy.u32) (.var 3) (.const (.int IntTy.u32 1)))
      (.int IntTy.u32 (code * 2)) := by
    refine EvE.bin (EvE.var hl3) (EvE.const _) ?_
    simpa [IntTy.u32] using (bin_u32_shl_by_one code hbound)
  have hbor : EvE Gen.prog s
      (.bin .bor (some IntTy.u32)
        (.bin .shl (some IntTy.u32) (.var 3) (.const (.int IntTy.u32 1))) (.var 6))
      (.int IntTy.u32 (code * 2 + bit)) := by
    refine EvE.bin (va := .int IntTy.u32 (code * 2)) (vb := .int IntTy.u32 bit)
      (v := .int IntTy.u32 (code * 2 + bit)) hshl (EvE.var hl6) ?_
    simpa [IntTy.u32] using (bin_u32_bor_bit code bit hbit)
  exact hbor
/-! ## Extra helpers for the valid-table loop -/
theorem cast_i32_self (n : Nat) (h : n < 2147483648) :
    evalCast IntTy.i32 (.int IntTy.i32 n) = .ok (.int IntTy.i32 n) := by
  change evalCast (⟨32, true⟩ : IntTy) (.int ⟨32, true⟩ n) = .ok (.int ⟨32, true⟩ n)
  unfold evalCast IntTy.wrap IntTy.toInt IntTy.modulus IntTy.width
  simp [IntTy.signed, show ¬ (2147483648 ≤ n) by omega]
  have hmod : (n : Int) % (4294967296 : Int) = n := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  norm_num
theorem toInt_wrap_i32_of_small {z : Int} (h1 : -2147483648 ≤ z) (h2 : z ≤ 2147483647) :
    IntTy.toInt (⟨32, true⟩ : IntTy) (IntTy.wrap (⟨32, true⟩ : IntTy) z) = z :=
  toInt_wrap_i32 h1 h2
theorem bin_i32_add_of_small (p d : Int)
    (hp1 : -2147483648 ≤ p) (hp2 : p ≤ 2147483647)
    (hd1 : -2147483648 ≤ d) (hd2 : d ≤ 2147483647)
    (hs0 : 0 ≤ p + d) (hs2 : p + d ≤ 2147483647) :
    evalBin .add (some IntTy.i32) (.int IntTy.i32 (IntTy.wrap IntTy.i32 p))
      (.int IntTy.i32 (IntTy.wrap IntTy.i32 d)) =
      .ok (.int IntTy.i32 ((p + d).toNat)) := by
  change evalBin .add (some (⟨32, true⟩ : IntTy))
      (.int ⟨32, true⟩ (IntTy.wrap (⟨32, true⟩ : IntTy) p))
      (.int ⟨32, true⟩ (IntTy.wrap (⟨32, true⟩ : IntTy) d)) =
    .ok (.int ⟨32, true⟩ ((p + d).toNat))
  rw [bin_i32_add]
  rw [toInt_wrap_i32_of_small hp1 hp2, toInt_wrap_i32_of_small hd1 hd2]
  rw [arith_i32_rng (by omega) hs2]
  unfold IntTy.wrap
  rw [show ((⟨32, true⟩ : IntTy).modulus : Int) = 4294967296 by rfl]
  have hlt : p + d < (4294967296 : Int) := by omega
  have hmod : (p + d) % (4294967296 : Int) = p + d :=
    Int.emod_eq_of_lt hs0 hlt
  rw [hmod]
theorem eval_idx_expr (s : State) (infoPtr tbl i code' : Nat) (st : JpegSt)
    (hH : HuffInfoHyp s.mem infoPtr st tbl)
    (hl1 : s.locals 1 = some (.ptr infoPtr 0))
    (hl2 : s.locals 2 = some (.int IntTy.i32 tbl))
    (hl3 : s.locals 3 = some (.int IntTy.u32 code'))
    (hl4 : s.locals 4 = some (.int IntTy.i32 i))
    (htbl : tbl ≤ 7) (hi : i ≤ 16)
    (hprange : -32768 ≤ (huffTables st tbl).2.2.getD i (-1) ∧
      (huffTables st tbl).2.2.getD i (-1) ≤ 32767)
    (hmnnonneg : 0 ≤ (huffTables st tbl).1.getD i 0)
    (hmnUpper : (huffTables st tbl).1.getD i 0 < 65536)
    (hmnle : (huffTables st tbl).1.getD i 0 ≤ (code' : Int))
    (hcodeLt : code' < 65536) (hp0 : 0 ≤ (huffTables st tbl).2.2.getD i (-1)) :
    EvE Gen.prog s dhSetIdx
      (.int IntTy.i32 (((huffTables st tbl).2.2.getD i (-1)) +
        ((code' : Int) - (huffTables st tbl).1.getD i 0)).toNat) := by
  unfold dhSetIdx
  let p : Int := (huffTables st tbl).2.2.getD i (-1)
  let hmn : Int := (huffTables st tbl).1.getD i 0
  have hpLoad := eval_info_ptr s infoPtr tbl i st hH hl1 hl2 hl4 htbl hi
  have hpCast : EvE Gen.prog s (.cast IntTy.i32 (.load (.int IntTy.i16) dhPtrAddr))
      (.int IntTy.i32 (IntTy.wrap IntTy.i32 p)) := by
    refine EvE.cast (va := .int IntTy.i16 (IntTy.wrap IntTy.i16 p))
      (v := .int IntTy.i32 (IntTy.wrap IntTy.i32 p)) hpLoad ?_
    simpa [p, IntTy.i16, IntTy.i32] using cast_i16_i32 p hprange.1 hprange.2
  have hmnlt : hmn.toNat < 65536 := by omega
  have hminLoad : EvE Gen.prog s (.cast IntTy.u32 (.load (.int IntTy.u16) dhMinAddr))
      (.int IntTy.u32 hmn.toNat) := by
    refine EvE.cast (va := .int IntTy.u16 hmn.toNat) (v := .int IntTy.u32 hmn.toNat)
      (eval_info_min s infoPtr tbl i st hH hl1 hl2 hl4 htbl hi) ?_
    simpa [hmn, IntTy.u16, IntTy.u32] using cast_u16_u32_small hmn.toNat hmnlt
  let hd : Nat := code' - hmn.toNat
  have hsub : EvE Gen.prog s
      (.bin .sub (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.load (.int IntTy.u16) dhMinAddr)))
      (.int IntTy.u32 hd) := by
    refine EvE.bin (va := .int IntTy.u32 code') (vb := .int IntTy.u32 hmn.toNat)
      (v := .int IntTy.u32 hd) (EvE.var hl3) hminLoad ?_
    change evalBin .sub (some IntTy.u32) (.int IntTy.u32 code') (.int IntTy.u32 hmn.toNat) =
      .ok (.int IntTy.u32 (code' - hmn.toNat))
    simpa [IntTy.u32] using bin_u32_sub_exact code' hmn.toNat (by
      have hle : (hmn.toNat : Int) ≤ (code' : Int) := by
        exact_mod_cast (show hmn.toNat ≤ code' by omega)
      omega)
  have hdc : EvE Gen.prog s
      (.cast IntTy.i32 (.bin .sub (some IntTy.u32) (.var 3)
        (.cast IntTy.u32 (.load (.int IntTy.u16) dhMinAddr))))
      (.int IntTy.i32 hd) := by
    refine EvE.cast (va := .int IntTy.u32 hd) (v := .int IntTy.i32 hd) hsub ?_
    change evalCast (⟨32, true⟩ : IntTy) (.int ⟨32, false⟩ hd) = .ok (.int ⟨32, true⟩ hd)
    simp [evalCast, IntTy.modulus, IntTy.toInt, Nat.mod_eq_of_lt (by omega : hd < 4294967296)]
  have hmnNatInt : (hmn.toNat : Int) = hmn := Int.toNat_of_nonneg hmnnonneg
  have hdnat : (hd : Int) = (code' : Int) - hmn := by
    dsimp [hd]
    rw [Nat.cast_sub (by
      have : (hmn.toNat : Int) ≤ (code' : Int) := by omega
      exact_mod_cast this)]
    rw [hmnNatInt]
  have hb := bin_i32_add_of_small p (hd : Int)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine EvE.bin (va := .int IntTy.i32 (IntTy.wrap IntTy.i32 p))
    (vb := .int IntTy.i32 hd)
    (v := .int IntTy.i32 ((p + ((code' : Int) - hmn)).toNat))
    hpCast hdc ?_
  have hnon : 0 ≤ (code' : Int) - hmn := by omega
  have hdc_eq : hd = ((code' : Int) - hmn).toNat := by omega
  have hwrap : IntTy.wrap IntTy.i32 ((code' : Int) - hmn) = hd := by
    unfold IntTy.wrap
    change (((code' : Int) - hmn) % (4294967296 : Int)).toNat = hd
    have hm : ((code' : Int) - hmn) % (4294967296 : Int) = (code' : Int) - hmn :=
      Int.emod_eq_of_lt hnon (by omega)
    rw [hm]
    exact hdc_eq.symm
  have hb' : evalBin .add (some IntTy.i32) (.int IntTy.i32 (IntTy.wrap IntTy.i32 p))
      (.int IntTy.i32 hd) = .ok (.int IntTy.i32 ((p + ((code' : Int) - hmn)).toNat)) := by
    rw [← hwrap]
    simpa [IntTy.i32, hdc_eq, hdnat, Int.toNat_of_nonneg hnon] using hb
  exact hb'
theorem exS_cont (p : Prog) (s : State) : ExS p s .cont .cont s := by
  refine ⟨1, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl
theorem exS_seq_cont {p : Prog} {s : State} {a b : Stmt} {s1 : State}
    (ha : ExS p s a .cont s1) : ExS p s (.seq a b) .cont s1 := by
  obtain ⟨K, hK⟩ := ha
  refine ⟨K + 1, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [execStmt, hK m (by omega)]
theorem bin_i32_add_nat (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648)
    (hs : a + b < 2147483648) :
    evalBin .add (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b) =
      .ok (.int IntTy.i32 (a + b)) := by
  change evalBin .add (some (⟨32, true⟩ : IntTy)) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b) =
    .ok (.int ⟨32, true⟩ (a + b))
  rw [bin_i32_add]
  rw [toInt_i32_small ha, toInt_i32_small hb]
  rw [arith_i32_rng (by omega) (by omega)]
  congr 1
  unfold IntTy.wrap
  rw [show ((⟨32, true⟩ : IntTy).modulus : Int) = 4294967296 by rfl]
  have hlt : (a : Int) + b < (4294967296 : Int) := by omega
  have hmod : ((a : Int) + b) % (4294967296 : Int) = (a : Int) + b :=
    Int.emod_eq_of_lt (by omega) hlt
  rw [hmod]
  have haddint : (a : Int) + b = ((a + b : Nat) : Int) := by norm_num
  rw [haddint]
  congr 1
theorem loop_step_exs (s : State) (i : Nat)
    (hl4 : s.locals 4 = some (.int IntTy.i32 i)) (hi : i < 2147483647) :
    ∃ s' : State, ExS Gen.prog s dhLoopStep .normal s' ∧
      s'.locals 4 = some (.int IntTy.i32 (i + 1)) ∧
      (∀ j, j ≠ 4 → s'.locals j = s.locals j) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  let e : Expr := (.cast IntTy.i32 (.bin .add (some IntTy.i32)
    (.cast IntTy.i32 (.var 4)) (.const (.int IntTy.i32 1))))
  have hi' : i < 2147483648 := by omega
  have hc : EvE Gen.prog s (.cast IntTy.i32 (.var 4)) (.int IntTy.i32 i) :=
    EvE.cast (va := .int IntTy.i32 i) (v := .int IntTy.i32 i) (EvE.var hl4)
      (cast_i32_self i hi')
  have hc1 : EvE Gen.prog s (.const (.int IntTy.i32 1)) (.int IntTy.i32 1) :=
    EvE.const _
  have hi1 : i + 1 < 2147483648 := by omega
  have hadd : EvE Gen.prog s
      (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 4))
        (.const (.int IntTy.i32 1))) (.int IntTy.i32 (i + 1)) := by
    refine EvE.bin (va := .int IntTy.i32 i) (vb := .int IntTy.i32 1)
      (v := .int IntTy.i32 (i + 1)) hc hc1 ?_
    simpa [IntTy.i32] using bin_i32_add_nat i 1 hi' (by norm_num) hi1
  have hcast : EvE Gen.prog s e (.int IntTy.i32 (i + 1)) :=
    EvE.cast (va := .int IntTy.i32 (i + 1)) (v := .int IntTy.i32 (i + 1)) hadd
      (cast_i32_self (i + 1) hi1)
  let s' : State := ⟨s.locals.upd 4 (.int IntTy.i32 (i + 1)), s.mem, s.ro⟩
  refine ⟨s', ?_, ?_, ?_, ?_, ?_⟩
  · unfold dhLoopStep
    exact ExS.set (p := Gen.prog) (s := s) (i := 4) (e := e)
      (v := (.int IntTy.i32 (i + 1))) hcast
  · simp [s']
  · intro j hj
    simp [s', hj]
  · rfl
  · rfl
theorem jpegGetBits_one_spec (ent : List UInt8) (esize : Nat) (br : JBr)
    (v : Nat) (br' : JBr) (h : jpegGetBits ent esize 1 br = some (v, br')) :
    ∃ brf : JBr, jpegBrFill ent esize 1 br = some brf ∧
      v = (brf.bitbuf / 2 ^ (brf.bitcount - 1)) % 2 ∧
      br'.bitcount = brf.bitcount - 1 ∧
      br'.bitbuf = (if brf.bitcount - 1 = 0 then 0 else brf.bitbuf % 2 ^ (brf.bitcount - 1)) ∧
      br'.bytePos = brf.bytePos := by
  unfold jpegGetBits at h
  simp only [show ¬(1 = 0 ∨ 1 > 16) by omega, ↓reduceIte] at h
  cases hf : jpegBrFill ent esize 1 br with
  | none => simp [hf] at h
  | some brf =>
      simp [hf] at h
      rcases h with ⟨hv, hbr⟩
      refine ⟨brf, rfl, hv.symm, ?_, ?_, ?_⟩
      · rw [← hbr]
      · rw [← hbr]
      · rw [← hbr]
theorem jpegBrFill_go_some_bple (ent : List UInt8) (esize need k : Nat) (br br' : JBr)
    (hbp0 : br.bytePos ≤ esize)
    (h : jpegBrFill.go ent esize need k br = some br') : br'.bytePos ≤ esize := by
  induction k generalizing br br' with
  | zero => simp [jpegBrFill.go] at h
  | succ k ih =>
      simp only [jpegBrFill.go] at h
      split_ifs at h with hge hbp hff hend hz
      all_goals
        first
        | cases h
          exact hbp0
        | exact ih _ _ (by simp_all) h
theorem jpegBrFill_some_bple (ent : List UInt8) (esize need : Nat) (br br' : JBr)
    (hbp0 : br.bytePos ≤ esize)
    (h : jpegBrFill ent esize need br = some br') : br'.bytePos ≤ esize := by
  unfold jpegBrFill at h
  exact jpegBrFill_go_some_bple ent esize need (esize + 2) br br' hbp0 h
theorem hnw_of_bitbuf_lt (bb bc : Nat) (hbb : bb < 4294967296)
    (hzero : bc = 0 → bb = 0) :
    (bb + 1) * 2 ^ (8 * brSteps 1 bc) ≤ 4294967296 := by
  by_cases h0 : bc = 0
  · subst bc
    have : bb = 0 := hzero rfl
    subst bb
    norm_num [brSteps]
  · have hs : brSteps 1 bc = 0 := by unfold brSteps; omega
    rw [hs]
    norm_num
    omega
theorem bin_i32_eq_1_0_false :
    evalBin .eq (some IntTy.i32) (.int IntTy.i32 1) (.int IntTy.i32 0) =
      .ok (boolVal false) := by
  change evalBin .eq (some (⟨32, true⟩ : IntTy)) (.int ⟨32, true⟩ 1) (.int ⟨32, true⟩ 0) =
    .ok (boolVal false)
  norm_num [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt, IntTy.modulus]
/-! ## One iteration: exact post-state -/
theorem huff_step_exs (s0 : State) (brPtr infoPtr bd : Nat) (ent : List UInt8)
    (esize : Nat) (st : JpegSt) (tbl : Nat) (br0 : JBr) (bp bb bc saw val sym i code k : Nat)
    (tail : List UInt8)
    (hH : HuffInfoHyp s0.mem infoPtr st tbl)
    (hbd : bd < 4294967296) (hbdne : bd ≠ brPtr) (hmdata : s0.mem bd = some ent)
    (hesize : esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
    (hsaw : saw < 4294967296) (htbl : tbl ≤ 7) (himin : 1 ≤ i)
    (hinfo_ne : infoPtr ≠ brPtr)
    (hinv : HuffInv s0 brPtr infoPtr bd ent esize st tbl br0
      bp bb bc saw val sym i code k tail)
    (hguard : i ≤ 16) :
    ∃ sBody : State, ∃ o : Outcome, ExS Gen.prog s0 dhLoopBody o sBody ∧
      (((o = .normal ∨ o = .cont) ∧
        ∃ sNext : State, ExS Gen.prog sBody dhLoopStep .normal sNext ∧
          ∃ bp' bb' bc' val' code' : Nat,
            HuffInv sNext brPtr infoPtr bd ent esize st tbl br0
              bp' bb' bc' saw val' sym (i + 1) code' (k - 1) tail ∧
            (∀ j, j ≠ brPtr → sNext.mem j = s0.mem j)) ∨
       (o = .ret (some (.int IntTy.i32 0)) ∧
        jpegHuffDecode.go ent esize (st.huffVals.getD tbl [])
          (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
          k i (code : Int) ⟨bp, bb, bc⟩ = none ∧
        ∃ bp' bb' bc' val' sw' : Nat,
          sBody.mem brPtr = some (jbrBlockV bd esize bp' bb' bc' sw' val' sym tail) ∧
          (∀ j, j ≠ brPtr → sBody.mem j = s0.mem j)) ∨
       (o = .ret (some (.int IntTy.i32 1)) ∧
        ∃ val' : Nat, val' < 2 ∧ ∃ r : Nat × JBr,
          jpegHuffDecode.go ent esize (st.huffVals.getD tbl [])
            (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
            k i (code : Int) ⟨bp, bb, bc⟩ = some r ∧
          sBody.mem brPtr = some (jbrBlockV bd esize r.2.bytePos r.2.bitbuf r.2.bitcount
            saw val' r.1 tail) ∧
          (∀ j, j ≠ brPtr → sBody.mem j = s0.mem j))) := by
  have hl0 := hinv.loc0
  have hl1 := hinv.loc1
  have hl2 := hinv.loc2
  have hl3 := hinv.loc3
  have hl4 := hinv.loc4
  have hmbr := hinv.mbr
  have hro := hinv.ro
  have hbp := hinv.hbp
  have hnw := hinv.hnw
  have hbc32 := hinv.hbc32
  have hval := hinv.hval
  have hsym := hinv.hsym
  have hcodeLt := hinv.codeLt
  have hfuel := hinv.fuel
  have hbb : bb < 4294967296 := bb_lt_of_hnw bb bc hnw
  have hbc : bc < 4294967296 := by omega
  have hkpos : 0 < k := by omega
  have hkdec : k - 1 + 1 = k := by omega
  have hGuardEv : EvE Gen.prog s0 dhGuard (boolVal true) := by
    unfold dhGuard
    refine EvE.bin (EvE.var hl4) (EvE.const _) ?_
    have h := bin_i32_le i 16
    simpa [IntTy.i32, toInt_i32_small (by omega : i < 2147483648),
      toInt_i32_small (by norm_num : 16 < 2147483648), hguard] using h
  have hargs : EvArgs Gen.prog s0 [(.var 0), (.const (.int IntTy.u32 1))]
      [.ptr brPtr 0, .int IntTy.u32 1] :=
    EvArgs.cons (EvE.var hl0) (EvArgs.cons (EvE.const _) EvArgs.nil)
  have hprog40 : Gen.prog 40 = some Gen.ni_jpeg_br_get_bits := rfl
  have hlen40 : Gen.ni_jpeg_br_get_bits.params.length =
      [Val.ptr brPtr 0, Val.int IntTy.u32 1].length := rfl
  obtain ⟨sg, og, hgetEx, hgetDone⟩ :=
    ni_jpeg_br_get_bits_exs s0.mem brPtr bd ent esize hesize hesize64
      bp bb bc 1 val sym tail hbp hbb hbc hsaw hval hsym
      hmbr hbd hbdne hmdata (by norm_num : 1 < 4294967296) hnw
      (by norm_num : 1 + 8 ≤ 4294967296) hbc32 s0.ro hro
  rcases hgetDone with hInvalid | hFail | hOk
  · rcases hInvalid with ⟨hog, hbad, hsame⟩
    norm_num at hbad
  · rcases hFail with ⟨hog, hspecGB, bp', bb', bc', sw', hmG, hotherG⟩
    have hgetEx0 : ExS Gen.prog
        ⟨frameLocals [0, 1] [.ptr brPtr 0, .int IntTy.u32 1], s0.mem, s0.ro⟩
        Gen.ni_jpeg_br_get_bits.body (.ret (some (.int IntTy.i32 0))) sg := by
      simpa [IntTy.i32, IntTy.u32, hog] using hgetEx
    let sCall : State := ⟨s0.locals.upd 5 (.int IntTy.i32 0), sg.mem, s0.ro⟩
    have hcallEx : ExS Gen.prog s0 dhCall .normal sCall := by
      unfold dhCall
      exact ExS.call_dst (p := Gen.prog) (d := 5) (f := 40)
        (args := [(.var 0), (.const (.int IntTy.u32 1))])
        (vs := [.ptr brPtr 0, .int IntTy.u32 1])
        (fn := Gen.ni_jpeg_br_get_bits) (v := .int IntTy.i32 0) (s' := sg)
        hargs hprog40 hlen40 hgetEx0
    have hl5Call : sCall.locals 5 = some (.int IntTy.i32 0) := by simp [sCall]
    have hOkTrue : EvE Gen.prog sCall dhOkZero (boolVal true) := by
      unfold dhOkZero
      refine EvE.bin (EvE.var hl5Call) (EvE.const _) ?_
      simpa [IntTy.i32] using (bin_i32_eq 0 0)
    have hOkIte : ExS Gen.prog sCall (.ite dhOkZero dhRet0 .skip)
        (.ret (some (.int IntTy.i32 0))) sCall :=
      ExS.ite (p := Gen.prog) (s := sCall) (c := dhOkZero) (a := dhRet0) (b := .skip)
        (vc := boolVal true) (bc := true) (r := .ret (some (.int IntTy.i32 0))) (s' := sCall)
        hOkTrue (truthy_boolVal true) (ExS.ret (EvE.const _))
    have hRest : ExS Gen.prog sCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep)
        (.ret (some (.int IntTy.i32 0))) sCall :=
      ExS.seq_ret hOkIte
    have hBody : ExS Gen.prog s0 dhLoopBody (.ret (some (.int IntTy.i32 0))) sCall := by
      unfold dhLoopBody
      exact ExS.ite (p := Gen.prog) (s := s0) (c := dhGuard)
        (a := (.seq dhCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep))) (b := .brk)
        (vc := boolVal true) (bc := true) (r := .ret (some (.int IntTy.i32 0))) (s' := sCall)
        hGuardEv (truthy_boolVal true) (ExS.seq hcallEx hRest)
    refine ⟨sCall, .ret (some (.int IntTy.i32 0)), hBody, ?_⟩
    right; left
    refine ⟨rfl, ?_, bp', bb', bc', val, sw', ?_, ?_⟩
    · rw [show k = (k - 1) + 1 by omega]
      rw [jpegHuffDecode.go]
      simp only [hspecGB]
    · simpa [sCall, jbrBlockV] using hmG
    · intro j hj
      simpa [sCall, Mem.upd, hj] using hotherG j hj
  · rcases hOk with ⟨hog, r, hspecGB, hmG, hotherG⟩
    have hgetEx1 : ExS Gen.prog
        ⟨frameLocals [0, 1] [.ptr brPtr 0, .int IntTy.u32 1], s0.mem, s0.ro⟩
        Gen.ni_jpeg_br_get_bits.body (.ret (some (.int IntTy.i32 1))) sg := by
      simpa [IntTy.i32, IntTy.u32, hog] using hgetEx
    let sCall : State := ⟨s0.locals.upd 5 (.int IntTy.i32 1), sg.mem, s0.ro⟩
    have hcallEx : ExS Gen.prog s0 dhCall .normal sCall := by
      unfold dhCall
      exact ExS.call_dst (p := Gen.prog) (d := 5) (f := 40)
        (args := [(.var 0), (.const (.int IntTy.u32 1))])
        (vs := [.ptr brPtr 0, .int IntTy.u32 1])
        (fn := Gen.ni_jpeg_br_get_bits) (v := .int IntTy.i32 1) (s' := sg)
        hargs hprog40 hlen40 hgetEx1
    have hl0Call : sCall.locals 0 = some (.ptr brPtr 0) := by simpa [sCall] using hl0
    have hl1Call : sCall.locals 1 = some (.ptr infoPtr 0) := by simpa [sCall] using hl1
    have hl2Call : sCall.locals 2 = some (.int IntTy.i32 tbl) := by simpa [sCall] using hl2
    have hl3Call : sCall.locals 3 = some (.int IntTy.u32 code) := by simpa [sCall] using hl3
    have hl4Call : sCall.locals 4 = some (.int IntTy.i32 i) := by simpa [sCall] using hl4
    have hl5Call : sCall.locals 5 = some (.int IntTy.i32 1) := by simp [sCall]
    have hmCall : sCall.mem brPtr =
        some (jbrBlockV bd esize r.2.bytePos r.2.bitbuf r.2.bitcount saw r.1 sym tail) := by
      simpa [sCall] using hmG
    have hotherCall : ∀ j, j ≠ brPtr → sCall.mem j = s0.mem j := by
      intro j hj
      simpa [sCall, Mem.upd, hj] using hotherG j hj
    have hHcall : HuffInfoHyp sCall.mem infoPtr st tbl :=
      huffInfoHyp_preserve hH sCall.mem brPtr hinfo_ne hotherCall
    have hbitlt : r.1 < 2 := jpegGetBits_one_bit_lt ent esize ⟨bp, bb, bc⟩ r.1 r.2 hspecGB
    obtain ⟨brf, hfill, hvEq, hbcEq, hbufEq, hbpEq⟩ :=
      jpegGetBits_one_spec ent esize ⟨bp, bb, bc⟩ r.1 r.2 hspecGB
    have hbb'lt : r.2.bitbuf < 4294967296 := by
      rw [hbufEq]
      split_ifs with hz
      · norm_num
      · exact lt_of_le_of_lt (Nat.mod_le _ _) (by have := jpegBrFill_go_bitbuf_lt ent esize 1 (esize + 2) ⟨bp, bb, bc⟩ brf hnw hfill; exact this)
    have hbc'32 : r.2.bitcount ≤ 31 := by
      have hp := jpegBrFill_some_props ent esize 1 ⟨bp, bb, bc⟩ brf hfill
      rw [hbcEq]
      rcases hp.2 with heq | hlt
      · rw [heq]
        exact Nat.le_trans (Nat.sub_le _ _) hbc32
      · have : brf.bitcount ≤ 8 := by omega
        omega
    have hbp' : r.2.bytePos ≤ esize := by
      rw [hbpEq]
      exact jpegBrFill_some_bple ent esize 1 ⟨bp, bb, bc⟩ brf hbp hfill
    have hnw' : (r.2.bitbuf + 1) * 2 ^ (8 * brSteps 1 r.2.bitcount) ≤ 4294967296 :=
      hnw_of_bitbuf_lt r.2.bitbuf r.2.bitcount hbb'lt (by
        intro hz
        rw [hbufEq]
        have hz' : brf.bitcount - 1 = 0 := by rwa [← hbcEq]
        simp [hz'])
    let code' := code * 2 + r.1
    have hbound : code * 2 < 4294967296 := by
      have hp : 2 ^ (i - 1) ≤ 32768 := Nat.pow_le_pow_right (by norm_num) (by omega : i - 1 ≤ 15)
      nlinarith
    have codeLt' : code' < 2 ^ ((i + 1) - 1) :=
      code_step_lt code r.1 i hcodeLt himin (by omega : i ≤ 16) hbitlt
    -- set local 6 = value
    let sSet6 : State := ⟨sCall.locals.upd 6 (.int IntTy.u32 r.1), sCall.mem, sCall.ro⟩
    have hSet6Ex : ExS Gen.prog sCall dhSetBit .normal sSet6 := by
      unfold dhSetBit
      exact ExS.set (p := Gen.prog) (s := sCall) (i := 6)
        (e := (.load (.int IntTy.u32) (.field (.var 0) 36)))
        (v := (.int IntTy.u32 r.1))
        (eval_value_field sCall brPtr bd esize r.2.bytePos r.2.bitbuf r.2.bitcount
          saw r.1 sym tail hmCall hl0Call (by have := hbitlt; omega))
    have hl6Set : sSet6.locals 6 = some (.int IntTy.u32 r.1) := by simp [sSet6]
    have hl3Set : sSet6.locals 3 = some (.int IntTy.u32 code) := by simpa [sSet6] using hl3Call
    have hl4Set : sSet6.locals 4 = some (.int IntTy.i32 i) := by simpa [sSet6] using hl4Call
    have hl0Set : sSet6.locals 0 = some (.ptr brPtr 0) := by simpa [sSet6] using hl0Call
    have hl1Set : sSet6.locals 1 = some (.ptr infoPtr 0) := by simpa [sSet6] using hl1Call
    have hl2Set : sSet6.locals 2 = some (.int IntTy.i32 tbl) := by simpa [sSet6] using hl2Call
    let sSet3 : State := ⟨sSet6.locals.upd 3 (.int IntTy.u32 code'), sSet6.mem, sSet6.ro⟩
    have hSet3Ex : ExS Gen.prog sSet6 dhSetCode .normal sSet3 := by
      unfold dhSetCode
      exact ExS.set (p := Gen.prog) (s := sSet6) (i := 3) (e := dhCodeExpr)
        (v := (.int IntTy.u32 code'))
        (by simpa [code'] using eval_code_update sSet6 code r.1 hl3Set hl6Set hbitlt hbound)
    have hl3Set3 : sSet3.locals 3 = some (.int IntTy.u32 code') := by simp [sSet3]
    have hl4Set3 : sSet3.locals 4 = some (.int IntTy.i32 i) := by simpa [sSet3] using hl4Set
    have hH3 : HuffInfoHyp sSet3.mem infoPtr st tbl := by simpa [sSet3, sSet6] using hHcall
    let p : Int := (huffTables st tbl).2.2.getD i (-1)
    let hmn : Int := (huffTables st tbl).1.getD i 0
    let hmx : Int := (huffTables st tbl).2.1.getD i 0
    have hprange := hH.ptrRange i (by omega : i ≤ 16)
    have hmnnonneg := hH.mnNonneg i (by omega : i ≤ 16)
    have hmnUpper := hH.mnUpper i (by omega : i ≤ 16)
    have hmxUpper := hH.mxUpper i (by omega : i ≤ 16)
    have hPtrEv : EvE Gen.prog sSet3 dhPtrNeg (boolVal (decide (p < 0))) := by
      unfold dhPtrNeg
      have hload := eval_info_ptr sSet3 infoPtr tbl i st hH3 hl1Set hl2Set hl4Set3 htbl (by omega : i ≤ 16)
      have hcast : EvE Gen.prog sSet3 (.cast IntTy.i32 (.load (.int IntTy.i16) dhPtrAddr))
          (.int IntTy.i32 (IntTy.wrap IntTy.i32 p)) := by
        refine EvE.cast (va := .int IntTy.i16 (IntTy.wrap IntTy.i16 p))
          (v := .int IntTy.i32 (IntTy.wrap IntTy.i32 p)) hload ?_
        simpa [p, IntTy.i16, IntTy.i32] using cast_i16_i32 p hprange.1 hprange.2
      refine EvE.bin hcast (EvE.const _) ?_
      have ht : IntTy.toInt (⟨32, true⟩ : IntTy) (IntTy.wrap (⟨32, true⟩ : IntTy) p) = p :=
        toInt_wrap_i32 (by omega) (by omega)
      have hb := bin_i32_lt (IntTy.wrap (⟨32, true⟩ : IntTy) p) 0
      rw [ht] at hb
      change evalBin .lt (some (⟨32, true⟩ : IntTy))
        (.int ⟨32, true⟩ (IntTy.wrap (⟨32, true⟩ : IntTy) p)) (.int ⟨32, true⟩ 0) =
        .ok (boolVal (decide (p < 0)))
      exact hb
    -- helper: build the cont/normal step state
    have mkStep : ∀ (hbitp : p ≥ 0) (hrange : EvE Gen.prog sSet3 dhInRange (boolVal (decide (code' ≥ hmn.toNat ∧ code' ≤ hmx.toNat)))), True := by
      intro; intro; trivial
    by_cases hpneg : p < 0
    · have hPtrTrue : EvE Gen.prog sSet3 dhPtrNeg (boolVal true) := by
        simpa [hpneg] using hPtrEv
      have hContEx : ExS Gen.prog sSet3 (.ite dhPtrNeg .cont .skip) .cont sSet3 :=
        ExS.ite (p := Gen.prog) (s := sSet3) (c := dhPtrNeg) (a := .cont) (b := .skip)
          (vc := boolVal true) (bc := true) (r := .cont) (s' := sSet3)
          hPtrTrue (truthy_boolVal true) (exS_cont Gen.prog sSet3)
      have hContSeq : ExS Gen.prog sSet3
          (.seq (.ite dhPtrNeg .cont .skip)
            (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip))
          .cont sSet3 := exS_seq_cont hContEx
      have hStepEx : ExS Gen.prog sCall dhStep .cont sSet3 := by
        unfold dhStep
        exact ExS.seq hSet6Ex (ExS.seq hSet3Ex hContSeq)
      have hOkFalse : EvE Gen.prog sCall dhOkZero (boolVal false) := by
        unfold dhOkZero
        refine EvE.bin (EvE.var hl5Call) (EvE.const _) ?_
        exact bin_i32_eq_1_0_false
      have hOkSkip : ExS Gen.prog sCall (.ite dhOkZero dhRet0 .skip) .normal sCall :=
        ExS.ite (p := Gen.prog) (s := sCall) (c := dhOkZero) (a := dhRet0) (b := .skip)
          (vc := boolVal false) (bc := false) (r := .normal) (s' := sCall)
          hOkFalse (truthy_boolVal false) (by simpa using ExS.skip)
      have hRest : ExS Gen.prog sCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep) .cont sSet3 :=
        ExS.seq hOkSkip hStepEx
      have hBody : ExS Gen.prog s0 dhLoopBody .cont sSet3 := by
        unfold dhLoopBody
        exact ExS.ite (p := Gen.prog) (s := s0) (c := dhGuard)
          (a := (.seq dhCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep))) (b := .brk)
          (vc := boolVal true) (bc := true) (r := .cont) (s' := sSet3)
          hGuardEv (truthy_boolVal true) (ExS.seq hcallEx hRest)
      obtain ⟨sNext, hNextEx, hl4Next, hlocNext, hmemNext, hroNext⟩ :=
        loop_step_exs sSet3 i hl4Set3 (by omega : i < 2147483647)
      refine ⟨sSet3, .cont, hBody, Or.inl ?_⟩
      refine ⟨Or.inr rfl, sNext, hNextEx, r.2.bytePos, r.2.bitbuf, r.2.bitcount, r.1, code', ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hlocNext 0 (by decide : 0 ≠ 4)]
          simpa [sSet3, sSet6] using hl0Call
        · rw [hlocNext 1 (by decide : 1 ≠ 4)]
          simpa [sSet3, sSet6] using hl1Call
        · rw [hlocNext 2 (by decide : 2 ≠ 4)]
          simpa [sSet3, sSet6] using hl2Call
        · rw [hlocNext 3 (by decide : 3 ≠ 4)]
          simpa [sSet3] using hl3Set3
        · exact hl4Next
        · rw [hmemNext]
          simpa [sSet3, sSet6] using hmCall
        · rw [hroNext]
          simpa [sSet3, sSet6] using (hinv.ro)
        · exact hbp'
        · exact hnw'
        · exact hbc'32
        · have hvv : r.1 < 4294967296 := by omega
          exact hvv
        · exact hsym
        · exact codeLt'
        · have hf := hinv.fuel
          omega
        · rw [hinv.spec]
          rw [show k = (k - 1) + 1 by omega]
          rw [jpegHuffDecode.go]
          simp only [hspecGB]
          rw [if_pos hpneg]
          rfl
      · intro j hj
        rw [hmemNext]
        change sSet3.mem j = s0.mem j
        simpa [sSet3, sSet6, sCall, Mem.upd, hj] using hotherG j hj
    · have hpnonneg : 0 ≤ p := by omega
      have hmnlt' : hmn.toNat < 65536 := by omega
      have hmxlt' : hmx.toNat < 65536 := by omega
      have hminEv : EvE Gen.prog sSet3 (.cast IntTy.u32 (.load (.int IntTy.u16) dhMinAddr))
          (.int IntTy.u32 hmn.toNat) := by
        refine EvE.cast (va := .int IntTy.u16 hmn.toNat) (v := .int IntTy.u32 hmn.toNat)
          (eval_info_min sSet3 infoPtr tbl i st hH3 hl1Set hl2Set hl4Set3 htbl (by omega : i ≤ 16)) ?_
        simpa [hmn, IntTy.u16, IntTy.u32] using cast_u16_u32_small hmn.toNat hmnlt'
      have hmaxEv : EvE Gen.prog sSet3 (.cast IntTy.u32 (.load (.int IntTy.u16) dhMaxAddr))
          (.int IntTy.u32 hmx.toNat) := by
        refine EvE.cast (va := .int IntTy.u16 hmx.toNat) (v := .int IntTy.u32 hmx.toNat)
          (eval_info_max sSet3 infoPtr tbl i st hH3 hl1Set hl2Set hl4Set3 htbl (by omega : i ≤ 16)) ?_
        simpa [hmx, IntTy.u16, IntTy.u32] using cast_u16_u32_small hmx.toNat hmxlt'
      have hgeEv : EvE Gen.prog sSet3
          (.bin .ge (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.load (.int IntTy.u16) dhMinAddr)))
          (boolVal (decide (code' ≥ hmn.toNat))) := by
        refine EvE.bin (va := .int IntTy.u32 code') (vb := .int IntTy.u32 hmn.toNat)
          (v := boolVal (decide (code' ≥ hmn.toNat))) (EvE.var hl3Set3) hminEv ?_
        simpa [IntTy.u32] using bin_u32_ge code' hmn.toNat
      have hleEv : EvE Gen.prog sSet3
          (.bin .le (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.load (.int IntTy.u16) dhMaxAddr)))
          (boolVal (decide (code' ≤ hmx.toNat))) := by
        refine EvE.bin (va := .int IntTy.u32 code') (vb := .int IntTy.u32 hmx.toNat)
          (v := boolVal (decide (code' ≤ hmx.toNat))) (EvE.var hl3Set3) hmaxEv ?_
        simpa [IntTy.u32] using bin_u32_le code' hmx.toNat
      have hPtrFalse : EvE Gen.prog sSet3 dhPtrNeg (boolVal false) := by
        simpa [hpneg] using hPtrEv
      have hPtrSkip : ExS Gen.prog sSet3 (.ite dhPtrNeg .cont .skip) .normal sSet3 :=
        ExS.ite (p := Gen.prog) (s := sSet3) (c := dhPtrNeg) (a := .cont) (b := .skip)
          (vc := boolVal false) (bc := false) (r := .normal) (s' := sSet3)
          hPtrFalse (truthy_boolVal false) (by simpa using ExS.skip)
      have hOkFalse : EvE Gen.prog sCall dhOkZero (boolVal false) := by
        unfold dhOkZero
        refine EvE.bin (EvE.var hl5Call) (EvE.const _) ?_
        exact bin_i32_eq_1_0_false
      have hOkSkip : ExS Gen.prog sCall (.ite dhOkZero dhRet0 .skip) .normal sCall :=
        ExS.ite (p := Gen.prog) (s := sCall) (c := dhOkZero) (a := dhRet0) (b := .skip)
          (vc := boolVal false) (bc := false) (r := .normal) (s' := sCall)
          hOkFalse (truthy_boolVal false) (by simpa using ExS.skip)
      by_cases hge : code' ≥ hmn.toNat
      · have hgeTrue : EvE Gen.prog sSet3
            (.bin .ge (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.load (.int IntTy.u16) dhMinAddr)))
            (boolVal true) := by simpa [hge] using hgeEv
        by_cases hle : code' ≤ hmx.toNat
        · have hleTrue : EvE Gen.prog sSet3
              (.bin .le (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.load (.int IntTy.u16) dhMaxAddr)))
              (boolVal true) := by simpa [hle] using hleEv
          -- in range
          have hmnleInt : hmn ≤ (code' : Int) := by
            have hleNat : (hmn.toNat : Int) ≤ (code' : Int) := by omega
            have hn : (hmn.toNat : Int) = hmn := Int.toNat_of_nonneg hmnnonneg
            rwa [hn] at hleNat
          have hleInt : (code' : Int) ≤ hmx := by
            have hleNat : (code' : Int) ≤ (hmx.toNat : Int) := by omega
            have hmxnonneg : 0 ≤ hmx := by simpa [hmx] using hH.mxNonneg i (by omega : i ≤ 16)
            have hn : (hmx.toNat : Int) = hmx := Int.toNat_of_nonneg hmxnonneg
            rwa [hn] at hleNat
          let idxNat : Nat := (p + ((code' : Int) - hmn)).toNat
          have hidx : idxNat < (st.huffVals.getD tbl []).length := by
            dsimp [idxNat]
            have hsumle : p + ((code' : Int) - hmn) ≤ p + (hmx - hmn) := by omega
            exact lt_of_le_of_lt (Int.toNat_le_toNat hsumle)
              (by simpa [p, hmn, hmx] using hH.idxBound i hguard hpnonneg)
          have hidxEv := eval_idx_expr sSet3 infoPtr tbl i code' st hH3 hl1Set hl2Set
            hl3Set3 hl4Set3 htbl (by omega : i ≤ 16)
            hprange hmnnonneg hmnUpper hmnleInt (by omega : code' < 65536) hpnonneg
          let sSet7 : State := ⟨sSet3.locals.upd 7 (.int IntTy.i32 idxNat), sSet3.mem, sSet3.ro⟩
          have hSet7Ex : ExS Gen.prog sSet3 (.set 7 dhSetIdx) .normal sSet7 := by
            exact ExS.set (p := Gen.prog) (s := sSet3) (i := 7) (e := dhSetIdx)
              (v := (.int IntTy.i32 idxNat)) (by simpa [p, hmn, idxNat] using hidxEv)
          have hl7Set : sSet7.locals 7 = some (.int IntTy.i32 idxNat) := by simp [sSet7]
          have hl0Set3 : sSet3.locals 0 = some (.ptr brPtr 0) := by simpa [sSet3, sSet6] using hl0Call
          have hl1Set3 : sSet3.locals 1 = some (.ptr infoPtr 0) := by simpa [sSet3, sSet6] using hl1Set
          have hl2Set3 : sSet3.locals 2 = some (.int IntTy.i32 tbl) := by simpa [sSet3, sSet6] using hl2Set
          have hValEv := eval_info_val sSet7 infoPtr tbl idxNat st
            (by simpa [sSet7] using hH3) (by simpa [sSet7] using hl1Set3)
            (by simpa [sSet7] using hl2Set3) hl7Set htbl hidx
          let symVal : Nat := (st.huffVals.getD tbl []).getD idxNat 0
          let sFinal : State := ⟨sSet7.locals,
            Mem.upd sSet7.mem brPtr (jbrBlockV bd esize r.2.bytePos r.2.bitbuf r.2.bitcount
              saw r.1 symVal tail), sSet7.ro⟩
          have hStoreEx : ExS Gen.prog sSet7 dhStoreSym .normal sFinal := by
            unfold dhStoreSym
            have hf : EvE Gen.prog sSet7 (.field (.var 0) 40) (.ptr brPtr 40) :=
              EvE.field (EvE.var (by simpa [sSet7] using hl0Set3))
                (ptrAddN_ok (by simpa [sSet7, sSet3, sSet6] using hmCall) (by simp [jbrBlockV] <;> omega))
            have hst : store sSet7.mem (.int IntTy.u8) (.ptr brPtr 40) (.int IntTy.u8 symVal) =
                .ok (Mem.upd sSet7.mem brPtr
                  (jbrBlockV bd esize r.2.bytePos r.2.bitbuf r.2.bitcount saw r.1 symVal tail)) := by
              have hmSet7 : sSet7.mem brPtr =
                  some (jbrBlockV bd esize r.2.bytePos r.2.bitbuf r.2.bitcount saw r.1 sym tail) := by
                simpa [sSet7, sSet3, sSet6] using hmCall
              simpa [jbrBlockV, IntTy.u8] using
                (store_jbr_sym sSet7.mem brPtr bd esize r.2.bytePos r.2.bitbuf r.2.bitcount
                  saw r.1 sym symVal tail hmSet7 (hH.valsByte idxNat hidx))
            exact ExS.store (p := Gen.prog) (s := sSet7) (ty := (.int IntTy.u8))
              (a := (.field (.var 0) 40)) (e := (.load (.int IntTy.u8) dhValAddr))
              (pa := (.ptr brPtr 40)) (v := (.int IntTy.u8 symVal))
              hf (by simpa [symVal] using hValEv) (by simpa [sFinal] using (hinv.ro)) hst
          have hRetEx : ExS Gen.prog sFinal dhRet1 (.ret (some (.int IntTy.i32 1))) sFinal :=
            ExS.ret (EvE.const _)
          have hRangeTrue : EvE Gen.prog sSet3 dhInRange (boolVal true) :=
            EvE.land_true hgeTrue (truthy_boolVal true) hleTrue (truthy_boolVal true)
          have hRangeIte : ExS Gen.prog sSet3
              (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip)
              (.ret (some (.int IntTy.i32 1))) sFinal :=
            ExS.ite (p := Gen.prog) (s := sSet3) (c := dhInRange)
              (a := (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1))) (b := .skip)
              (vc := boolVal true) (bc := true) (r := .ret (some (.int IntTy.i32 1))) (s' := sFinal)
              hRangeTrue (truthy_boolVal true)
              (ExS.seq hSet7Ex (ExS.seq hStoreEx hRetEx))
          have hInner : ExS Gen.prog sSet3
              (.seq (.ite dhPtrNeg .cont .skip)
                (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip))
              (.ret (some (.int IntTy.i32 1))) sFinal := ExS.seq hPtrSkip hRangeIte
          have hStepEx : ExS Gen.prog sCall dhStep (.ret (some (.int IntTy.i32 1))) sFinal := by
            unfold dhStep
            exact ExS.seq hSet6Ex (ExS.seq hSet3Ex hInner)
          have hRest : ExS Gen.prog sCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep)
              (.ret (some (.int IntTy.i32 1))) sFinal := ExS.seq hOkSkip hStepEx
          have hBody : ExS Gen.prog s0 dhLoopBody (.ret (some (.int IntTy.i32 1))) sFinal := by
            unfold dhLoopBody
            exact ExS.ite (p := Gen.prog) (s := s0) (c := dhGuard)
              (a := (.seq dhCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep))) (b := .brk)
              (vc := boolVal true) (bc := true) (r := .ret (some (.int IntTy.i32 1))) (s' := sFinal)
              hGuardEv (truthy_boolVal true) (ExS.seq hcallEx hRest)
          refine ⟨sFinal, .ret (some (.int IntTy.i32 1)), hBody, ?_⟩
          right; right
          have hvlt : r.1 < 2 := hbitlt
          refine ⟨rfl, r.1, hvlt, ⟨symVal, ⟨r.2.bytePos, r.2.bitbuf, r.2.bitcount⟩⟩, ?_, ?_, ?_⟩
          · rw [show k = (k - 1) + 1 by omega]
            rw [jpegHuffDecode.go]
            simp only [hspecGB]
            rw [if_neg hpneg]
            rw [if_pos ⟨hmnleInt, hleInt⟩]
            rfl
          · change sFinal.mem brPtr = some (jbrBlockV bd esize r.2.bytePos r.2.bitbuf r.2.bitcount saw r.1 symVal tail)
            simp [sFinal, Mem.upd, jbrBlockV]
          · intro j hj
            simpa [sFinal, sSet7, sSet3, sSet6, sCall, Mem.upd, hj] using hotherG j hj
        · have hleFalse : EvE Gen.prog sSet3
              (.bin .le (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.load (.int IntTy.u16) dhMaxAddr)))
              (boolVal false) := by simpa [hle] using hleEv
          -- out of range: normal step
          have hRangeFalse : EvE Gen.prog sSet3 dhInRange (boolVal false) :=
            EvE.land_true hgeTrue (truthy_boolVal true) hleFalse (truthy_boolVal false)
          have hRangeSkip : ExS Gen.prog sSet3
              (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip)
              .normal sSet3 :=
            ExS.ite (p := Gen.prog) (s := sSet3) (c := dhInRange)
              (a := (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1))) (b := .skip)
              (vc := boolVal false) (bc := false) (r := .normal) (s' := sSet3)
              hRangeFalse (truthy_boolVal false) (by simpa using ExS.skip)
          have hInner : ExS Gen.prog sSet3
              (.seq (.ite dhPtrNeg .cont .skip)
                (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip))
              .normal sSet3 := ExS.seq hPtrSkip hRangeSkip
          have hStepBody : ExS Gen.prog sCall dhStep .normal sSet3 := by
            unfold dhStep
            exact ExS.seq hSet6Ex (ExS.seq hSet3Ex hInner)
          have hRest : ExS Gen.prog sCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep) .normal sSet3 :=
            ExS.seq hOkSkip hStepBody
          have hBody : ExS Gen.prog s0 dhLoopBody .normal sSet3 := by
            unfold dhLoopBody
            exact ExS.ite (p := Gen.prog) (s := s0) (c := dhGuard)
              (a := (.seq dhCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep))) (b := .brk)
              (vc := boolVal true) (bc := true) (r := .normal) (s' := sSet3)
              hGuardEv (truthy_boolVal true) (ExS.seq hcallEx hRest)
          obtain ⟨sNext, hNextEx, hl4Next, hlocNext, hmemNext, hroNext⟩ :=
            loop_step_exs sSet3 i hl4Set3 (by omega : i < 2147483647)
          refine ⟨sSet3, .normal, hBody, Or.inl ?_⟩
          refine ⟨Or.inl rfl, sNext, hNextEx, r.2.bytePos, r.2.bitbuf, r.2.bitcount, r.1, code', ?_, ?_⟩
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hlocNext 0 (by decide : 0 ≠ 4)]
              simpa [sSet3, sSet6] using hl0Call
            · rw [hlocNext 1 (by decide : 1 ≠ 4)]
              simpa [sSet3, sSet6] using hl1Call
            · rw [hlocNext 2 (by decide : 2 ≠ 4)]
              simpa [sSet3, sSet6] using hl2Call
            · rw [hlocNext 3 (by decide : 3 ≠ 4)]
              simpa [sSet3] using hl3Set3
            · exact hl4Next
            · rw [hmemNext]
              simpa [sSet3, sSet6] using hmCall
            · rw [hroNext]
              simpa [sSet3, sSet6] using (hinv.ro)
            · exact hbp'
            · exact hnw'
            · exact hbc'32
            · exact (by have := hbitlt; omega : r.1 < 4294967296)
            · exact hsym
            · exact codeLt'
            · omega
            · rw [hinv.spec]
              rw [show k = (k - 1) + 1 by omega]
              rw [jpegHuffDecode.go]
              simp only [hspecGB]
              rw [if_neg hpneg]
              have hmxn : 0 ≤ hmx := by simpa [hmx] using hH.mxNonneg i (by omega : i ≤ 16)
              have hn : (hmx.toNat : Int) = hmx := Int.toNat_of_nonneg hmxn
              have hcontra : ¬ ((code' : Int) ≤ hmx) := by
                rw [← hn]
                omega
              rw [if_neg (by intro h; exact hcontra h.2)]
              rfl
          · intro j hj
            rw [hmemNext]
            simpa [sSet3, sSet6, sCall, Mem.upd, hj] using hotherG j hj
      · have hgeFalse : EvE Gen.prog sSet3
            (.bin .ge (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.load (.int IntTy.u16) dhMinAddr)))
            (boolVal false) := by simpa [hge] using hgeEv
        have hRangeFalse : EvE Gen.prog sSet3 dhInRange (boolVal false) :=
          EvE.land_false hgeFalse (truthy_boolVal false)
        have hRangeSkip : ExS Gen.prog sSet3
            (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip)
            .normal sSet3 :=
          ExS.ite (p := Gen.prog) (s := sSet3) (c := dhInRange)
            (a := (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1))) (b := .skip)
            (vc := boolVal false) (bc := false) (r := .normal) (s' := sSet3)
            hRangeFalse (truthy_boolVal false) (by simpa using ExS.skip)
        have hInner : ExS Gen.prog sSet3
            (.seq (.ite dhPtrNeg .cont .skip)
              (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip))
            .normal sSet3 := ExS.seq hPtrSkip hRangeSkip
        have hStepBody : ExS Gen.prog sCall dhStep .normal sSet3 := by
          unfold dhStep
          exact ExS.seq hSet6Ex (ExS.seq hSet3Ex hInner)
        have hRest : ExS Gen.prog sCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep) .normal sSet3 :=
          ExS.seq hOkSkip hStepBody
        have hBody : ExS Gen.prog s0 dhLoopBody .normal sSet3 := by
          unfold dhLoopBody
          exact ExS.ite (p := Gen.prog) (s := s0) (c := dhGuard)
            (a := (.seq dhCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep))) (b := .brk)
            (vc := boolVal true) (bc := true) (r := .normal) (s' := sSet3)
            hGuardEv (truthy_boolVal true) (ExS.seq hcallEx hRest)
        obtain ⟨sNext, hNextEx, hl4Next, hlocNext, hmemNext, hroNext⟩ :=
          loop_step_exs sSet3 i hl4Set3 (by omega : i < 2147483647)
        refine ⟨sSet3, .normal, hBody, Or.inl ?_⟩
        refine ⟨Or.inl rfl, sNext, hNextEx, r.2.bytePos, r.2.bitbuf, r.2.bitcount, r.1, code', ?_, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hlocNext 0 (by decide : 0 ≠ 4)]
            simpa [sSet3, sSet6] using hl0Call
          · rw [hlocNext 1 (by decide : 1 ≠ 4)]
            simpa [sSet3, sSet6] using hl1Call
          · rw [hlocNext 2 (by decide : 2 ≠ 4)]
            simpa [sSet3, sSet6] using hl2Call
          · rw [hlocNext 3 (by decide : 3 ≠ 4)]
            simpa [sSet3] using hl3Set3
          · exact hl4Next
          · rw [hmemNext]
            simpa [sSet3, sSet6] using hmCall
          · rw [hroNext]
            simpa [sSet3, sSet6] using (hinv.ro)
          · exact hbp'
          · exact hnw'
          · exact hbc'32
          · exact (by have := hbitlt; omega : r.1 < 4294967296)
          · exact hsym
          · exact codeLt'
          · have hf := hinv.fuel
            omega
          · rw [hinv.spec]
            rw [show k = (k - 1) + 1 by omega]
            rw [jpegHuffDecode.go]
            simp only [hspecGB]
            rw [if_neg hpneg]
            have hmn0 : 0 ≤ hmn := by simpa [hmn] using hH.mnNonneg i (by omega : i ≤ 16)
            have hn : (hmn.toNat : Int) = hmn := Int.toNat_of_nonneg hmn0
            have hcontra : ¬ (hmn ≤ (code' : Int)) := by
              rw [← hn]
              omega
            rw [if_neg (by intro h; exact hcontra h.1)]
            rfl
        · intro j hj
          rw [hmemNext]
          change sSet3.mem j = s0.mem j
          simpa [sSet3, sSet6, sCall, Mem.upd, hj] using hotherG j hj
/-! ## Invalid-table early return (compiling subset) -/
theorem ni_jpeg_decode_huffman_invalid_exs (m : Mem) (brPtr infoPtr tbl : Nat)
    (st : JpegSt) (hH : HuffInfoHyp m infoPtr st tbl) (htbl : tbl ≤ 7)
    (hinvalid : tbl > 7 ∨ st.haveHuff.getD tbl false = false) :
    ∃ s' : State, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int IntTy.i32 tbl], m, false⟩
      Gen.ni_jpeg_decode_huffman.body (.ret (some (.int IntTy.i32 0))) s' ∧
      s'.mem = m ∧ jpegHuffDecode [] 0 st tbl ⟨0, 0, 0⟩ = none := by
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int IntTy.i32 tbl], m, false⟩
  have hl1 : s0.locals 1 = some (.ptr infoPtr 0) := rfl
  have hl2 : s0.locals 2 = some (.int IntTy.i32 tbl) := rfl
  have hCondTrue : EvE Gen.prog s0 dhInvalid (boolVal true) := by
    unfold dhInvalid
    have hlt : EvE Gen.prog s0
        (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
        (boolVal false) := by
      refine EvE.bin (EvE.var hl2) (EvE.const _) ?_
      have h := bin_i32_lt tbl 0
      rw [toInt_i32_small (by omega : tbl < 2147483648), toInt_i32_zero] at h
      change evalBin .lt (some IntTy.i32) (.int IntTy.i32 tbl) (.int IntTy.i32 0) =
        .ok (boolVal false) at h
      exact h
    rcases hinvalid with hgt | hhave
    · have hgtE : EvE Gen.prog s0
          (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 7)))
          (boolVal true) := by
        refine EvE.bin (EvE.var hl2) (EvE.const _) ?_
        simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt, IntTy.modulus]
        omega
      have hinner : EvE Gen.prog s0
          (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
            (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 7))))
          (boolVal true) :=
        EvE.lor_false (a := (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0))))
          (b := (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 7))))
          (va := boolVal false) (vb := boolVal true) (bb := true)
          hlt (truthy_boolVal false) hgtE (truthy_boolVal true)
      exact EvE.lor_true hinner (truthy_boolVal true)
    · have hgtE : EvE Gen.prog s0
          (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 7)))
          (boolVal false) := by
        refine EvE.bin (EvE.var hl2) (EvE.const _) ?_
        simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt, IntTy.modulus,
          IntTy.i32, IntTy.signed, IntTy.width, show ¬ (tbl > 7) from by omega,
          show ¬ (2147483648 ≤ tbl) from by omega]
      have hlorF : EvE Gen.prog s0
          (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
            (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 7))))
          (boolVal false) :=
        EvE.lor_false (a := (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0))))
          (b := (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 7))))
          (va := boolVal false) (vb := boolVal false) (bb := false)
          hlt (truthy_boolVal false) hgtE (truthy_boolVal false)
      have hload := eval_info_have s0 infoPtr tbl st hH hl1 hl2 htbl
      have hval : (if st.haveHuff.getD tbl false then 1 else 0) = 0 := by rw [hhave]; rfl
      have hload0 : EvE Gen.prog s0
          (.load (.int IntTy.u8) (.index (.field (.var 1) 295) (.var 2) 1))
          (.int IntTy.u8 0) := by simpa only [hval] using hload
      have hcast : EvE Gen.prog s0
          (.cast IntTy.u32 (.load (.int IntTy.u8) (.index (.field (.var 1) 295) (.var 2) 1)))
          (.int IntTy.u32 0) :=
        EvE.cast (va := .int IntTy.u8 0) (v := .int IntTy.u32 0) hload0 (by
          change evalCast (⟨32, false⟩ : IntTy) (.int ⟨8, false⟩ 0) = .ok (.int ⟨32, false⟩ 0)
          norm_num [evalCast, IntTy.modulus])
      have hzero : EvE Gen.prog s0
          (.bin .eq (some IntTy.u32)
            (.cast IntTy.u32 (.load (.int IntTy.u8) (.index (.field (.var 1) 295) (.var 2) 1)))
            (.const (.int IntTy.u32 0)))
          (boolVal true) := by
        refine EvE.bin hcast (EvE.const _) ?_
        simpa [IntTy.u32] using (bin_u32_eq 0 0)
      exact EvE.lor_false hlorF (truthy_boolVal false) hzero (truthy_boolVal true)
  let sSet3 : State := ⟨s0.locals.upd 3 (.int IntTy.u32 0), s0.mem, s0.ro⟩
  have hSet3 : ExS Gen.prog s0 (.set 3 (.const (.int IntTy.u32 0))) .normal sSet3 := by
    exact ExS.set (p := Gen.prog) (s := s0) (i := 3)
      (e := (.const (.int IntTy.u32 0))) (v := .int IntTy.u32 0) (EvE.const _)
  have hCondTrue : EvE Gen.prog sSet3 dhInvalid (boolVal true) := by
    unfold dhInvalid
    have hlt : EvE Gen.prog sSet3
        (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
        (boolVal false) := by
      refine EvE.bin (EvE.var hl2) (EvE.const _) ?_
      have h := bin_i32_lt tbl 0
      rw [toInt_i32_small (by omega : tbl < 2147483648), toInt_i32_zero] at h
      change evalBin .lt (some IntTy.i32) (.int IntTy.i32 tbl) (.int IntTy.i32 0) =
        .ok (boolVal false) at h
      exact h
    rcases hinvalid with hgt | hhave
    · have hgtE : EvE Gen.prog sSet3
          (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 7)))
          (boolVal true) := by
        refine EvE.bin (EvE.var hl2) (EvE.const _) ?_
        simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt, IntTy.modulus]
        omega
      have hinner : EvE Gen.prog sSet3
          (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
            (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 7))))
          (boolVal true) :=
        EvE.lor_false (a := (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0))))
          (b := (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 7))))
          (va := boolVal false) (vb := boolVal true) (bb := true)
          hlt (truthy_boolVal false) hgtE (truthy_boolVal true)
      exact EvE.lor_true hinner (truthy_boolVal true)
    · have hgtE : EvE Gen.prog sSet3
          (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 7)))
          (boolVal false) := by
        refine EvE.bin (EvE.var hl2) (EvE.const _) ?_
        simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt, IntTy.modulus,
          IntTy.i32, IntTy.signed, IntTy.width, show ¬ (tbl > 7) from by omega,
          show ¬ (2147483648 ≤ tbl) from by omega]
      have hlorF : EvE Gen.prog sSet3
          (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
            (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 7))))
          (boolVal false) :=
        EvE.lor_false (a := (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0))))
          (b := (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 7))))
          (va := boolVal false) (vb := boolVal false) (bb := false)
          hlt (truthy_boolVal false) hgtE (truthy_boolVal false)
      have hload := eval_info_have sSet3 infoPtr tbl st hH hl1 hl2 htbl
      have hval : (if st.haveHuff.getD tbl false then 1 else 0) = 0 := by rw [hhave]; rfl
      have hload0 : EvE Gen.prog sSet3
          (.load (.int IntTy.u8) (.index (.field (.var 1) 295) (.var 2) 1))
          (.int IntTy.u8 0) := by simpa only [hval] using hload
      have hcast : EvE Gen.prog sSet3
          (.cast IntTy.u32 (.load (.int IntTy.u8) (.index (.field (.var 1) 295) (.var 2) 1)))
          (.int IntTy.u32 0) :=
        EvE.cast (va := .int IntTy.u8 0) (v := .int IntTy.u32 0) hload0 (by
          change evalCast (⟨32, false⟩ : IntTy) (.int ⟨8, false⟩ 0) = .ok (.int ⟨32, false⟩ 0)
          norm_num [evalCast, IntTy.modulus])
      have hzero : EvE Gen.prog sSet3
          (.bin .eq (some IntTy.u32)
            (.cast IntTy.u32 (.load (.int IntTy.u8) (.index (.field (.var 1) 295) (.var 2) 1)))
            (.const (.int IntTy.u32 0)))
          (boolVal true) := by
        refine EvE.bin hcast (EvE.const _) ?_
        simpa [IntTy.u32] using (bin_u32_eq 0 0)
      exact EvE.lor_false hlorF (truthy_boolVal false) hzero (truthy_boolVal true)
  have hIte : ExS Gen.prog sSet3 (.ite dhInvalid dhRet0 .skip)
      (.ret (some (.int IntTy.i32 0))) sSet3 :=
    ExS.ite (p := Gen.prog) (s := sSet3) (c := dhInvalid) (a := dhRet0) (b := .skip)
      (vc := boolVal true) (bc := true) (r := .ret (some (.int IntTy.i32 0))) (s' := sSet3)
      hCondTrue (truthy_boolVal true) (ExS.ret (EvE.const _))
  have hBody : ExS Gen.prog s0 dhBody (.ret (some (.int IntTy.i32 0))) sSet3 := by
    unfold dhBody
    exact ExS.seq hSet3 (ExS.seq_ret hIte)
  refine ⟨sSet3, ?_, rfl, ?_⟩
  · rw [← dhBody_eq]
    exact hBody
  · rcases hinvalid with hgt | hhave
    · unfold jpegHuffDecode
      rw [if_pos (by left; exact hgt)]
    · unfold jpegHuffDecode
      rw [if_pos (by right; exact hhave)]

/-! ## Fuel induction for the decode loop -/


/-! ## Fuel induction for the decode loop -/

theorem huff_loop_exs (s0 : State) (brPtr infoPtr bd : Nat) (ent : List UInt8)
    (esize : Nat) (st : JpegSt) (tbl : Nat) (br0 : JBr)
    (bp bb bc saw val sym i code k : Nat) (tail : List UInt8)
    (hH : HuffInfoHyp s0.mem infoPtr st tbl)
    (hbd : bd < 4294967296) (hbdne : bd ≠ brPtr) (hmdata : s0.mem bd = some ent)
    (hesize : esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
    (hsaw : saw < 4294967296) (htbl : tbl ≤ 7) (himin : 1 ≤ i)
    (hiUpper : i < 2147483648) (hinfo_ne : infoPtr ≠ brPtr)
    (hinv : HuffInv s0 brPtr infoPtr bd ent esize st tbl br0
      bp bb bc saw val sym i code k tail) :
    ∃ s' o, ExS Gen.prog s0 dhLoop o s' ∧
      ((o = .normal ∧
        jpegHuffDecode.go ent esize (st.huffVals.getD tbl [])
          (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
          16 1 0 br0 = none ∧
        ∃ bp' bb' bc' val' : Nat,
          s'.mem brPtr = some (jbrBlockV bd esize bp' bb' bc' saw val' sym tail) ∧
          (∀ j, j ≠ brPtr → s'.mem j = s0.mem j)) ∨
       (o = .ret (some (.int IntTy.i32 0)) ∧
        jpegHuffDecode.go ent esize (st.huffVals.getD tbl [])
          (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
          16 1 0 br0 = none ∧
        ∃ bp' bb' bc' val' sw' : Nat,
          s'.mem brPtr = some (jbrBlockV bd esize bp' bb' bc' sw' val' sym tail) ∧
          (∀ j, j ≠ brPtr → s'.mem j = s0.mem j)) ∨
       (o = .ret (some (.int IntTy.i32 1)) ∧
        ∃ val' : Nat, val' < 2 ∧ ∃ r : Nat × JBr,
          jpegHuffDecode.go ent esize (st.huffVals.getD tbl [])
            (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
            16 1 0 br0 = some r ∧
          s'.mem brPtr = some (jbrBlockV bd esize r.2.bytePos r.2.bitbuf r.2.bitcount
            saw val' r.1 tail) ∧
          (∀ j, j ≠ brPtr → s'.mem j = s0.mem j))) := by
  induction k generalizing s0 bp bb bc saw val sym i code with
  | zero =>
      have hi : 17 - i = 0 := hinv.fuel.symm
      have higt : 16 < i := by omega
      have hl4 := hinv.loc4
      have hmbr := hinv.mbr
      have hGuardFalse : EvE Gen.prog s0 dhGuard (boolVal false) := by
        unfold dhGuard
        refine EvE.bin (EvE.var hl4) (EvE.const _) ?_
        have h := bin_i32_le i 16
        rw [toInt_i32_small hiUpper,
          toInt_i32_small (by norm_num : 16 < 2147483648)] at h
        change evalBin .le (some IntTy.i32) (.int IntTy.i32 i) (.int IntTy.i32 16) =
          .ok (boolVal (decide ((i : Int) ≤ (16 : Int)))) at h
        have hn : ¬ ((i : Int) ≤ (16 : Int)) := by omega
        rw [decide_eq_false hn] at h
        exact h
      have hBodyBrk : ExS Gen.prog s0 dhLoopBody .brk s0 := by
        unfold dhLoopBody
        exact ExS.ite (p := Gen.prog) (s := s0) (c := dhGuard)
          (a := (.seq dhCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep))) (b := .brk)
          (vc := boolVal false) (bc := false) (r := .brk) (s' := s0)
          hGuardFalse (truthy_boolVal false) (by simpa using ExS.brk)
      have hBody : ExS Gen.prog s0 dhLoop .normal s0 :=
        ExS.loop_brk (p := Gen.prog) (body := dhLoopBody) (step := dhLoopStep) hBodyBrk
      refine ⟨s0, .normal, hBody, Or.inl ?_⟩
      refine ⟨rfl, ?_, bp, bb, bc, val, hmbr, ?_⟩
      · rw [hinv.spec]
        rfl
      · intro j hj
        rfl
  | succ k ih =>
      have hguard : i ≤ 16 := by
        have hf := hinv.fuel
        omega
      obtain ⟨sBody, o, hBodyEx, hRest⟩ :=
        huff_step_exs s0 brPtr infoPtr bd ent esize st tbl br0 bp bb bc saw val sym i code (k + 1)
          tail hH hbd hbdne hmdata hesize hesize64 hsaw htbl himin hinfo_ne hinv hguard
      rcases hRest with hcont | hret0 | hret1
      · rcases hcont with ⟨ho, sNext, hStepEx, bp', bb', bc', val', code', hinvNext, hother⟩
        have hHNext : HuffInfoHyp sNext.mem infoPtr st tbl :=
          huffInfoHyp_preserve hH sNext.mem brPtr hinfo_ne hother
        have hbdne' : bd ≠ brPtr := hbdne
        have hmdataNext : sNext.mem bd = some ent := by
          rw [hother bd hbdne']
          exact hmdata
        obtain ⟨sFinal, oFinal, hLoopFinal, hDoneFinal⟩ :=
          ih sNext bp' bb' bc' saw val' sym (i + 1) code'
            hHNext hmdataNext hsaw (by omega) (by omega) hinvNext
        refine ⟨sFinal, oFinal, ?_, ?_⟩
        · exact ExS.loop_next (p := Gen.prog) (body := dhLoopBody) (step := dhLoopStep)
            (s1 := sBody) (s2 := sNext) (r := oFinal) (o := o)
            hBodyEx ho hStepEx hLoopFinal
        · rcases hDoneFinal with hnormF | hret0F | hret1F
          · rcases hnormF with ⟨hoF, hspecF, bp2, bb2, bc2, val2, hmF, hotherF⟩
            refine Or.inl ⟨hoF, hspecF, bp2, bb2, bc2, val2, hmF, ?_⟩
            intro j hj
            rw [hotherF j hj]
            exact hother j hj
          · rcases hret0F with ⟨hoF, hspecF, bp2, bb2, bc2, val2, sw2, hmF, hotherF⟩
            refine Or.inr (Or.inl ⟨hoF, hspecF, bp2, bb2, bc2, val2, sw2, hmF, ?_⟩)
            intro j hj
            rw [hotherF j hj]
            exact hother j hj
          · rcases hret1F with ⟨hoF, val2, hv2, r2, hspecF, hmF, hotherF⟩
            refine Or.inr (Or.inr ⟨hoF, val2, hv2, r2, hspecF, hmF, ?_⟩)
            intro j hj
            rw [hotherF j hj]
            exact hother j hj
      · rcases hret0 with ⟨ho, hspec, bp', bb', bc', val', sw', hmFinal, hother⟩
        refine ⟨sBody, .ret (some (.int IntTy.i32 0)), ?_, ?_⟩
        · have hb0 : ExS Gen.prog s0 dhLoopBody (.ret (some (.int IntTy.i32 0))) sBody := by
            rw [← ho]
            exact hBodyEx
          exact ExS.loop_ret (p := Gen.prog) (body := dhLoopBody) (step := dhLoopStep)
            (v := some (.int IntTy.i32 0)) hb0
        · right; left
          have hspec0 : jpegHuffDecode.go ent esize (st.huffVals.getD tbl [])
              (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
              16 1 0 br0 = none := by
            rw [hinv.spec]
            exact hspec
          exact ⟨rfl, hspec0, bp', bb', bc', val', sw', hmFinal, hother⟩
      · rcases hret1 with ⟨ho, val', hv, r, hspec, hmFinal, hother⟩
        refine ⟨sBody, .ret (some (.int IntTy.i32 1)), ?_, ?_⟩
        · have hb1 : ExS Gen.prog s0 dhLoopBody (.ret (some (.int IntTy.i32 1))) sBody := by
            rw [← ho]
            exact hBodyEx
          exact ExS.loop_ret (p := Gen.prog) (body := dhLoopBody) (step := dhLoopStep)
            (v := some (.int IntTy.i32 1)) hb1
        · right; right
          have hspec0 : jpegHuffDecode.go ent esize (st.huffVals.getD tbl [])
              (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
              16 1 0 br0 = some r := by
            rw [hinv.spec]
            exact hspec
          exact ⟨rfl, val', hv, r, hspec0, hmFinal, hother⟩

end NANO.C.Proofs
