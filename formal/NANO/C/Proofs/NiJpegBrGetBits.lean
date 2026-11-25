/-
  Refinement of `ni_jpeg_br_get_bits` (fid 40) against `NANO.jpegGetBits`.

  We reuse the bit-reader block model of `NiJpegBrFill` and extend it with the
  two fields that `get_bits` touches: `value` (u32 at offset 36) and `sym`
  (u8 at offset 40).  The call to `ni_jpeg_br_fill` is handled by importing
  `ni_jpeg_br_fill_exs`; the rest of the function is pure u32 arithmetic.

  No-wrap hypotheses: the fill's `(bitbuf+1)*2^(8*brSteps bits bitcount) ≤ 2^32`,
  plus a bound on the bit count after filling (`bitcount ≤ 31`) which makes
  the C shifts `1u << bits` and `bitbuf >> (bitcount - bits)` well defined.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegBrFill

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 1500000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ## Extended block model -/

def jbrBlockV (bd esize bp bb bc saw val sym : Nat) (tail : List UInt8) : List UInt8 :=
  jbrBlock bd esize bp bb bc saw (encodeLE 4 val ++ encodeLE 1 sym ++ tail)

@[simp] theorem jbrBlockV_length (bd esize bp bb bc saw val sym : Nat) (tail : List UInt8) :
    (jbrBlockV bd esize bp bb bc saw val sym tail).length = 41 + tail.length := by
  simp [jbrBlockV, jbrBlock, encodeLE_length]
  omega

theorem jbrBlockV_slice_val (bd esize bp bb bc saw val sym : Nat) (tail : List UInt8) :
    ((jbrBlockV bd esize bp bb bc saw val sym tail).drop 36).take 4 = encodeLE 4 val := by
  simp [jbrBlockV, jbrBlock, encodeLE_length, List.take_append, List.take_append_of_le_length,
    List.drop_append, List.drop_of_length_le, List.take_of_length_le]

theorem jbrBlockV_slice_sym (bd esize bp bb bc saw val sym : Nat) (tail : List UInt8) :
    ((jbrBlockV bd esize bp bb bc saw val sym tail).drop 40).take 1 = encodeLE 1 sym := by
  simp [jbrBlockV, jbrBlock, encodeLE_length, List.take_append, List.take_append_of_le_length,
    List.drop_append, List.drop_of_length_le, List.take_of_length_le]

theorem jbrPatch_val (bd esize bp bb bc saw val sym val' : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlockV bd esize bp bb bc saw val sym tail) 36 (encodeLE 4 val') =
      jbrBlockV bd esize bp bb bc saw val' sym tail := by
  simp [jbrPatch, jbrBlockV, jbrBlock, encodeLE_length, List.take_append,
    List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
    List.drop_append_of_le_length, List.take_of_length_le]

theorem jbrPatch_sym (bd esize bp bb bc saw val sym sym' : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlockV bd esize bp bb bc saw val sym tail) 40 (encodeLE 1 sym') =
      jbrBlockV bd esize bp bb bc saw val sym' tail := by
  simp [jbrPatch, jbrBlockV, jbrBlock, encodeLE_length, List.take_append,
    List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
    List.drop_append_of_le_length, List.take_of_length_le]

theorem store_jbr_val (m : Mem) (brPtr bd esize bp bb bc saw val sym val' : Nat)
    (tail : List UInt8)
    (hm : m brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hv : val' < 4294967296) :
    store m (.int ⟨32, false⟩) (.ptr brPtr 36) (.int ⟨32, false⟩ val') =
      .ok (m.upd brPtr (jbrBlockV bd esize bp bb bc saw val' sym tail)) := by
  have ho : 36 + 4 ≤ (jbrBlockV bd esize bp bb bc saw val sym tail).length := by
    simp [jbrBlockV] <;> omega
  have hst := store_u32_at m brPtr 36 val' (jbrBlockV bd esize bp bb bc saw val sym tail) hm ho hv
  rw [hst]
  rw [jbrPatch_val]

theorem store_jbr_sym (m : Mem) (brPtr bd esize bp bb bc saw val sym sym' : Nat)
    (tail : List UInt8)
    (hm : m brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hv : sym' < 256) :
    store m (.int ⟨8, false⟩) (.ptr brPtr 40) (.int ⟨8, false⟩ sym') =
      .ok (m.upd brPtr (jbrBlockV bd esize bp bb bc saw val sym' tail)) := by
  have hbytes : IntTy.bytes ⟨8, false⟩ = 1 := rfl
  have hlen : (encodeLE 1 sym').length = 1 := encodeLE_length 1 sym'
  simp only [store, writeBytes, jbrPatch, hm, hbytes, hlen]
  have ho : 40 + 1 ≤ (jbrBlockV bd esize bp bb bc saw val sym tail).length := by
    simp [jbrBlockV] <;> omega
  rw [if_pos ho]
  simp only [if_true]
  congr 1

/-! ## Bitwise helper lemmas -/

theorem bit_mod_pow_succ (b : Bool) (y k : Nat) :
    Nat.bit b y % 2 ^ (k + 1) = Nat.bit b (y % 2 ^ k) := by
  rw [show 2 ^ (k + 1) = 2 * 2 ^ k by ring]
  cases b
  · simp [Nat.bit_false, Nat.mul_mod_mul_left]
  · change (2 * y + 1) % (2 * 2 ^ k) = 2 * (y % 2 ^ k) + 1
    have hdiv : y % 2 ^ k + 2 ^ k * (y / 2 ^ k) = y := Nat.mod_add_div y (2 ^ k)
    have hdecomp : 2 * y + 1 = (2 * (y % 2 ^ k) + 1) + (2 * 2 ^ k) * (y / 2 ^ k) := by
      calc
        2 * y + 1 = 2 * (y % 2 ^ k + 2 ^ k * (y / 2 ^ k)) + 1 := by rw [hdiv]
        _ = (2 * (y % 2 ^ k) + 1) + (2 * 2 ^ k) * (y / 2 ^ k) := by ring
    rw [hdecomp, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by
      have hylt : y % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
      nlinarith)

theorem mask_eq_bit (k : Nat) : 2 ^ (k + 1) - 1 = Nat.bit true (2 ^ k - 1) := by
  change 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hpos : 0 < 2 ^ k := by positivity
  omega

theorem land_mask (x k : Nat) : x &&& (2 ^ k - 1) = x % (2 ^ k) := by
  induction x using Nat.binaryRec' generalizing k with
  | zero => simp [Nat.mod_eq_of_lt (by positivity : 0 < 2 ^ k)]
  | bit b y hy ih =>
      cases k with
      | zero => simp [Nat.mod_one]
      | succ k =>
          rw [mask_eq_bit]
          rw [Nat.land_bit]
          simp only [Bool.and_true]
          rw [ih k]
          exact (bit_mod_pow_succ b y k).symm

/-! ## Spec-side bounds on a successful fill -/

theorem jpegBrFill_go_some_props (ent : List UInt8) (esize need k : Nat) (br br' : JBr)
    (h : jpegBrFill.go ent esize need k br = some br') :
    need ≤ br'.bitcount ∧ (br'.bitcount = br.bitcount ∨ br'.bitcount < need + 8) := by
  induction k generalizing br br' with
  | zero => simp [jpegBrFill.go] at h
  | succ k ih =>
      simp only [jpegBrFill.go] at h
      split_ifs at h with hge hbp hff hend hz
      all_goals
        first
        | injection h with hbr'
          subst br'
          exact ⟨hge, Or.inl rfl⟩
        | obtain ⟨hmin, hbnd⟩ := ih _ _ h
          constructor
          · exact hmin
          · rcases hbnd with heq | hlt
            · right
              rw [heq]
              simp
              omega
            · right
              omega

theorem jpegBrFill_some_props (ent : List UInt8) (esize need : Nat) (br br' : JBr)
    (h : jpegBrFill ent esize need br = some br') :
    need ≤ br'.bitcount ∧ (br'.bitcount = br.bitcount ∨ br'.bitcount < need + 8) := by
  unfold jpegBrFill at h
  exact jpegBrFill_go_some_props ent esize need (esize + 2) br br' h

theorem jpegBrFill_go_bitbuf_lt (ent : List UInt8) (esize need k : Nat) (br br' : JBr)
    (hnw : (br.bitbuf + 1) * 2 ^ (8 * brSteps need br.bitcount) ≤ 4294967296)
    (h : jpegBrFill.go ent esize need k br = some br') : br'.bitbuf < 4294967296 := by
  induction k generalizing br br' with
  | zero => simp [jpegBrFill.go] at h
  | succ k ih =>
      simp only [jpegBrFill.go] at h
      split_ifs at h with hge hbp hff hend hz
      all_goals
        first
        | injection h with hbr'
          subst br'
          have hle : br.bitbuf + 1 ≤ (br.bitbuf + 1) * 2 ^ (8 * brSteps need br.bitcount) :=
            Nat.le_mul_of_pos_right _ (by positivity)
          exact Nat.lt_of_succ_le (le_trans hle hnw)
        | have hbclt : br.bitcount < need := by omega
          have hb : byteAt ent br.bytePos < 256 := byteAt_lt _ _
          have hnw' := br_no_wrap_step need br.bitbuf (byteAt ent br.bytePos) br.bitcount hbclt hb hnw
          exact ih _ _ hnw' h

theorem jpegBrFill_some_bitbuf_lt (ent : List UInt8) (esize need : Nat) (br br' : JBr)
    (hnw : (br.bitbuf + 1) * 2 ^ (8 * brSteps need br.bitcount) ≤ 4294967296)
    (h : jpegBrFill ent esize need br = some br') : br'.bitbuf < 4294967296 := by
  unfold jpegBrFill at h
  exact jpegBrFill_go_bitbuf_lt ent esize need (esize + 2) br br' hnw h

/-! ## u32 arithmetic evaluation helpers -/

theorem bin_u32_shr (x k : Nat) (hk : k < 32) :
    evalBin .shr (some ⟨32, false⟩) (.int ⟨32, false⟩ x) (.int ⟨32, false⟩ k) =
      .ok (.int ⟨32, false⟩ (x / 2 ^ k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, IntTy.toInt, C.guard, hk]

theorem bin_u32_shl_one (k : Nat) (hk : k < 32) :
    evalBin .shl (some ⟨32, false⟩) (.int ⟨32, false⟩ 1) (.int ⟨32, false⟩ k) =
      .ok (.int ⟨32, false⟩ (2 ^ k)) := by
  have hpow : 2 ^ k < 4294967296 := by
    have hle : k ≤ 31 := by omega
    have hle' : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hle
    omega
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, IntTy.toInt, C.guard, hk,
    Nat.mod_eq_of_lt hpow]

theorem bin_u32_gt (x y : Nat) :
    evalBin .gt (some ⟨32, false⟩) (.int ⟨32, false⟩ x) (.int ⟨32, false⟩ y) =
      .ok (boolVal (decide (x > y))) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus]

theorem bin_u32_sub_exact (x y : Nat) (h : y ≤ x) :
    evalBin .sub (some ⟨32, false⟩) (.int ⟨32, false⟩ x) (.int ⟨32, false⟩ y) =
      .ok (.int ⟨32, false⟩ (x - y)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, h]

theorem bin_u32_band (x y : Nat) :
    evalBin .band (some ⟨32, false⟩) (.int ⟨32, false⟩ x) (.int ⟨32, false⟩ y) =
      .ok (.int ⟨32, false⟩ (x &&& y)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus]

theorem cast_u32_self (x : Nat) (hx : x < 4294967296) :
    evalCast ⟨32, false⟩ (.int ⟨32, false⟩ x) = .ok (.int ⟨32, false⟩ x) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hx]

/-! ## Statement aliases for the generated body -/

def gbCond : Expr :=
  .lor (.bin .eq (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 0)))
    (.bin .gt (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 16)))
def gbRet0 : Stmt := .ret (some (.const (.int ⟨32, true⟩ 0)))
def gbRet1 : Stmt := .ret (some (.const (.int ⟨32, true⟩ 1)))
def gbCallFill : Stmt := .call (some 2) 39 [(.var 0), (.var 1)]
def gbOkZero : Expr :=
  .bin .eq (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 0))
def gbBC : Expr := .load (.int ⟨32, false⟩) (.field (.var 0) 28)
def gbBB : Expr := .load (.int ⟨32, false⟩) (.field (.var 0) 24)
def gbBCsub : Expr := .bin .sub (some ⟨32, false⟩) gbBC (.var 1)
def gbValueExpr : Expr :=
  .bin .band (some ⟨32, false⟩)
    (.bin .shr (some ⟨32, false⟩) gbBB gbBCsub)
    (.bin .sub (some ⟨32, false⟩)
      (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 1))
      (.const (.int ⟨32, false⟩ 1)))
def gbStoreVal : Stmt := .store (.int ⟨32, false⟩) (.field (.var 0) 36) gbValueExpr
def gbStoreBC : Stmt :=
  .store (.int ⟨32, false⟩) (.field (.var 0) 28)
    (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ gbBC) (.cast ⟨32, false⟩ (.var 1))))
def gbBCeq0 : Expr :=
  .bin .eq (some ⟨32, false⟩) (.load (.int ⟨32, false⟩) (.field (.var 0) 28))
    (.const (.int ⟨32, false⟩ 0))
def gbStoreBBzero : Stmt :=
  .store (.int ⟨32, false⟩) (.field (.var 0) 24) (.const (.int ⟨32, false⟩ 0))
def gbMaskExpr : Expr :=
  .cast ⟨32, false⟩ (.bin .sub (some ⟨32, false⟩)
    (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) gbBC)
    (.const (.int ⟨32, false⟩ 1)))
def gbStoreBBmask : Stmt :=
  .store (.int ⟨32, false⟩) (.field (.var 0) 24)
    (.cast ⟨32, false⟩ (.bin .band (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ gbBB) gbMaskExpr))
def gbTail : Stmt :=
  .seq gbStoreVal (.seq gbStoreBC
    (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1))
def gbBody : Stmt :=
  .seq (.ite gbCond gbRet0 .skip)
    (.seq gbCallFill (.seq (.ite gbOkZero gbRet0 .skip) gbTail))

theorem gbBody_eq : gbBody = Gen.ni_jpeg_br_get_bits.body := rfl

/-! ## Field loads and u32 expressions -/

theorem eval_vfield_bc (s : State) (brPtr bd esize bp bb bc saw val sym : Nat) (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hv : bc < 4294967296) :
    EvE Gen.prog s gbBC (.int ⟨32, false⟩ bc) := by
  unfold gbBC
  exact eval_field_bc s brPtr bd [] esize bp bb bc saw (encodeLE 4 val ++ encodeLE 1 sym ++ tail)
    (by simpa [jbrBlockV] using hm) hl0 hv

theorem eval_vfield_bb (s : State) (brPtr bd esize bp bb bc saw val sym : Nat) (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hv : bb < 4294967296) :
    EvE Gen.prog s gbBB (.int ⟨32, false⟩ bb) := by
  unfold gbBB
  exact eval_field_bb s brPtr bd [] esize bp bb bc saw (encodeLE 4 val ++ encodeLE 1 sym ++ tail)
    (by simpa [jbrBlockV] using hm) hl0 hv

theorem eval_bc_sub_bits (s : State) (brPtr bd esize bp bb bc saw val sym bits : Nat) (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hl1 : s.locals 1 = some (.int ⟨32, false⟩ bits))
    (hbc : bc < 4294967296) (hge : bits ≤ bc) :
    EvE Gen.prog s gbBCsub (.int ⟨32, false⟩ (bc - bits)) := by
  unfold gbBCsub
  refine EvE.bin (eval_vfield_bc s brPtr bd esize bp bb bc saw val sym tail hm hl0 hbc)
    (EvE.var hl1) ?_
  exact bin_u32_sub_exact bc bits hge

theorem eval_value (s : State) (brPtr bd esize bp bb bc saw val sym bits : Nat) (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hl1 : s.locals 1 = some (.int ⟨32, false⟩ bits))
    (hbb : bb < 4294967296) (hbc : bc < 4294967296)
    (hbits1 : 1 ≤ bits) (hbits16 : bits ≤ 16) (hge : bits ≤ bc) (hsmall : bc - bits < 32) :
    EvE Gen.prog s gbValueExpr (.int ⟨32, false⟩ ((bb / 2 ^ (bc - bits)) % 2 ^ bits)) := by
  unfold gbValueExpr
  have hshr : EvE Gen.prog s
      (.bin .shr (some ⟨32, false⟩) gbBB gbBCsub)
      (.int ⟨32, false⟩ (bb / 2 ^ (bc - bits))) := by
    refine EvE.bin (eval_vfield_bb s brPtr bd esize bp bb bc saw val sym tail hm hl0 hbb)
      (eval_bc_sub_bits s brPtr bd esize bp bb bc saw val sym bits tail hm hl0 hl1 hbc hge) ?_
    exact bin_u32_shr bb (bc - bits) hsmall
  have hshl : EvE Gen.prog s
      (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 1))
      (.int ⟨32, false⟩ (2 ^ bits)) := by
    refine EvE.bin (EvE.const _) (EvE.var hl1) ?_
    exact bin_u32_shl_one bits (by omega)
  have hsub : EvE Gen.prog s
      (.bin .sub (some ⟨32, false⟩)
        (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 1))
        (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (2 ^ bits - 1)) := by
    refine EvE.bin hshl (EvE.const _) ?_
    exact bin_u32_sub_exact (2 ^ bits) 1 (by
      have h : 0 < 2 ^ bits := by positivity
      omega)
  refine EvE.bin hshr hsub ?_
  rw [bin_u32_band, land_mask]

theorem eval_store_bc_expr (s : State) (brPtr bd esize bp bb bc saw val sym bits : Nat) (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hl1 : s.locals 1 = some (.int ⟨32, false⟩ bits))
    (hbc : bc < 4294967296) (hge : bits ≤ bc) :
    EvE Gen.prog s
      (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ gbBC) (.cast ⟨32, false⟩ (.var 1))))
      (.int ⟨32, false⟩ (bc - bits)) := by
  unfold gbBC
  have hc : EvE Gen.prog s (.cast ⟨32, false⟩
      (.load (.int ⟨32, false⟩) (.field (.var 0) 28))) (.int ⟨32, false⟩ bc) := by
    refine EvE.cast (eval_field_bc s brPtr bd [] esize bp bb bc saw
      (encodeLE 4 val ++ encodeLE 1 sym ++ tail) (by simpa [jbrBlockV] using hm) hl0 hbc) ?_
    exact cast_u32_self bc hbc
  have hb : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 1)) (.int ⟨32, false⟩ bits) := by
    refine EvE.cast (EvE.var hl1) ?_
    exact cast_u32_self bits (by omega)
  have hbin : EvE Gen.prog s
      (.bin .sub (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ gbBC) (.cast ⟨32, false⟩ (.var 1)))
      (.int ⟨32, false⟩ (bc - bits)) := by
    refine EvE.bin (va := .int ⟨32, false⟩ bc) (vb := .int ⟨32, false⟩ bits)
      (v := .int ⟨32, false⟩ (bc - bits)) hc hb ?_
    exact bin_u32_sub_exact bc bits hge
  exact EvE.cast (va := .int ⟨32, false⟩ (bc - bits))
    (v := .int ⟨32, false⟩ (bc - bits)) hbin
    (cast_u32_self (bc - bits) (by omega))

theorem eval_mask_expr (s : State) (brPtr bd esize bp bb bc saw val sym : Nat) (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0))
    (hbc : bc < 4294967296) (hsmall : bc < 32) :
    EvE Gen.prog s gbMaskExpr (.int ⟨32, false⟩ (2 ^ bc - 1)) := by
  unfold gbMaskExpr gbBC
  have hshl : EvE Gen.prog s
      (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
        (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
      (.int ⟨32, false⟩ (2 ^ bc)) := by
    refine EvE.bin (EvE.const _) (eval_field_bc s brPtr bd [] esize bp bb bc saw
      (encodeLE 4 val ++ encodeLE 1 sym ++ tail) (by simpa [jbrBlockV] using hm) hl0 hbc) ?_
    exact bin_u32_shl_one bc hsmall
  have hsub : EvE Gen.prog s
      (.bin .sub (some ⟨32, false⟩)
        (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
          (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
        (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (2 ^ bc - 1)) := by
    refine EvE.bin hshl (EvE.const _) ?_
    exact bin_u32_sub_exact (2 ^ bc) 1 (by
      have h : 0 < 2 ^ bc := by positivity
      omega)
  exact EvE.cast hsub (cast_u32_self (2 ^ bc - 1) (by
    have hle : 2 ^ bc ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega : bc ≤ 31)
    omega))

theorem eval_bb_masked (s : State) (brPtr bd esize bp bb bc saw val sym : Nat) (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0))
    (hbb : bb < 4294967296) (hbc : bc < 4294967296) (hsmall : bc < 32) :
    EvE Gen.prog s
      (.cast ⟨32, false⟩ (.bin .band (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ gbBB) gbMaskExpr))
      (.int ⟨32, false⟩ (bb % 2 ^ bc)) := by
  unfold gbBB
  have hc : EvE Gen.prog s (.cast ⟨32, false⟩
      (.load (.int ⟨32, false⟩) (.field (.var 0) 24))) (.int ⟨32, false⟩ bb) := by
    refine EvE.cast (eval_field_bb s brPtr bd [] esize bp bb bc saw
      (encodeLE 4 val ++ encodeLE 1 sym ++ tail) (by simpa [jbrBlockV] using hm) hl0 hbb) ?_
    exact cast_u32_self bb hbb
  have hband : EvE Gen.prog s
      (.bin .band (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ gbBB) gbMaskExpr)
      (.int ⟨32, false⟩ (bb % 2 ^ bc)) := by
    refine EvE.bin (va := .int ⟨32, false⟩ bb) (vb := .int ⟨32, false⟩ (2 ^ bc - 1))
      (v := .int ⟨32, false⟩ (bb % 2 ^ bc)) hc
      (eval_mask_expr s brPtr bd esize bp bb bc saw val sym tail hm hl0 hbc hsmall) ?_
    rw [bin_u32_band, land_mask]
  exact EvE.cast (va := .int ⟨32, false⟩ (bb % 2 ^ bc))
    (v := .int ⟨32, false⟩ (bb % 2 ^ bc)) hband
    (cast_u32_self (bb % 2 ^ bc) (by
      have hlt : 2 ^ bc ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega : bc ≤ 31)
      have hmod : bb % 2 ^ bc < 2 ^ bc := Nat.mod_lt _ (by positivity)
      omega))

/-! ## The straight-line tail after a successful fill -/

theorem gb_tail_success_exs (s : State) (brPtr bd esize bp bb bc bits saw val sym : Nat)
    (tail : List UInt8)
    (hl0 : s.locals 0 = some (.ptr brPtr 0))
    (hl1 : s.locals 1 = some (.int ⟨32, false⟩ bits))
    (hm : s.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hro : s.ro = false)
    (hbb : bb < 4294967296) (hbc : bc < 4294967296)
    (hbits1 : 1 ≤ bits) (hbits16 : bits ≤ 16)
    (hge : bits ≤ bc) (hsmall : bc - bits < 32) :
    ∃ s' : State, ExS Gen.prog s gbTail (.ret (some (.int ⟨32, true⟩ 1))) s' ∧
      s'.mem brPtr = some (jbrBlockV bd esize bp
        (if bc - bits = 0 then 0 else bb % 2 ^ (bc - bits)) (bc - bits) saw
        ((bb / 2 ^ (bc - bits)) % 2 ^ bits) sym tail) ∧
      (∀ j, j ≠ brPtr → s'.mem j = s.mem j) := by
  let bc' := bc - bits
  let vv := (bb / 2 ^ bc') % 2 ^ bits
  have hbc'lt : bc' < 4294967296 := by omega
  have hvvlt : vv < 4294967296 := by
    have hmod : vv < 2 ^ bits := Nat.mod_lt _ (by positivity)
    have hp : 2 ^ bits ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hbits16
    omega
  let sVal : State := ⟨s.locals,
    Mem.upd s.mem brPtr (jbrBlockV bd esize bp bb bc saw vv sym tail), s.ro⟩
  have hmVal : sVal.mem brPtr = some (jbrBlockV bd esize bp bb bc saw vv sym tail) := by
    simp [sVal, Mem.upd]
  have hValEx : ExS Gen.prog s gbStoreVal .normal sVal := by
    unfold gbStoreVal
    have hf : EvE Gen.prog s (.field (.var 0) 36) (.ptr brPtr 36) :=
      EvE.field (EvE.var hl0) (ptrAddN_ok hm (by simp [jbrBlockV] <;> omega))
    have hvEx : EvE Gen.prog s gbValueExpr (.int ⟨32, false⟩ vv) := by
      simpa [vv, bc'] using
        (eval_value s brPtr bd esize bp bb bc saw val sym bits tail
          hm hl0 hl1 hbb hbc hbits1 hbits16 hge hsmall)
    have hst : store s.mem (.int ⟨32, false⟩) (.ptr brPtr 36) (.int ⟨32, false⟩ vv) =
        .ok (Mem.upd s.mem brPtr (jbrBlockV bd esize bp bb bc saw vv sym tail)) := by
      simpa [jbrBlockV] using
        (store_jbr_val s.mem brPtr bd esize bp bb bc saw val sym vv tail hm hvvlt)
    exact ExS.store (p := Gen.prog) (s := s) (ty := (.int ⟨32, false⟩))
      (a := (.field (.var 0) 36)) (e := gbValueExpr)
      (pa := (.ptr brPtr 36)) (v := (.int ⟨32, false⟩ vv))
      (m' := Mem.upd s.mem brPtr (jbrBlockV bd esize bp bb bc saw vv sym tail))
      hf hvEx (by simpa [sVal] using hro) hst
  let sBC : State := ⟨sVal.locals,
    Mem.upd sVal.mem brPtr (jbrBlockV bd esize bp bb bc' saw vv sym tail), sVal.ro⟩
  have hmBC : sBC.mem brPtr = some (jbrBlockV bd esize bp bb bc' saw vv sym tail) := by
    simp [sBC, Mem.upd]
  have hl0Val : sVal.locals 0 = some (.ptr brPtr 0) := hl0
  have hl1Val : sVal.locals 1 = some (.int ⟨32, false⟩ bits) := hl1
  have hBCEx : ExS Gen.prog sVal gbStoreBC .normal sBC := by
    unfold gbStoreBC
    have hf : EvE Gen.prog sVal (.field (.var 0) 28) (.ptr brPtr 28) :=
      EvE.field (EvE.var hl0Val) (ptrAddN_ok hmVal (by simp [jbrBlockV] <;> omega))
    have hvEx : EvE Gen.prog sVal
        (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ gbBC) (.cast ⟨32, false⟩ (.var 1))))
        (.int ⟨32, false⟩ bc') := by
      simpa [bc'] using (eval_store_bc_expr sVal brPtr bd esize bp bb bc saw vv sym bits
        tail hmVal hl0Val hl1Val hbc hge)
    have hst : store sVal.mem (.int ⟨32, false⟩) (.ptr brPtr 28) (.int ⟨32, false⟩ bc') =
        .ok (Mem.upd sVal.mem brPtr (jbrBlockV bd esize bp bb bc' saw vv sym tail)) := by
      simpa [jbrBlockV, bc'] using (store_jbr_bc sVal.mem brPtr bd esize bp bb bc saw
        bc' (encodeLE 4 vv ++ encodeLE 1 sym ++ tail) (by simpa [jbrBlockV] using hmVal) hbc'lt)
    exact ExS.store (p := Gen.prog) (s := sVal) (ty := (.int ⟨32, false⟩))
      (a := (.field (.var 0) 28))
      (e := (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ gbBC) (.cast ⟨32, false⟩ (.var 1)))))
      (pa := (.ptr brPtr 28)) (v := (.int ⟨32, false⟩ bc'))
      (m' := Mem.upd sVal.mem brPtr (jbrBlockV bd esize bp bb bc' saw vv sym tail))
      hf hvEx (by simpa [sBC] using hro) hst

  have hl0BC : sBC.locals 0 = some (.ptr brPtr 0) := hl0Val
  have hBCeq : EvE Gen.prog sBC gbBCeq0 (boolVal (decide (bc' = 0))) := by
    unfold gbBCeq0
    have hload := eval_vfield_bc sBC brPtr bd esize bp bb bc' saw vv sym tail hmBC hl0BC hbc'lt
    refine EvE.bin hload (EvE.const _) ?_
    rw [bin_u32_eq]
  by_cases hz : bc' = 0
  · have hBCeqTrue : EvE Gen.prog sBC gbBCeq0 (boolVal true) := by
      simpa [hz] using hBCeq
    let sBB : State := ⟨sBC.locals,
      Mem.upd sBC.mem brPtr (jbrBlockV bd esize bp 0 bc' saw vv sym tail), sBC.ro⟩
    have hmBB : sBB.mem brPtr = some (jbrBlockV bd esize bp 0 bc' saw vv sym tail) := by
      simp [sBB, Mem.upd]
    have hBBEx : ExS Gen.prog sBC gbStoreBBzero .normal sBB := by
      unfold gbStoreBBzero
      have hf : EvE Gen.prog sBC (.field (.var 0) 24) (.ptr brPtr 24) :=
        EvE.field (EvE.var hl0BC) (ptrAddN_ok hmBC (by simp [jbrBlockV] <;> omega))
      have hst : store sBC.mem (.int ⟨32, false⟩) (.ptr brPtr 24) (.int ⟨32, false⟩ 0) =
          .ok (Mem.upd sBC.mem brPtr (jbrBlockV bd esize bp 0 bc' saw vv sym tail)) := by
        simpa [jbrBlockV] using (store_jbr_bb sBC.mem brPtr bd esize bp bb bc' saw
          0 (encodeLE 4 vv ++ encodeLE 1 sym ++ tail) (by simpa [jbrBlockV] using hmBC)
          (by omega : 0 < 4294967296))
      exact ExS.store (p := Gen.prog) (s := sBC) (ty := (.int ⟨32, false⟩))
        (a := (.field (.var 0) 24)) (e := (.const (.int ⟨32, false⟩ 0)))
        (pa := (.ptr brPtr 24)) (v := (.int ⟨32, false⟩ 0))
        (m' := Mem.upd sBC.mem brPtr (jbrBlockV bd esize bp 0 bc' saw vv sym tail))
        hf (EvE.const _) (by simpa [sBB] using hro) hst
    have hIteEx : ExS Gen.prog sBC (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) .normal sBB :=
      ExS.ite (p := Gen.prog) (s := sBC) (c := gbBCeq0) (a := gbStoreBBzero) (b := gbStoreBBmask)
        (vc := boolVal true) (bc := true) (r := .normal) (s' := sBB)
        hBCeqTrue (truthy_boolVal true) hBBEx
    have hRestEx : ExS Gen.prog sBC
        (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1)
        (.ret (some (.int ⟨32, true⟩ 1))) sBB :=
      ExS.seq (p := Gen.prog) (s := sBC) (a := (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask))
        (b := gbRet1) (s1 := sBB) (r := .ret (some (.int ⟨32, true⟩ 1))) (s2 := sBB)
        hIteEx (ExS.ret (EvE.const _))
    refine ⟨sBB, ?_, ?_, ?_⟩
    · have h1 : ExS Gen.prog sVal
          (.seq gbStoreBC (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1))
          (.ret (some (.int ⟨32, true⟩ 1))) sBB :=
        ExS.seq (p := Gen.prog) (s := sVal) (a := gbStoreBC)
          (b := (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1))
          (s1 := sBC) (r := .ret (some (.int ⟨32, true⟩ 1))) (s2 := sBB) hBCEx hRestEx
      exact ExS.seq (p := Gen.prog) (s := s) (a := gbStoreVal)
        (b := (.seq gbStoreBC (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1)))
        (s1 := sVal) (r := .ret (some (.int ⟨32, true⟩ 1))) (s2 := sBB) hValEx h1
    · simpa [hz, sBB, sBC, sVal, Mem.upd, bc', vv]
    · intro j hj
      simp [sBB, sBC, sVal, Mem.upd, hj]
  · have hBCeqFalse : EvE Gen.prog sBC gbBCeq0 (boolVal false) := by
      simpa [hz] using hBCeq
    have hbbmodlt : bb % 2 ^ bc' < 4294967296 := by
      have hlt : 2 ^ bc' ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega : bc' ≤ 31)
      have hmod : bb % 2 ^ bc' < 2 ^ bc' := Nat.mod_lt _ (by positivity)
      omega
    let sBB : State := ⟨sBC.locals,
      Mem.upd sBC.mem brPtr (jbrBlockV bd esize bp (bb % 2 ^ bc') bc' saw vv sym tail), sBC.ro⟩
    have hmBB : sBB.mem brPtr = some (jbrBlockV bd esize bp (bb % 2 ^ bc') bc' saw vv sym tail) := by
      simp [sBB, Mem.upd]
    have hBBEx : ExS Gen.prog sBC gbStoreBBmask .normal sBB := by
      unfold gbStoreBBmask
      have hf : EvE Gen.prog sBC (.field (.var 0) 24) (.ptr brPtr 24) :=
        EvE.field (EvE.var hl0BC) (ptrAddN_ok hmBC (by simp [jbrBlockV] <;> omega))
      have hvEx : EvE Gen.prog sBC
          (.cast ⟨32, false⟩ (.bin .band (some ⟨32, false⟩)
            (.cast ⟨32, false⟩ gbBB) gbMaskExpr))
          (.int ⟨32, false⟩ (bb % 2 ^ bc')) := by
        simpa [bc'] using (eval_bb_masked sBC brPtr bd esize bp bb bc' saw vv sym tail
          hmBC hl0BC hbb hbc'lt (by simpa [bc'] using hsmall))
      have hst : store sBC.mem (.int ⟨32, false⟩) (.ptr brPtr 24) (.int ⟨32, false⟩ (bb % 2 ^ bc')) =
          .ok (Mem.upd sBC.mem brPtr (jbrBlockV bd esize bp (bb % 2 ^ bc') bc' saw vv sym tail)) := by
        simpa [jbrBlockV, bc'] using (store_jbr_bb sBC.mem brPtr bd esize bp bb bc' saw
          (bb % 2 ^ bc') (encodeLE 4 vv ++ encodeLE 1 sym ++ tail) (by simpa [jbrBlockV] using hmBC) hbbmodlt)
      exact ExS.store (p := Gen.prog) (s := sBC) (ty := (.int ⟨32, false⟩))
        (a := (.field (.var 0) 24)) (e := (.cast ⟨32, false⟩ (.bin .band (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ gbBB) gbMaskExpr)))
        (pa := (.ptr brPtr 24)) (v := (.int ⟨32, false⟩ (bb % 2 ^ bc')))
        (m' := Mem.upd sBC.mem brPtr (jbrBlockV bd esize bp (bb % 2 ^ bc') bc' saw vv sym tail))
        hf hvEx (by simpa [sBB] using hro) hst

    have hIteEx : ExS Gen.prog sBC (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) .normal sBB :=
      ExS.ite (p := Gen.prog) (s := sBC) (c := gbBCeq0) (a := gbStoreBBzero) (b := gbStoreBBmask)
        (vc := boolVal false) (bc := false) (r := .normal) (s' := sBB)
        hBCeqFalse (truthy_boolVal false) hBBEx
    have hRestEx : ExS Gen.prog sBC
        (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1)
        (.ret (some (.int ⟨32, true⟩ 1))) sBB :=
      ExS.seq (p := Gen.prog) (s := sBC) (a := (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask))
        (b := gbRet1) (s1 := sBB) (r := .ret (some (.int ⟨32, true⟩ 1))) (s2 := sBB)
        hIteEx (ExS.ret (EvE.const _))
    refine ⟨sBB, ?_, ?_, ?_⟩
    · have h1 : ExS Gen.prog sVal
          (.seq gbStoreBC (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1))
          (.ret (some (.int ⟨32, true⟩ 1))) sBB :=
        ExS.seq (p := Gen.prog) (s := sVal) (a := gbStoreBC)
          (b := (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1))
          (s1 := sBC) (r := .ret (some (.int ⟨32, true⟩ 1))) (s2 := sBB) hBCEx hRestEx
      exact ExS.seq (p := Gen.prog) (s := s) (a := gbStoreVal)
        (b := (.seq gbStoreBC (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1)))
        (s1 := sVal) (r := .ret (some (.int ⟨32, true⟩ 1))) (s2 := sBB) hValEx h1
    · simpa [hz, sBB, sBC, sVal, Mem.upd, bc', vv]
    · intro j hj
      simp [sBB, sBC, sVal, Mem.upd, hj]

/-! ## Main refinement theorem -/

theorem ni_jpeg_br_get_bits_exs (m : Mem) (brPtr bd : Nat) (ent : List UInt8)
    (esize : Nat) (hesize : esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
    (bytePos bitbuf bitcount bits val sym : Nat) (tail : List UInt8)
    (hbp : bytePos ≤ esize) (hbb : bitbuf < 4294967296) (hbc : bitcount < 4294967296)
    (hsaw : saw < 4294967296) (hval : val < 4294967296) (hsym : sym < 256)
    (hent : m brPtr = some (jbrBlockV bd esize bytePos bitbuf bitcount saw val sym tail))
    (hbd : bd < 4294967296) (hbdne : bd ≠ brPtr) (hmdata : m bd = some ent)
    (hbits32 : bits < 4294967296)
    (hnw : (bitbuf + 1) * 2 ^ (8 * brSteps bits bitcount) ≤ 4294967296)
    (hneedtop : bits + 8 ≤ 4294967296)
    (hbc32 : bitcount ≤ 31)
    (ro : Bool) (hro : ro = false) :
    ∃ s' o, ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ bits], m, ro⟩
      Gen.ni_jpeg_br_get_bits.body o s' ∧
      ((o = .ret (some (.int ⟨32, true⟩ 0)) ∧ (bits = 0 ∨ bits > 16) ∧
          s' = ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ bits], m, ro⟩) ∨
       (o = .ret (some (.int ⟨32, true⟩ 0)) ∧
          jpegGetBits ent esize bits ⟨bytePos, bitbuf, bitcount⟩ = none ∧
          ∃ bp bb bc sw : Nat,
            s'.mem brPtr = some (jbrBlockV bd esize bp bb bc sw val sym tail) ∧
            (∀ j, j ≠ brPtr → s'.mem j = m j)) ∨
       (o = .ret (some (.int ⟨32, true⟩ 1)) ∧
          ∃ r : Nat × JBr, jpegGetBits ent esize bits ⟨bytePos, bitbuf, bitcount⟩ = some r ∧
            s'.mem brPtr = some (jbrBlockV bd esize r.2.bytePos r.2.bitbuf r.2.bitcount
              saw r.1 sym tail) ∧
            (∀ j, j ≠ brPtr → s'.mem j = m j))) := by
  let s0 : State := ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ bits], m, ro⟩
  have hl0 : s0.locals 0 = some (.ptr brPtr 0) := rfl
  have hl1 : s0.locals 1 = some (.int ⟨32, false⟩ bits) := rfl
  by_cases hinvalid : bits = 0 ∨ bits > 16
  · have hCondTrue : EvE Gen.prog s0 gbCond (boolVal true) := by
      unfold gbCond
      rcases hinvalid with hzero | hgt
      · have heqT : EvE Gen.prog s0
            (.bin .eq (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 0)))
            (boolVal true) := by
          refine EvE.bin (EvE.var hl1) (EvE.const _) ?_
          rw [bin_u32_eq, decide_eq_true hzero]
        exact EvE.lor_true heqT (truthy_boolVal true)
      · have heqF : EvE Gen.prog s0
            (.bin .eq (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 0)))
            (boolVal false) := by
          refine EvE.bin (EvE.var hl1) (EvE.const _) ?_
          rw [bin_u32_eq, decide_eq_false]
          omega
        have hgtT : EvE Gen.prog s0
            (.bin .gt (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 16)))
            (boolVal true) := by
          refine EvE.bin (EvE.var hl1) (EvE.const _) ?_
          rw [bin_u32_gt, decide_eq_true hgt]
        exact EvE.lor_false heqF (truthy_boolVal false) hgtT (truthy_boolVal true)
    have hIte : ExS Gen.prog s0 (.ite gbCond gbRet0 .skip)
        (.ret (some (.int ⟨32, true⟩ 0))) s0 :=
      ExS.ite (p := Gen.prog) (s := s0) (c := gbCond) (a := gbRet0) (b := .skip)
        (vc := boolVal true) (bc := true) (r := .ret (some (.int ⟨32, true⟩ 0))) (s' := s0)
        hCondTrue (truthy_boolVal true) (ExS.ret (EvE.const _))
    have hBody : ExS Gen.prog s0 gbBody (.ret (some (.int ⟨32, true⟩ 0))) s0 :=
      ExS.seq_ret (p := Gen.prog) (s := s0) (a := (.ite gbCond gbRet0 .skip))
        (b := (.seq gbCallFill (.seq (.ite gbOkZero gbRet0 .skip) gbTail)))
        (s1 := s0) (v := some (.int ⟨32, true⟩ 0)) hIte
    refine ⟨s0, .ret (some (.int ⟨32, true⟩ 0)), ?_, ?_⟩
    · rw [← gbBody_eq]
      exact hBody
    · left
      exact ⟨rfl, hinvalid, rfl⟩
  · have hbits1 : 1 ≤ bits := by omega
    have hbits16 : bits ≤ 16 := by omega
    have heqF : EvE Gen.prog s0
        (.bin .eq (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 0)))
        (boolVal false) := by
      refine EvE.bin (EvE.var hl1) (EvE.const _) ?_
      rw [bin_u32_eq, decide_eq_false]
      omega
    have hgtF : EvE Gen.prog s0
        (.bin .gt (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 16)))
        (boolVal false) := by
      refine EvE.bin (EvE.var hl1) (EvE.const _) ?_
      rw [bin_u32_gt, decide_eq_false]
      omega
    have hCondFalse : EvE Gen.prog s0 gbCond (boolVal false) :=
      EvE.lor_false heqF (truthy_boolVal false) hgtF (truthy_boolVal false)
    have hIteSkip : ExS Gen.prog s0 (.ite gbCond gbRet0 .skip) .normal s0 :=
      ExS.ite (p := Gen.prog) (s := s0) (c := gbCond) (a := gbRet0) (b := .skip)
        (vc := boolVal false) (bc := false) (r := .normal) (s' := s0)
        hCondFalse (truthy_boolVal false) (by simpa using ExS.skip)
    have hargs : EvArgs Gen.prog s0 [(.var 0), (.var 1)]
        [.ptr brPtr 0, .int ⟨32, false⟩ bits] :=
      EvArgs.cons (EvE.var hl0) (EvArgs.cons (EvE.var hl1) EvArgs.nil)
    have hprog : Gen.prog 39 = some Gen.ni_jpeg_br_fill := rfl
    have hlen : Gen.ni_jpeg_br_fill.params.length =
        [Val.ptr brPtr 0, Val.int ⟨32, false⟩ bits].length := rfl
    obtain ⟨sf, of, hfillEx, hfillDone⟩ :=
      ni_jpeg_br_fill_exs m brPtr bd ent esize hesize hesize64
        bytePos bitbuf bitcount hbp hbb hbc saw hsaw
        (encodeLE 4 val ++ encodeLE 1 sym ++ tail)
        (by simpa [jbrBlockV] using hent) hbd hbdne hmdata bits hbits32 hneedtop hnw ro hro
    rcases hfillDone with hfail | hsuccess
    · rcases hfail with ⟨hof, hspecNone, bp, bb, bc, sw, hmF, hotherF⟩
      have hfillEx0 : ExS Gen.prog
          ⟨frameLocals Gen.ni_jpeg_br_fill.params [.ptr brPtr 0, .int ⟨32, false⟩ bits],
            m, ro⟩ Gen.ni_jpeg_br_fill.body (.ret (some (.int ⟨32, true⟩ 0))) sf := by
        rw [← hof]
        exact hfillEx
      let sCall : State := ⟨s0.locals.upd 2 (.int ⟨32, true⟩ 0), sf.mem, s0.ro⟩
      have hcallEx : ExS Gen.prog s0 gbCallFill .normal sCall := by
        unfold gbCallFill
        exact ExS.call_dst (p := Gen.prog) (d := 2) (f := 39)
          (args := [(.var 0), (.var 1)])
          (vs := [.ptr brPtr 0, .int ⟨32, false⟩ bits])
          (fn := Gen.ni_jpeg_br_fill) (v := .int ⟨32, true⟩ 0) (s' := sf)
          hargs hprog hlen hfillEx0
      have hl2Call : sCall.locals 2 = some (.int ⟨32, true⟩ 0) := by simp [sCall]
      have hOkTrue : EvE Gen.prog sCall gbOkZero (boolVal true) := by
        unfold gbOkZero
        refine EvE.bin (EvE.var hl2Call) (EvE.const _) ?_
        rw [bin_i32_eq, decide_eq_true rfl]
      have hOkIte : ExS Gen.prog sCall (.ite gbOkZero gbRet0 .skip)
          (.ret (some (.int ⟨32, true⟩ 0))) sCall :=
        ExS.ite (p := Gen.prog) (s := sCall) (c := gbOkZero) (a := gbRet0) (b := .skip)
          (vc := boolVal true) (bc := true) (r := .ret (some (.int ⟨32, true⟩ 0)))
          (s' := sCall) hOkTrue (truthy_boolVal true) (ExS.ret (EvE.const _))
      have hRest : ExS Gen.prog sCall
          (.seq (.ite gbOkZero gbRet0 .skip) gbTail)
          (.ret (some (.int ⟨32, true⟩ 0))) sCall :=
        ExS.seq_ret (p := Gen.prog) (s := sCall) (a := (.ite gbOkZero gbRet0 .skip))
          (b := gbTail) (s1 := sCall) (v := some (.int ⟨32, true⟩ 0)) hOkIte
      have hBody : ExS Gen.prog s0 gbBody (.ret (some (.int ⟨32, true⟩ 0))) sCall := by
        unfold gbBody
        exact ExS.seq hIteSkip (ExS.seq hcallEx hRest)
      refine ⟨sCall, .ret (some (.int ⟨32, true⟩ 0)), ?_, ?_⟩
      · rw [← gbBody_eq]
        exact hBody
      · right; left
        refine ⟨rfl, ?_, bp, bb, bc, sw, ?_, ?_⟩
        · have hb0 : bits ≠ 0 := by omega
          have hb16 : ¬ bits > 16 := by omega
          simpa [jpegGetBits, hb0, hb16, hspecNone]
        · simpa [sCall, jbrBlockV] using hmF
        · intro j hj
          simpa [sCall, Mem.upd, hj] using hotherF j hj
    · rcases hsuccess with ⟨br', hof, hspecSome, hmF, hotherF⟩
      let bp := br'.bytePos
      let bb := br'.bitbuf
      let bc := br'.bitcount
      let bc' := bc - bits
      let vv := (bb / 2 ^ bc') % 2 ^ bits
      have hmFV : sf.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail) := by
        simpa [jbrBlockV, bp, bb, bc] using hmF
      have hprops := jpegBrFill_some_props ent esize bits ⟨bytePos, bitbuf, bitcount⟩ br' hspecSome
      have hbcge : bits ≤ bc := by simpa [bc] using hprops.1
      have hbb_lt : bb < 4294967296 := by
        simpa [bb] using
          (jpegBrFill_some_bitbuf_lt ent esize bits ⟨bytePos, bitbuf, bitcount⟩ br' hnw hspecSome)
      have hbc_lt : bc < 4294967296 := by
        rcases hprops.2 with heq | hlt
        · simp [bc] at heq ⊢
          omega
        · simp [bc] at hlt ⊢
          omega
      have hsmall : bc - bits < 32 := by
        rcases hprops.2 with heq | hlt
        · simp [bc] at heq ⊢
          omega
        · simp [bc] at hlt ⊢
          omega
      have hfillEx1 : ExS Gen.prog
          ⟨frameLocals Gen.ni_jpeg_br_fill.params [.ptr brPtr 0, .int ⟨32, false⟩ bits],
            m, ro⟩ Gen.ni_jpeg_br_fill.body (.ret (some (.int ⟨32, true⟩ 1))) sf := by
        rw [← hof]
        exact hfillEx
      let sCall : State := ⟨s0.locals.upd 2 (.int ⟨32, true⟩ 1), sf.mem, s0.ro⟩
      have hcallEx : ExS Gen.prog s0 gbCallFill .normal sCall := by
        unfold gbCallFill
        exact ExS.call_dst (p := Gen.prog) (d := 2) (f := 39)
          (args := [(.var 0), (.var 1)])
          (vs := [.ptr brPtr 0, .int ⟨32, false⟩ bits])
          (fn := Gen.ni_jpeg_br_fill) (v := .int ⟨32, true⟩ 1) (s' := sf)
          hargs hprog hlen hfillEx1
      have hl0Call : sCall.locals 0 = some (.ptr brPtr 0) := by simpa [sCall] using hl0
      have hl1Call : sCall.locals 1 = some (.int ⟨32, false⟩ bits) := by simpa [sCall] using hl1
      have hl2Call : sCall.locals 2 = some (.int ⟨32, true⟩ 1) := by simp [sCall]
      have hOkFalse : EvE Gen.prog sCall gbOkZero (boolVal false) := by
        unfold gbOkZero
        refine EvE.bin (EvE.var hl2Call) (EvE.const _) ?_
        rw [bin_i32_eq, decide_eq_false]
        decide
      have hOkSkip : ExS Gen.prog sCall (.ite gbOkZero gbRet0 .skip) .normal sCall :=
        ExS.ite (p := Gen.prog) (s := sCall) (c := gbOkZero) (a := gbRet0) (b := .skip)
          (vc := boolVal false) (bc := false) (r := .normal) (s' := sCall)
          hOkFalse (truthy_boolVal false) (by simpa using ExS.skip)
      obtain ⟨sFinal, htailEx, hmFinal, hotherFinal⟩ :=
        gb_tail_success_exs sCall brPtr bd esize bp bb bc bits saw val sym tail
          hl0Call hl1Call (by simpa [sCall] using hmFV) (by simpa [sCall] using hro)
          hbb_lt hbc_lt hbits1 hbits16 hbcge hsmall
      have hAfterOk : ExS Gen.prog sCall
          (.seq (.ite gbOkZero gbRet0 .skip) gbTail)
          (.ret (some (.int ⟨32, true⟩ 1))) sFinal :=
        ExS.seq hOkSkip htailEx
      have hBody : ExS Gen.prog s0 gbBody (.ret (some (.int ⟨32, true⟩ 1))) sFinal := by
        unfold gbBody
        exact ExS.seq hIteSkip (ExS.seq hcallEx hAfterOk)
      refine ⟨sFinal, .ret (some (.int ⟨32, true⟩ 1)), ?_, ?_⟩
      · rw [← gbBody_eq]
        exact hBody
      · right; right
        let r : Nat × JBr := (vv, { br' with bitcount := bc', bitbuf := if bc' = 0 then 0 else bb % 2 ^ bc' })
        refine ⟨rfl, r, ?_, ?_, ?_⟩
        · dsimp [r, vv, bc', bp, bb, bc]
          have hb0 : bits ≠ 0 := by omega
          have hb16 : ¬ bits > 16 := by omega
          simp [jpegGetBits, hb0, hb16, hspecSome]
        · simpa [r, vv, bc', bp, bb, bc] using hmFinal
        · intro j hj
          have hotherCall : ∀ j, j ≠ brPtr → sCall.mem j = m j := by
            intro j hj
            simpa [sCall, Mem.upd, hj] using hotherF j hj
          rw [hotherFinal j hj]
          exact hotherCall j hj

end NANO.C.Proofs
