/-
  DC stage refinement for one JPEG block, including signed arithmetic and
  all DC error outcomes (12, 13, 14).

  The generated DC stage is parameterized by the predictor local (`22`, `23`
  or `24` for components 0, 1 and 2).  The machine carries the predictor as an
  `int32` two's-complement bit pattern; the specification `DJ` carries a
  mathematical integer.  We expose the concrete signed range hypotheses needed
  for i32 addition / multiplication and for the final `int16` wrap.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegBrGetBits
import NANO.C.Proofs.NiJpegPure
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeDc
import NANO.C.Proofs.NiJpegDecodeBlock
import NANO.C.Proofs.NiJpegDecodeLoop7Post
import NANO.C.Proofs.NiJpegDecodeLoop7Final
import NANO.C.Proofs.NiJpegHuffman
import NANO.C.Proofs.NiJpegHuffmanTop
import NANO.C.Proofs.NiJpegBlockWords

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Generic DC statement parameterized by the predictor local -/

def dcInnerStmtG (pred : Nat) : Stmt :=
  Stmt.seq (Stmt.call (some 31) 40 [.var 8, .cast ⟨32, false⟩ (.var 28)])
    (Stmt.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
      (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip)
      (Stmt.seq (.set 29 (.load (.int ⟨32, false⟩) (.field (.var 8) 36)))
        (Stmt.seq (.set 30 (Expr.call 37 [.var 29, .cast ⟨32, false⟩ (.var 28)]))
          (.set pred (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
            (.cast ⟨32, true⟩ (.var pred)) (.cast ⟨32, true⟩ (.var 30))))))))

def dcStmtListG (pred : Nat) : List Stmt :=
  [ Stmt.call (some 31) 41 [.var 8, .var 2,
      .cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3316) (.var 21) 1))],
    .ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
      (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip,
    .set 28 (.load (.int ⟨8, false⟩) (.field (.var 8) 40)),
    .ite (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 11)))
      (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip,
    .ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 0)))
      (dcInnerStmtG pred) .skip,
    .set 25 (.var pred),
    dcRangeGate,
    .store (.int ⟨16, true⟩) (.index (.var 5) (.var 37) 2)
      (.cast ⟨16, true⟩ (.bin .mul (some ⟨32, true⟩) (.var 25)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1))))) ]

def niJpegDecodeDcStmtG (pred : Nat) : Stmt :=
  niJpegDecodePrologueAux (dcStmtListG pred)

theorem dcStmtListG_22 : dcStmtListG 22 = dcStmtList := rfl
theorem dcStmtListG_23 : dcStmtListG 23 = dcStmtListC1 := rfl
theorem dcStmtListG_24 : dcStmtListG 24 = dcStmtListC2 := rfl

theorem niJpegDecodeDcStmtG_22 : niJpegDecodeDcStmtG 22 = niJpegDecodeDcStmt := rfl
theorem niJpegDecodeDcStmtG_23 : niJpegDecodeDcStmtG 23 = niJpegDecodeDcStmtC1 := rfl
theorem niJpegDecodeDcStmtG_24 : niJpegDecodeDcStmtG 24 = niJpegDecodeDcStmtC2 := rfl

/-! ### Specification of the DC stage -/

def jpegPd (dj : DJ) (c : Nat) : Int :=
  if c = 0 then dj.pd0 else if c = 1 then dj.pd1 else dj.pd2

def jpegDecodeDc (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (dj : DJ) (c base qtbl dcTbl : Nat) : Except Nat DJ := do
  let r ← match jpegHuffDecode ent esize st dcTbl dj.br with
    | some r => pure r
    | none => throw 12
  let sym := r.1
  let dj := { dj with br := r.2 }
  if sym > 11 then throw 13
  let dj ← if sym = 0 then pure dj
    else
      match jpegGetBits ent esize sym dj.br with
      | none => throw 14
      | some (bval, br) =>
        let ext := jpegExtend bval sym
        let dj := { dj with br := br }
        let dj := if c = 0 then { dj with pd0 := dj.pd0 + ext }
                  else if c = 1 then { dj with pd1 := dj.pd1 + ext }
                  else { dj with pd2 := dj.pd2 + ext }
        pure dj
  let pdc := if c = 0 then dj.pd0 else if c = 1 then dj.pd1 else dj.pd2
  if pdc < -32768 ∨ pdc > 32767 then throw 13
  let q0 := ((st.quant.getD qtbl []).getD 0 0 : Int)
  let dj := { dj with blocks := dj.blocks.set base (jpegWrapI16 (pdc * q0)) }
  pure dj

/-! ### Small signed arithmetic facts -/

theorem jpegExtend_abs_bound_copy (v bits : Nat) (hb1 : 1 ≤ bits) (hb30 : bits ≤ 30)
    (hv : v < 2 ^ bits) :
    -(2 ^ bits - 1 : Int) ≤ jpegExtend v bits ∧
      jpegExtend v bits ≤ (2 ^ bits - 1 : Int) := by
  unfold jpegExtend
  have hb0 : ¬ (bits = 0 ∨ bits ≥ 31) := by omega
  rw [if_neg hb0]
  have hpow : (2 : Int) ^ bits = ((2 ^ bits : Nat) : Int) := by norm_num
  by_cases hlt : v < 2 ^ (bits - 1)
  · rw [if_pos hlt]
    have hvn : (v : Int) < 2 ^ (bits - 1) := by exact_mod_cast hlt
    have hpos : (0 : Int) ≤ v := by exact_mod_cast Nat.zero_le v
    have hpow_split : (2 : Int) ^ bits = 2 * 2 ^ (bits - 1) := by
      rw [show bits = (bits - 1) + 1 by omega, pow_succ]
      norm_num [mul_comm]
    constructor
    · rw [hpow_split]
      have : (v : Int) ≤ 2 ^ (bits - 1) - 1 := by omega
      omega
    · rw [hpow_split]
      omega
  · rw [if_neg hlt]
    have hvn : (v : Int) < 2 ^ bits := by exact_mod_cast hv
    have hpos : (0 : Int) ≤ v := by exact_mod_cast Nat.zero_le v
    constructor <;> omega

theorem jpegExtend_abs_bound11 (v bits : Nat) (hb1 : 1 ≤ bits) (hb11 : bits ≤ 11)
    (hv : v < 2 ^ bits) :
    -(2047 : Int) ≤ jpegExtend v bits ∧ jpegExtend v bits ≤ 2047 := by
  have h := jpegExtend_abs_bound_copy v bits hb1 (by omega) hv
  have hpowNat : 2 ^ bits ≤ 2048 := by
    have h0 : 2 ^ bits ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hb11
    norm_num at h0 ⊢
    exact h0
  have hpow : (2 : Int) ^ bits ≤ 2048 := by
    have h0 : ((2 ^ bits : Nat) : Int) ≤ 2048 := by exact_mod_cast hpowNat
    simpa using h0
  constructor <;> omega

theorem jpegExtend_abs_bound10 (v bits : Nat) (hb1 : 1 ≤ bits) (hb10 : bits ≤ 10)
    (hv : v < 2 ^ bits) :
    -(1023 : Int) ≤ jpegExtend v bits ∧ jpegExtend v bits ≤ 1023 := by
  have h := jpegExtend_abs_bound_copy v bits hb1 (by omega) hv
  have hpowNat : 2 ^ bits ≤ 1024 := by
    have h0 : 2 ^ bits ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hb10
    norm_num at h0 ⊢
    exact h0
  have hpow : (2 : Int) ^ bits ≤ 1024 := by
    have h0 : ((2 ^ bits : Nat) : Int) ≤ 1024 := by exact_mod_cast hpowNat
    simpa using h0
  constructor <;> omega

theorem jpegGetBits_val_lt_copy (ent : List UInt8) (esize bits : Nat) (br : JBr)
    (val : Nat) (br' : JBr)
    (h : jpegGetBits ent esize bits br = some (val, br')) :
    val < 2 ^ bits := by
  by_cases hbad : bits = 0 ∨ bits > 16
  · simp [jpegGetBits, hbad] at h
  · simp only [jpegGetBits, if_neg hbad] at h
    cases hfill : jpegBrFill ent esize bits br with
    | none => rw [hfill] at h; cases h
    | some brf =>
        rw [hfill] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hval, hbr⟩
        rw [← hval]
        exact Nat.mod_lt _ (Nat.two_pow_pos bits)

theorem dc_hnw_of_bb_lt (bb bc need : Nat) (hbb : bb < 2 ^ bc) (hbc : bc ≤ 31)
    (hneed : need ≤ 16) :
    (bb + 1) * 2 ^ (8 * brSteps need bc) ≤ 4294967296 := by
  have hb1 : bb + 1 ≤ 2 ^ bc := by omega
  by_cases hge : bc ≥ need
  · have hs : brSteps need bc = 0 := by unfold brSteps; omega
    rw [hs]
    norm_num
    have hp : 2 ^ bc ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hbc
    norm_num at hp
    omega
  · have hlt : bc < need := by omega
    have hstep8 : 8 * brSteps need bc ≤ need - bc + 7 := by
      unfold brSteps
      have h := Nat.div_mul_le_self (need - bc + 7) 8
      rw [Nat.mul_comm]
      exact h
    have hpow1 : 2 ^ (8 * brSteps need bc) ≤ 2 ^ (need - bc + 7) :=
      Nat.pow_le_pow_right (by norm_num) hstep8
    have hpow2 : 2 ^ bc * 2 ^ (need - bc + 7) = 2 ^ (need + 7) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hprod : (bb + 1) * 2 ^ (8 * brSteps need bc) ≤ 2 ^ (need + 7) := by
      calc
        (bb + 1) * 2 ^ (8 * brSteps need bc)
            ≤ 2 ^ bc * 2 ^ (8 * brSteps need bc) :=
              Nat.mul_le_mul_right _ hb1
        _ ≤ 2 ^ bc * 2 ^ (need - bc + 7) :=
              Nat.mul_le_mul_left _ hpow1
        _ = 2 ^ (need + 7) := hpow2
    have hp23 : (2 : Nat) ^ (need + 7) ≤ 2 ^ 23 :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hp23
    omega

theorem evalBin_i32_add_signed (a b : Nat) (z : Int)
    (hz : IntTy.toInt ⟨32, true⟩ a + IntTy.toInt ⟨32, true⟩ b = z)
    (hr1 : -2147483648 ≤ z) (hr2 : z ≤ 2147483647) :
    evalBin .add (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b) =
      .ok (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ z)) := by
  rw [bin_i32_add, hz]
  exact arith_i32_rng hr1 hr2

theorem evalBin_i32_mul_signed (a b : Nat) (z : Int)
    (hz : IntTy.toInt ⟨32, true⟩ a * IntTy.toInt ⟨32, true⟩ b = z)
    (hr1 : -2147483648 ≤ z) (hr2 : z ≤ 2147483647) :
    evalBin .mul (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b) =
      .ok (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ z)) := by
  rw [bin_i32_mul, hz]
  exact arith_i32_rng hr1 hr2

theorem evalCast_i32_i16_wrap (a : Nat) (z : Int)
    (hz : IntTy.toInt ⟨32, true⟩ a = z) :
    evalCast ⟨16, true⟩ (.int ⟨32, true⟩ a) =
      .ok (.int ⟨16, true⟩ (IntTy.wrap ⟨16, true⟩ z)) := by
  simp [evalCast, hz]

theorem jpegWrapI16_toInt_wrap (x : Int) :
    jpegWrapI16 x = IntTy.toInt ⟨16, true⟩ (IntTy.wrap ⟨16, true⟩ x) :=
  jpegWrapI16_eq_toInt_wrap x

theorem evalCast_u8_i32_small (n : Nat) (hn : n < 256) :
    evalCast ⟨32, true⟩ (.int ⟨8, false⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

theorem evalCast_u32_i32_small (n : Nat) (hn : n < 256) :
    evalCast ⟨32, true⟩ (.int ⟨32, false⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

/-! ### Selector and entropy call helpers -/

theorem dc_selector_ev (s : State) (infoPtr c dcTbl : Nat) (infoBlk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    (hinfo : s.mem infoPtr = some infoBlk)
    (hlen : 3320 ≤ infoBlk.length)
    (hc3 : c < 3)
    (hbyte : byteAt infoBlk (3316 + c) = dcTbl) (hdcTblLt : dcTbl < 256) :
    EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3316) (.var 21) 1))
      (.int ⟨8, false⟩ dcTbl) := by
  have hf : EvE Gen.prog s (.field (.var 2) 3316) (.ptr infoPtr 3316) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hidx : EvE Gen.prog s
      (.index (.field (.var 2) 3316) (.var 21) 1) (.ptr infoPtr (3316 + c)) := by
    refine EvE.index (t := ⟨8, false⟩) (i := c) hf (EvE.var hl21) ?_
    simp only [IntTy.signed, Bool.false_eq_true, ite_false, Nat.mul_one]
    exact ptrAddN_ok hinfo (by omega)
  refine EvE.load hidx ?_
  have hl := load_u8_at s.mem infoPtr (3316 + c) infoBlk hinfo (by omega)
  rw [hbyte] at hl
  exact hl

/-- The caller state after a call that returns `v` into local 31. -/
def dcCallFinal (s s' : State) (v : Nat) : State :=
  { s with mem := s'.mem, locals := s.locals.upd 31 (.int ⟨32, true⟩ v) }

theorem IntTy_wrap_toInt_i32 (n : Nat) (hn : n < 4294967296) :
    IntTy.wrap (⟨32, true⟩ : IntTy) (IntTy.toInt (⟨32, true⟩ : IntTy) n) = n := by
  unfold IntTy.toInt IntTy.wrap IntTy.modulus
  simp only [IntTy.width, IntTy.signed]
  norm_num
  have hnI : (n : Int) < 4294967296 := by exact_mod_cast hn
  by_cases h : (2147483648 : Nat) ≤ n
  · have hI : (2147483648 : Int) ≤ n := by exact_mod_cast h
    simp [h, hI]
    have hmod : (n : Int) % 4294967296 = n := Int.emod_eq_of_lt (by omega) hnI
    rw [hmod]
    simp
  · have hI : ¬ (2147483648 : Int) ≤ n := by exact_mod_cast h
    simp [h, hI]
    have hmod : (n : Int) % 4294967296 = n := Int.emod_eq_of_lt (by omega) hnI
    rw [hmod]
    simp

theorem evalCast_i32_self (n : Nat) (hn : n < 4294967296) :
    evalCast ⟨32, true⟩ (.int ⟨32, true⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  simp [evalCast, IntTy.signed, IntTy_wrap_toInt_i32 n hn]

theorem dc_quant_load_ev (s : State) (infoPtr : Nat) (infoBlk : List UInt8) (q0 : Nat)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl33 : s.locals 33 = some (.int ⟨32, true⟩ 0))
    (hinfo : s.mem infoPtr = some infoBlk)
    (hlen : 39 + 1 ≤ infoBlk.length)
    (hbyte : byteAt infoBlk 39 = q0) (hqLt : q0 < 256) :
    EvE Gen.prog s
      (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1))
      (.int ⟨8, false⟩ q0) := by
  have hf : EvE Gen.prog s (.field (.var 2) 39) (.ptr infoPtr 39) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hi1 : EvE Gen.prog s
      (.index (.field (.var 2) 39) (.var 33) 64) (.ptr infoPtr 39) := by
    refine EvE.index (t := ⟨32, true⟩) (i := 0) hf (EvE.var hl33) ?_
    have hptr : ptrAdd s.mem (.ptr infoPtr 39) (IntTy.toInt ⟨32, true⟩ 0 * (64 : Int)) =
        .ok (.ptr infoPtr 39) := by
      simp [ptrAdd, hinfo, IntTy.toInt]
      omega
    exact hptr
  have hi2 : EvE Gen.prog s
      (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1)
      (.ptr infoPtr 39) := by
    refine EvE.index (t := ⟨32, true⟩) (i := 0) hi1 (EvE.const _) ?_
    have hptr : ptrAdd s.mem (.ptr infoPtr 39) (IntTy.toInt ⟨32, true⟩ 0 * (1 : Int)) =
        .ok (.ptr infoPtr 39) := by
      simp [ptrAdd, hinfo, IntTy.toInt]
      omega
    exact hptr
  refine EvE.load hi2 ?_
  have hl := load_u8_at s.mem infoPtr 39 infoBlk hinfo (by omega)
  rw [hbyte] at hl
  exact hl


end NANO.C.Proofs
