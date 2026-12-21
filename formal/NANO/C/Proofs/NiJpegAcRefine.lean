/-
  AC-loop refinement with concrete entropy and signed arithmetic.

  The invariant `AcDoneInv` relates a MiniC state to the specification
  `NANO.DJ` at an AC-loop iteration.  `ni_jpeg_decode_ac_loop_spec` proves by
  induction on the specification fuel that the generated AC loop matches
  `NANO.jpegAcLoop` for every reachable initial state.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Mono
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiBmpLoop
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegBrGetBits
import NANO.C.Proofs.NiJpegPure
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeDc
import NANO.C.Proofs.NiJpegDecodeBlock
import NANO.C.Proofs.NiJpegDecodeAc
import NANO.C.Proofs.NiJpegDecodeAcFull
import NANO.C.Proofs.NiJpegDecodeAcStore
import NANO.C.Proofs.NiJpegDecodeAcLoop
import NANO.C.Proofs.NiJpegDecodeAcExact
import NANO.C.Proofs.NiJpegDecodeBlockCompose
import NANO.C.Proofs.NiJpegDecodeHuffmanInst
import NANO.C.Proofs.NiJpegAcSpec
import NANO.C.Proofs.NiJpegBrOffset
import NANO.C.Proofs.NiJpegHuffmanOff

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ## Specification bit-reader invariants -/

theorem jpegBrFill_go_inv (ent : List UInt8) (esize need : Nat) (hneed : need ≤ 16) :
    ∀ (k : Nat) (br br' : JBr),
      jpegBrFill.go ent esize need k br = some br' →
      br.bitbuf < 2 ^ br.bitcount →
      br.bytePos ≤ esize →
      br.bitcount ≤ 31 →
      br'.bitbuf < 2 ^ br'.bitcount ∧
      br'.bytePos ≤ esize ∧
      br'.bitcount ≤ max br.bitcount (need + 7) := by
  intro k
  induction k with
  | zero =>
      intro br br' h
      simp [jpegBrFill.go] at h
  | succ k ih =>
      intro br br' h hbb hbp hbc
      unfold jpegBrFill.go at h
      by_cases hge : br.bitcount ≥ need
      · simp only [if_pos hge, Option.some.injEq] at h
        subst br'
        refine ⟨hbb, hbp, ?_⟩
        omega
      · simp only [if_neg hge] at h
        by_cases hbpge : br.bytePos ≥ esize
        · simp only [if_pos hbpge] at h
          cases h
        · simp only [if_neg hbpge] at h
          have hb : byteAt ent br.bytePos < 256 := byteAt_lt ent br.bytePos
          by_cases hff : byteAt ent br.bytePos = 255
          · simp only [if_pos hff] at h
            have hbp_lt : br.bytePos < esize := by omega
            by_cases h1 : br.bytePos + 1 ≥ esize
            · simp only [if_pos h1] at h
              cases h
            · simp only [if_neg h1] at h
              have hb2 : byteAt ent (br.bytePos + 1) < 256 := byteAt_lt ent (br.bytePos + 1)
              by_cases h2 : byteAt ent (br.bytePos + 1) = 0
              · simp only [if_pos h2] at h
                let br3 : JBr :=
                  { br with bytePos := br.bytePos + 2
                            bitbuf := br.bitbuf * 256 + byteAt ent br.bytePos
                            bitcount := br.bitcount + 8 }
                have hgo : jpegBrFill.go ent esize need k br3 = some br' := by
                  simpa [br3] using h
                have hbb3 : br3.bitbuf < 2 ^ br3.bitcount := by
                  have hbnd : br.bitbuf * 256 + byteAt ent br.bytePos <
                      2 ^ br.bitcount * 256 := by
                    have hmul : br.bitbuf * 256 < 2 ^ br.bitcount * 256 :=
                      Nat.mul_lt_mul_of_pos_right hbb (by norm_num)
                    omega
                  have hpow : (2 : Nat) ^ (br.bitcount + 8) = 2 ^ br.bitcount * 256 := by
                    simp [Nat.pow_add]
                  dsimp [br3]
                  rw [hpow]
                  exact hbnd
                have hbp3 : br3.bytePos ≤ esize := by
                  dsimp [br3]; omega
                have hbc3le : br3.bitcount ≤ 31 := by
                  have hltneed : br.bitcount < need := by omega
                  have hbc3 : br3.bitcount = br.bitcount + 8 := rfl
                  omega
                have hrec := ih br3 br' hgo hbb3 hbp3 hbc3le
                have hltneed : br.bitcount < need := by omega
                refine ⟨hrec.1, hrec.2.1, ?_⟩
                refine le_trans hrec.2.2 ?_
                have hbc3 : br3.bitcount = br.bitcount + 8 := by rfl
                omega
              · simp only [if_neg h2] at h
                cases h
          · simp only [if_neg hff] at h
            let br2 : JBr :=
              { br with bytePos := br.bytePos + 1
                        bitbuf := br.bitbuf * 256 + byteAt ent br.bytePos
                        bitcount := br.bitcount + 8 }
            have hgo : jpegBrFill.go ent esize need k br2 = some br' := by
              simpa [br2] using h
            have hbb2 : br2.bitbuf < 2 ^ br2.bitcount := by
              have hbnd : br.bitbuf * 256 + byteAt ent br.bytePos <
                  2 ^ br.bitcount * 256 := by
                have hmul : br.bitbuf * 256 < 2 ^ br.bitcount * 256 :=
                  Nat.mul_lt_mul_of_pos_right hbb (by norm_num)
                omega
              have hpow : (2 : Nat) ^ (br.bitcount + 8) = 2 ^ br.bitcount * 256 := by
                simp [Nat.pow_add]
              dsimp [br2]
              rw [hpow]
              exact hbnd
            have hbp2 : br2.bytePos ≤ esize := by
              dsimp [br2]; omega
            have hbc2le : br2.bitcount ≤ 31 := by
              have hltneed : br.bitcount < need := by omega
              have hbc2 : br2.bitcount = br.bitcount + 8 := rfl
              omega
            have hrec := ih br2 br' hgo hbb2 hbp2 hbc2le
            have hltneed : br.bitcount < need := by omega
            refine ⟨hrec.1, hrec.2.1, ?_⟩
            refine le_trans hrec.2.2 ?_
            have hbc2 : br2.bitcount = br.bitcount + 8 := by rfl
            omega

theorem jpegBrFill_inv (ent : List UInt8) (esize need : Nat) (br br' : JBr)
    (h : jpegBrFill ent esize need br = some br') (hneed : need ≤ 16)
    (hbb : br.bitbuf < 2 ^ br.bitcount)
    (hbp : br.bytePos ≤ esize)
    (hbc : br.bitcount ≤ 31) :
    br'.bitbuf < 2 ^ br'.bitcount ∧
    br'.bytePos ≤ esize ∧
    br'.bitcount ≤ max br.bitcount (need + 7) := by
  unfold jpegBrFill at h
  exact jpegBrFill_go_inv ent esize need hneed (esize + 2) br br' h hbb hbp hbc

theorem jpegGetBits_val_lt (ent : List UInt8) (esize bits : Nat) (br : JBr)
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

theorem jpegGetBits_inv (ent : List UInt8) (esize bits : Nat) (br : JBr)
    (val : Nat) (br' : JBr)
    (h : jpegGetBits ent esize bits br = some (val, br'))
    (hbb : br.bitbuf < 2 ^ br.bitcount)
    (hbp : br.bytePos ≤ esize)
    (hbc : br.bitcount ≤ 31)
    (hbits1 : 1 ≤ bits) (hbits16 : bits ≤ 16) :
    br'.bitbuf < 2 ^ br'.bitcount ∧
    br'.bytePos ≤ esize ∧
    br'.bitcount ≤ 31 := by
  unfold jpegGetBits at h
  have hbad : ¬ (bits = 0 ∨ bits > 16) := by omega
  simp only [if_neg hbad] at h
  cases hfill : jpegBrFill ent esize bits br with
  | none => rw [hfill] at h; cases h
  | some brf =>
      rw [hfill] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hval, hbr⟩
      have hfinv := jpegBrFill_inv ent esize bits br brf hfill hbits16 hbb hbp hbc
      have hbc_le : brf.bitcount ≤ max br.bitcount (bits + 7) := hfinv.2.2
      have hmax : max br.bitcount (bits + 7) ≤ 31 := by omega
      have hfillbc : brf.bitcount ≤ 31 := le_trans hbc_le hmax
      have hbitsle : bits ≤ brf.bitcount :=
        (jpegBrFill_some_props ent esize bits br brf hfill).1
      have hbc' : brf.bitcount - bits ≤ 31 := by omega
      rw [← hbr]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only
        split_ifs with hz
        · norm_num
        · exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · simpa using hfinv.2.1
      · simpa using hbc'

theorem jpegHuffDecode_go_inv (vals : List Nat) (mn mx ptr : List Int) :
    ∀ (n i : Nat) (code : Int) (ent : List UInt8) (esize : Nat) (br : JBr)
      (sym : Nat) (br' : JBr),
      jpegHuffDecode.go ent esize vals mn mx ptr n i code br = some (sym, br') →
      br.bitbuf < 2 ^ br.bitcount → br.bytePos ≤ esize → br.bitcount ≤ 31 →
      br'.bitbuf < 2 ^ br'.bitcount ∧
      br'.bytePos ≤ esize ∧
      br'.bitcount ≤ 31 := by
  intro n
  induction n with
  | zero =>
      intro i code ent esize br sym br' h
      simp [jpegHuffDecode.go] at h
  | succ n ih =>
      intro i code ent esize br sym br' h hbb hbp hbc
      unfold jpegHuffDecode.go at h
      cases hg : jpegGetBits ent esize 1 br with
      | none => rw [hg] at h; cases h
      | some p =>
          obtain ⟨bit, br1⟩ := p
          rw [hg] at h
          simp only at h
          have hgInv := jpegGetBits_inv ent esize 1 br bit br1 hg hbb hbp hbc (by omega) (by omega)
          by_cases hp : ptr.getD i (-1) < 0
          · simp only [if_pos hp] at h
            exact ih (i + 1) (code * 2 + (bit : Int)) ent esize br1 sym br' h
              hgInv.1 hgInv.2.1 hgInv.2.2
          · simp only [if_neg hp] at h
            by_cases hrange : code * 2 + (bit : Int) ≥ mn.getD i 0 ∧
                code * 2 + (bit : Int) ≤ mx.getD i 0
            · simp only [if_pos hrange] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.2]
              exact hgInv
            · simp only [if_neg hrange] at h
              exact ih (i + 1) (code * 2 + (bit : Int)) ent esize br1 sym br' h
                hgInv.1 hgInv.2.1 hgInv.2.2

theorem jpegHuffDecode_result_inv (ent : List UInt8) (esize : Nat) (st : JpegSt)
    (tbl : Nat) (bp bb bc : Nat) (sym : Nat) (br' : JBr)
    (hvals : ∀ j, j < (st.huffVals.getD tbl []).length →
      (st.huffVals.getD tbl []).getD j 0 < 256)
    (hbb : bb < 2 ^ bc) (hbp : bp ≤ esize) (hbc : bc ≤ 31)
    (h : jpegHuffDecode ent esize st tbl ⟨bp, bb, bc⟩ = some (sym, br')) :
    sym < 256 ∧ br'.bitbuf < 2 ^ br'.bitcount ∧
    br'.bytePos ≤ esize ∧ br'.bitcount ≤ 31 := by
  rw [jpegHuffDecode_eq_go] at h
  by_cases hbad : tbl > 7 ∨ st.haveHuff.getD tbl false = false
  · rw [if_pos hbad] at h
    cases h
  · simp only [if_neg hbad] at h
    let vals := st.huffVals.getD tbl []
    let t := jpegBuildHuff (st.huffBits.getD tbl []) vals
    have hgo : jpegHuffDecode.go ent esize vals t.1 t.2.1 t.2.2 16 1 0
        ⟨bp, bb, bc⟩ = some (sym, br') := by
      simpa [vals, t] using h
    have hg := jpegHuffDecode_go_inv vals t.1 t.2.1 t.2.2 (16 : Nat) 1 0 ent esize
      ⟨bp, bb, bc⟩ sym br' hgo hbb hbp hbc
    refine ⟨?_, hg.1, hg.2.1, hg.2.2⟩
    have hsym : ∀ (n i : Nat) (code : Int) (br : JBr) (s : Nat) (b : JBr),
        jpegHuffDecode.go ent esize vals t.1 t.2.1 t.2.2 n i code br = some (s, b) →
        s < 256 := by
      intro n
      induction n with
      | zero => intro i code br s b hh; simp [jpegHuffDecode.go] at hh
      | succ n ih =>
          intro i code br s b hh
          unfold jpegHuffDecode.go at hh
          cases hgb : jpegGetBits ent esize 1 br with
          | none => rw [hgb] at hh; cases hh
          | some p =>
              obtain ⟨bit, br1⟩ := p
              rw [hgb] at hh
              simp only at hh
              by_cases hp : t.2.2.getD i (-1) < 0
              · simp only [if_pos hp] at hh
                exact ih (i + 1) (code * 2 + (bit : Int)) br1 s b hh
              · simp only [if_neg hp] at hh
                by_cases hrange : code * 2 + (bit : Int) ≥ t.1.getD i 0 ∧
                    code * 2 + (bit : Int) ≤ t.2.1.getD i 0
                · simp only [if_pos hrange] at hh
                  simp only [Option.some.injEq, Prod.mk.injEq] at hh
                  rw [← hh.1]
                  let idx := (t.2.2.getD i (-1) +
                    ((code * 2 + (bit : Int)) - t.1.getD i 0)).toNat
                  by_cases hidx : idx < vals.length
                  · simpa [idx, vals] using hvals idx hidx
                  · have hz : vals.getD idx 0 = 0 := by
                      simp [List.getD_eq_getElem?_getD, hidx]
                    rw [hz]
                    norm_num
                · simp only [if_neg hrange] at hh
                  exact ih (i + 1) (code * 2 + (bit : Int)) br1 s b hh
    exact hsym 16 1 0 ⟨bp, bb, bc⟩ sym br' hgo

/-! ## Small arithmetic helpers -/

theorem nat_and15_eq_mod (n : Nat) : n &&& 15 = n % 16 := by
  have h := land_mask n 4
  norm_num at h
  exact h

theorem jpegAshr_nat_small (n : Int) (h0 : 0 ≤ n) :
    jpegAshr n 4 = n / 16 := by
  unfold jpegAshr
  norm_num

theorem jpegExtend_abs_bound (v bits : Nat) (hb1 : 1 ≤ bits) (hb10 : bits ≤ 10)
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

/-! ## Named statements of the generated AC iteration -/

def acHuffCallStmt : Stmt :=
  .call (some 31) 41 [.var 8, .var 2,
    .cast ⟨32, true⟩ (.bin .add (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 4))
      (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3319) (.var 21) 1))))]

def acGate15Stmt : Stmt :=
  .ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
    (.ret (some (.const (.int ⟨32, true⟩ 15)))) .skip

def acSetSymStmt : Stmt :=
  .set 28 (.load (.int ⟨8, false⟩) (.field (.var 8) 40))

def acGateEOBStmt : Stmt :=
  .ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
    (.const (.int ⟨32, false⟩ 0))) .brk .skip

def acSetK16Stmt : Stmt :=
  .set 26 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
    (.cast ⟨32, false⟩ (.var 26)) (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 16)))))

def acGateZRLStmt : Stmt :=
  .ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
    (.const (.int ⟨32, false⟩ 240))) (.seq acSetK16Stmt .cont) .skip

def acRunExpr : Expr :=
  .cast ⟨8, false⟩ (.bin .shr (some ⟨32, true⟩)
    (.cast ⟨32, true⟩ (.var 28)) (.const (.int ⟨32, false⟩ 4)))

def acSzExpr : Expr :=
  .cast ⟨8, false⟩ (.bin .band (some ⟨32, false⟩)
    (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 15)))

def acSetRunStmt : Stmt := .set 38 acRunExpr
def acSetSzStmt : Stmt := .set 39 acSzExpr

def acSetKStmt : Stmt :=
  .set 26 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
    (.cast ⟨32, false⟩ (.var 26))
    (.cast ⟨32, false⟩ (.cast ⟨32, false⟩ (.var 38)))))

def acGate16Cond : Expr :=
  .lor (.lor
    (.bin .ge (some ⟨32, false⟩) (.var 26) (.const (.int ⟨32, false⟩ 64)))
    (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39))
      (.const (.int ⟨32, false⟩ 0))))
    (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39))
      (.const (.int ⟨32, false⟩ 10)))

def acGate16Stmt : Stmt :=
  .ite acGate16Cond (.ret (some (.const (.int ⟨32, true⟩ 16)))) .skip

def acGetBitsStmt : Stmt :=
  .call (some 31) 40 [.var 8, .cast ⟨32, false⟩ (.var 39)]

def acGate17Stmt : Stmt :=
  .ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
    (.ret (some (.const (.int ⟨32, true⟩ 17)))) .skip

def acSetValStmt : Stmt :=
  .set 29 (.load (.int ⟨32, false⟩) (.field (.var 8) 36))

def acSetExtStmt : Stmt :=
  .set 30 (Expr.call 37 [.var 29, .cast ⟨32, false⟩ (.var 39)])

def acRestEOB : List Stmt :=
  [acGateZRLStmt, acSetRunStmt, acSetSzStmt, acSetKStmt, acGate16Stmt,
    acGetBitsStmt, acGate17Stmt, acSetValStmt, acSetExtStmt]

theorem acIterStmts_decomp :
    acIterStmts =
      [acHuffCallStmt, acGate15Stmt, acSetSymStmt, acGateEOBStmt, acGateZRLStmt,
        acSetRunStmt, acSetSzStmt, acSetKStmt, acGate16Stmt, acGetBitsStmt,
        acGate17Stmt, acSetValStmt, acSetExtStmt] := rfl

theorem acIterStmts_eq_restEOB :
    acIterStmts =
      acHuffCallStmt :: acGate15Stmt :: acSetSymStmt :: acGateEOBStmt :: acRestEOB := rfl

/-! ## Continuation helper -/

theorem ac_exS_cont (p : Prog) (s : State) : ExS p s .cont .cont s := by
  refine ⟨1, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

theorem ac_exS_seq_cont {p : Prog} {s : State} {a b : Stmt} {s1 : State}
    (ha : ExS p s a .cont s1) : ExS p s (.seq a b) .cont s1 := by
  obtain ⟨K, hK⟩ := ha
  refine ⟨K + 1, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [execStmt, hK m (by omega)]

/-! ## State/DJ invariant at an AC-loop iteration -/

/-! ## Component-generalized machine invariant -/

/-- Machine invariant at an AC loop iteration for scan component `c`.
Like `AcLoopInv` but the component selector local 21 is `c`, not fixed 0. -/
structure AcInvC (blockPtr infoPtr brPtr base k c : Nat) (s : State) : Type where
  hl2 : s.locals 2 = some (.ptr infoPtr 0)
  hl5 : s.locals 5 = some (.ptr blockPtr 0)
  hl8 : s.locals 8 = some (.ptr brPtr 0)
  hl21 : s.locals 21 = some (.int ⟨8, false⟩ c)
  hl26 : s.locals 26 = some (.int ⟨32, false⟩ k)
  qtbl : Nat
  hqtblLt : qtbl < 4
  hl33 : s.locals 33 = some (.int ⟨8, false⟩ qtbl)
  hl37 : s.locals 37 = some (.int ⟨64, false⟩ base)
  hro : s.ro = false
  blk : List UInt8
  hblk : s.mem blockPtr = some blk
  off : Nat
  bd : Nat
  esize : Nat
  bp : Nat
  bb : Nat
  bc : Nat
  saw : Nat
  val : Nat
  sym : Nat
  tail : List UInt8
  hbr : s.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail)
  infoBlk : List UInt8
  hinfo : s.mem infoPtr = some infoBlk

structure AcDoneInv (st : JpegSt) (ent : List UInt8) (esize qtbl base acTbl c : Nat)
    (infoPtr blockPtr brPtr : Nat) (k : Nat) (s : State) (dj : DJ) : Type where
  inv : AcInvC blockPtr infoPtr brPtr base k c s
  hblocks : inv.blk = jpegBlockWordsBytes dj.blocks
  hbaseLen : base + 64 ≤ dj.blocks.length
  hbase64 : base + 64 < 18446744073709551616
  hbr : dj.br = { bytePos := inv.bp, bitbuf := inv.bb, bitcount := inv.bc }
  hqtbl : inv.qtbl = qtbl
  infoLen : 3320 + c ≤ inv.infoBlk.length
  acSel : Nat
  hacSelByte : byteAt inv.infoBlk (3319 + c) = acSel
  hacSelLt : acSel < 256
  hacTblEq : acTbl = 4 + acSel
  hacTblLe : acTbl ≤ 7
  hHuff : HuffInfoHyp s.mem infoPtr st acTbl
  infoNeBr : infoPtr ≠ brPtr
  infoNeBlk : infoPtr ≠ blockPtr
  brNeBlk : brPtr ≠ blockPtr
  hesEq : inv.esize = esize
  hbd : inv.bd < 4294967296
  hoff32 : inv.off < 4294967295
  hbdne : inv.bd ≠ brPtr
  bdNeBlk : inv.bd ≠ blockPtr
  data : List UInt8
  hmdata : s.mem inv.bd = some data
  hdrop : data.drop inv.off = ent
  hfullLe : inv.off + inv.esize ≤ data.length
  hsizeLe : inv.esize ≤ ent.length
  hsize64 : inv.esize < 18446744073709551616
  hsaw : inv.saw < 4294967296
  hbp : inv.bp ≤ inv.esize
  hbc : inv.bc ≤ 31
  hbbpow : inv.bb < 2 ^ inv.bc
  hval : inv.val < 4294967296
  hsym : inv.sym < 256
  hquantByte : ∀ i, i < 64 → byteAt inv.infoBlk (39 + inv.qtbl * 64 + i) =
    (st.quant.getD qtbl []).getD i 0
  hquantLt : ∀ i, i < 64 → (st.quant.getD qtbl []).getD i 0 < 256
  decPtr : Nat
  tmpPtr : Nat
  hl6 : s.locals 6 = some (.ptr decPtr 0)
  hl7 : s.locals 7 = some (.ptr tmpPtr 0)
  hl22 : s.locals 22 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj.pd0))
  hl23 : s.locals 23 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj.pd1))
  hl24 : s.locals 24 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj.pd2))
  hdeclen : base + 64 ≤ dj.dec.length
  hmDec : s.mem decPtr = some dj.dec
  hmTmp : ∃ tmpBlk, s.mem tmpPtr = some tmpBlk ∧ tmpBlk.length = 512
  decNeBr : decPtr ≠ brPtr
  decNeBlk : decPtr ≠ blockPtr
  tmpNeBr : tmpPtr ≠ brPtr
  tmpNeBlk : tmpPtr ≠ blockPtr

def AcDoneInvP (st : JpegSt) (ent : List UInt8) (esize qtbl base acTbl c : Nat)
    (infoPtr blockPtr brPtr : Nat) (k : Nat) (s : State) (dj : DJ) : Prop :=
  Nonempty (AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr k s dj)

/-! ## Expression evaluations over the info block -/

theorem ac_selector_ev (s : State) (infoPtr : Nat) (infoBlk : List UInt8)
    (c acSel acTbl : Nat)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    (hinfo : s.mem infoPtr = some infoBlk)
    (hlen : 3320 + c ≤ infoBlk.length)
    (hbyte : byteAt infoBlk (3319 + c) = acSel)
    (hselLt : acSel < 256)
    (hacTbl : acTbl = 4 + acSel) (hacTblLt : acTbl < 2147483648) :
    EvE Gen.prog s
      (.cast ⟨32, true⟩
        (.bin .add (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 4))
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
            (.index (.field (.var 2) 3319) (.var 21) 1)))))
      (.int ⟨32, true⟩ acTbl) := by
  have hf : EvE Gen.prog s (.field (.var 2) 3319) (.ptr infoPtr 3319) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hfIdx : EvE Gen.prog s
      (.index (.field (.var 2) 3319) (.var 21) 1) (.ptr infoPtr (3319 + c)) := by
    refine EvE.index (t := ⟨8, false⟩) (i := c) hf (EvE.var hl21) ?_
    rw [show c * 1 = c by omega]
    exact ptrAddN_ok hinfo (by omega)
  have hload : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3319) (.var 21) 1))
      (.int ⟨8, false⟩ acSel) := by
    refine EvE.load hfIdx ?_
    have hl := load_u8_at s.mem infoPtr (3319 + c) infoBlk hinfo (by omega)
    rw [hbyte] at hl
    exact hl
  have hcU32 : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ acSel) =
      .ok (.int ⟨32, false⟩ acSel) := by
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : acSel < 4294967296)]
  have hadd : evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ 4)
      (.int ⟨32, false⟩ acSel) = .ok (.int ⟨32, false⟩ (4 + acSel)) := by
    have hlt : 4 + acSel < 4294967296 := by omega
    have hmod : (4 + acSel) % 4294967296 = 4 + acSel := Nat.mod_eq_of_lt hlt
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, hmod]
  have hcI32 : evalCast ⟨32, true⟩ (.int ⟨32, false⟩ (4 + acSel)) =
      .ok (.int ⟨32, true⟩ acTbl) := by
    simp only [evalCast, IntTy.u32, IntTy.i32, IntTy.modulus, IntTy.wrap]
    norm_num
    rw [show acTbl = 4 + acSel from hacTbl]
    rw [Nat.mod_eq_of_lt (by omega : 4 + acSel < 4294967296)]
  refine EvE.cast (EvE.bin (EvE.const _) (EvE.cast hload hcU32) hadd) ?_
  simpa [hacTbl] using hcI32

theorem ac_quant_load_ev (s : State) (infoPtr : Nat) (infoBlk : List UInt8)
    (qtbl k q : Nat) (hk : k < 64)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k))
    (hl33 : s.locals 33 = some (.int ⟨8, false⟩ qtbl))
    (hinfo : s.mem infoPtr = some infoBlk)
    (hlen : 39 + qtbl * 64 + k + 1 ≤ infoBlk.length)
    (hbyte : byteAt infoBlk (39 + qtbl * 64 + k) = q) :
    EvE Gen.prog s
      (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 2) 39) (.var 33) 64) (.var 26) 1))
      (.int ⟨8, false⟩ q) := by
  have hf : EvE Gen.prog s (.field (.var 2) 39) (.ptr infoPtr 39) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hi1 : EvE Gen.prog s
      (.index (.field (.var 2) 39) (.var 33) 64)
      (.ptr infoPtr (39 + qtbl * 64)) := by
    refine EvE.index (t := ⟨8, false⟩) (i := qtbl) hf (EvE.var hl33) ?_
    have hp : 39 + qtbl * 64 ≤ infoBlk.length := by omega
    simp [ptrAddN, hinfo, hp]
  have hi2 : EvE Gen.prog s
      (.index (.index (.field (.var 2) 39) (.var 33) 64) (.var 26) 1)
      (.ptr infoPtr (39 + qtbl * 64 + k)) := by
    refine EvE.index (t := ⟨32, false⟩) hi1 (EvE.var hl26) ?_
    rw [show k * 1 = k by omega]
    exact ptrAddN_ok hinfo (by omega)
  refine EvE.load hi2 ?_
  have hl := load_u8_at s.mem infoPtr (39 + qtbl * 64 + k) infoBlk hinfo (by omega)
  rw [hbyte] at hl
  exact hl

/-! ## Whole-call lifting -/

theorem ac_huff_call_exs (s sH : State) (brPtr infoPtr c acSel acTbl v : Nat)
    (infoBlk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    (hinfo : s.mem infoPtr = some infoBlk)
    (hlen : 3320 + c ≤ infoBlk.length)
    (hbyte : byteAt infoBlk (3319 + c) = acSel)
    (hselLt : acSel < 256)
    (hacTbl : acTbl = 4 + acSel) (hacTblLt : acTbl < 2147483648)
    (hbody : ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int ⟨32, true⟩ acTbl],
        s.mem, s.ro⟩
      Gen.ni_jpeg_decode_huffman.body (.ret (some (.int ⟨32, true⟩ v))) sH) :
    ExS Gen.prog s acHuffCallStmt .normal
      { s with mem := sH.mem, locals := s.locals.upd 31 (.int ⟨32, true⟩ v) } := by
  have hsel := ac_selector_ev s infoPtr infoBlk c acSel acTbl hl2 hl21 hinfo hlen hbyte
    hselLt hacTbl hacTblLt
  refine ExS.call_dst (p := Gen.prog) (d := 31) (f := 41)
    (args := [.var 8, .var 2, .cast ⟨32, true⟩
      (.bin .add (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 4))
        (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.field (.var 2) 3319) (.var 21) 1))))])
    (vs := [.ptr brPtr 0, .ptr infoPtr 0, .int ⟨32, true⟩ acTbl])
    ?_ (show Gen.prog 41 = some Gen.ni_jpeg_decode_huffman from rfl)
    (show Gen.ni_jpeg_decode_huffman.params.length = 3 from rfl) ?_
  · exact EvArgs.cons (EvE.var hl8) (EvArgs.cons (EvE.var hl2) (EvArgs.cons hsel EvArgs.nil))
  · simpa [Gen.ni_jpeg_decode_huffman, frameLocals] using hbody

theorem ac_getbits_call_exs (s sB : State) (brPtr sz v : Nat)
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hl39 : s.locals 39 = some (.int ⟨8, false⟩ sz))
    (hszLt : sz < 256)
    (hbody : ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sz],
        s.mem, s.ro⟩
      Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ v))) sB) :
    ExS Gen.prog s acGetBitsStmt .normal
      { s with mem := sB.mem, locals := s.locals.upd 31 (.int ⟨32, true⟩ v) } := by
  have hcast : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sz) =
      .ok (.int ⟨32, false⟩ sz) := by
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : sz < 4294967296)]
  refine ExS.call_dst (p := Gen.prog) (d := 31) (f := 40)
    (args := [.var 8, .cast ⟨32, false⟩ (.var 39)])
    (vs := [.ptr brPtr 0, .int ⟨32, false⟩ sz])
    ?_ (show Gen.prog 40 = some Gen.ni_jpeg_br_get_bits from rfl)
    (show Gen.ni_jpeg_br_get_bits.params.length = 2 from rfl) ?_
  · exact EvArgs.cons (EvE.var hl8) (EvArgs.cons (EvE.cast (EvE.var hl39) hcast) EvArgs.nil)
  · simpa [Gen.ni_jpeg_br_get_bits, frameLocals] using hbody

/-! ## Arbitrary need bit-reader non-wrapping -/

theorem hnw_of_bb_lt (bb bc need : Nat) (hbb : bb < 2 ^ bc) (hbc : bc ≤ 31)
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


/-! ## Lifting entropy outcomes to the AC loop body -/

theorem ac_branch_eob
    (s s' : State) (k : Nat)
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k))
    (hklt : k < 64)
    (hEnt : ExS Gen.prog s niJpegDecodeAcEntropy .brk s') :
    ExS Gen.prog s acLoopBody .brk s' := by
  have hcomb : ExS Gen.prog s
      (.seq (niJpegDecodePrologueAux acIterStmts) (acStoreStmt.seq acIncStmt)) .brk s' :=
    ExS.seq_brk hEnt
  have hThen : ExS Gen.prog s acLoopThen .brk s' :=
    (exs_seq_prologueAux_append acIterStmts s (acStoreStmt.seq acIncStmt) .brk s').1 hcomb
  have hcond : EvE Gen.prog s (loopCondOf acLoopBody) (boolVal true) := by
    dsimp [loopCondOf, acLoopBody, Gen.ni_jpeg_decode_into_loop1]
    refine EvE.bin (EvE.var hl26) (EvE.const _) ?_
    rw [bin_u32_lt, decide_eq_true hklt]
  rw [acLoopBody_shape]
  exact ExS.ite hcond (truthy_boolVal true) hThen

theorem ac_branch_zrl
    (s s' : State) (k : Nat)
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k))
    (hklt : k < 64)
    (hEnt : ExS Gen.prog s niJpegDecodeAcEntropy .cont s') :
    ExS Gen.prog s acLoopBody .cont s' := by
  have hcomb : ExS Gen.prog s
      (.seq (niJpegDecodePrologueAux acIterStmts) (acStoreStmt.seq acIncStmt)) .cont s' :=
    ac_exS_seq_cont hEnt
  have hThen : ExS Gen.prog s acLoopThen .cont s' :=
    (exs_seq_prologueAux_append acIterStmts s (acStoreStmt.seq acIncStmt) .cont s').1 hcomb
  have hcond : EvE Gen.prog s (loopCondOf acLoopBody) (boolVal true) := by
    dsimp [loopCondOf, acLoopBody, Gen.ni_jpeg_decode_into_loop1]
    refine EvE.bin (EvE.var hl26) (EvE.const _) ?_
    rw [bin_u32_lt, decide_eq_true hklt]
  rw [acLoopBody_shape]
  exact ExS.ite hcond (truthy_boolVal true) hThen

theorem ac_branch_huff_fail
    (s s' : State) (k : Nat)
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k))
    (hklt : k < 64)
    (hEnt : ExS Gen.prog s niJpegDecodeAcEntropy
      (.ret (some (.int ⟨32, true⟩ 15))) s') :
    ExS Gen.prog s acLoopBody (.ret (some (.int ⟨32, true⟩ 15))) s' := by
  have hcomb : ExS Gen.prog s
      (.seq (niJpegDecodePrologueAux acIterStmts) (acStoreStmt.seq acIncStmt))
      (.ret (some (.int ⟨32, true⟩ 15))) s' := ExS.seq_ret hEnt
  have hThen : ExS Gen.prog s acLoopThen
      (.ret (some (.int ⟨32, true⟩ 15))) s' :=
    (exs_seq_prologueAux_append acIterStmts s (acStoreStmt.seq acIncStmt)
      (.ret (some (.int ⟨32, true⟩ 15))) s').1 hcomb
  have hcond : EvE Gen.prog s (loopCondOf acLoopBody) (boolVal true) := by
    dsimp [loopCondOf, acLoopBody, Gen.ni_jpeg_decode_into_loop1]
    refine EvE.bin (EvE.var hl26) (EvE.const _) ?_
    rw [bin_u32_lt, decide_eq_true hklt]
  rw [acLoopBody_shape]
  exact ExS.ite hcond (truthy_boolVal true) hThen

theorem ac_branch_invalid
    (s s' : State) (k : Nat)
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k))
    (hklt : k < 64)
    (hEnt : ExS Gen.prog s niJpegDecodeAcEntropy
      (.ret (some (.int ⟨32, true⟩ 16))) s') :
    ExS Gen.prog s acLoopBody (.ret (some (.int ⟨32, true⟩ 16))) s' := by
  have hcomb : ExS Gen.prog s
      (.seq (niJpegDecodePrologueAux acIterStmts) (acStoreStmt.seq acIncStmt))
      (.ret (some (.int ⟨32, true⟩ 16))) s' := ExS.seq_ret hEnt
  have hThen : ExS Gen.prog s acLoopThen
      (.ret (some (.int ⟨32, true⟩ 16))) s' :=
    (exs_seq_prologueAux_append acIterStmts s (acStoreStmt.seq acIncStmt)
      (.ret (some (.int ⟨32, true⟩ 16))) s').1 hcomb
  have hcond : EvE Gen.prog s (loopCondOf acLoopBody) (boolVal true) := by
    dsimp [loopCondOf, acLoopBody, Gen.ni_jpeg_decode_into_loop1]
    refine EvE.bin (EvE.var hl26) (EvE.const _) ?_
    rw [bin_u32_lt, decide_eq_true hklt]
  rw [acLoopBody_shape]
  exact ExS.ite hcond (truthy_boolVal true) hThen

theorem ac_branch_getbits_fail
    (s s' : State) (k : Nat)
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k))
    (hklt : k < 64)
    (hEnt : ExS Gen.prog s niJpegDecodeAcEntropy
      (.ret (some (.int ⟨32, true⟩ 17))) s') :
    ExS Gen.prog s acLoopBody (.ret (some (.int ⟨32, true⟩ 17))) s' := by
  have hcomb : ExS Gen.prog s
      (.seq (niJpegDecodePrologueAux acIterStmts) (acStoreStmt.seq acIncStmt))
      (.ret (some (.int ⟨32, true⟩ 17))) s' := ExS.seq_ret hEnt
  have hThen : ExS Gen.prog s acLoopThen
      (.ret (some (.int ⟨32, true⟩ 17))) s' :=
    (exs_seq_prologueAux_append acIterStmts s (acStoreStmt.seq acIncStmt)
      (.ret (some (.int ⟨32, true⟩ 17))) s').1 hcomb
  have hcond : EvE Gen.prog s (loopCondOf acLoopBody) (boolVal true) := by
    dsimp [loopCondOf, acLoopBody, Gen.ni_jpeg_decode_into_loop1]
    refine EvE.bin (EvE.var hl26) (EvE.const _) ?_
    rw [bin_u32_lt, decide_eq_true hklt]
  rw [acLoopBody_shape]
  exact ExS.ite hcond (truthy_boolVal true) hThen

/-! ## Concrete Huffman body extraction -/

theorem ac_huff_body_exs
    {st : JpegSt} {ent : List UInt8} {esize qtbl base acTbl : Nat}
    {infoPtr blockPtr brPtr k : Nat} {s : State} {dj : DJ}
    (d : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr k s dj) :
    ∃ sH o, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int ⟨32, true⟩ acTbl],
        s.mem, s.ro⟩
      Gen.ni_jpeg_decode_huffman.body o sH ∧
      ((o = .ret (some (.int ⟨32, true⟩ 0)) ∧
          jpegHuffDecode ent d.inv.esize st acTbl ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = none ∧
          (∀ j, j ≠ brPtr → sH.mem j = s.mem j)) ∨
       (o = .ret (some (.int ⟨32, true⟩ 1)) ∧
          ∃ val0 : Nat, val0 < 2 ∧ ∃ r : Nat × JBr,
            jpegHuffDecode ent d.inv.esize st acTbl ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = some r ∧
            sH.mem brPtr = some (jbrBlockVO d.inv.bd d.inv.off d.inv.esize r.2.bytePos r.2.bitbuf
              r.2.bitcount d.inv.saw val0 r.1 d.inv.tail) ∧
            (∀ j, j ≠ brPtr → sH.mem j = s.mem j))) := by
  have hnw1 := hnw_of_bb_lt d.inv.bb d.inv.bc 1 d.hbbpow d.hbc (by norm_num)
  obtain ⟨sH, o, hbody, hres⟩ :=
    ni_jpeg_decode_huffman_exs_off s.mem brPtr infoPtr acTbl st d.hHuff d.hacTblLe
      d.inv.tail d.data d.inv.esize d.inv.bd d.inv.off d.inv.bp d.inv.bb d.inv.bc d.inv.saw
      d.inv.val d.inv.sym d.inv.hbr d.hbd d.hoff32 d.hbdne d.hmdata
      d.hfullLe d.hsize64 d.hsaw d.hbp d.hbc hnw1 d.hval d.hsym d.infoNeBr
      s.ro d.inv.hro
  have hres' : ((o = .ret (some (.int ⟨32, true⟩ 0)) ∧
          jpegHuffDecode ent d.inv.esize st acTbl ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = none ∧
          (∀ j, j ≠ brPtr → sH.mem j = s.mem j)) ∨
       (o = .ret (some (.int ⟨32, true⟩ 1)) ∧
          ∃ val0 : Nat, val0 < 2 ∧ ∃ r : Nat × JBr,
            jpegHuffDecode ent d.inv.esize st acTbl ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = some r ∧
            sH.mem brPtr = some (jbrBlockVO d.inv.bd d.inv.off d.inv.esize r.2.bytePos r.2.bitbuf
              r.2.bitcount d.inv.saw val0 r.1 d.inv.tail) ∧
            (∀ j, j ≠ brPtr → sH.mem j = s.mem j))) := by
    simpa [d.hdrop, IntTy.i32] using hres
  exact ⟨sH, o, hbody, hres'⟩


/-! ## Concrete branch: Huffman failure (error 15) -/

theorem ac_huffman_fail_loop_exs
    {st : JpegSt} {ent : List UInt8} {esize qtbl base acTbl : Nat}
    {infoPtr blockPtr brPtr k : Nat} {s : State} {dj : DJ}
    (d : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr k s dj)
    (hspec : jpegHuffDecode ent esize st acTbl
      ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = none)
    (hklt : k < 64) :
    ∃ s', ExS Gen.prog s acLoopBody
      (.ret (some (.int ⟨32, true⟩ 15))) s' := by
  have hspecI : jpegHuffDecode ent d.inv.esize st acTbl
      ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = none := by
    have hfun : jpegHuffDecode ent d.inv.esize st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ =
        jpegHuffDecode ent esize st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ :=
      congrArg (fun e => jpegHuffDecode ent e st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩) d.hesEq
    exact hfun.trans hspec
  obtain ⟨sH, o, hbody, hres⟩ := ac_huff_body_exs d
  rcases hres with hf | hs
  · rcases hf with ⟨ho, hnone, hpres⟩
    rw [ho] at hbody
    let s1 : State :=
      { s with mem := sH.mem, locals := s.locals.upd 31 (.int ⟨32, true⟩ 0) }
    have hacTblLt : acTbl < 2147483648 := by
      have hs := d.hacSelLt
      rw [d.hacTblEq]; omega
    have hCall : ExS Gen.prog s acHuffCallStmt .normal s1 :=
      ac_huff_call_exs s sH brPtr infoPtr c d.acSel acTbl 0 d.inv.infoBlk
        d.inv.hl2 d.inv.hl8 d.inv.hl21 d.inv.hinfo d.infoLen d.hacSelByte d.hacSelLt
        d.hacTblEq hacTblLt hbody
    have hl31 : s1.locals 31 = some (.int ⟨32, true⟩ 0) := by simp [s1]
    have hcond : EvE Gen.prog s1
        (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
        (boolVal true) := by
      refine EvE.bin (EvE.var hl31) (EvE.const _) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]
    have hGate : ExS Gen.prog s1 acGate15Stmt
        (.ret (some (.int ⟨32, true⟩ 15))) s1 := by
      have hret : ExS Gen.prog s1
          (.ret (some (.const (.int ⟨32, true⟩ 15))))
          (.ret (some (.int ⟨32, true⟩ 15))) s1 := ExS.ret (EvE.const _)
      exact ExS.ite hcond (truthy_boolVal true) (by simpa using hret)
    have hEnt : ExS Gen.prog s niJpegDecodeAcEntropy
        (.ret (some (.int ⟨32, true⟩ 15))) s1 := by
      dsimp [niJpegDecodeAcEntropy, acIterStmts, niJpegDecodePrologueAux]
      exact ExS.seq hCall (ExS.seq_ret hGate)
    exact ⟨s1, ac_branch_huff_fail s s1 k d.inv.hl26 hklt hEnt⟩
  · rcases hs with ⟨ho, val0, hv, r, hsome, hmem, hpres⟩
    have hbad : (some r) = none := hsome.symm.trans hspecI
    cases hbad


/-! ## Concrete branch: End of block (EOB) -/

theorem ac_eob_loop_step
    {st : JpegSt} {ent : List UInt8} {esize qtbl base acTbl : Nat}
    {infoPtr blockPtr brPtr k : Nat} {s : State} {dj : DJ}
    (d : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr k s dj)
    (br1 : JBr)
    (hspec : jpegHuffDecode ent esize st acTbl
      ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = some (0, br1))
    (hklt : k < 64) :
    ∃ (s' : State) (dF : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr k s'
        { dj with br := br1 }),
      ExS Gen.prog s acLoopBody .brk s' ∧
      (∀ j, j < 19 → j ≠ 4 → s'.locals j = s.locals j) ∧
      s'.locals 27 = s.locals 27 ∧
      dF.inv.bd = d.inv.bd ∧ dF.inv.off = d.inv.off ∧ dF.inv.tail = d.inv.tail ∧
      (∀ a, a ≠ blockPtr → a ≠ brPtr → s'.mem a = s.mem a) := by
  have hspecI : jpegHuffDecode ent d.inv.esize st acTbl
      ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = some (0, br1) := by
    have hfun : jpegHuffDecode ent d.inv.esize st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ =
        jpegHuffDecode ent esize st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ :=
      congrArg (fun e => jpegHuffDecode ent e st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩) d.hesEq
    exact hfun.trans hspec
  obtain ⟨sH, o, hbody, hres⟩ := ac_huff_body_exs d
  rcases hres with hf | hs
  · rcases hf with ⟨ho, hnone, hpres⟩
    have hbad : none = some (0, br1) := hnone.symm.trans hspecI
    cases hbad
  · rcases hs with ⟨ho, val0, hv0, r, hsome, hmem, hpres⟩
    have hr : r = (0, br1) := by
      have heq : some r = some (0, br1) := hsome.symm.trans hspecI
      injection heq
    subst hr
    have hmem' : sH.mem brPtr = some (jbrBlockVO d.inv.bd d.inv.off d.inv.esize
        br1.bytePos br1.bitbuf br1.bitcount d.inv.saw val0 0 d.inv.tail) := by
      simpa using hmem
    rw [ho] at hbody
    let s1 : State :=
      { s with mem := sH.mem, locals := s.locals.upd 31 (.int ⟨32, true⟩ 1) }
    have hacTblLt : acTbl < 2147483648 := by
      have hs := d.hacSelLt
      rw [d.hacTblEq]; omega
    have hCall : ExS Gen.prog s acHuffCallStmt .normal s1 :=
      ac_huff_call_exs s sH brPtr infoPtr c d.acSel acTbl 1 d.inv.infoBlk
        d.inv.hl2 d.inv.hl8 d.inv.hl21 d.inv.hinfo d.infoLen d.hacSelByte d.hacSelLt
        d.hacTblEq hacTblLt hbody
    have hl31_1 : s1.locals 31 = some (.int ⟨32, true⟩ 1) := by simp [s1]
    have hcond15 : EvE Gen.prog s1
        (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
        (boolVal false) := by
      refine EvE.bin (EvE.var hl31_1) (EvE.const _) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]
    have hGate15 : ExS Gen.prog s1 acGate15Stmt .normal s1 := by
      exact ExS.ite hcond15 (truthy_boolVal false) (by simpa using ExS.skip)
    have hbr1_s1 : s1.mem brPtr = some (jbrBlockVO d.inv.bd d.inv.off d.inv.esize
        br1.bytePos br1.bitbuf br1.bitcount d.inv.saw val0 0 d.inv.tail) := by
      simpa [s1] using hmem'
    have hl8_s1 : s1.locals 8 = some (.ptr brPtr 0) := by simpa [s1] using d.inv.hl8
    have hF40 : EvE Gen.prog s1 (.field (.var 8) 40) (.ptr brPtr 40) :=
      EvE.field (EvE.var hl8_s1) (ptrAddN_ok hbr1_s1 (by simp [jbrBlockVO] <;> omega))
    have hLoad : EvE Gen.prog s1 (.load (.int ⟨8, false⟩) (.field (.var 8) 40))
        (.int ⟨8, false⟩ 0) :=
      EvE.load hF40 (jpeg_load_u8_at s1.mem brPtr 40 0 _
        hbr1_s1 (by simp [jbrBlockVO] <;> omega)
        (jbrBlockVO_slice_sym d.inv.bd d.inv.off d.inv.esize br1.bytePos br1.bitbuf br1.bitcount
          d.inv.saw val0 0 d.inv.tail) (by omega))
    let s2 : State := { s1 with locals := s1.locals.upd 28 (.int ⟨8, false⟩ 0) }
    have hSet28 : ExS Gen.prog s1 acSetSymStmt .normal s2 := ExS.set hLoad
    have hl28_2 : s2.locals 28 = some (.int ⟨8, false⟩ 0) := by simp [s2]
    have hcast0 : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ 0) =
        .ok (.int ⟨32, false⟩ 0) := by
      simp [evalCast, IntTy.modulus]
    have hcondEOB : EvE Gen.prog s2
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
          (.const (.int ⟨32, false⟩ 0))) (boolVal true) := by
      refine EvE.bin (EvE.cast (EvE.var hl28_2) hcast0) (EvE.const _) ?_
      rw [bin_u32_eq]
      norm_num
    have hGateEOB : ExS Gen.prog s2 acGateEOBStmt .brk s2 :=
      ExS.ite hcondEOB (truthy_boolVal true) (by simpa using ExS.brk)
    have hEnt : ExS Gen.prog s niJpegDecodeAcEntropy .brk s2 := by
      dsimp [niJpegDecodeAcEntropy, acIterStmts, niJpegDecodePrologueAux]
      refine ExS.seq hCall ?_
      refine ExS.seq hGate15 ?_
      refine ExS.seq hSet28 ?_
      exact ExS.seq_brk hGateEOB
    refine ⟨s2, ?_, ac_branch_eob s s2 k d.inv.hl26 hklt hEnt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    have hresInv := jpegHuffDecode_result_inv ent d.inv.esize st acTbl
      d.inv.bp d.inv.bb d.inv.bc 0 br1 d.hHuff.valsByte d.hbbpow d.hbp d.hbc hspecI
    have hpresBlock : sH.mem blockPtr = s.mem blockPtr :=
      hpres blockPtr (Ne.symm d.brNeBlk)
    have hpresInfo : sH.mem infoPtr = s.mem infoPtr :=
      hpres infoPtr d.infoNeBr
    have hpresBd : sH.mem d.inv.bd = s.mem d.inv.bd :=
      hpres d.inv.bd d.hbdne
    let inv' : AcInvC blockPtr infoPtr brPtr base k c s2 :=
      { hl2 := by simpa [s2, s1] using d.inv.hl2
        hl5 := by simpa [s2, s1] using d.inv.hl5
        hl8 := by simpa [s2, s1] using d.inv.hl8
        hl21 := by simpa [s2, s1] using d.inv.hl21
        hl26 := by simpa [s2, s1] using d.inv.hl26
        qtbl := d.inv.qtbl
        hqtblLt := d.inv.hqtblLt
        hl33 := by simpa [s2, s1] using d.inv.hl33
        hl37 := by simpa [s2, s1] using d.inv.hl37
        hro := by simpa [s2, s1] using d.inv.hro
        blk := d.inv.blk
        hblk := by
          change sH.mem blockPtr = some d.inv.blk
          rw [hpresBlock]
          exact d.inv.hblk
        off := d.inv.off
        bd := d.inv.bd
        esize := d.inv.esize
        bp := br1.bytePos
        bb := br1.bitbuf
        bc := br1.bitcount
        saw := d.inv.saw
        val := val0
        sym := 0
        tail := d.inv.tail
        hbr := by simpa [s2, s1] using hbr1_s1
        infoBlk := d.inv.infoBlk
        hinfo := by
          change sH.mem infoPtr = some d.inv.infoBlk
          rw [hpresInfo]
          exact d.inv.hinfo }
    exact {
      inv := inv'
      hblocks := by simpa [inv'] using d.hblocks
      hbaseLen := d.hbaseLen
      hbase64 := d.hbase64
      hbr := by simp [inv']
      hqtbl := d.hqtbl
      infoLen := d.infoLen
      acSel := d.acSel
      hacSelByte := d.hacSelByte
      hacSelLt := d.hacSelLt
      hacTblEq := d.hacTblEq
      hacTblLe := d.hacTblLe
      hHuff := by
        have hpres' : ∀ j, j ≠ brPtr → s2.mem j = s.mem j := by
          intro j hj
          have := hpres j hj
          simpa [s2, s1] using this
        simpa [s2, s1] using huffInfoHyp_preserve d.hHuff sH.mem brPtr d.infoNeBr hpres
      infoNeBr := d.infoNeBr
      infoNeBlk := d.infoNeBlk
      brNeBlk := d.brNeBlk
      hesEq := d.hesEq
      hbd := d.hbd
      hbdne := d.hbdne
      bdNeBlk := d.bdNeBlk
      hoff32 := d.hoff32
      data := d.data
      hmdata := by
        change sH.mem inv'.bd = some d.data
        rw [hpresBd]
        exact d.hmdata
      hdrop := d.hdrop
      hfullLe := d.hfullLe
      hsizeLe := d.hsizeLe
      hsize64 := d.hsize64
      hsaw := d.hsaw
      hbp := hresInv.2.2.1
      hbc := hresInv.2.2.2
      hbbpow := hresInv.2.1
      hval := by simpa [inv'] using (show val0 < 4294967296 by omega)
      hsym := by simp [inv']
      hquantByte := d.hquantByte
      hquantLt := d.hquantLt
      decPtr := d.decPtr
      tmpPtr := d.tmpPtr
      hmDec := by
        change sH.mem d.decPtr = some dj.dec
        rw [hpres d.decPtr d.decNeBr]
        exact d.hmDec
      hmTmp := by
        rcases d.hmTmp with ⟨tmpBlk, htmp, hlen⟩
        refine ⟨tmpBlk, ?_, hlen⟩
        change sH.mem d.tmpPtr = some tmpBlk
        rw [hpres d.tmpPtr d.tmpNeBr]
        exact htmp
      decNeBr := d.decNeBr
      decNeBlk := d.decNeBlk
      tmpNeBr := d.tmpNeBr
      tmpNeBlk := d.tmpNeBlk
      hl6 := by simpa [s2, s1] using d.hl6
      hl7 := by simpa [s2, s1] using d.hl7
      hl22 := by simpa [s2, s1] using d.hl22
      hl23 := by simpa [s2, s1] using d.hl23
      hl24 := by simpa [s2, s1] using d.hl24
      hdeclen := d.hdeclen }
    · intro j hj hj4
      have hloc : s2.locals j = s.locals j := by
        simp [s2, s1, Locals.upd, show j ≠ 28 by omega, show j ≠ 31 by omega]
      rw [hloc]
    · simp [s2, s1, Locals.upd, show 27 ≠ 28 by omega, show 27 ≠ 31 by omega]
    · rfl
    · rfl
    · rfl
    · intro a haBlk haBr
      change sH.mem a = s.mem a
      exact hpres a haBr


/-! ## Concrete branch: Zero run length (ZRL) -/

theorem evalCast_u8_u32_of_lt256 (n : Nat) (hn : n < 256) :
    evalCast ⟨32, false⟩ (.int ⟨8, false⟩ n) = .ok (.int ⟨32, false⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

theorem evalCast_u8_i32_of_lt256 (n : Nat) (hn : n < 256) :
    evalCast ⟨32, true⟩ (.int ⟨8, false⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

theorem ac_zrl_loop_step
    {st : JpegSt} {ent : List UInt8} {esize qtbl base acTbl : Nat}
    {infoPtr blockPtr brPtr k : Nat} {s : State} {dj : DJ}
    (d : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr k s dj)
    (br1 : JBr)
    (hspec : jpegHuffDecode ent esize st acTbl
      ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = some (240, br1))
    (hklt : k < 64) :
    ∃ (s' : State) (dF : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr (k + 16) s'
        { dj with br := br1 }),
      ExS Gen.prog s acLoopBody .cont s' ∧
      (∀ j, j < 19 → j ≠ 4 → s'.locals j = s.locals j) ∧
      s'.locals 27 = s.locals 27 ∧
      dF.inv.bd = d.inv.bd ∧ dF.inv.off = d.inv.off ∧ dF.inv.tail = d.inv.tail ∧
      (∀ a, a ≠ blockPtr → a ≠ brPtr → s'.mem a = s.mem a) := by
  have hspecI : jpegHuffDecode ent d.inv.esize st acTbl
      ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = some (240, br1) := by
    have hfun : jpegHuffDecode ent d.inv.esize st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ =
        jpegHuffDecode ent esize st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ :=
      congrArg (fun e => jpegHuffDecode ent e st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩) d.hesEq
    exact hfun.trans hspec
  obtain ⟨sH, o, hbody, hres⟩ := ac_huff_body_exs d
  rcases hres with hf | hs
  · rcases hf with ⟨ho, hnone, hpres⟩
    have hbad : none = some (240, br1) := hnone.symm.trans hspecI
    cases hbad
  · rcases hs with ⟨ho, val0, hv0, r, hsome, hmem, hpres⟩
    have hr : r = (240, br1) := by
      have heq : some r = some (240, br1) := hsome.symm.trans hspecI
      injection heq
    subst hr
    have hmem' : sH.mem brPtr = some (jbrBlockVO d.inv.bd d.inv.off d.inv.esize
        br1.bytePos br1.bitbuf br1.bitcount d.inv.saw val0 240 d.inv.tail) := by
      simpa using hmem
    rw [ho] at hbody
    let s1 : State :=
      { s with mem := sH.mem, locals := s.locals.upd 31 (.int ⟨32, true⟩ 1) }
    have hacTblLt : acTbl < 2147483648 := by
      have hs := d.hacSelLt
      rw [d.hacTblEq]; omega
    have hCall : ExS Gen.prog s acHuffCallStmt .normal s1 :=
      ac_huff_call_exs s sH brPtr infoPtr c d.acSel acTbl 1 d.inv.infoBlk
        d.inv.hl2 d.inv.hl8 d.inv.hl21 d.inv.hinfo d.infoLen d.hacSelByte d.hacSelLt
        d.hacTblEq hacTblLt hbody
    have hl31_1 : s1.locals 31 = some (.int ⟨32, true⟩ 1) := by simp [s1]
    have hcond15 : EvE Gen.prog s1
        (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
        (boolVal false) := by
      refine EvE.bin (EvE.var hl31_1) (EvE.const _) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]
    have hGate15 : ExS Gen.prog s1 acGate15Stmt .normal s1 :=
      ExS.ite hcond15 (truthy_boolVal false) (by simpa using ExS.skip)
    have hbr1_s1 : s1.mem brPtr = some (jbrBlockVO d.inv.bd d.inv.off d.inv.esize
        br1.bytePos br1.bitbuf br1.bitcount d.inv.saw val0 240 d.inv.tail) := by
      simpa [s1] using hmem'
    have hl8_s1 : s1.locals 8 = some (.ptr brPtr 0) := by simpa [s1] using d.inv.hl8
    have hF40 : EvE Gen.prog s1 (.field (.var 8) 40) (.ptr brPtr 40) :=
      EvE.field (EvE.var hl8_s1) (ptrAddN_ok hbr1_s1 (by simp [jbrBlockVO] <;> omega))
    have hLoad : EvE Gen.prog s1 (.load (.int ⟨8, false⟩) (.field (.var 8) 40))
        (.int ⟨8, false⟩ 240) :=
      EvE.load hF40 (jpeg_load_u8_at s1.mem brPtr 40 240 _
        hbr1_s1 (by simp [jbrBlockVO] <;> omega)
        (jbrBlockVO_slice_sym d.inv.bd d.inv.off d.inv.esize br1.bytePos br1.bitbuf br1.bitcount
          d.inv.saw val0 240 d.inv.tail) (by omega))
    let s2 : State := { s1 with locals := s1.locals.upd 28 (.int ⟨8, false⟩ 240) }
    have hSet28 : ExS Gen.prog s1 acSetSymStmt .normal s2 := ExS.set hLoad
    have hl28_2 : s2.locals 28 = some (.int ⟨8, false⟩ 240) := by simp [s2]
    have hcast240 : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ 240) =
        .ok (.int ⟨32, false⟩ 240) := evalCast_u8_u32_of_lt256 240 (by omega)
    have hcondEOB : EvE Gen.prog s2
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
          (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by
      refine EvE.bin (EvE.cast (EvE.var hl28_2) hcast240) (EvE.const _) ?_
      rw [bin_u32_eq]
      norm_num
    have hGateEOB : ExS Gen.prog s2 acGateEOBStmt .normal s2 :=
      ExS.ite hcondEOB (truthy_boolVal false) (by simpa using ExS.skip)
    have hcondZRL : EvE Gen.prog s2
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
          (.const (.int ⟨32, false⟩ 240))) (boolVal true) := by
      refine EvE.bin (EvE.cast (EvE.var hl28_2) hcast240) (EvE.const _) ?_
      rw [bin_u32_eq]
      norm_num
    have hl26_s2 : s2.locals 26 = some (.int ⟨32, false⟩ k) := by
      simpa [s2, s1] using d.inv.hl26
    have hcastK : evalCast ⟨32, false⟩ (.int ⟨32, false⟩ k) =
        .ok (.int ⟨32, false⟩ k) := u32_u32_cast k (by omega)
    have hcast16 : evalCast ⟨32, false⟩ (.int ⟨32, false⟩ 16) =
        .ok (.int ⟨32, false⟩ 16) := u32_u32_cast 16 (by norm_num)
    have haddK : evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ k)
        (.int ⟨32, false⟩ 16) = .ok (.int ⟨32, false⟩ (k + 16)) := by
      have hmod : (k + 16) % 4294967296 = k + 16 :=
        Nat.mod_eq_of_lt (by omega : k + 16 < 4294967296)
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, hmod]
    have hKev : EvE Gen.prog s2
        (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.var 26))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 16)))))
        (.int ⟨32, false⟩ (k + 16)) := by
      refine EvE.cast (EvE.bin
        (EvE.cast (EvE.var hl26_s2) hcastK)
        (EvE.cast (EvE.const _) hcast16) haddK) ?_
      exact u32_u32_cast (k + 16) (by omega)
    let s3 : State := { s2 with locals := s2.locals.upd 26 (.int ⟨32, false⟩ (k + 16)) }
    have hSetK : ExS Gen.prog s2 acSetK16Stmt .normal s3 := ExS.set hKev
    have hCont : ExS Gen.prog s3 .cont .cont s3 := ac_exS_cont Gen.prog s3
    have hZRL : ExS Gen.prog s2 acGateZRLStmt .cont s3 :=
      ExS.ite hcondZRL (truthy_boolVal true) (ExS.seq hSetK hCont)
    have hEnt : ExS Gen.prog s niJpegDecodeAcEntropy .cont s3 := by
      dsimp [niJpegDecodeAcEntropy, acIterStmts, niJpegDecodePrologueAux]
      refine ExS.seq hCall ?_
      refine ExS.seq hGate15 ?_
      refine ExS.seq hSet28 ?_
      refine ExS.seq hGateEOB ?_
      exact ac_exS_seq_cont hZRL
    refine ⟨s3, ?_, ac_branch_zrl s s3 k d.inv.hl26 hklt hEnt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    have hresInv := jpegHuffDecode_result_inv ent d.inv.esize st acTbl
      d.inv.bp d.inv.bb d.inv.bc 240 br1 d.hHuff.valsByte d.hbbpow d.hbp d.hbc hspecI
    have hpresBlock : sH.mem blockPtr = s.mem blockPtr :=
      hpres blockPtr (Ne.symm d.brNeBlk)
    have hpresInfo : sH.mem infoPtr = s.mem infoPtr :=
      hpres infoPtr d.infoNeBr
    have hpresBd : sH.mem d.inv.bd = s.mem d.inv.bd :=
      hpres d.inv.bd d.hbdne
    let inv' : AcInvC blockPtr infoPtr brPtr base (k + 16) c s3 :=
      { hl2 := by simpa [s3, s2, s1] using d.inv.hl2
        hl5 := by simpa [s3, s2, s1] using d.inv.hl5
        hl8 := by simpa [s3, s2, s1] using d.inv.hl8
        hl21 := by simpa [s3, s2, s1] using d.inv.hl21
        hl26 := by simp [s3]
        qtbl := d.inv.qtbl
        hqtblLt := d.inv.hqtblLt
        hl33 := by simpa [s3, s2, s1] using d.inv.hl33
        hl37 := by simpa [s3, s2, s1] using d.inv.hl37
        hro := by simpa [s3, s2, s1] using d.inv.hro
        blk := d.inv.blk
        hblk := by
          change sH.mem blockPtr = some d.inv.blk
          rw [hpresBlock]
          exact d.inv.hblk
        off := d.inv.off
        bd := d.inv.bd
        esize := d.inv.esize
        bp := br1.bytePos
        bb := br1.bitbuf
        bc := br1.bitcount
        saw := d.inv.saw
        val := val0
        sym := 240
        tail := d.inv.tail
        hbr := by simpa [s3, s2, s1] using hbr1_s1
        infoBlk := d.inv.infoBlk
        hinfo := by
          change sH.mem infoPtr = some d.inv.infoBlk
          rw [hpresInfo]
          exact d.inv.hinfo }
    exact {
      inv := inv'
      hblocks := by simpa [inv'] using d.hblocks
      hbaseLen := d.hbaseLen
      hbase64 := d.hbase64
      hbr := by simp [inv']
      hqtbl := d.hqtbl
      infoLen := d.infoLen
      acSel := d.acSel
      hacSelByte := d.hacSelByte
      hacSelLt := d.hacSelLt
      hacTblEq := d.hacTblEq
      hacTblLe := d.hacTblLe
      hHuff := by
        simpa [s3, s2, s1] using huffInfoHyp_preserve d.hHuff sH.mem brPtr d.infoNeBr hpres
      infoNeBr := d.infoNeBr
      infoNeBlk := d.infoNeBlk
      brNeBlk := d.brNeBlk
      hesEq := d.hesEq
      hbd := d.hbd
      hbdne := d.hbdne
      bdNeBlk := d.bdNeBlk
      hoff32 := d.hoff32
      data := d.data
      hmdata := by
        change sH.mem inv'.bd = some d.data
        rw [hpresBd]
        exact d.hmdata
      hdrop := d.hdrop
      hfullLe := d.hfullLe
      hsizeLe := d.hsizeLe
      hsize64 := d.hsize64
      hsaw := d.hsaw
      hbp := hresInv.2.2.1
      hbc := hresInv.2.2.2
      hbbpow := hresInv.2.1
      hval := by simpa [inv'] using (show val0 < 4294967296 by omega)
      hsym := by simp [inv']
      hquantByte := d.hquantByte
      hquantLt := d.hquantLt
      decPtr := d.decPtr
      tmpPtr := d.tmpPtr
      hmDec := by
        change sH.mem d.decPtr = some dj.dec
        rw [hpres d.decPtr d.decNeBr]
        exact d.hmDec
      hmTmp := by
        rcases d.hmTmp with ⟨tmpBlk, htmp, hlen⟩
        refine ⟨tmpBlk, ?_, hlen⟩
        change sH.mem d.tmpPtr = some tmpBlk
        rw [hpres d.tmpPtr d.tmpNeBr]
        exact htmp
      decNeBr := d.decNeBr
      decNeBlk := d.decNeBlk
      tmpNeBr := d.tmpNeBr
      tmpNeBlk := d.tmpNeBlk
      hl6 := by simpa [s3, s2, s1] using d.hl6
      hl7 := by simpa [s3, s2, s1] using d.hl7
      hl22 := by simpa [s3, s2, s1] using d.hl22
      hl23 := by simpa [s3, s2, s1] using d.hl23
      hl24 := by simpa [s3, s2, s1] using d.hl24
      hdeclen := d.hdeclen }
    · intro j hj hj4
      have hloc : s3.locals j = s.locals j := by
        simp [s3, s2, s1, Locals.upd, show j ≠ 26 by omega, show j ≠ 28 by omega,
          show j ≠ 31 by omega]
      rw [hloc]
    · simp [s3, s2, s1, Locals.upd, show 27 ≠ 26 by omega, show 27 ≠ 28 by omega,
        show 27 ≠ 31 by omega]
    · rfl
    · rfl
    · rfl
    · intro a haBlk haBr
      change sH.mem a = s.mem a
      exact hpres a haBr


/-! ## Prefix decomposition and inspection through `k1` -/

def acPrefixList : List Stmt :=
  [acHuffCallStmt, acGate15Stmt, acSetSymStmt, acGateEOBStmt, acGateZRLStmt,
    acSetRunStmt, acSetSzStmt, acSetKStmt]

def acPrefixStmt : Stmt := niJpegDecodePrologueAux acPrefixList

def acSuffixList : List Stmt :=
  [acGate16Stmt, acGetBitsStmt, acGate17Stmt, acSetValStmt, acSetExtStmt]

def acSuffixStmt : Stmt := niJpegDecodePrologueAux acSuffixList

theorem acIterStmts_prefix_suffix :
    acIterStmts = acPrefixList ++ acSuffixList := rfl

theorem niJpegDecodeAcEntropy_eq_seq :
    niJpegDecodeAcEntropy = seqListR (acPrefixList ++ [acSuffixStmt]) := by
  simp [niJpegDecodeAcEntropy, acIterStmts_prefix_suffix, acPrefixList, acSuffixList,
    acSuffixStmt, niJpegDecodePrologueAux, seqListR]

theorem ac_entropy_combine {s s1 s2 : State} {o : Outcome}
    (hP : ExS Gen.prog s acPrefixStmt .normal s1)
    (hS : ExS Gen.prog s1 acSuffixStmt o s2) :
    ExS Gen.prog s niJpegDecodeAcEntropy o s2 := by
  have hseq : ExS Gen.prog s (.seq acPrefixStmt acSuffixStmt) o s2 := ExS.seq hP hS
  rw [niJpegDecodeAcEntropy_eq_seq]
  exact (exs_seq_prologueAux_append (p := Gen.prog) acPrefixList s acSuffixStmt o s2).1 (by
    simpa [acPrefixStmt] using hseq)

theorem jpegZigzagAt_lt64 (k : Nat) : jpegZigzagAt k < 64 := by
  have hfinite : ∀ i ∈ List.range 64, jpegZigzag.getD i 0 < 64 := by decide
  unfold jpegZigzagAt
  by_cases hk : k < 64
  · exact hfinite k (by simp [hk])
  · have hlen : jpegZigzag.length = 64 := rfl
    have hle : jpegZigzag.length ≤ k := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
    norm_num

theorem evalBin_shr_i32_u32_4 (n : Nat) :
    evalBin .shr (some ⟨32, true⟩) (.int ⟨32, true⟩ n) (.int ⟨32, false⟩ 4) =
      .ok (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩
        (jpegAshr (IntTy.toInt ⟨32, true⟩ n) 4))) := by
  have hk' : IntTy.toInt ⟨32, false⟩ 4 = 4 := by norm_num [IntTy.toInt, IntTy.u32]
  have hk2 : (IntTy.toInt ⟨32, false⟩ 4).toNat = 4 := by rw [hk']; norm_num
  have hk32 : ((4 : Nat) : Int) < 32 := by norm_num
  have hk0 : (0 : Int) ≤ 4 := by norm_num
  have hw : ((⟨32, true⟩ : IntTy).width : Int) = 32 := rfl
  have hg : (decide ((0 : Int) ≤ 4) && decide ((4 : Int) < 32)) = true := by
    norm_num
  simp only [evalBin, evalBinInt, binInt, intOf, isPtr, C.guard, hk', hk2, hw, hg,
    ↓reduceIte, ite_true, ite_false, Int.toNat_natCast, Bool.and_false, Bool.false_eq_true,
    reduceCtorEq, Res.bind_ok, Res.bind_eq, pure, Res.ok, Res.bind]
  simp [jpegAshr]

theorem evalCast_i32_u8_of_lt256 (n : Nat) (hn : n < 256) :
    evalCast ⟨8, false⟩ (.int ⟨32, true⟩ n) = .ok (.int ⟨8, false⟩ n) := by
  have hto : IntTy.toInt ⟨32, true⟩ n = (n : Int) := toInt_i32_small (by omega)
  have hmod : (n : Int) % (256 : Int) = (n : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  simp [evalCast, IntTy.modulus, IntTy.wrap, hto, hmod]

theorem evalCast_u32_u8_of_lt256 (n : Nat) (hn : n < 256) :
    evalCast ⟨8, false⟩ (.int ⟨32, false⟩ n) = .ok (.int ⟨8, false⟩ n) := by
  have hmod : (n : Nat) % 256 = n := Nat.mod_eq_of_lt hn
  simp [evalCast, IntTy.modulus, hmod]

theorem evalBin_shr_i32_u32_4_sym (n : Nat) (hn : n < 256) :
    evalBin .shr (some ⟨32, true⟩) (.int ⟨32, true⟩ n) (.int ⟨32, false⟩ 4) =
      .ok (.int ⟨32, true⟩ (n / 16)) := by
  rw [evalBin_shr_i32_u32_4]
  have hto : IntTy.toInt ⟨32, true⟩ n = (n : Int) := toInt_i32_small (by omega)
  rw [hto]
  have hdiv : jpegAshr (n : Int) 4 = ((n / 16 : Nat) : Int) := by
    unfold jpegAshr
    norm_num
  rw [hdiv]
  have hwrap : IntTy.wrap ⟨32, true⟩ ((n / 16 : Nat) : Int) = n / 16 := by
    simpa [IntTy.i32] using (wrap_i32_ofNat (n := n / 16) (by omega))
  rw [hwrap]

theorem ac_prefix_exs
    {st : JpegSt} {ent : List UInt8} {esize qtbl base acTbl : Nat}
    {infoPtr blockPtr brPtr k : Nat} {s : State} {dj : DJ}
    (d : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr k s dj)
    (sym : Nat) (br1 : JBr)
    (hspec : jpegHuffDecode ent esize st acTbl
      ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = some (sym, br1))
    (hsym0 : sym ≠ 0) (hsym240 : sym ≠ 240) (hklt : k < 64) :
    ∃ sH : State, ∃ s5 : State, ∃ val0 : Nat,
      val0 < 2 ∧
      ExS Gen.prog s acPrefixStmt .normal s5 ∧
      s5.locals 26 = some (.int ⟨32, false⟩ (k + sym / 16)) ∧
      s5.locals 28 = some (.int ⟨8, false⟩ sym) ∧
      s5.locals 38 = some (.int ⟨8, false⟩ (sym / 16)) ∧
      s5.locals 39 = some (.int ⟨8, false⟩ (sym % 16)) ∧
      s5.locals 8 = some (.ptr brPtr 0) ∧
      s5.locals 2 = some (.ptr infoPtr 0) ∧
      s5.locals 5 = some (.ptr blockPtr 0) ∧
      s5.locals 21 = some (.int ⟨8, false⟩ c) ∧
      s5.locals 31 = some (.int ⟨32, true⟩ 1) ∧
      s5.locals 33 = some (.int ⟨8, false⟩ d.inv.qtbl) ∧
      s5.locals 37 = some (.int ⟨64, false⟩ base) ∧
      s5.ro = false ∧
      s5.mem brPtr = some (jbrBlockVO d.inv.bd d.inv.off d.inv.esize
        br1.bytePos br1.bitbuf br1.bitcount d.inv.saw val0 sym d.inv.tail) ∧
      (∀ j, j ≠ brPtr → s5.mem j = s.mem j) ∧
      s5.locals 6 = s.locals 6 ∧
      s5.locals 7 = s.locals 7 ∧
      s5.locals 22 = s.locals 22 ∧
      s5.locals 23 = s.locals 23 ∧
      s5.locals 24 = s.locals 24 ∧
      (∀ j, j < 19 → j ≠ 4 → s5.locals j = s.locals j) ∧
      s5.locals 27 = s.locals 27 := by
  have hspecI : jpegHuffDecode ent d.inv.esize st acTbl
      ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = some (sym, br1) := by
    have hfun : jpegHuffDecode ent d.inv.esize st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ =
        jpegHuffDecode ent esize st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ :=
      congrArg (fun e => jpegHuffDecode ent e st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩) d.hesEq
    exact hfun.trans hspec
  obtain ⟨sH, o, hbody, hres⟩ := ac_huff_body_exs d
  rcases hres with hf | hs
  · rcases hf with ⟨ho, hnone, hpres⟩
    have hbad : none = some (sym, br1) := hnone.symm.trans hspecI
    cases hbad
  · rcases hs with ⟨ho, val0, hv0, r, hsome, hmem, hpres⟩
    have hr : r = (sym, br1) := by
      have heq : some r = some (sym, br1) := hsome.symm.trans hspecI
      injection heq
    subst hr
    have hmem' : sH.mem brPtr = some (jbrBlockVO d.inv.bd d.inv.off d.inv.esize
        br1.bytePos br1.bitbuf br1.bitcount d.inv.saw val0 sym d.inv.tail) := by
      simpa using hmem
    rw [ho] at hbody
    have hresInv := jpegHuffDecode_result_inv ent d.inv.esize st acTbl
      d.inv.bp d.inv.bb d.inv.bc sym br1 d.hHuff.valsByte d.hbbpow d.hbp d.hbc hspecI
    have hsymLt : sym < 256 := hresInv.1
    let s1 : State :=
      { s with mem := sH.mem, locals := s.locals.upd 31 (.int ⟨32, true⟩ 1) }
    have hacTblLt : acTbl < 2147483648 := by
      have hs := d.hacSelLt
      rw [d.hacTblEq]; omega
    have hCall : ExS Gen.prog s acHuffCallStmt .normal s1 :=
      ac_huff_call_exs s sH brPtr infoPtr c d.acSel acTbl 1 d.inv.infoBlk
        d.inv.hl2 d.inv.hl8 d.inv.hl21 d.inv.hinfo d.infoLen d.hacSelByte d.hacSelLt
        d.hacTblEq hacTblLt hbody
    have hl31_1 : s1.locals 31 = some (.int ⟨32, true⟩ 1) := by simp [s1]
    have hcond15 : EvE Gen.prog s1
        (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
        (boolVal false) := by
      refine EvE.bin (EvE.var hl31_1) (EvE.const _) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]
    have hGate15 : ExS Gen.prog s1 acGate15Stmt .normal s1 :=
      ExS.ite hcond15 (truthy_boolVal false) (by simpa using ExS.skip)
    have hbr1_s1 : s1.mem brPtr = some (jbrBlockVO d.inv.bd d.inv.off d.inv.esize
        br1.bytePos br1.bitbuf br1.bitcount d.inv.saw val0 sym d.inv.tail) := by
      simpa [s1] using hmem'
    have hl8_s1 : s1.locals 8 = some (.ptr brPtr 0) := by simpa [s1] using d.inv.hl8
    have hF40 : EvE Gen.prog s1 (.field (.var 8) 40) (.ptr brPtr 40) :=
      EvE.field (EvE.var hl8_s1) (ptrAddN_ok hbr1_s1 (by simp [jbrBlockVO] <;> omega))
    have hLoad : EvE Gen.prog s1 (.load (.int ⟨8, false⟩) (.field (.var 8) 40))
        (.int ⟨8, false⟩ sym) :=
      EvE.load hF40 (jpeg_load_u8_at s1.mem brPtr 40 sym _
        hbr1_s1 (by simp [jbrBlockVO] <;> omega)
        (jbrBlockVO_slice_sym d.inv.bd d.inv.off d.inv.esize br1.bytePos br1.bitbuf br1.bitcount
          d.inv.saw val0 sym d.inv.tail) hsymLt)
    let s2 : State := { s1 with locals := s1.locals.upd 28 (.int ⟨8, false⟩ sym) }
    have hSet28 : ExS Gen.prog s1 acSetSymStmt .normal s2 := ExS.set hLoad
    have hl28_2 : s2.locals 28 = some (.int ⟨8, false⟩ sym) := by simp [s2]
    have hcastSym : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sym) =
        .ok (.int ⟨32, false⟩ sym) := evalCast_u8_u32_of_lt256 sym hsymLt
    have hcondEOB : EvE Gen.prog s2
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
          (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by
      refine EvE.bin (EvE.cast (EvE.var hl28_2) hcastSym) (EvE.const _) ?_
      rw [bin_u32_eq]
      simp [hsym0]
    have hGateEOB : ExS Gen.prog s2 acGateEOBStmt .normal s2 :=
      ExS.ite hcondEOB (truthy_boolVal false) (by simpa using ExS.skip)
    have hcondZRL : EvE Gen.prog s2
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
          (.const (.int ⟨32, false⟩ 240))) (boolVal false) := by
      refine EvE.bin (EvE.cast (EvE.var hl28_2) hcastSym) (EvE.const _) ?_
      rw [bin_u32_eq]
      simp [hsym240]
    have hGateZRL : ExS Gen.prog s2 acGateZRLStmt .normal s2 :=
      ExS.ite hcondZRL (truthy_boolVal false) (by simpa using ExS.skip)
    have hcastSymI : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ sym) =
        .ok (.int ⟨32, true⟩ sym) := evalCast_u8_i32_of_lt256 sym hsymLt
    have hShr : evalBin .shr (some ⟨32, true⟩) (.int ⟨32, true⟩ sym)
        (.int ⟨32, false⟩ 4) = .ok (.int ⟨32, true⟩ (sym / 16)) :=
      evalBin_shr_i32_u32_4_sym sym hsymLt
    have hRunEv : EvE Gen.prog s2 acRunExpr (.int ⟨8, false⟩ (sym / 16)) :=
      EvE.cast (EvE.bin (EvE.cast (EvE.var hl28_2) hcastSymI) (EvE.const _) hShr)
        (evalCast_i32_u8_of_lt256 (sym / 16) (by omega))
    let s3 : State := { s2 with locals := s2.locals.upd 38 (.int ⟨8, false⟩ (sym / 16)) }
    have hSetRun : ExS Gen.prog s2 acSetRunStmt .normal s3 := ExS.set hRunEv
    have hl28_3 : s3.locals 28 = some (.int ⟨8, false⟩ sym) := by simpa [s3, s2] using hl28_2
    have hszLt : sym % 16 < 256 := by omega
    have hBand : evalBin .band (some ⟨32, false⟩) (.int ⟨32, false⟩ sym)
        (.int ⟨32, false⟩ 15) = .ok (.int ⟨32, false⟩ (sym % 16)) := by
      rw [bin_u32_band]
      rw [nat_and15_eq_mod]
    have hSzEv : EvE Gen.prog s3 acSzExpr (.int ⟨8, false⟩ (sym % 16)) :=
      EvE.cast (EvE.bin (EvE.cast (EvE.var hl28_3) hcastSym) (EvE.const _) hBand)
        (evalCast_u32_u8_of_lt256 (sym % 16) hszLt)
    let s4 : State := { s3 with locals := s3.locals.upd 39 (.int ⟨8, false⟩ (sym % 16)) }
    have hSetSz : ExS Gen.prog s3 acSetSzStmt .normal s4 := ExS.set hSzEv
    have hl26_4 : s4.locals 26 = some (.int ⟨32, false⟩ k) := by
      simpa [s4, s3, s2, s1] using d.inv.hl26
    have hl38_4 : s4.locals 38 = some (.int ⟨8, false⟩ (sym / 16)) := by simp [s4, s3]
    have hrunLt : sym / 16 < 16 := by omega
    have hcastK : evalCast ⟨32, false⟩ (.int ⟨32, false⟩ k) =
        .ok (.int ⟨32, false⟩ k) := u32_u32_cast k (by omega)
    have hcastRun : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ (sym / 16)) =
        .ok (.int ⟨32, false⟩ (sym / 16)) := evalCast_u8_u32_of_lt256 _ (by omega)
    have hcastRun2 : evalCast ⟨32, false⟩ (.int ⟨32, false⟩ (sym / 16)) =
        .ok (.int ⟨32, false⟩ (sym / 16)) := u32_u32_cast _ (by omega)
    have haddRun : evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ k)
        (.int ⟨32, false⟩ (sym / 16)) = .ok (.int ⟨32, false⟩ (k + sym / 16)) := by
      have hmod : (k + sym / 16) % 4294967296 = k + sym / 16 :=
        Nat.mod_eq_of_lt (by omega : k + sym / 16 < 4294967296)
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, hmod]
    have hKev : EvE Gen.prog s4
        (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.var 26))
          (.cast ⟨32, false⟩ (.cast ⟨32, false⟩ (.var 38)))))
        (.int ⟨32, false⟩ (k + sym / 16)) := by
      refine EvE.cast (EvE.bin
        (EvE.cast (EvE.var hl26_4) hcastK)
        (EvE.cast (EvE.cast (EvE.var hl38_4) hcastRun) hcastRun2) haddRun) ?_
      exact u32_u32_cast (k + sym / 16) (by omega)
    let s5 : State := { s4 with locals := s4.locals.upd 26 (.int ⟨32, false⟩ (k + sym / 16)) }
    have hSetK : ExS Gen.prog s4 acSetKStmt .normal s5 := ExS.set hKev
    have hPre : ExS Gen.prog s acPrefixStmt .normal s5 := by
      dsimp [acPrefixStmt, acPrefixList, niJpegDecodePrologueAux]
      refine ExS.seq hCall ?_
      refine ExS.seq hGate15 ?_
      refine ExS.seq hSet28 ?_
      refine ExS.seq hGateEOB ?_
      refine ExS.seq hGateZRL ?_
      refine ExS.seq hSetRun ?_
      refine ExS.seq hSetSz ?_
      exact hSetK
    refine ⟨sH, s5, val0, hv0, hPre, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s5]
    · simp [s5, s4, s3, s2]
    · simp [s5, s4, s3]
    · simp [s5, s4]
    · simpa [s5, s4, s3, s2, s1] using d.inv.hl8
    · simpa [s5, s4, s3, s2, s1] using d.inv.hl2
    · simpa [s5, s4, s3, s2, s1] using d.inv.hl5
    · simpa [s5, s4, s3, s2, s1] using d.inv.hl21
    · simp [s5, s4, s3, s2, s1]
    · simpa [s5, s4, s3, s2, s1] using d.inv.hl33
    · simpa [s5, s4, s3, s2, s1] using d.inv.hl37
    · simpa [s5, s4, s3, s2, s1] using d.inv.hro
    · simpa [s5, s4, s3, s2, s1] using hbr1_s1
    · intro j hj
      have := hpres j hj
      simpa [s5, s4, s3, s2, s1] using this
    · simp [s5, s4, s3, s2, s1]
    · simp [s5, s4, s3, s2, s1]
    · simp [s5, s4, s3, s2, s1]
    · simp [s5, s4, s3, s2, s1]
    · simp [s5, s4, s3, s2, s1]
    · intro j hj hj4
      simp [s5, s4, s3, s2, s1, Locals.upd, show j ≠ 31 by omega,
        show j ≠ 28 by omega, show j ≠ 38 by omega, show j ≠ 39 by omega,
        show j ≠ 26 by omega]
    · simp [s5, s4, s3, s2, s1, Locals.upd, show 27 ≠ 31 by omega,
        show 27 ≠ 28 by omega, show 27 ≠ 38 by omega, show 27 ≠ 39 by omega,
        show 27 ≠ 26 by omega]


/-! ## Gate evaluation and the invalid/get-bits failure branches -/

theorem ac_gate16_cond_eval (s : State) (k1 sz : Nat)
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k1))
    (hl39 : s.locals 39 = some (.int ⟨8, false⟩ sz))
    (hszLt : sz < 256) :
    EvE Gen.prog s acGate16Cond
      (boolVal (decide (k1 ≥ 64 ∨ sz = 0 ∨ sz > 10))) := by
  have hSzCast : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 39)) (.int ⟨32, false⟩ sz) :=
    EvE.cast (EvE.var hl39) (evalCast_u8_u32_of_lt256 sz hszLt)
  have hGe0 : EvE Gen.prog s
      (.bin .ge (some ⟨32, false⟩) (.var 26) (.const (.int ⟨32, false⟩ 64)))
      (boolVal (decide (k1 ≥ 64))) := by
    refine EvE.bin (EvE.var hl26) (EvE.const _) ?_
    exact bin_u32_ge_ac k1 64
  have hEq0 : EvE Gen.prog s
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39))
        (.const (.int ⟨32, false⟩ 0))) (boolVal (decide (sz = 0))) := by
    refine EvE.bin hSzCast (EvE.const _) ?_
    rw [bin_u32_eq]
  have hGt0 : EvE Gen.prog s
      (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39))
        (.const (.int ⟨32, false⟩ 10))) (boolVal (decide (sz > 10))) := by
    refine EvE.bin hSzCast (EvE.const _) ?_
    rw [bin_u32_gt]
  by_cases hP : k1 ≥ 64
  · have hGeT : EvE Gen.prog s
        (.bin .ge (some ⟨32, false⟩) (.var 26) (.const (.int ⟨32, false⟩ 64)))
        (boolVal true) := by simpa [hP] using hGe0
    have houter : EvE Gen.prog s acGate16Cond (boolVal true) := by
      unfold acGate16Cond
      exact EvE.lor_true (EvE.lor_true hGeT (truthy_boolVal true)) (truthy_boolVal true)
    simpa [hP] using houter
  · have hGeF : EvE Gen.prog s
        (.bin .ge (some ⟨32, false⟩) (.var 26) (.const (.int ⟨32, false⟩ 64)))
        (boolVal false) := by simpa [hP] using hGe0
    by_cases hQ : sz = 0
    · have hEqT : EvE Gen.prog s
          (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39))
            (.const (.int ⟨32, false⟩ 0))) (boolVal true) := by simpa [hQ] using hEq0
      have houter : EvE Gen.prog s acGate16Cond (boolVal true) := by
        unfold acGate16Cond
        exact EvE.lor_true
          (EvE.lor_false hGeF (truthy_boolVal false) hEqT (truthy_boolVal true))
          (truthy_boolVal true)
      simpa [hP, hQ] using houter
    · have hEqF : EvE Gen.prog s
          (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39))
            (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by simpa [hQ] using hEq0
      by_cases hR : sz > 10
      · have hGtT : EvE Gen.prog s
            (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39))
              (.const (.int ⟨32, false⟩ 10))) (boolVal true) := by simpa [hR] using hGt0
        have houter : EvE Gen.prog s acGate16Cond (boolVal true) := by
          unfold acGate16Cond
          exact EvE.lor_false
            (EvE.lor_false hGeF (truthy_boolVal false) hEqF (truthy_boolVal false))
            (truthy_boolVal false) hGtT (truthy_boolVal true)
        simpa [hP, hQ, hR] using houter
      · have hGtF : EvE Gen.prog s
            (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39))
              (.const (.int ⟨32, false⟩ 10))) (boolVal false) := by simpa [hR] using hGt0
        have houter : EvE Gen.prog s acGate16Cond (boolVal false) := by
          unfold acGate16Cond
          exact EvE.lor_false
            (EvE.lor_false hGeF (truthy_boolVal false) hEqF (truthy_boolVal false))
            (truthy_boolVal false) hGtF (truthy_boolVal false)
        simpa [hP, hQ, hR] using houter

theorem ac_invalid_loop_step
    {st : JpegSt} {ent : List UInt8} {esize qtbl base acTbl : Nat}
    {infoPtr blockPtr brPtr k : Nat} {s : State} {dj : DJ}
    (d : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr k s dj)
    (sym : Nat) (br1 : JBr)
    (hspec : jpegHuffDecode ent esize st acTbl
      ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = some (sym, br1))
    (hsym0 : sym ≠ 0) (hsym240 : sym ≠ 240) (hklt : k < 64)
    (hbad : k + sym / 16 ≥ 64 ∨ sym % 16 = 0 ∨ sym % 16 > 10) :
    ∃ s', ExS Gen.prog s acLoopBody
      (.ret (some (.int ⟨32, true⟩ 16))) s' := by
  obtain ⟨sH, s5, val0, hv0, hPre, hl26, hl28, hl38, hl39, hl8, hl2, hl5,
    hl21, hl31, hl33, hl37, hro, hbr, hpres, _, _, _, _, _, _, _⟩ :=
    ac_prefix_exs d sym br1 hspec hsym0 hsym240 hklt
  have hszLt : sym % 16 < 256 := by omega
  have hcond := ac_gate16_cond_eval s5 (k + sym / 16) (sym % 16) hl26 hl39 hszLt
  have hcondT : EvE Gen.prog s5 acGate16Cond (boolVal true) := by
    simpa [hbad] using hcond
  have hGate16 : ExS Gen.prog s5 acGate16Stmt
      (.ret (some (.int ⟨32, true⟩ 16))) s5 := by
    have hret : ExS Gen.prog s5
        (.ret (some (.const (.int ⟨32, true⟩ 16))))
        (.ret (some (.int ⟨32, true⟩ 16))) s5 := ExS.ret (EvE.const _)
    exact ExS.ite hcondT (truthy_boolVal true) (by simpa using hret)
  have hSuf : ExS Gen.prog s5 acSuffixStmt
      (.ret (some (.int ⟨32, true⟩ 16))) s5 := by
    dsimp [acSuffixStmt, acSuffixList, niJpegDecodePrologueAux]
    exact ExS.seq_ret hGate16
  have hEnt := ac_entropy_combine hPre hSuf
  exact ⟨s5, ac_branch_invalid s s5 k d.inv.hl26 hklt hEnt⟩

theorem ac_getbits_fail_loop_step
    {st : JpegSt} {ent : List UInt8} {esize qtbl base acTbl : Nat}
    {infoPtr blockPtr brPtr k : Nat} {s : State} {dj : DJ}
    (d : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr k s dj)
    (sym : Nat) (br1 : JBr)
    (hspec : jpegHuffDecode ent esize st acTbl
      ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = some (sym, br1))
    (hsym0 : sym ≠ 0) (hsym240 : sym ≠ 240) (hklt : k < 64)
    (hvalid : ¬ (k + sym / 16 ≥ 64 ∨ sym % 16 = 0 ∨ sym % 16 > 10))
    (hgb : jpegGetBits ent esize (sym % 16)
      ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩ = none) :
    ∃ s', ExS Gen.prog s acLoopBody
      (.ret (some (.int ⟨32, true⟩ 17))) s' := by
  obtain ⟨sH, s5, val0, hv0, hPre, hl26, hl28, hl38, hl39, hl8, hl2, hl5,
    hl21, hl31, hl33, hl37, hro, hbr, hpres, _, _, _, _, _, _, _⟩ :=
    ac_prefix_exs d sym br1 hspec hsym0 hsym240 hklt
  have hszLt : sym % 16 < 256 := by omega
  have hcond := ac_gate16_cond_eval s5 (k + sym / 16) (sym % 16) hl26 hl39 hszLt
  have hcondF : EvE Gen.prog s5 acGate16Cond (boolVal false) := by
    simpa [hvalid] using hcond
  have hGate16 : ExS Gen.prog s5 acGate16Stmt .normal s5 :=
    ExS.ite hcondF (truthy_boolVal false) (by simpa using ExS.skip)
  have hspecI : jpegHuffDecode ent d.inv.esize st acTbl
      ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = some (sym, br1) := by
    have hfun : jpegHuffDecode ent d.inv.esize st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ =
        jpegHuffDecode ent esize st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ :=
      congrArg (fun e => jpegHuffDecode ent e st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩) d.hesEq
    exact hfun.trans hspec
  have hresInv := jpegHuffDecode_result_inv ent d.inv.esize st acTbl
    d.inv.bp d.inv.bb d.inv.bc sym br1 d.hHuff.valsByte d.hbbpow d.hbp d.hbc hspecI
  have hgbI : jpegGetBits ent d.inv.esize (sym % 16)
      ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩ = none := by
    have hfun : jpegGetBits ent d.inv.esize (sym % 16)
        ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩ =
        jpegGetBits ent esize (sym % 16)
        ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩ :=
      congrArg (fun e => jpegGetBits ent e (sym % 16)
        ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩) d.hesEq
    exact hfun.trans hgb
  have hszpos : 0 < sym % 16 := by omega
  have hszle : sym % 16 ≤ 10 := by omega
  have hbb32 : br1.bitbuf < 4294967296 := by
    have h := hresInv.2.1
    have hbc := hresInv.2.2.2
    have hp : 2 ^ br1.bitcount ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hbc
    norm_num at hp
    omega
  have hbc32 : br1.bitcount < 4294967296 := by
    have hbc := hresInv.2.2.2
    omega
  have hnw := hnw_of_bb_lt br1.bitbuf br1.bitcount (sym % 16)
    hresInv.2.1 hresInv.2.2.2 (by omega)
  have hmd : s5.mem d.inv.bd = some d.data := by
    rw [hpres d.inv.bd d.hbdne]
    exact d.hmdata
  obtain ⟨sB, o, hbodyEx, hgbRes⟩ :=
    ni_jpeg_br_get_bits_exs_off s5.mem brPtr d.inv.bd d.inv.off d.data d.inv.tail d.inv.esize
      d.hfullLe d.hsize64 br1.bytePos br1.bitbuf br1.bitcount (sym % 16)
      val0 sym hresInv.2.2.1 hbb32 hbc32 d.hsaw
      (by omega) hresInv.1 hbr d.hbd d.hoff32 d.hbdne hmd
      (by omega) hnw (by omega) hresInv.2.2.2 s5.ro hro
  rcases hgbRes with hinv | hnone | hsome
  · rcases hinv with ⟨_, hbad, _⟩
    omega
  · rcases hnone with ⟨ho, hspecNone, bp', bb', bc', sw', hmemB, hpresB⟩
    have hnoneI : jpegGetBits ent d.inv.esize (sym % 16)
        ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩ = none := by
      simpa [d.hdrop] using hspecNone
    -- compat with the esize-normalised hypothesis is automatic
    rw [ho] at hbodyEx
    let s6 : State :=
      { s5 with mem := sB.mem, locals := s5.locals.upd 31 (.int ⟨32, true⟩ 0) }
    have hCall : ExS Gen.prog s5 acGetBitsStmt .normal s6 :=
      ac_getbits_call_exs s5 sB brPtr (sym % 16) 0 hl8 hl39 hszLt hbodyEx
    have hl31_6 : s6.locals 31 = some (.int ⟨32, true⟩ 0) := by simp [s6]
    have hcond17 : EvE Gen.prog s6
        (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
        (boolVal true) := by
      refine EvE.bin (EvE.var hl31_6) (EvE.const _) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]
    have hGate17 : ExS Gen.prog s6 acGate17Stmt
        (.ret (some (.int ⟨32, true⟩ 17))) s6 := by
      have hret : ExS Gen.prog s6
          (.ret (some (.const (.int ⟨32, true⟩ 17))))
          (.ret (some (.int ⟨32, true⟩ 17))) s6 := ExS.ret (EvE.const _)
      exact ExS.ite hcond17 (truthy_boolVal true) (by simpa using hret)
    have hSuf : ExS Gen.prog s5 acSuffixStmt
        (.ret (some (.int ⟨32, true⟩ 17))) s6 := by
      dsimp [acSuffixStmt, acSuffixList, niJpegDecodePrologueAux]
      refine ExS.seq hGate16 ?_
      refine ExS.seq hCall ?_
      refine ExS.seq_ret hGate17
    have hEnt := ac_entropy_combine hPre hSuf
    exact ⟨s6, ac_branch_getbits_fail s s6 k d.inv.hl26 hklt hEnt⟩
  · rcases hsome with ⟨_, r, hspecSome, _⟩
    have hspecSome' : jpegGetBits ent d.inv.esize (sym % 16)
        ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩ = some r := by
      simpa [d.hdrop] using hspecSome
    have hbad : some r = none := hspecSome'.symm.trans hgbI
    cases hbad

/-! ## Loop continuation lifting -/

theorem ac_loop_cont_lift {s s1 sF : State} {o : Outcome}
    (hbody : ExS Gen.prog s acLoopBody .cont s1)
    (hrec : ExS Gen.prog s1 Gen.ni_jpeg_decode_into_loop1 o sF) :
    ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1 o sF := by
  change ExS Gen.prog s (acLoopBody.loop .skip) o sF
  have hrec' : ExS Gen.prog s1 (acLoopBody.loop .skip) o sF := by
    simpa [acLoopBody_eq_gen] using hrec
  exact ExS.loop_next hbody (Or.inr rfl) (by simpa using ExS.skip) hrec'

theorem ac_loop_normal_lift {s s1 sF : State} {o : Outcome}
    (hbody : ExS Gen.prog s acLoopBody .normal s1)
    (hrec : ExS Gen.prog s1 Gen.ni_jpeg_decode_into_loop1 o sF) :
    ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1 o sF := by
  change ExS Gen.prog s (acLoopBody.loop .skip) o sF
  have hrec' : ExS Gen.prog s1 (acLoopBody.loop .skip) o sF := by
    simpa [acLoopBody_eq_gen] using hrec
  exact ExS.loop_next hbody (Or.inl rfl) (by simpa using ExS.skip) hrec'

theorem ac_loop_brk_lift {s sF : State}
    (hbody : ExS Gen.prog s acLoopBody .brk sF) :
    ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1 .normal sF := by
  change ExS Gen.prog s (acLoopBody.loop .skip) .normal sF
  exact ExS.loop_brk hbody

theorem ac_loop_ret_lift {s sF : State} {v : Option Val}
    (hbody : ExS Gen.prog s acLoopBody (.ret v) sF) :
    ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1 (.ret v) sF := by
  change ExS Gen.prog s (acLoopBody.loop .skip) (.ret v) sF
  exact ExS.loop_ret hbody

/-! ## Helpers for the signed normal branch -/

theorem evalCast_i32_i16_of_toInt (a : Nat) (z : Int)
    (hz : IntTy.toInt ⟨32, true⟩ a = z) :
    evalCast ⟨16, true⟩ (.int ⟨32, true⟩ a) =
      .ok (.int ⟨16, true⟩ (IntTy.wrap ⟨16, true⟩ z)) := by
  simp [evalCast, hz]

theorem ac_zigzag_ev_u32 (s : State) (k z : Nat) (hk : k < 64)
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k))
    (hz : z = jpegZigzagAt k) :
    EvE Gen.prog s (.call 42 [.cast ⟨32, true⟩ (.var 26)]) (.int ⟨32, true⟩ z) := by
  obtain ⟨sZ, hZ⟩ := ni_jpeg_zigzag_exs s.mem true k hk
  rw [hz]
  have hcast : evalCast ⟨32, true⟩ (.int ⟨32, false⟩ k) =
      .ok (.int ⟨32, true⟩ k) := by
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : k < 4294967296)]
  exact EvE.call (s' := sZ) (EvArgs.cons (EvE.cast (EvE.var hl26) hcast) EvArgs.nil)
    (show Gen.prog 42 = some Gen.ni_jpeg_zigzag from rfl)
    (show Gen.ni_jpeg_zigzag.params.length = 1 from rfl) hZ

/-- Spec update of one normal AC coefficient. -/
def acStepDJ (dj : DJ) (br : JBr) (base k bval sz : Nat) (q : Int) : DJ :=
  { br := br, pd0 := dj.pd0, pd1 := dj.pd1, pd2 := dj.pd2, blocks := dj.blocks.set (base + jpegZigzagAt k) (jpegWrapI16 (jpegExtend bval sz * q)), dec := dj.dec }

/-! ## Concrete normal (run/size) branch -/

theorem ac_normal_loop_step
    {st : JpegSt} {ent : List UInt8} {esize qtbl base acTbl : Nat}
    {infoPtr blockPtr brPtr k : Nat} {s : State} {dj : DJ}
    (d : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr k s dj)
    (sym bval : Nat) (br1 br2 : JBr)
    (hspec : jpegHuffDecode ent esize st acTbl
      ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = some (sym, br1))
    (hsym0 : sym ≠ 0) (hsym240 : sym ≠ 240) (hklt : k < 64)
    (hvalid : ¬ (k + sym / 16 ≥ 64 ∨ sym % 16 = 0 ∨ sym % 16 > 10))
    (hgb : jpegGetBits ent esize (sym % 16)
      ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩ = some (bval, br2)) :
    ∃ (s' : State) (dF : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr
        (k + sym / 16 + 1) s'
        (acStepDJ dj br2 base (k + sym / 16) bval (sym % 16)
          ((st.quant.getD qtbl []).getD (k + sym / 16) 0 : Int))),
      ExS Gen.prog s acLoopBody .normal s' ∧
      (∀ j, j < 19 → j ≠ 4 → s'.locals j = s.locals j) ∧
      s'.locals 27 = s.locals 27 ∧
      dF.inv.bd = d.inv.bd ∧ dF.inv.off = d.inv.off ∧ dF.inv.tail = d.inv.tail ∧
      (∀ a, a ≠ blockPtr → a ≠ brPtr → s'.mem a = s.mem a) := by
  let run := sym / 16
  let sz := sym % 16
  let k1 := k + run
  let q : Nat := (st.quant.getD qtbl []).getD k1 0
  let prod : Int := jpegExtend bval sz * (q : Int)
  let z : Nat := jpegZigzagAt k1
  let ext : Nat := IntTy.wrap ⟨32, true⟩ (jpegExtend bval sz)
  let p : Nat := IntTy.wrap ⟨32, true⟩ prod
  let dc : Nat := IntTy.wrap ⟨16, true⟩ prod
  let djF : DJ := acStepDJ dj br2 base k1 bval sz (q : Int)
  obtain ⟨sH, s5, val0, hv0, hPre, hl26_5, hl28_5, hl38_5, hl39_5, hl8_5, hl2_5,
    hl5_5, hl21_5, hl31_5, hl33_5, hl37_5, hro_5, hbr5, hpres5,
    hl6_5, hl7_5, hl22_5, hl23_5, hl24_5, hframeLow5, hframe27_5⟩ :=
    ac_prefix_exs d sym br1 hspec hsym0 hsym240 hklt
  have hspecI : jpegHuffDecode ent d.inv.esize st acTbl
      ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = some (sym, br1) := by
    have hfun : jpegHuffDecode ent d.inv.esize st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ =
        jpegHuffDecode ent esize st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ :=
      congrArg (fun e => jpegHuffDecode ent e st acTbl
        ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩) d.hesEq
    exact hfun.trans hspec
  have hresInv := jpegHuffDecode_result_inv ent d.inv.esize st acTbl
    d.inv.bp d.inv.bb d.inv.bc sym br1 d.hHuff.valsByte d.hbbpow d.hbp d.hbc hspecI
  have hsymLt : sym < 256 := hresInv.1
  have hk1lt : k1 < 64 := by
    change k + sym / 16 < 64
    by_contra h
    exact hvalid (Or.inl (by omega))
  have hszpos : 0 < sz := by
    change 0 < sym % 16
    by_contra h
    have hz0 : sym % 16 = 0 := by omega
    exact hvalid (Or.inr (Or.inl hz0))
  have hszle : sz ≤ 10 := by
    change sym % 16 ≤ 10
    by_contra h
    exact hvalid (Or.inr (Or.inr (by omega)))
  have hszLt : sz < 256 := by
    have := Nat.mod_lt sym (by norm_num : 0 < 16)
    dsimp [sz]; omega
  have hsz32 : sz < 4294967296 := by omega
  have hbb32 : br1.bitbuf < 4294967296 := by
    have h := hresInv.2.1
    have hbc := hresInv.2.2.2
    have hp : 2 ^ br1.bitcount ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hbc
    norm_num at hp
    omega
  have hbc32 : br1.bitcount < 4294967296 := by
    have := hresInv.2.2.2
    omega
  have hnw := hnw_of_bb_lt br1.bitbuf br1.bitcount sz
    hresInv.2.1 hresInv.2.2.2 (by omega)
  have hgbI : jpegGetBits ent d.inv.esize sz
      ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩ = some (bval, br2) := by
    have hfun : jpegGetBits ent d.inv.esize sz
        ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩ =
        jpegGetBits ent esize sz
        ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩ :=
      congrArg (fun e => jpegGetBits ent e sz
        ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩) d.hesEq
    exact hfun.trans (by simpa [sz] using hgb)
  have hval_lt : bval < 2 ^ sz :=
    jpegGetBits_val_lt ent d.inv.esize sz
      ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩ bval br2 hgbI
  have hval32 : bval < 4294967296 := by
    have hp : 2 ^ sz ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hszle
    norm_num at hp
    omega
  have hgbInv := jpegGetBits_inv ent d.inv.esize sz br1 bval br2
    hgbI hresInv.2.1 hresInv.2.2.1 hresInv.2.2.2 hszpos (by omega)
  have hmd5 : s5.mem d.inv.bd = some d.data := by
    rw [hpres5 d.inv.bd d.hbdne]
    exact d.hmdata
  obtain ⟨sB, oB, hbodyB, hgbRes⟩ :=
    ni_jpeg_br_get_bits_exs_off s5.mem brPtr d.inv.bd d.inv.off d.data d.inv.tail d.inv.esize
      d.hfullLe d.hsize64 br1.bytePos br1.bitbuf br1.bitcount sz val0 sym
      hresInv.2.2.1 hbb32 hbc32 d.hsaw (by omega) hsymLt hbr5 d.hbd d.hoff32 d.hbdne hmd5
      hsz32 hnw (by omega) hresInv.2.2.2 s5.ro hro_5
  have hB_result : ExS Gen.prog
        ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sz], s5.mem, s5.ro⟩
        Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB ∧
      sB.mem brPtr = some (jbrBlockVO d.inv.bd d.inv.off d.inv.esize br2.bytePos br2.bitbuf
        br2.bitcount d.inv.saw bval sym d.inv.tail) ∧
      (∀ j, j ≠ brPtr → sB.mem j = s5.mem j) := by
    rcases hgbRes with hinv | hnone | hsome
    · rcases hinv with ⟨_, hinvalid, _⟩
      rcases hinvalid with h | h <;> omega
    · rcases hnone with ⟨_, hspecNone, _⟩
      have hspecNone' : jpegGetBits ent d.inv.esize sz
          ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩ = none := by
        simpa [d.hdrop] using hspecNone
      have hbad : some (bval, br2) = none := hgbI.symm.trans hspecNone'
      cases hbad
    · rcases hsome with ⟨ho, r, hspecSome, hmemB, hpresB⟩
      have hspecSome' : jpegGetBits ent d.inv.esize sz
          ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩ = some r := by
        simpa [d.hdrop] using hspecSome
      have hr : r = (bval, br2) := by
        have he : some r = some (bval, br2) := hspecSome'.symm.trans hgbI
        injection he
      subst hr
      have hbodyB' : ExS Gen.prog
          ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sz], s5.mem, s5.ro⟩
          Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB := by
        simpa [ho] using hbodyB
      exact ⟨hbodyB', hmemB, hpresB⟩
  obtain ⟨hbodyBs, hbrBmem, hpresB⟩ := hB_result
  have hGate16 : ExS Gen.prog s5 acGate16Stmt .normal s5 := by
    have hcond := ac_gate16_cond_eval s5 k1 sz hl26_5 hl39_5 hszLt
    have hcondF : EvE Gen.prog s5 acGate16Cond (boolVal false) := by
      simpa [k1, run, sz, hvalid] using hcond
    exact ExS.ite hcondF (truthy_boolVal false) (by simpa using ExS.skip)
  have hcSz32 : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sz) =
      .ok (.int ⟨32, false⟩ sz) := evalCast_u8_u32_of_lt256 sz hszLt
  have hBCall := (ni_jpeg_get_bits_call_exs_at s5 brPtr 39 sz
    hl8_5 hl39_5 hcSz32 sB hbodyBs).1
  let s6 : State := getBitsFinal s5 sB
  have hBCall' : ExS Gen.prog s5 acGetBitsStmt .normal s6 := hBCall
  have hl31_6 : s6.locals 31 = some (.int ⟨32, true⟩ 1) := by simp [s6, getBitsFinal]
  have hcond17 : EvE Gen.prog s6
      (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
      (boolVal false) := by
    refine EvE.bin (EvE.var hl31_6) (EvE.const _) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]
  have hGate17 : ExS Gen.prog s6 acGate17Stmt .normal s6 :=
    ExS.ite hcond17 (truthy_boolVal false) (by simpa using ExS.skip)
  have hl8_6 : s6.locals 8 = some (.ptr brPtr 0) := by
    simpa [s6, getBitsFinal] using hl8_5
  have hl39_6 : s6.locals 39 = some (.int ⟨8, false⟩ sz) := by
    simpa [s6, getBitsFinal] using hl39_5
  have hmem6 : s6.mem brPtr = some (jbrBlockVO d.inv.bd d.inv.off d.inv.esize
      br2.bytePos br2.bitbuf br2.bitcount d.inv.saw bval sym d.inv.tail) := by
    simpa [s6, getBitsFinal] using hbrBmem
  have hF36 : EvE Gen.prog s6 (.field (.var 8) 36) (.ptr brPtr 36) :=
    EvE.field (EvE.var hl8_6) (ptrAddN_ok hmem6 (by simp [jbrBlockVO] <;> omega))
  have hLoadVal : EvE Gen.prog s6 (.load (.int ⟨32, false⟩) (.field (.var 8) 36))
      (.int ⟨32, false⟩ bval) := by
    refine EvE.load hF36 ?_
    exact load_u32_at s6.mem brPtr 36 bval
      (jbrBlockVO d.inv.bd d.inv.off d.inv.esize br2.bytePos br2.bitbuf br2.bitcount
        d.inv.saw bval sym d.inv.tail) hmem6 (by simp [jbrBlockVO] <;> omega)
      (jbrBlockVO_slice_val d.inv.bd d.inv.off d.inv.esize br2.bytePos br2.bitbuf br2.bitcount
        d.inv.saw bval sym d.inv.tail) hval32
  let s7 : State := { s6 with locals := s6.locals.upd 29 (.int ⟨32, false⟩ bval) }
  have hSet29 : ExS Gen.prog s6 acSetValStmt .normal s7 := ExS.set hLoadVal
  have hl29_7 : s7.locals 29 = some (.int ⟨32, false⟩ bval) := by simp [s7]
  have hl39_7 : s7.locals 39 = some (.int ⟨8, false⟩ sz) := by
    simpa [s7, s6, getBitsFinal] using hl39_5
  have hExt : EvE Gen.prog s7 (.call 37 [.var 29, .cast ⟨32, false⟩ (.var 39)])
      (.int ⟨32, true⟩ ext) :=
    ni_jpeg_extend_call_ev_at s7 bval sz ext 39 hval32 (by omega) hl29_7 hl39_7
      hcSz32 (by rfl)
  let s8 : State := { s7 with locals := s7.locals.upd 30 (.int ⟨32, true⟩ ext) }
  have hSet30 : ExS Gen.prog s7 acSetExtStmt .normal s8 := ExS.set hExt
  have hSuf : ExS Gen.prog s5 acSuffixStmt .normal s8 := by
    dsimp [acSuffixStmt, acSuffixList, niJpegDecodePrologueAux]
    exact ExS.seq hGate16 (ExS.seq hBCall' (ExS.seq hGate17 (ExS.seq hSet29 hSet30)))
  have hEnt : ExS Gen.prog s niJpegDecodeAcEntropy .normal s8 :=
    ac_entropy_combine hPre hSuf
  have hpres8 : ∀ j, j ≠ brPtr → s8.mem j = s5.mem j := by
    intro j hj
    have := hpresB j hj
    simpa [s8, s7, s6, getBitsFinal] using this
  have hpres8s : ∀ j, j ≠ brPtr → s8.mem j = s.mem j := by
    intro j hj
    exact (hpres8 j hj).trans (hpres5 j hj)
  have hl2_8 : s8.locals 2 = some (.ptr infoPtr 0) := by
    simpa [s8, s7, s6, getBitsFinal] using hl2_5
  have hl5_8 : s8.locals 5 = some (.ptr blockPtr 0) := by
    simpa [s8, s7, s6, getBitsFinal] using hl5_5
  have hl8_8 : s8.locals 8 = some (.ptr brPtr 0) := by
    simpa [s8, s7, s6, getBitsFinal] using hl8_5
  have hl21_8 : s8.locals 21 = some (.int ⟨8, false⟩ c) := by
    simpa [s8, s7, s6, getBitsFinal] using hl21_5
  have hl26_8 : s8.locals 26 = some (.int ⟨32, false⟩ k1) := by
    simpa [s8, s7, s6, getBitsFinal] using hl26_5
  have hl30_8 : s8.locals 30 = some (.int ⟨32, true⟩ ext) := by simp [s8]
  have hl33_8 : s8.locals 33 = some (.int ⟨8, false⟩ d.inv.qtbl) := by
    simpa [s8, s7, s6, getBitsFinal] using hl33_5
  have hl37_8 : s8.locals 37 = some (.int ⟨64, false⟩ base) := by
    simpa [s8, s7, s6, getBitsFinal] using hl37_5
  have hro8 : s8.ro = false := by
    simpa [s8, s7, s6, getBitsFinal] using hro_5
  have hbr8 : s8.mem brPtr = some (jbrBlockVO d.inv.bd d.inv.off d.inv.esize
      br2.bytePos br2.bitbuf br2.bitcount d.inv.saw bval sym d.inv.tail) := by
    simpa [s8, s7, s6, getBitsFinal] using hbrBmem
  have hb8 : s8.mem blockPtr = some d.inv.blk := by
    rw [hpres8s blockPtr (Ne.symm d.brNeBlk)]
    exact d.inv.hblk
  have hinfo8 : s8.mem infoPtr = some d.inv.infoBlk := by
    rw [hpres8s infoPtr d.infoNeBr]
    exact d.inv.hinfo
  have hvq : EvE Gen.prog s8
      (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 2) 39) (.var 33) 64) (.var 26) 1))
      (.int ⟨8, false⟩ q) := by
    have hlen : 39 + d.inv.qtbl * 64 + k1 + 1 ≤ d.inv.infoBlk.length := by
      have hlt := d.inv.hqtblLt
      have := d.infoLen
      omega
    simpa [q] using ac_quant_load_ev s8 infoPtr d.inv.infoBlk d.inv.qtbl k1 q hk1lt
      hl2_8 hl26_8 hl33_8 hinfo8 hlen (d.hquantByte k1 hk1lt)
  have hzEv : EvE Gen.prog s8 (.call 42 [.cast ⟨32, true⟩ (.var 26)])
      (.int ⟨32, true⟩ z) := ac_zigzag_ev_u32 s8 k1 z hk1lt hl26_8 rfl
  have hqLt : q < 256 := d.hquantLt k1 hk1lt
  have hExtBound : -(1023 : Int) ≤ jpegExtend bval sz ∧
      jpegExtend bval sz ≤ (1023 : Int) := by
    have hb := jpegExtend_abs_bound bval sz hszpos hszle hval_lt
    have hpN : 2 ^ sz ≤ 1024 := by
      have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) hszle
      norm_num at h
      exact h
    have hpI : (2 : Int) ^ sz ≤ 1024 := by
      rw [show (2 : Int) ^ sz = ((2 ^ sz : Nat) : Int) by norm_num]
      exact_mod_cast hpN
    have hb1 := hb.1
    have hb2 := hb.2
    constructor <;> omega
  have hExtToInt : IntTy.toInt ⟨32, true⟩ ext = jpegExtend bval sz := by
    exact toInt_wrap_i32 (by omega) (by omega)
  have hqToInt : IntTy.toInt ⟨32, true⟩ q = (q : Int) := toInt_i32_small (by omega)
  have hprodBound : -(2 ^ 31 : Int) ≤ prod ∧ prod ≤ 2 ^ 31 - 1 := by
    have hq0 : (0 : Int) ≤ (q : Int) := by exact_mod_cast Nat.zero_le q
    have hq255 : (q : Int) ≤ 255 := by exact_mod_cast (by omega : q ≤ 255)
    have he1 := hExtBound.1
    have he2 := hExtBound.2
    dsimp [prod]
    constructor <;> nlinarith
  have hMulVal : evalBin .mul (some ⟨32, true⟩)
      (.int ⟨32, true⟩ ext) (.int ⟨32, true⟩ q) = .ok (.int ⟨32, true⟩ p) := by
    rw [bin_i32_mul]
    have hto : IntTy.toInt ⟨32, true⟩ ext * IntTy.toInt ⟨32, true⟩ q = prod := by
      rw [hExtToInt, hqToInt]
    rw [hto]
    exact arith_i32_rng (by omega) (by omega)
  have hcQ : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ q) = .ok (.int ⟨32, true⟩ q) :=
    evalCast_u8_i32_of_lt256 q hqLt
  have hToIntP : IntTy.toInt ⟨32, true⟩ p = prod := by
    dsimp [p]
    exact toInt_wrap_i32 (by omega) (by omega)
  have hcastDc : evalCast ⟨16, true⟩ (.int ⟨32, true⟩ p) = .ok (.int ⟨16, true⟩ dc) := by
    have h := evalCast_i32_i16_of_toInt p prod hToIntP
    simpa [dc] using h
  have hdc16 : dc < 65536 := by
    dsimp [dc, IntTy.wrap, IntTy.modulus]
    have h0 : (0 : Int) ≤ prod % 65536 := Int.emod_nonneg prod (by norm_num)
    have h1 : prod % 65536 < 65536 := Int.emod_lt_of_pos prod (by norm_num)
    omega
  have hblkLen : d.inv.blk.length = dj.blocks.length * 2 := by
    rw [d.hblocks, jpegBlockWordsBytes_length]
  have hoff : (base + z) * 2 + 2 ≤ d.inv.blk.length := by
    rw [hblkLen]
    have hz64 : z < 64 := by dsimp [z]; exact jpegZigzagAt_lt64 k1
    have := d.hbaseLen
    omega
  have hz31 : z < 2147483648 := by
    dsimp [z]; have := jpegZigzagAt_lt64 k1; omega
  have hbasez64 : base + z < 18446744073709551616 := by
    dsimp [z]; have := jpegZigzagAt_lt64 k1; have := d.hbase64; omega
  have hinfoLenStore : 40 + 64 + k1 ≤ d.inv.infoBlk.length := by
    have := d.infoLen; omega
  have hStore := ni_jpeg_ac_store_gen_exs s8 blockPtr infoPtr k1 z ext q p dc base
    d.inv.blk d.inv.infoBlk hl2_8 hl5_8 hl26_8 hl30_8 hl37_8 hro8
    hb8 hinfo8 hinfoLenStore hz31 hbasez64 hoff hMulVal hcQ hcastDc hdc16 hvq hzEv
    d.infoNeBlk
  let s9 : State := acStoreFinal s8 blockPtr base z dc d.inv.blk
  have hStore' : ExS Gen.prog s8 acStoreStmt .normal s9 := by
    simpa [s9, acStoreStmt] using hStore
  have hl26_9 : s9.locals 26 = some (.int ⟨32, false⟩ k1) := by
    simpa [s9, acStoreFinal] using hl26_8
  have hIncCast : evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ k1)
      (.int ⟨32, false⟩ 1) = .ok (.int ⟨32, false⟩ (k1 + 1)) := by
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : k1 + 1 < 4294967296)]
  let sF : State :=
    { s9 with locals := s9.locals.upd 26 (.int ⟨32, false⟩ (k1 + 1)) }
  have hSetInc : ExS Gen.prog s9 acIncStmt .normal sF := by
    dsimp [acIncStmt]
    refine ExS.set ?_
    refine EvE.cast (EvE.bin
      (EvE.cast (EvE.var hl26_9) (u32_u32_cast k1 (by omega))) (EvE.const _)
      hIncCast) ?_
    exact u32_u32_cast (k1 + 1) (by omega)
  have hCondBody : EvE Gen.prog s (loopCondOf acLoopBody) (boolVal true) := by
    dsimp [loopCondOf, acLoopBody, Gen.ni_jpeg_decode_into_loop1]
    refine EvE.bin (EvE.var d.inv.hl26) (EvE.const _) ?_
    rw [bin_u32_lt, decide_eq_true hklt]
  have hThen : ExS Gen.prog s acLoopThen .normal sF := by
    have hcomb : ExS Gen.prog s
        (.seq (niJpegDecodePrologueAux acIterStmts) (acStoreStmt.seq acIncStmt))
        .normal sF := ExS.seq hEnt (ExS.seq hStore' hSetInc)
    exact (exs_seq_prologueAux_append acIterStmts s (acStoreStmt.seq acIncStmt)
      .normal sF).1 hcomb
  have hBody : ExS Gen.prog s acLoopBody .normal sF := by
    rw [acLoopBody_shape]
    exact ExS.ite hCondBody (truthy_boolVal true) hThen
  have hpatchWords : jbrPatch d.inv.blk ((base + z) * 2) (encodeLE 2 dc) =
      jpegBlockWordsBytes djF.blocks := by
    change jpegPatch d.inv.blk ((base + z) * 2) (encodeLE 2 dc) =
      jpegBlockWordsBytes djF.blocks
    rw [d.hblocks]
    have hi : base + z < dj.blocks.length := by
      have hz64 : z < 64 := by dsimp [z]; exact jpegZigzagAt_lt64 k1
      have := d.hbaseLen; omega
    have hp := jpegBlockWordsBytes_patch dj.blocks (base + z) hi prod
    simpa [dc, djF, acStepDJ, prod] using hp
  have hmemBlock9 : s9.mem blockPtr = some (jpegBlockWordsBytes djF.blocks) := by
    have h1 : s9.mem blockPtr =
        some (jbrPatch d.inv.blk ((base + z) * 2) (encodeLE 2 dc)) := by
      simp [s9, acStoreFinal]
    rw [h1, hpatchWords]
  have hmem9_ne : ∀ j, j ≠ blockPtr → s9.mem j = s8.mem j := by
    intro j hj
    simp [s9, acStoreFinal, hj]
  have hbrF : sF.mem brPtr = some (jbrBlockVO d.inv.bd d.inv.off d.inv.esize
      br2.bytePos br2.bitbuf br2.bitcount d.inv.saw bval sym d.inv.tail) := by
    have h9 : s9.mem brPtr = s8.mem brPtr :=
      hmem9_ne brPtr d.brNeBlk
    simpa [sF] using h9.symm ▸ hbr8
  have hinfo9 : s9.mem infoPtr = s8.mem infoPtr :=
    hmem9_ne infoPtr d.infoNeBlk
  have hinfoF : sF.mem infoPtr = some d.inv.infoBlk := by
    rw [show sF.mem = s9.mem from rfl, hinfo9]
    exact hinfo8
  have hbd8 : s8.mem d.inv.bd = some d.data := by
    have := hpres8 d.inv.bd d.hbdne
    exact this.trans hmd5
  have hbd9 : s9.mem d.inv.bd = s8.mem d.inv.bd :=
    hmem9_ne d.inv.bd d.bdNeBlk
  have hmdataF : sF.mem d.inv.bd = some d.data := by
    rw [show sF.mem = s9.mem from rfl, hbd9]
    exact hbd8
  have hh5 : HuffInfoHyp s5.mem infoPtr st acTbl :=
    huffInfoHyp_preserve d.hHuff s5.mem brPtr d.infoNeBr hpres5
  have hh8 : HuffInfoHyp s8.mem infoPtr st acTbl :=
    huffInfoHyp_preserve hh5 s8.mem brPtr d.infoNeBr hpres8
  have hh9 : HuffInfoHyp s9.mem infoPtr st acTbl :=
    huffInfoHyp_preserve hh8 s9.mem blockPtr d.infoNeBlk hmem9_ne
  have hhF : HuffInfoHyp sF.mem infoPtr st acTbl := by
    simpa [sF] using hh9
  have hl2F : sF.locals 2 = some (.ptr infoPtr 0) := by
    simpa [sF, s9, acStoreFinal] using hl2_8
  have hl5F : sF.locals 5 = some (.ptr blockPtr 0) := by
    simpa [sF, s9, acStoreFinal] using hl5_8
  have hl8F : sF.locals 8 = some (.ptr brPtr 0) := by
    simpa [sF, s9, acStoreFinal] using hl8_8
  have hl21F : sF.locals 21 = some (.int ⟨8, false⟩ c) := by
    simpa [sF, s9, acStoreFinal] using hl21_8
  have hl26F : sF.locals 26 = some (.int ⟨32, false⟩ (k1 + 1)) := by simp [sF]
  have hl30F : sF.locals 30 = some (.int ⟨32, true⟩ ext) := by
    simpa [sF, s9, acStoreFinal] using hl30_8
  have hl33F : sF.locals 33 = some (.int ⟨8, false⟩ d.inv.qtbl) := by
    simpa [sF, s9, acStoreFinal] using hl33_8
  have hl37F : sF.locals 37 = some (.int ⟨64, false⟩ base) := by
    simpa [sF, s9, acStoreFinal] using hl37_8
  have hroF : sF.ro = false := by
    simpa [sF, s9, acStoreFinal] using hro8
  let inv' : AcInvC blockPtr infoPtr brPtr base (k1 + 1) c sF :=
    { hl2 := hl2F
      hl5 := hl5F
      hl8 := hl8F
      hl21 := hl21F
      hl26 := hl26F
      qtbl := d.inv.qtbl
      hqtblLt := d.inv.hqtblLt
      hl33 := hl33F
      hl37 := hl37F
      hro := hroF
      blk := jpegBlockWordsBytes djF.blocks
      hblk := by simpa [sF, s9] using hmemBlock9
      off := d.inv.off
      bd := d.inv.bd
      esize := d.inv.esize
      bp := br2.bytePos
      bb := br2.bitbuf
      bc := br2.bitcount
      saw := d.inv.saw
      val := bval
      sym := sym
      tail := d.inv.tail
      hbr := hbrF
      infoBlk := d.inv.infoBlk
      hinfo := hinfoF }
  refine ⟨sF, {
    inv := inv'
    hblocks := rfl
    hbaseLen := by
      simpa [djF, acStepDJ, List.length_set] using d.hbaseLen
    hbase64 := d.hbase64
    hbr := by
      dsimp [inv', acStepDJ]
    hqtbl := d.hqtbl
    infoLen := d.infoLen
    acSel := d.acSel
    hacSelByte := d.hacSelByte
    hacSelLt := d.hacSelLt
    hacTblEq := d.hacTblEq
    hacTblLe := d.hacTblLe
    hHuff := hhF
    infoNeBr := d.infoNeBr
    infoNeBlk := d.infoNeBlk
    brNeBlk := d.brNeBlk
    hesEq := d.hesEq
    hbd := d.hbd
    hbdne := d.hbdne
    bdNeBlk := d.bdNeBlk
    hoff32 := d.hoff32
    data := d.data
    hmdata := hmdataF
    hdrop := d.hdrop
    hfullLe := d.hfullLe
    hsizeLe := d.hsizeLe
    hsize64 := d.hsize64
    hsaw := d.hsaw
    hbp := hgbInv.2.1
    hbc := hgbInv.2.2
    hbbpow := hgbInv.1
    hval := by simpa [inv'] using hval32
    hsym := by simpa [inv'] using hsymLt
    hquantByte := d.hquantByte
    hquantLt := d.hquantLt
    decPtr := d.decPtr
    tmpPtr := d.tmpPtr
    hmDec := by
      have hdec8 : s8.mem d.decPtr = s.mem d.decPtr :=
        hpres8s d.decPtr d.decNeBr
      have hdec9 : s9.mem d.decPtr = s8.mem d.decPtr :=
        hmem9_ne d.decPtr d.decNeBlk
      have hdecF : sF.mem d.decPtr = s.mem d.decPtr := by
        change s9.mem d.decPtr = s.mem d.decPtr
        exact hdec9.trans hdec8
      change sF.mem d.decPtr = some djF.dec
      change sF.mem d.decPtr = some dj.dec
      rw [hdecF]
      exact d.hmDec
    hmTmp := by
      rcases d.hmTmp with ⟨tmpBlk, htmp, hlen⟩
      refine ⟨tmpBlk, ?_, hlen⟩
      have htmp8 : s8.mem d.tmpPtr = s.mem d.tmpPtr :=
        hpres8s d.tmpPtr d.tmpNeBr
      have htmp9 : s9.mem d.tmpPtr = s8.mem d.tmpPtr :=
        hmem9_ne d.tmpPtr d.tmpNeBlk
      have htmpF : sF.mem d.tmpPtr = s.mem d.tmpPtr := by
        change s9.mem d.tmpPtr = s.mem d.tmpPtr
        exact htmp9.trans htmp8
      change sF.mem d.tmpPtr = some tmpBlk
      rw [htmpF]
      exact htmp
    decNeBr := d.decNeBr
    decNeBlk := d.decNeBlk
    tmpNeBr := d.tmpNeBr
    tmpNeBlk := d.tmpNeBlk
    hl6 := by
      simpa [sF, s9, acStoreFinal, s8, s7, s6, getBitsFinal] using (hl6_5.trans d.hl6)
    hl7 := by
      simpa [sF, s9, acStoreFinal, s8, s7, s6, getBitsFinal] using (hl7_5.trans d.hl7)
    hl22 := by
      simpa [sF, s9, acStoreFinal, s8, s7, s6, getBitsFinal, acStepDJ] using
        (hl22_5.trans d.hl22)
    hl23 := by
      simpa [sF, s9, acStoreFinal, s8, s7, s6, getBitsFinal, acStepDJ] using
        (hl23_5.trans d.hl23)
    hl24 := by
      simpa [sF, s9, acStoreFinal, s8, s7, s6, getBitsFinal, acStepDJ] using
        (hl24_5.trans d.hl24)
    hdeclen := d.hdeclen }, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hBody
  · intro j hj hj4
    have hp5 : s5.locals j = s.locals j := hframeLow5 j hj hj4
    have hF5 : sF.locals j = s5.locals j := by
      simp [sF, s9, acStoreFinal, s8, s7, s6, getBitsFinal, Locals.upd,
        show j ≠ 31 by omega, show j ≠ 29 by omega, show j ≠ 30 by omega,
        show j ≠ 26 by omega]
    rw [hF5, hp5]
  · have hF27 : sF.locals 27 = s5.locals 27 := by
      simp [sF, s9, acStoreFinal, s8, s7, s6, getBitsFinal, Locals.upd,
        show 27 ≠ 31 by omega, show 27 ≠ 29 by omega, show 27 ≠ 30 by omega,
        show 27 ≠ 26 by omega]
    rw [hF27, hframe27_5]
  · rfl
  · rfl
  · rfl
  · intro a haBlk haBr
    have h5 : s5.mem a = s.mem a := hpres5 a haBr
    have h8 : s8.mem a = s5.mem a := hpres8 a haBr
    have h9 : s9.mem a = s8.mem a := hmem9_ne a haBlk
    change s9.mem a = s.mem a
    exact h9.trans (h8.trans h5)

/-! ## Fuel induction for the AC loop -/

theorem ni_jpeg_decode_ac_loop_spec_fuel
    (st : JpegSt) (ent : List UInt8) (esize qtbl base acTbl c : Nat)
    (infoPtr blockPtr brPtr : Nat) (fuel k : Nat) (s : State) (dj : DJ)
    (d : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr k s dj)
    (hpos : 0 < fuel) (hle : k < 64 → 65 ≤ k + fuel) :
    match jpegAcLoop st ent esize qtbl base acTbl fuel k dj with
    | .ok djF =>
        ∃ kF sF, ∃ (dF : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr
            kF sF djF),
          ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1 .normal sF ∧
          (∀ j, j < 19 → j ≠ 4 → sF.locals j = s.locals j) ∧
          sF.locals 27 = s.locals 27 ∧
          dF.inv.bd = d.inv.bd ∧ dF.inv.off = d.inv.off ∧ dF.inv.tail = d.inv.tail ∧
          (∀ a, a ≠ blockPtr → a ≠ brPtr → sF.mem a = s.mem a)
    | .error e =>
        ∃ sF, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1
          (.ret (some (.int ⟨32, true⟩ e))) sF := by
  revert hle hpos d dj s k
  induction fuel with
  | zero =>
      intro k s dj d hpos hle
      omega
  | succ f ih =>
      intro k s dj d hpos hle
      by_cases hkge : k ≥ 64
      · have hspec : jpegAcLoop st ent esize qtbl base acTbl (f + 1) k dj = .ok dj := by
          simp [jpegAcLoop, hkge]
        rw [hspec]
        have hcond : EvE Gen.prog s (loopCondOf acLoopBody) (boolVal false) := by
          dsimp [loopCondOf, acLoopBody, Gen.ni_jpeg_decode_into_loop1]
          refine EvE.bin (EvE.var d.inv.hl26) (EvE.const _) ?_
          rw [bin_u32_lt, decide_eq_false (by omega : ¬ k < 64)]
        have hbrk : ExS Gen.prog s acLoopBody .brk s := by
          rw [acLoopBody_shape]
          exact ExS.ite hcond (truthy_boolVal false) (by simpa using ExS.brk)
        have hloop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1 .normal s :=
          ac_loop_brk_lift hbrk
        exact ⟨k, s, d, hloop,
          by intro j hj hj4; rfl, rfl, rfl, rfl, rfl, by intro a ha1 ha2; rfl⟩
      · have hklt : k < 64 := by omega
        have hleOld : 65 ≤ k + (f + 1) := hle hklt
        have hfpos : 0 < f := by omega
        have hbr : (dj.br = { bytePos := d.inv.bp, bitbuf := d.inv.bb, bitcount := d.inv.bc }) :=
          d.hbr
        cases hH : jpegHuffDecode ent esize st acTbl dj.br with
        | none =>
            have hH' : jpegHuffDecode ent esize st acTbl
                ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = none := by
              simpa [hbr] using hH
            have hspec : jpegAcLoop st ent esize qtbl base acTbl (f + 1) k dj =
                .error 15 := by
              simp [jpegAcLoop, hkge, hH]
              rfl
            rw [hspec]
            obtain ⟨s', hbody⟩ := ac_huffman_fail_loop_exs d hH' hklt
            exact ⟨s', ac_loop_ret_lift hbody⟩
        | some p =>
            obtain ⟨sym, br1⟩ := p
            have hH' : jpegHuffDecode ent esize st acTbl
                ⟨d.inv.bp, d.inv.bb, d.inv.bc⟩ = some (sym, br1) := by
              simpa [hbr] using hH
            by_cases hsym0 : sym = 0
            · subst sym
              have hspec : jpegAcLoop st ent esize qtbl base acTbl (f + 1) k dj =
                  .ok { dj with br := br1 } := by
                simp [jpegAcLoop, hkge, hH]
              rw [hspec]
              obtain ⟨s', d', hbody, hlow, h27, hbd, hoff, htail, hmem⟩ :=
                ac_eob_loop_step d br1 hH' hklt
              exact ⟨k, s', d', ac_loop_brk_lift hbody,
                hlow, h27, hbd, hoff, htail, hmem⟩
            · by_cases hsym240 : sym = 240
              · subst sym
                have hspec : jpegAcLoop st ent esize qtbl base acTbl (f + 1) k dj =
                    jpegAcLoop st ent esize qtbl base acTbl f (k + 16)
                      { dj with br := br1 } := by
                  simp [jpegAcLoop, hkge, hH]
                rw [hspec]
                obtain ⟨s', d', hbody, hlow, h27, hbd, hoff, htail, hmem⟩ :=
                  ac_zrl_loop_step d br1 hH' hklt
                have hle' : k + 16 < 64 → 65 ≤ k + 16 + f := by
                  intro _; omega
                have hI := ih (k + 16) s' { dj with br := br1 } d' hfpos hle'
                cases hrec : jpegAcLoop st ent esize qtbl base acTbl f (k + 16)
                    { dj with br := br1 } with
                | ok djF =>
                    rw [hrec] at hI
                    obtain ⟨kF, sF, dF, hloopF, hlowF, h27F, hbdF, hoffF, htailF, hmemF⟩ := hI
                    refine ⟨kF, sF, dF, ac_loop_cont_lift hbody hloopF, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro j hj hj4
                      rw [hlowF j hj hj4, hlow j hj hj4]
                    · rw [h27F, h27]
                    · rw [hbdF, hbd]
                    · rw [hoffF, hoff]
                    · rw [htailF, htail]
                    · intro a haBlk haBr
                      rw [hmemF a haBlk haBr, hmem a haBlk haBr]
                | error e =>
                    rw [hrec] at hI
                    obtain ⟨sF, hloopF⟩ := hI
                    exact ⟨sF, ac_loop_cont_lift hbody hloopF⟩
              · by_cases hbad : k + sym / 16 ≥ 64 ∨ sym % 16 = 0 ∨ sym % 16 > 10
                · have hspec : jpegAcLoop st ent esize qtbl base acTbl (f + 1) k dj =
                      .error 16 := by
                    simp [jpegAcLoop, hkge, hH, hsym0, hsym240, hbad]
                    rfl
                  rw [hspec]
                  obtain ⟨s', hbody⟩ :=
                    ac_invalid_loop_step d sym br1 hH' hsym0 hsym240 hklt hbad
                  exact ⟨s', ac_loop_ret_lift hbody⟩
                · cases hgb : jpegGetBits ent esize (sym % 16)
                      ⟨br1.bytePos, br1.bitbuf, br1.bitcount⟩ with
                  | none =>
                      have hspec : jpegAcLoop st ent esize qtbl base acTbl (f + 1) k dj =
                          .error 17 := by
                        simp [jpegAcLoop, hkge, hH, hsym0, hsym240, hbad, hgb]
                        rfl
                      rw [hspec]
                      obtain ⟨s', hbody⟩ :=
                        ac_getbits_fail_loop_step d sym br1 hH' hsym0 hsym240 hklt
                          hbad hgb
                      exact ⟨s', ac_loop_ret_lift hbody⟩
                  | some pr =>
                      obtain ⟨bval, br2⟩ := pr
                      have hspec : jpegAcLoop st ent esize qtbl base acTbl (f + 1) k dj =
                          jpegAcLoop st ent esize qtbl base acTbl f (k + sym / 16 + 1)
                            (acStepDJ dj br2 base (k + sym / 16) bval (sym % 16)
                              ((st.quant.getD qtbl []).getD (k + sym / 16) 0 : Int)) := by
                        have hnotge : ¬ k ≥ 64 := hkge
                        simp [jpegAcLoop, hnotge, hH, hsym0, hsym240, hbad, hgb, acStepDJ]
                      rw [hspec]
                      obtain ⟨s', d', hbody, hlow, h27, hbd, hoff, htail, hmem⟩ :=
                        ac_normal_loop_step d sym bval br1 br2 hH' hsym0 hsym240 hklt
                          hbad hgb
                      let k1 := k + sym / 16
                      let djF : DJ := acStepDJ dj br2 base k1 bval (sym % 16)
                        ((st.quant.getD qtbl []).getD k1 0 : Int)
                      have hmeta' : d'.inv.bd = d.inv.bd ∧ d'.inv.off = d.inv.off ∧
                          d'.inv.tail = d.inv.tail := ⟨hbd, hoff, htail⟩
                      have hle' : k1 + 1 < 64 → 65 ≤ k1 + 1 + f := by
                        intro _; dsimp [k1]; omega
                      have hI := ih (k1 + 1) s' djF d' hfpos hle'
                      cases hrec : jpegAcLoop st ent esize qtbl base acTbl f
                          (k1 + 1) djF with
                      | ok djOut =>
                          rw [hrec] at hI
                          obtain ⟨kF, sF, dF, hloopF, hlowF, h27F, hbdF, hoffF, htailF, hmemF⟩ := hI
                          refine ⟨kF, sF, dF, ac_loop_normal_lift hbody hloopF, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · intro j hj hj4
                            rw [hlowF j hj hj4, hlow j hj hj4]
                          · rw [h27F, h27]
                          · rw [hbdF, hmeta'.1]
                          · rw [hoffF, hmeta'.2.1]
                          · rw [htailF, hmeta'.2.2]
                          · intro a haBlk haBr
                            rw [hmemF a haBlk haBr, hmem a haBlk haBr]
                      | error e =>
                          rw [hrec] at hI
                          obtain ⟨sF, hloopF⟩ := hI
                          exact ⟨sF, ac_loop_normal_lift hbody hloopF⟩

/-- Full AC loop refinement for the block decoder (initial counter `1`,
    sufficient fuel `128`). -/
theorem ni_jpeg_decode_ac_loop_spec
    (st : JpegSt) (ent : List UInt8) (esize qtbl base acTbl c : Nat)
    (infoPtr blockPtr brPtr : Nat) (s : State) (dj : DJ)
    (d : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr 1 s dj) :
    match jpegAcLoop st ent esize qtbl base acTbl 128 1 dj with
    | .ok djF =>
        ∃ kF sF, ∃ (dF : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr
            kF sF djF),
          ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1 .normal sF ∧
          (∀ j, j < 19 → j ≠ 4 → sF.locals j = s.locals j) ∧
          sF.locals 27 = s.locals 27 ∧
          dF.inv.bd = d.inv.bd ∧ dF.inv.off = d.inv.off ∧ dF.inv.tail = d.inv.tail ∧
          (∀ a, a ≠ blockPtr → a ≠ brPtr → sF.mem a = s.mem a)
    | .error e =>
        ∃ sF, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1
          (.ret (some (.int ⟨32, true⟩ e))) sF := by
  exact ni_jpeg_decode_ac_loop_spec_fuel st ent esize qtbl base acTbl c infoPtr
    blockPtr brPtr 128 1 s dj d (by norm_num) (by intro _; norm_num)

/-- Frame-preserving companion (same statement as the strengthened AC loop
    theorem, kept under the explicit name requested by the block layer). -/
theorem ni_jpeg_decode_ac_loop_spec_frame
    (st : JpegSt) (ent : List UInt8) (esize qtbl base acTbl c : Nat)
    (infoPtr blockPtr brPtr : Nat) (s : State) (dj : DJ)
    (d : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr 1 s dj) :
    match jpegAcLoop st ent esize qtbl base acTbl 128 1 dj with
    | .ok djF =>
        ∃ kF sF, ∃ (dF : AcDoneInv st ent esize qtbl base acTbl c infoPtr blockPtr brPtr
            kF sF djF),
          ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1 .normal sF ∧
          (∀ j, j < 19 → j ≠ 4 → sF.locals j = s.locals j) ∧
          sF.locals 27 = s.locals 27 ∧
          dF.inv.bd = d.inv.bd ∧ dF.inv.off = d.inv.off ∧ dF.inv.tail = d.inv.tail ∧
          (∀ a, a ≠ blockPtr → a ≠ brPtr → sF.mem a = s.mem a)
    | .error e =>
        ∃ sF, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1
          (.ret (some (.int ⟨32, true⟩ e))) sF := by
  exact ni_jpeg_decode_ac_loop_spec_fuel st ent esize qtbl base acTbl c infoPtr
    blockPtr brPtr 128 1 s dj d (by norm_num) (by intro _; norm_num)

end NANO.C.Proofs
