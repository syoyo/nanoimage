/-
  Concrete component-general DC-stage refinement.

  This file proves the signed DC stage of `jpegDecodeBlock` for the
  component-general statement `niJpegDecodeDcStmtG (dcPredLocal c)`, using
  local 33 as the `u8` quantizer selector (`39 + qtbl*64`).  All machine
  executions are constructed from the concrete entropy lemmas; only the
  explicit signed range hypothesis `DcSignedRanges` remains a parameter.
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
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegBrGetBits
import NANO.C.Proofs.NiJpegPure
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeDc
import NANO.C.Proofs.NiJpegDecodeBlock
import NANO.C.Proofs.NiJpegDecodeRowExact
import NANO.C.Proofs.NiJpegHuffman
import NANO.C.Proofs.NiJpegHuffmanTop
import NANO.C.Proofs.NiJpegBlockDc
import NANO.C.Proofs.NiJpegBlockCtx
import NANO.C.Proofs.NiJpegAcRefine
import NANO.C.Proofs.NiJpegBrOffset
import NANO.C.Proofs.NiJpegHuffmanOff

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ## Named sub-statements of the DC stage -/

def dcHuffStmt : Stmt :=
  .call (some 31) 41 [.var 8, .var 2,
    .cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3316) (.var 21) 1))]

def dcGate12Stmt : Stmt :=
  .ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
    (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip

def dcSetSymStmt : Stmt :=
  .set 28 (.load (.int ⟨8, false⟩) (.field (.var 8) 40))

def dcGate13Stmt : Stmt :=
  .ite (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
    (.const (.int ⟨32, false⟩ 11)))
    (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip

def dcSymNeCond : Expr :=
  .bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
    (.const (.int ⟨32, false⟩ 0))

def dcGate14Stmt : Stmt :=
  .ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
    (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip

def dcSetValStmt : Stmt :=
  .set 29 (.load (.int ⟨32, false⟩) (.field (.var 8) 36))

def dcSetExtStmt : Stmt :=
  .set 30 (.call 37 [.var 29, .cast ⟨32, false⟩ (.var 28)])

def dcSetPredStmtG (pred : Nat) : Stmt :=
  .set pred (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
    (.cast ⟨32, true⟩ (.var pred)) (.cast ⟨32, true⟩ (.var 30))))

def dcSet25StmtG (pred : Nat) : Stmt :=
  .set 25 (.var pred)

def dcStoreStmt : Stmt :=
  .store (.int ⟨16, true⟩) (.index (.var 5) (.var 37) 2)
    (.cast ⟨16, true⟩ (.bin .mul (some ⟨32, true⟩) (.var 25)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 2) 39) (.var 33) 64)
          (.const (.int ⟨32, true⟩ 0)) 1)))))

def dcInnerStmtG' (pred : Nat) : Stmt :=
  .seq (.call (some 31) 40 [.var 8, .cast ⟨32, false⟩ (.var 28)])
    (.seq dcGate14Stmt (.seq dcSetValStmt (.seq dcSetExtStmt (dcSetPredStmtG pred))))

def dcIteSymNeG (pred : Nat) : Stmt :=
  .ite dcSymNeCond (dcInnerStmtG' pred) .skip

def dcTailAfterGate14G (pred : Nat) : Stmt :=
  .seq dcGate14Stmt (.seq dcSetValStmt (.seq dcSetExtStmt (dcSetPredStmtG pred)))

def dcTailAfterGate13G (pred : Nat) : Stmt :=
  .seq dcGate13Stmt (.seq (dcIteSymNeG pred)
    (.seq (dcSet25StmtG pred) (.seq dcRangeGate dcStoreStmt)))

def dcTailAfterGate12G (pred : Nat) : Stmt :=
  .seq dcGate12Stmt (.seq dcSetSymStmt (dcTailAfterGate13G pred))

def dcBodyG' (pred : Nat) : Stmt :=
  .seq dcHuffStmt (dcTailAfterGate12G pred)

theorem dcInnerStmtG'_eq (pred : Nat) : dcInnerStmtG' pred = dcInnerStmtG pred := rfl

theorem niJpegDecodeDcStmtG_eq (pred : Nat) :
    niJpegDecodeDcStmtG pred = dcBodyG' pred := by
  simp only [niJpegDecodeDcStmtG, dcBodyG', dcTailAfterGate12G, dcTailAfterGate13G,
    dcIteSymNeG, dcInnerStmtG', dcHuffStmt, dcGate12Stmt, dcSetSymStmt,
    dcGate13Stmt, dcGate14Stmt, dcSymNeCond, dcSetValStmt, dcSetExtStmt,
    dcSetPredStmtG, dcSet25StmtG, dcStoreStmt, dcInnerStmtG, dcStmtListG,
    niJpegDecodePrologueAux]

/-! ## Small helpers -/

theorem intTy_wrap_i32_lt (z : Int) :
    IntTy.wrap (⟨32, true⟩ : IntTy) z < 4294967296 := by
  unfold IntTy.wrap IntTy.modulus
  simp only [IntTy.width]
  have hpos : (0 : Int) < 4294967296 := by norm_num
  have h0 : 0 ≤ z % (4294967296 : Int) := Int.emod_nonneg z (by norm_num)
  have h2 : z % (4294967296 : Int) < (4294967296 : Int) := Int.emod_lt_of_pos z hpos
  have : (z % (4294967296 : Int)).toNat < 4294967296 := by omega
  simpa using this

theorem evalCast_i32_wrap_self (z : Int) :
    evalCast ⟨32, true⟩ (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ z)) =
      .ok (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ z)) :=
  evalCast_i32_self (IntTy.wrap ⟨32, true⟩ z) (intTy_wrap_i32_lt z)

/-- State after a value-returning call that writes `v` into local 31. -/
def dcAfterCall (s sH : State) (v : Nat) : State :=
  { s with mem := sH.mem, locals := s.locals.upd 31 (.int ⟨32, true⟩ v) }

/-! ## Huffman call wrappers -/

theorem dc_huff_some_call
    (ctx : JpegBlockCtx) (base infoPtr blockPtr brPtr declkPtr tmpPtr : Nat)
    (s : State) (dj : DJ)
    (i : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj)
    (sym : Nat) (br1 : JBr)
    (hspec : jpegHuffDecode ctx.ent ctx.esize ctx.st ctx.dcTbl dj.br = some (sym, br1)) :
    ∃ (s1 sH : State) (val' : Nat),
      ExS Gen.prog s dcHuffStmt .normal s1 ∧
      s1 = dcAfterCall s sH 1 ∧
      val' < 2 ∧
      sym < 256 ∧
      br1.bitbuf < 2 ^ br1.bitcount ∧ br1.bytePos ≤ ctx.esize ∧
      br1.bitcount ≤ 31 ∧
      sH.mem brPtr = some (jbrBlockVO ctx.bd ctx.off ctx.esize br1.bytePos br1.bitbuf
        br1.bitcount i.hbr.saw val' sym ctx.tail) ∧
      (∀ j, j ≠ brPtr → sH.mem j = s.mem j) := by
  let b := i.hbr
  have hspecI : jpegHuffDecode (ctx.dataBlk.drop ctx.off) ctx.esize ctx.st ctx.dcTbl
      ⟨b.bp, b.bb, b.bc⟩ = some (sym, br1) := by
    have hdj : dj.br = { bytePos := b.bp, bitbuf := b.bb, bitcount := b.bc } := b.hbr
    rw [ctx.hDrop]
    simpa [hdj] using hspec
  have hsel := dc_selector_ev s infoPtr ctx.c ctx.dcTbl ctx.infoBlk
    i.hl2 i.hl21 i.hinfo (by have := ctx.hInfoLen; omega)
    (by rcases i.hcCases with h | h | h <;> omega)
    ctx.hDcTblByte ctx.hDcTblLt
  have hselcast := evalCast_u8_i32_small ctx.dcTbl ctx.hDcTblLt
  have hhnw : (b.bb + 1) * 2 ^ (8 * brSteps 1 b.bc) ≤ 4294967296 :=
    dc_hnw_of_bb_lt b.bb b.bc 1 b.hbb b.hbc (by norm_num)
  obtain ⟨sH, oH, hbody, hdisj⟩ :=
    ni_jpeg_decode_huffman_exs_off s.mem brPtr infoPtr ctx.dcTbl ctx.st
      i.hHuffDc ctx.hDcTblLe ctx.tail ctx.dataBlk ctx.esize ctx.bd ctx.off b.bp b.bb b.bc b.saw b.val b.sym
      b.hmem ctx.hBdLt ctx.hOff32 (by intro h; exact i.hBrNeBd h.symm) i.hdata
      ctx.hFullLe ctx.hEsize64 b.hsaw b.hbp b.hbc hhnw b.hval b.hsym i.hInfoNeBr
      s.ro i.hro
  rcases hdisj with ⟨ho, hnone, hpres⟩ | ⟨ho, val', hval', r, hr, hmem, hpres⟩
  · rw [hspecI] at hnone
    cases hnone
  · have hrEq : r = (sym, br1) := by
      rw [hspecI] at hr
      exact (Option.some.inj hr).symm
    subst r
    subst oH
    have hresInv := jpegHuffDecode_result_inv (ctx.dataBlk.drop ctx.off) ctx.esize ctx.st ctx.dcTbl
      b.bp b.bb b.bc sym br1 i.hHuffDc.valsByte b.hbb b.hbp b.hbc hspecI
    let s1 := dcAfterCall s sH 1
    have hcall : ExS Gen.prog s dcHuffStmt .normal s1 := by
      have hC := ExS.call_dst (d := 31)
        (EvArgs.cons (EvE.var i.hl8) (EvArgs.cons (EvE.var i.hl2)
          (EvArgs.cons (EvE.cast hsel hselcast) EvArgs.nil)))
        (show Gen.prog 41 = some Gen.ni_jpeg_decode_huffman from rfl)
        (show Gen.ni_jpeg_decode_huffman.params.length = 3 from rfl)
        hbody
      exact hC
    refine ⟨s1, sH, val', hcall, rfl, hval', hresInv.1, hresInv.2.1, hresInv.2.2.1,
      hresInv.2.2.2, ?_, hpres⟩
    simpa [s1, dcAfterCall, Mem.upd] using hmem

theorem dc_huff_none_call
    (ctx : JpegBlockCtx) (base infoPtr blockPtr brPtr declkPtr tmpPtr : Nat)
    (s : State) (dj : DJ)
    (i : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj)
    (hnone : jpegHuffDecode ctx.ent ctx.esize ctx.st ctx.dcTbl dj.br = none) :
    ∃ s1 sH : State,
      ExS Gen.prog s dcHuffStmt .normal s1 ∧
      s1 = dcAfterCall s sH 0 ∧
      (∀ j, j ≠ brPtr → sH.mem j = s.mem j) := by
  let b := i.hbr
  have hspecI : jpegHuffDecode (ctx.dataBlk.drop ctx.off) ctx.esize ctx.st ctx.dcTbl
      ⟨b.bp, b.bb, b.bc⟩ = none := by
    have hdj : dj.br = { bytePos := b.bp, bitbuf := b.bb, bitcount := b.bc } := b.hbr
    rw [ctx.hDrop]
    simpa [hdj] using hnone
  have hsel := dc_selector_ev s infoPtr ctx.c ctx.dcTbl ctx.infoBlk
    i.hl2 i.hl21 i.hinfo (by have := ctx.hInfoLen; omega)
    (by rcases i.hcCases with h | h | h <;> omega)
    ctx.hDcTblByte ctx.hDcTblLt
  have hselcast := evalCast_u8_i32_small ctx.dcTbl ctx.hDcTblLt
  have hhnw : (b.bb + 1) * 2 ^ (8 * brSteps 1 b.bc) ≤ 4294967296 :=
    dc_hnw_of_bb_lt b.bb b.bc 1 b.hbb b.hbc (by norm_num)
  obtain ⟨sH, oH, hbody, hdisj⟩ :=
    ni_jpeg_decode_huffman_exs_off s.mem brPtr infoPtr ctx.dcTbl ctx.st
      i.hHuffDc ctx.hDcTblLe ctx.tail ctx.dataBlk ctx.esize ctx.bd ctx.off b.bp b.bb b.bc b.saw b.val b.sym
      b.hmem ctx.hBdLt ctx.hOff32 (by intro h; exact i.hBrNeBd h.symm) i.hdata
      ctx.hFullLe ctx.hEsize64 b.hsaw b.hbp b.hbc hhnw b.hval b.hsym i.hInfoNeBr
      s.ro i.hro
  rcases hdisj with ⟨ho, hnone', hpres⟩ | ⟨ho, val', hval', r, hr, hmem, hpres⟩
  · subst oH
    have hcall : ExS Gen.prog s dcHuffStmt .normal (dcAfterCall s sH 0) :=
      ExS.call_dst (d := 31)
        (EvArgs.cons (EvE.var i.hl8) (EvArgs.cons (EvE.var i.hl2)
          (EvArgs.cons (EvE.cast hsel hselcast) EvArgs.nil)))
        (show Gen.prog 41 = some Gen.ni_jpeg_decode_huffman from rfl)
        (show Gen.ni_jpeg_decode_huffman.params.length = 3 from rfl)
        hbody
    exact ⟨dcAfterCall s sH 0, sH, hcall, rfl, hpres⟩
  · rw [hspecI] at hr
    cases hr


/-! ## Bit-getting call wrappers (offset form) -/

def dcGetBitsStmt : Stmt :=
  .call (some 31) 40 [.var 8, .cast ⟨32, false⟩ (.var 28)]

theorem dc_getbits_some_call
    (ctx : JpegBlockCtx) (s : State) (brPtr : Nat)
    (bp bb bc saw val sym bval : Nat) (br2 : JBr)
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hl28 : s.locals 28 = some (.int ⟨8, false⟩ sym))
    (hsymle : sym ≤ 11) (hsymne : sym ≠ 0)
    (hro : s.ro = false)
    (hbr : s.mem brPtr = some (jbrBlockVO ctx.bd ctx.off ctx.esize bp bb bc saw val sym ctx.tail))
    (hbd : ctx.bd < 4294967296) (hoff32 : ctx.off < 4294967295)
    (hbdne : ctx.bd ≠ brPtr) (hdata : s.mem ctx.bd = some ctx.dataBlk)
    (hfull : ctx.off + ctx.esize ≤ ctx.dataBlk.length)
    (hesize64 : ctx.esize < 18446744073709551616)
    (hsaw : saw < 4294967296) (hval : val < 4294967296) (hsym : sym < 256)
    (hbp : bp ≤ ctx.esize) (hbbpow : bb < 2 ^ bc) (hbc : bc ≤ 31)
    (hspec : jpegGetBits ctx.ent ctx.esize sym
      { bytePos := bp, bitbuf := bb, bitcount := bc } = some (bval, br2)) :
    ∃ s1 sG : State,
      ExS Gen.prog s dcGetBitsStmt .normal s1 ∧
      s1 = dcAfterCall s sG 1 ∧
      bval < 2 ^ sym ∧
      br2.bitbuf < 2 ^ br2.bitcount ∧ br2.bytePos ≤ ctx.esize ∧ br2.bitcount ≤ 31 ∧
      sG.mem brPtr = some (jbrBlockVO ctx.bd ctx.off ctx.esize br2.bytePos br2.bitbuf
        br2.bitcount saw bval sym ctx.tail) ∧
      (∀ j, j ≠ brPtr → sG.mem j = s.mem j) := by
  have hbits32 : sym < 4294967296 := by omega
  have hsym16 : sym ≤ 16 := by omega
  have hbits1 : 1 ≤ sym := by omega
  have hbc32 : bc < 4294967296 := by omega
  have hbb32 : bb < 4294967296 := by
    have hp : 2 ^ bc ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hbc
    norm_num at hp ⊢
    omega
  have hnw : (bb + 1) * 2 ^ (8 * brSteps sym bc) ≤ 4294967296 :=
    dc_hnw_of_bb_lt bb bc sym hbbpow hbc hsym16
  have hspec' : jpegGetBits (ctx.dataBlk.drop ctx.off) ctx.esize sym
      { bytePos := bp, bitbuf := bb, bitcount := bc } = some (bval, br2) := by
    rw [ctx.hDrop]
    exact hspec
  obtain ⟨sG, oG, hbody, hdisj⟩ :=
    ni_jpeg_br_get_bits_exs_off s.mem brPtr ctx.bd ctx.off ctx.dataBlk ctx.tail ctx.esize
      hfull hesize64 bp bb bc sym val sym hbp hbb32 hbc32 hsaw hval hsym hbr
      hbd hoff32 hbdne hdata hbits32 hnw (by omega) hbc s.ro hro
  rcases hdisj with ⟨ho, hbad, hsEq⟩ | ⟨ho, hnone, bp', bb', bc', sw', hmem, hpres⟩ |
    ⟨ho, r, hr, hmem, hpres⟩
  · rcases hbad with h0 | hgt <;> omega
  · rw [hspec'] at hnone
    cases hnone
  · have hrEq : r = (bval, br2) := by
      rw [hspec'] at hr
      exact (Option.some.inj hr).symm
    subst r
    subst oG
    have hvalLt := jpegGetBits_val_lt_copy (ctx.dataBlk.drop ctx.off) ctx.esize sym
      { bytePos := bp, bitbuf := bb, bitcount := bc } bval br2 hspec'
    have hinv := jpegGetBits_inv (ctx.dataBlk.drop ctx.off) ctx.esize sym
      { bytePos := bp, bitbuf := bb, bitcount := bc } bval br2 hspec'
      hbbpow hbp hbc hbits1 hsym16
    have hcSym : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sym) =
        .ok (.int ⟨32, false⟩ sym) := by
      simp [evalCast, IntTy.modulus, IntTy.wrap, hsymle,
        Nat.mod_eq_of_lt (by omega : sym < 4294967296)]
    let s1 := dcAfterCall s sG 1
    have hcall : ExS Gen.prog s dcGetBitsStmt .normal s1 := by
      have hC := ExS.call_dst (d := 31)
        (EvArgs.cons (EvE.var hl8) (EvArgs.cons (EvE.cast (EvE.var hl28) hcSym) EvArgs.nil))
        (show Gen.prog 40 = some Gen.ni_jpeg_br_get_bits from rfl)
        (show Gen.ni_jpeg_br_get_bits.params.length = 2 from rfl)
        hbody
      exact hC
    refine ⟨s1, sG, hcall, rfl, hvalLt, hinv.1, hinv.2.1, hinv.2.2, ?_, hpres⟩
    simpa [Mem.upd] using hmem

theorem dc_getbits_none_call
    (ctx : JpegBlockCtx) (s : State) (brPtr : Nat)
    (bp bb bc saw val sym : Nat)
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hl28 : s.locals 28 = some (.int ⟨8, false⟩ sym))
    (hsymle : sym ≤ 11) (hsymne : sym ≠ 0)
    (hro : s.ro = false)
    (hbr : s.mem brPtr = some (jbrBlockVO ctx.bd ctx.off ctx.esize bp bb bc saw val sym ctx.tail))
    (hbd : ctx.bd < 4294967296) (hoff32 : ctx.off < 4294967295)
    (hbdne : ctx.bd ≠ brPtr) (hdata : s.mem ctx.bd = some ctx.dataBlk)
    (hfull : ctx.off + ctx.esize ≤ ctx.dataBlk.length)
    (hesize64 : ctx.esize < 18446744073709551616)
    (hsaw : saw < 4294967296) (hval : val < 4294967296) (hsym : sym < 256)
    (hbp : bp ≤ ctx.esize) (hbbpow : bb < 2 ^ bc) (hbc : bc ≤ 31)
    (hnone : jpegGetBits ctx.ent ctx.esize sym
      { bytePos := bp, bitbuf := bb, bitcount := bc } = none) :
    ∃ s1 sG : State,
      ExS Gen.prog s dcGetBitsStmt .normal s1 ∧
      s1 = dcAfterCall s sG 0 ∧
      (∀ j, j ≠ brPtr → sG.mem j = s.mem j) := by
  have hbits32 : sym < 4294967296 := by omega
  have hsym16 : sym ≤ 16 := by omega
  have hbc32 : bc < 4294967296 := by omega
  have hbb32 : bb < 4294967296 := by
    have hp : 2 ^ bc ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hbc
    norm_num at hp ⊢
    omega
  have hnw : (bb + 1) * 2 ^ (8 * brSteps sym bc) ≤ 4294967296 :=
    dc_hnw_of_bb_lt bb bc sym hbbpow hbc hsym16
  have hnone' : jpegGetBits (ctx.dataBlk.drop ctx.off) ctx.esize sym
      { bytePos := bp, bitbuf := bb, bitcount := bc } = none := by
    rw [ctx.hDrop]
    exact hnone
  obtain ⟨sG, oG, hbody, hdisj⟩ :=
    ni_jpeg_br_get_bits_exs_off s.mem brPtr ctx.bd ctx.off ctx.dataBlk ctx.tail ctx.esize
      hfull hesize64 bp bb bc sym val sym hbp hbb32 hbc32 hsaw hval hsym hbr
      hbd hoff32 hbdne hdata hbits32 hnw (by omega) hbc s.ro hro
  rcases hdisj with ⟨ho, hbad, hsEq⟩ | ⟨ho, hnoneT, bp', bb', bc', sw', hmem, hpres⟩ |
    ⟨ho, r, hr, hmem, hpres⟩
  · rcases hbad with h0 | hgt <;> omega
  · subst oG
    have hcSym : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sym) =
        .ok (.int ⟨32, false⟩ sym) := by
      simp [evalCast, IntTy.modulus, IntTy.wrap, hsymle,
        Nat.mod_eq_of_lt (by omega : sym < 4294967296)]
    let s1 := dcAfterCall s sG 0
    have hcall : ExS Gen.prog s dcGetBitsStmt .normal s1 := by
      exact ExS.call_dst (d := 31)
        (EvArgs.cons (EvE.var hl8) (EvArgs.cons (EvE.cast (EvE.var hl28) hcSym) EvArgs.nil))
        (show Gen.prog 40 = some Gen.ni_jpeg_br_get_bits from rfl)
        (show Gen.ni_jpeg_br_get_bits.params.length = 2 from rfl)
        hbody
    exact ⟨s1, sG, hcall, rfl, hpres⟩
  · rw [hnone'] at hr
    cases hr


theorem intTy_wrap_i16_lt (z : Int) :
    IntTy.wrap (⟨16, true⟩ : IntTy) z < 65536 := by
  unfold IntTy.wrap IntTy.modulus
  simp only [IntTy.width]
  have hpos : (0 : Int) < 65536 := by norm_num
  have h0 : 0 ≤ z % (65536 : Int) := Int.emod_nonneg z (by norm_num)
  have h2 : z % (65536 : Int) < (65536 : Int) := Int.emod_lt_of_pos z hpos
  have : (z % (65536 : Int)).toNat < 65536 := by omega
  simpa using this

def dcStoreDJ (dj0 : DJ) (base : Nat) (pdc q0 : Int) : DJ :=
  { dj0 with blocks := dj0.blocks.set base (jpegWrapI16 (pdc * q0)) }

def dcPdDJ (dj : DJ) (c : Nat) (ext : Int) : DJ :=
  if c = 0 then { dj with pd0 := dj.pd0 + ext }
  else if c = 1 then { dj with pd1 := dj.pd1 + ext }
  else { dj with pd2 := dj.pd2 + ext }

def dcBlockStoreDJ (dj : DJ) (base c : Nat) (q0 : Int) : DJ :=
  { dj with blocks := dj.blocks.set base (jpegWrapI16 (jpegPd dj c * q0)) }

/-- The common suffix `pdc := pred; store16 block[base] = (int16)(pdc * q0)`. -/
theorem dc_tail_normal
    (ctx : JpegBlockCtx) (base infoPtr blockPtr declkPtr tmpPtr brPtr : Nat)
    (pred : Nat) (s : State) (dj0 : DJ) (pdc : Int)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.ptr blockPtr 0))
    (hl33 : s.locals 33 = some (.int ⟨8, false⟩ ctx.qtbl))
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base))
    (hlpred : s.locals pred = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdc)))
    (hro : s.ro = false)
    (hinfo : s.mem infoPtr = some ctx.infoBlk)
    (hblocks : s.mem blockPtr = some (jpegBlockWordsBytes dj0.blocks))
    (hbaseLen : base + 64 ≤ dj0.blocks.length)
    (hinfoNeBlock : infoPtr ≠ blockPtr)
    (hpdRange : -2147483648 ≤ pdc ∧ pdc ≤ 2147483647)
    (hfit : ¬ (pdc < -32768 ∨ pdc > 32767))
    (hprodRange : -2147483648 ≤ pdc * ((ctx.st.quant.getD ctx.qtbl []).getD 0 0 : Int) ∧
      pdc * ((ctx.st.quant.getD ctx.qtbl []).getD 0 0 : Int) ≤ 2147483647) :
    let q0 : Nat := (ctx.st.quant.getD ctx.qtbl []).getD 0 0
    ∃ sP : State,
      ExS Gen.prog s (.seq (dcSet25StmtG pred) (.seq dcRangeGate dcStoreStmt)) .normal sP ∧
      sP.mem blockPtr = some (jpegBlockWordsBytes (dcStoreDJ dj0 base pdc (q0 : Int)).blocks) ∧
      sP.locals = s.locals.upd 25 (.int ⟨32, true⟩
        (IntTy.wrap ⟨32, true⟩ pdc)) ∧
      sP.ro = s.ro ∧
      (∀ j, j ≠ blockPtr → sP.mem j = s.mem j) := by
  let q0 : Nat := (ctx.st.quant.getD ctx.qtbl []).getD 0 0
  let prod : Int := pdc * (q0 : Int)
  let w := IntTy.wrap ⟨32, true⟩ prod
  have hqLt : q0 < 256 := ctx.hQuantLt 0 (by norm_num)
  have hq31 : q0 < 2147483648 := by omega
  let s25 : State := { s with locals := s.locals.upd 25 (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdc)) }
  have hSet25 : ExS Gen.prog s (dcSet25StmtG pred) .normal s25 :=
    ExS.set (EvE.var hlpred)
  have hl2_25 : s25.locals 2 = some (.ptr infoPtr 0) := by
    simp [s25, Locals.upd]
    exact hl2
  have hl33_25 : s25.locals 33 = some (.int ⟨8, false⟩ ctx.qtbl) := by
    simp [s25, Locals.upd]
    exact hl33
  have hlenQ : 39 + ctx.qtbl * 64 + 1 ≤ ctx.infoBlk.length := by
    have := ctx.hInfoLen; have := ctx.hQtblLt; omega
  have hQ : EvE Gen.prog s25
      (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1))
      (.int ⟨8, false⟩ q0) :=
    dc_quant_load_ev_g s25 infoPtr ctx.infoBlk ctx.qtbl q0 hl2_25 hl33_25 hinfo
      hlenQ (by simpa [q0] using ctx.hQuantByte 0 (by norm_num)) hqLt
  have hQcast : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ q0) =
      .ok (.int ⟨32, true⟩ q0) := evalCast_u8_i32_small q0 hqLt
  have htoPdc : IntTy.toInt ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdc) = pdc :=
    toInt_wrap_i32 hpdRange.1 hpdRange.2
  have htoQ : IntTy.toInt ⟨32, true⟩ q0 = (q0 : Int) :=
    toInt_i32_small hq31
  have hMul : evalBin .mul (some ⟨32, true⟩)
      (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdc)) (.int ⟨32, true⟩ q0) =
      .ok (.int ⟨32, true⟩ w) := by
    refine evalBin_i32_mul_signed (IntTy.wrap ⟨32, true⟩ pdc) q0 prod ?_
      hprodRange.1 hprodRange.2
    rw [htoPdc, htoQ]
  have hl25_25 : s25.locals 25 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdc)) := by
    simp [s25, Locals.upd]
  have hCastDc : evalCast ⟨16, true⟩ (.int ⟨32, true⟩ w) =
      .ok (.int ⟨16, true⟩ (IntTy.wrap ⟨16, true⟩ prod)) :=
    evalCast_i32_i16_wrap w prod (toInt_wrap_i32 hprodRange.1 hprodRange.2)
  have hVal : EvE Gen.prog s25
      (.cast ⟨16, true⟩ (.bin .mul (some ⟨32, true⟩) (.var 25)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.index (.field (.var 2) 39) (.var 33) 64)
            (.const (.int ⟨32, true⟩ 0)) 1)))))
      (.int ⟨16, true⟩ (IntTy.wrap ⟨16, true⟩ prod)) :=
    EvE.cast (EvE.bin (EvE.var hl25_25) (EvE.cast hQ hQcast) hMul) hCastDc
  let blkBytes := jpegBlockWordsBytes dj0.blocks
  have hblkLen : blkBytes.length = dj0.blocks.length * 2 := jpegBlockWordsBytes_length _
  have hAddr : EvE Gen.prog s25 (.index (.var 5) (.var 37) 2)
      (.ptr blockPtr (base * 2)) := by
    have hb25 : s25.mem blockPtr = some blkBytes := by simpa [s25, blkBytes] using hblocks
    have hle : (base + 64) * 2 ≤ blkBytes.length := by rw [hblkLen]; omega
    have hle2 : base * 2 ≤ blkBytes.length := by omega
    refine EvE.index (EvE.var (by simpa [s25, Locals.upd] using hl5))
      (EvE.var (by simpa [s25, Locals.upd] using hl37)) ?_
    simp [ptrAddN, hb25, hle2, Nat.mul_comm]
  have hro25 : s25.ro = false := by simpa [s25] using hro
  let sP : State := { s25 with
    mem := s25.mem.upd blockPtr
      (jbrPatch blkBytes (base * 2) (encodeLE 2 (IntTy.wrap ⟨16, true⟩ prod))) }
  have hStore : ExS Gen.prog s25 dcStoreStmt .normal sP := by
    have hoff : base * 2 + 2 ≤ blkBytes.length := by rw [hblkLen]; omega
    apply ExS.store hAddr hVal hro25
    have hb25 : s25.mem blockPtr = some blkBytes := by simpa [s25, blkBytes] using hblocks
    rw [jpeg_store_i16_at s25.mem blockPtr (base * 2) (IntTy.wrap ⟨16, true⟩ prod) blkBytes
      hb25 hoff (intTy_wrap_i16_lt prod)]
  have hg := dc_range_gate hl25_25 (toInt_wrap_i32_small hpdRange.1 hpdRange.2)
  rw [if_neg hfit] at hg
  refine ⟨sP, ExS.seq hSet25 (ExS.seq hg hStore), ?_, ?_, ?_, ?_⟩
  · have hpatch := jpegBlockWordsBytes_patch_dc dj0.blocks base
      (by omega : base < dj0.blocks.length) prod (IntTy.wrap ⟨16, true⟩ prod) rfl
    have hmem : sP.mem blockPtr =
        some (jbrPatch blkBytes (base * 2) (encodeLE 2 (IntTy.wrap ⟨16, true⟩ prod))) := by
      simp [sP, s25, Mem.upd, blkBytes]
    rw [hmem]
    simpa [jbrPatch, jpegPatch, blkBytes, dcStoreDJ, prod, q0] using hpatch
  · simp [sP, s25]
  · simp [sP, s25, hro]
  · intro j hj
    simp [sP, s25, Mem.upd, hj]


theorem huffInfoHyp_of_same_info {m m' : Mem} {infoPtr : Nat} {st : JpegSt} {tbl : Nat}
    (hH : HuffInfoHyp m infoPtr st tbl) (hinfo : m' infoPtr = m infoPtr) :
    HuffInfoHyp m' infoPtr st tbl := by
  obtain ⟨infoBlk, hblk, hlen⟩ := hH.blk
  refine {
    blk := ⟨infoBlk, by rw [hinfo]; exact hblk, hlen⟩
    haveHuff := by simpa [load, readBytes, hinfo] using hH.haveHuff
    ptrRange := hH.ptrRange
    ptr := fun i hi => by simpa [load, readBytes, hinfo] using hH.ptr i hi
    mnNonneg := hH.mnNonneg
    mnUpper := hH.mnUpper
    mn := fun i hi => by simpa [load, readBytes, hinfo] using hH.mn i hi
    mxNonneg := hH.mxNonneg
    mxUpper := hH.mxUpper
    mx := fun i hi => by simpa [load, readBytes, hinfo] using hH.mx i hi
    valsLen256 := hH.valsLen256
    valsByte := hH.valsByte
    vals := fun j hj => by simpa [load, readBytes, hinfo] using hH.vals j hj
    idxBound := hH.idxBound }

/-- Re-establish `JpegStageInv` after a DC-stage run that only updates locals
    (`25,28,29,30,31,pred`), predictor `dj'.pd*`, br memory and block memory. -/
theorem dc_post_inv
    (ctx : JpegBlockCtx) (base infoPtr blockPtr brPtr declkPtr tmpPtr : Nat)
    (pred : Nat) (hpredCases : pred = 22 ∨ pred = 23 ∨ pred = 24)
    (s sP : State) (dj dj' : DJ)
    (i : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj)
    (hLocals : ∀ j, j ≠ 25 → j ≠ 28 → j ≠ 29 → j ≠ 30 → j ≠ 31 → j ≠ pred →
      sP.locals j = s.locals j)
    (hpd0 : sP.locals 22 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj'.pd0)))
    (hpd1 : sP.locals 23 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj'.pd1)))
    (hpd2 : sP.locals 24 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj'.pd2)))
    (hblocks : sP.mem blockPtr = some (jpegBlockWordsBytes dj'.blocks))
    (hblocksSet : dj'.blocks = dj.blocks.set base (jpegWrapI16
      ((if ctx.c = 0 then dj'.pd0 else if ctx.c = 1 then dj'.pd1 else dj'.pd2) *
        ((ctx.st.quant.getD ctx.qtbl []).getD 0 0 : Int))))
    (hdecEq : dj'.dec = dj.dec)
    (hMem : ∀ j, j ≠ brPtr → j ≠ blockPtr → sP.mem j = s.mem j)
    (hro : sP.ro = false)
    (hbr : BrRel ctx.bd ctx.off ctx.esize ctx.tail brPtr sP dj'.br) :
    Nonempty (JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr sP dj') := by
  have hN2 : 2 ≠ pred := by rintro rfl; rcases hpredCases with h|h|h <;> omega
  have hN5 : 5 ≠ pred := by rintro rfl; rcases hpredCases with h|h|h <;> omega
  have hN6 : 6 ≠ pred := by rintro rfl; rcases hpredCases with h|h|h <;> omega
  have hN7 : 7 ≠ pred := by rintro rfl; rcases hpredCases with h|h|h <;> omega
  have hN8 : 8 ≠ pred := by rintro rfl; rcases hpredCases with h|h|h <;> omega
  have hN21 : 21 ≠ pred := by rintro rfl; rcases hpredCases with h|h|h <;> omega
  have hN27 : 27 ≠ pred := by rintro rfl; rcases hpredCases with h|h|h <;> omega
  have hN33 : 33 ≠ pred := by rintro rfl; rcases hpredCases with h|h|h <;> omega
  have hN37 : 37 ≠ pred := by rintro rfl; rcases hpredCases with h|h|h <;> omega
  have hl2 : sP.locals 2 = some (.ptr infoPtr 0) := by
    rw [hLocals 2 (by decide) (by decide) (by decide) (by decide) (by decide) hN2]; exact i.hl2
  have hl5 : sP.locals 5 = some (.ptr blockPtr 0) := by
    rw [hLocals 5 (by decide) (by decide) (by decide) (by decide) (by decide) hN5]; exact i.hl5
  have hl6 : sP.locals 6 = some (.ptr declkPtr 0) := by
    rw [hLocals 6 (by decide) (by decide) (by decide) (by decide) (by decide) hN6]; exact i.hl6
  have hl7 : sP.locals 7 = some (.ptr tmpPtr 0) := by
    rw [hLocals 7 (by decide) (by decide) (by decide) (by decide) (by decide) hN7]; exact i.hl7
  have hl8 : sP.locals 8 = some (.ptr brPtr 0) := by
    rw [hLocals 8 (by decide) (by decide) (by decide) (by decide) (by decide) hN8]; exact i.hl8
  have hl21 : sP.locals 21 = some (.int ⟨8, false⟩ ctx.c) := by
    rw [hLocals 21 (by decide) (by decide) (by decide) (by decide) (by decide) hN21]; exact i.hl21
  have hl27 : sP.locals 27 = some (.int ⟨8, false⟩ i.bi) := by
    rw [hLocals 27 (by decide) (by decide) (by decide) (by decide) (by decide) hN27]; exact i.hl27
  have hl33 : sP.locals 33 = some (.int ⟨8, false⟩ ctx.qtbl) := by
    rw [hLocals 33 (by decide) (by decide) (by decide) (by decide) (by decide) hN33]; exact i.hl33
  have hbad : ∀ j, j ≠ brPtr → j ≠ blockPtr → sP.mem j = s.mem j := hMem
  have hinfoEq : sP.mem infoPtr = s.mem infoPtr :=
    hMem infoPtr i.hInfoNeBr i.hInfoNeBlk
  have hdecode : sP.mem declkPtr = some dj.dec := by
    rw [hMem declkPtr i.hBrNeDec.symm i.hBlkNeDec.symm]
    exact i.hdec
  obtain ⟨tmpblk, htmpmem, htlen⟩ := i.htmp
  have htmpP : ∃ tmpblk : List UInt8, sP.mem tmpPtr = some tmpblk ∧ tmpblk.length = 512 := by
    refine ⟨tmpblk, ?_, htlen⟩
    rw [hMem tmpPtr i.hBrNeTmp.symm i.hBlkNeTmp.symm]
    exact htmpmem
  have hbaseLenP : base + 64 ≤ dj'.blocks.length := by
    rw [hblocksSet, List.length_set]; exact i.hbaseLen
  refine ⟨{
    bi := i.bi
    hl2 := hl2, hl5 := hl5, hl6 := hl6, hl7 := hl7, hl8 := hl8,
    hl21 := hl21, hl27 := hl27, hl33 := hl33
    hcCases := i.hcCases, hc256 := i.hc256, hbi256 := i.hbi256
    hbase := i.hbase, hbase64 := i.hbase64, hro := hro
    hpd0 := hpd0, hpd1 := hpd1, hpd2 := hpd2
    hblocks := hblocks
    hbaseLen := hbaseLenP
    hdec := by simpa [hdecEq] using hdecode
    hdeclen := by simpa [hdecEq] using i.hdeclen
    htmp := htmpP
    hinfo := by rw [hinfoEq]; exact i.hinfo
    hdata := by rw [hMem ctx.bd i.hBrNeBd.symm i.hBlkNeBd.symm]; exact i.hdata
    hHuffDc := huffInfoHyp_of_same_info i.hHuffDc hinfoEq
    hHuffAc := huffInfoHyp_of_same_info i.hHuffAc hinfoEq
    hbr := hbr
    hInfoNeBr := i.hInfoNeBr, hInfoNeBlk := i.hInfoNeBlk,
    hInfoNeDec := i.hInfoNeDec, hInfoNeTmp := i.hInfoNeTmp,
    hInfoNeBd := i.hInfoNeBd,
    hBrNeBlk := i.hBrNeBlk, hBrNeDec := i.hBrNeDec,
    hBrNeTmp := i.hBrNeTmp, hBrNeBd := i.hBrNeBd,
    hBlkNeDec := i.hBlkNeDec, hBlkNeTmp := i.hBlkNeTmp,
    hBlkNeBd := i.hBlkNeBd, hDecNeTmp := i.hDecNeTmp,
    hDecNeBd := i.hDecNeBd, hTmpNeBd := i.hTmpNeBd }⟩


/-! ## Gate evaluations -/

theorem dc_gate12_false_exs (s : State)
    (hl31 : s.locals 31 = some (.int ⟨32, true⟩ 1)) :
    ExS Gen.prog s dcGate12Stmt .normal s := by
  unfold dcGate12Stmt
  refine ExS.ite ?_ (truthy_boolVal false) ExS.skip
  refine EvE.bin (EvE.var hl31) (EvE.const _) ?_
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]

theorem dc_gate12_ret12_exs (s : State)
    (hl31 : s.locals 31 = some (.int ⟨32, true⟩ 0)) :
    ExS Gen.prog s dcGate12Stmt (.ret (some (.int ⟨32, true⟩ 12))) s := by
  unfold dcGate12Stmt
  refine ExS.ite ?_ (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine EvE.bin (EvE.var hl31) (EvE.const _) ?_
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt, boolVal]

theorem dc_gate14_false_exs (s : State)
    (hl31 : s.locals 31 = some (.int ⟨32, true⟩ 1)) :
    ExS Gen.prog s dcGate14Stmt .normal s := by
  unfold dcGate14Stmt
  refine ExS.ite ?_ (truthy_boolVal false) ExS.skip
  refine EvE.bin (EvE.var hl31) (EvE.const _) ?_
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]

theorem dc_gate14_ret14_exs (s : State)
    (hl31 : s.locals 31 = some (.int ⟨32, true⟩ 0)) :
    ExS Gen.prog s dcGate14Stmt (.ret (some (.int ⟨32, true⟩ 14))) s := by
  unfold dcGate14Stmt
  refine ExS.ite ?_ (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine EvE.bin (EvE.var hl31) (EvE.const _) ?_
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt, boolVal]

theorem dc_sym_cast_u32 (sym : Nat) (hsym256 : sym < 256) :
    evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sym) = .ok (.int ⟨32, false⟩ sym) := by
  simp [evalCast, IntTy.modulus, IntTy.wrap,
    Nat.mod_eq_of_lt (by omega : sym < 4294967296)]

theorem dc_gate13_false_exs (s : State) (sym : Nat)
    (hl28 : s.locals 28 = some (.int ⟨8, false⟩ sym)) (hsymle : sym ≤ 11) :
    ExS Gen.prog s dcGate13Stmt .normal s := by
  unfold dcGate13Stmt
  refine ExS.ite ?_ (truthy_boolVal false) ExS.skip
  refine EvE.bin (EvE.cast (EvE.var hl28) (dc_sym_cast_u32 sym (by omega))) (EvE.const _) ?_
  rw [bin_u32_gt, decide_eq_false (by omega : ¬ sym > 11)]

theorem dc_gate13_ret13_exs (s : State) (sym : Nat)
    (hl28 : s.locals 28 = some (.int ⟨8, false⟩ sym)) (hsymgt : sym > 11) (hsym256 : sym < 256) :
    ExS Gen.prog s dcGate13Stmt (.ret (some (.int ⟨32, true⟩ 13))) s := by
  unfold dcGate13Stmt
  refine ExS.ite ?_ (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine EvE.bin (EvE.cast (EvE.var hl28) (dc_sym_cast_u32 sym hsym256)) (EvE.const _) ?_
  rw [bin_u32_gt, decide_eq_true hsymgt]

theorem dc_symne_false_exs (s : State) (pred : Nat)
    (hl28 : s.locals 28 = some (.int ⟨8, false⟩ 0)) :
    ExS Gen.prog s (dcIteSymNeG pred) .normal s := by
  unfold dcIteSymNeG dcSymNeCond
  refine ExS.ite ?_ (truthy_boolVal false) ExS.skip
  refine EvE.bin (EvE.cast (EvE.var hl28) (dc_sym_cast_u32 0 (by norm_num))) (EvE.const _) ?_
  rw [bin_u32_ne, decide_eq_false (by norm_num : ¬ (0 : Nat) ≠ 0)]

theorem dc_symne_true_exs (s s' : State) (pred sym : Nat) (o : Outcome)
    (hl28 : s.locals 28 = some (.int ⟨8, false⟩ sym)) (hsymne : sym ≠ 0)
    (hsym256 : sym < 256)
    (hInner : ExS Gen.prog s (dcInnerStmtG' pred) o s') :
    ExS Gen.prog s (dcIteSymNeG pred) o s' := by
  unfold dcIteSymNeG dcSymNeCond
  refine ExS.ite ?_ (truthy_boolVal true) hInner
  refine EvE.bin (EvE.cast (EvE.var hl28) (dc_sym_cast_u32 sym hsym256)) (EvE.const _) ?_
  rw [bin_u32_ne, decide_eq_true hsymne]


/-! ## Assembly of the named DC body -/

theorem dc_body_range_error (pred : Nat) (s s1 s2 sI : State)
    (hH : ExS Gen.prog s dcHuffStmt .normal s1)
    (hG12 : ExS Gen.prog s1 dcGate12Stmt .normal s1)
    (h28 : ExS Gen.prog s1 dcSetSymStmt .normal s2)
    (hG13 : ExS Gen.prog s2 dcGate13Stmt .normal s2)
    (hIte : ExS Gen.prog s2 (dcIteSymNeG pred) .normal sI)
    {v : Int}
    (hl : sI.locals pred = some (.int ⟨32,true⟩ (IntTy.wrap ⟨32,true⟩ v)))
    (hr : -2147483648 ≤ v ∧ v ≤ 2147483647)
    (bad : v < -32768 ∨ v > 32767) :
    ∃ t, ExS Gen.prog s (niJpegDecodeDcStmtG pred) (.ret (some (.int ⟨32,true⟩ 13))) t := by
  let t := {sI with locals := sI.locals.upd 25 (.int ⟨32,true⟩ (IntTy.wrap ⟨32,true⟩ v))}
  have hs : ExS Gen.prog sI (dcSet25StmtG pred) .normal t := ExS.set (EvE.var hl)
  have hg := dc_range_gate (s := t) (by rfl) (toInt_wrap_i32_small hr.1 hr.2)
  rw [if_pos bad] at hg
  rw [niJpegDecodeDcStmtG_eq]
  exact ⟨t, ExS.seq hH (ExS.seq hG12 (ExS.seq h28 (ExS.seq hG13
    (ExS.seq hIte (ExS.seq hs (ExS.seq_ret hg))))))⟩

theorem dc_body_normal_asm (pred : Nat) (s s1 s2 sI sP : State)
    (hH : ExS Gen.prog s dcHuffStmt .normal s1)
    (hG12 : ExS Gen.prog s1 dcGate12Stmt .normal s1)
    (h28 : ExS Gen.prog s1 dcSetSymStmt .normal s2)
    (hG13 : ExS Gen.prog s2 dcGate13Stmt .normal s2)
    (hIte : ExS Gen.prog s2 (dcIteSymNeG pred) .normal sI)
    (hTail : ExS Gen.prog sI (.seq (dcSet25StmtG pred) (.seq dcRangeGate dcStoreStmt)) .normal sP) :
    ExS Gen.prog s (niJpegDecodeDcStmtG pred) .normal sP := by
  rw [niJpegDecodeDcStmtG_eq]
  unfold dcBodyG' dcTailAfterGate12G dcTailAfterGate13G
  exact ExS.seq hH (ExS.seq hG12 (ExS.seq h28 (ExS.seq hG13 (ExS.seq hIte hTail))))

theorem dc_body_ret12_asm (pred e : Nat) (s s1 : State)
    (hH : ExS Gen.prog s dcHuffStmt .normal s1)
    (hG12 : ExS Gen.prog s1 dcGate12Stmt (.ret (some (.int ⟨32, true⟩ e))) s1) :
    ExS Gen.prog s (niJpegDecodeDcStmtG pred)
      (.ret (some (.int ⟨32, true⟩ e))) s1 := by
  rw [niJpegDecodeDcStmtG_eq]
  unfold dcBodyG' dcTailAfterGate12G
  refine ExS.seq hH ?_
  exact ExS.seq_ret (a := dcGate12Stmt)
    (b := .seq dcSetSymStmt (dcTailAfterGate13G pred)) hG12

theorem dc_body_ret13_asm (pred e : Nat) (s s1 s2 : State)
    (hH : ExS Gen.prog s dcHuffStmt .normal s1)
    (hG12 : ExS Gen.prog s1 dcGate12Stmt .normal s1)
    (h28 : ExS Gen.prog s1 dcSetSymStmt .normal s2)
    (hG13 : ExS Gen.prog s2 dcGate13Stmt (.ret (some (.int ⟨32, true⟩ e))) s2) :
    ExS Gen.prog s (niJpegDecodeDcStmtG pred)
      (.ret (some (.int ⟨32, true⟩ e))) s2 := by
  rw [niJpegDecodeDcStmtG_eq]
  unfold dcBodyG' dcTailAfterGate12G
  refine ExS.seq hH ?_
  refine ExS.seq hG12 ?_
  refine ExS.seq h28 ?_
  unfold dcTailAfterGate13G
  exact ExS.seq_ret (a := dcGate13Stmt)
    (b := .seq (dcIteSymNeG pred) (.seq (dcSet25StmtG pred) (.seq dcRangeGate dcStoreStmt))) hG13

theorem dc_body_ret14_asm (pred e : Nat) (s s1 s2 sI : State)
    (hH : ExS Gen.prog s dcHuffStmt .normal s1)
    (hG12 : ExS Gen.prog s1 dcGate12Stmt .normal s1)
    (h28 : ExS Gen.prog s1 dcSetSymStmt .normal s2)
    (hG13 : ExS Gen.prog s2 dcGate13Stmt .normal s2)
    (hIte : ExS Gen.prog s2 (dcIteSymNeG pred) (.ret (some (.int ⟨32, true⟩ e))) sI) :
    ExS Gen.prog s (niJpegDecodeDcStmtG pred)
      (.ret (some (.int ⟨32, true⟩ e))) sI := by
  rw [niJpegDecodeDcStmtG_eq]
  unfold dcBodyG' dcTailAfterGate12G
  refine ExS.seq hH ?_
  refine ExS.seq hG12 ?_
  refine ExS.seq h28 ?_
  unfold dcTailAfterGate13G
  refine ExS.seq hG13 ?_
  exact ExS.seq_ret (a := dcIteSymNeG pred)
    (b := .seq (dcSet25StmtG pred) (.seq dcRangeGate dcStoreStmt)) hIte



theorem locals_upd_other_val {l : Locals} {i j : Nat} {v : Val} (h : j ≠ i) :
    l.upd i v j = l j := by
  unfold Locals.upd
  rw [if_neg (show ¬ j = i from h)]

theorem locals_upd_self_val {l : Locals} {i : Nat} {v : Val} :
    l.upd i v i = some v := by
  unfold Locals.upd
  rw [if_pos rfl]

theorem state_upd_locals_other (s : State) (i j : Nat) (v : Val) (h : j ≠ i) :
    ({ s with locals := s.locals.upd i v } : State).locals j = s.locals j := by
  change s.locals.upd i v j = s.locals j
  exact locals_upd_other_val h

theorem state_upd_locals_self (s : State) (i : Nat) (v : Val) :
    ({ s with locals := s.locals.upd i v } : State).locals i = some v :=
  locals_upd_self_val

theorem dcAfterCall_locals_other (s sH : State) (v j : Nat) (h : j ≠ 31) :
    (dcAfterCall s sH v).locals j = s.locals j := by
  unfold dcAfterCall
  exact state_upd_locals_other s 31 j (.int ⟨32, true⟩ v) h

theorem dcAfterCall_locals_31 (s sH : State) (v : Nat) :
    (dcAfterCall s sH v).locals 31 = some (.int ⟨32, true⟩ v) := by
  unfold dcAfterCall
  exact state_upd_locals_self s 31 (.int ⟨32, true⟩ v)

theorem dcAfterCall_mem (s sH : State) (v : Nat) :
    (dcAfterCall s sH v).mem = sH.mem := rfl

theorem dcAfterCall_ro (s sH : State) (v : Nat) :
    (dcAfterCall s sH v).ro = s.ro := rfl

/-- Post-state predictor locals for a block update at component `c`. -/
theorem dc_predictors_post
    (c pred : Nat) (hcCases : c = 0 ∨ c = 1 ∨ c = 2)
    (hpredDef : pred = dcPredLocal c)
    (s sPre sP : State) (dj djPre dj' : DJ) (base : Nat) (pdc q0 : Int)
    (hLocPre22 : 22 ≠ pred → sPre.locals 22 = s.locals 22)
    (hLocPre23 : 23 ≠ pred → sPre.locals 23 = s.locals 23)
    (hLocPre24 : 24 ≠ pred → sPre.locals 24 = s.locals 24)
    (hlpred : sPre.locals pred = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdc)))
    (hlocalsP : sP.locals = sPre.locals.upd 25 (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdc)))
    (hdj' : dj' = dcStoreDJ djPre base pdc q0)
    (hpre0 : djPre.pd0 = if c = 0 then pdc else dj.pd0)
    (hpre1 : djPre.pd1 = if c = 1 then pdc else dj.pd1)
    (hpre2 : djPre.pd2 = if c = 2 then pdc else dj.pd2)
    (hpd0 : s.locals 22 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj.pd0)))
    (hpd1 : s.locals 23 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj.pd1)))
    (hpd2 : s.locals 24 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj.pd2))) :
    sP.locals 22 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj'.pd0)) ∧
    sP.locals 23 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj'.pd1)) ∧
    sP.locals 24 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj'.pd2)) := by
  have hupd : ∀ k, k ≠ 25 → sP.locals k = sPre.locals k := by
    intro k hk
    rw [hlocalsP]
    exact locals_upd_other_val (i := 25) (j := k) hk
  rcases hcCases with hc | hc | hc
  · have hpred22 : pred = 22 := by simp [hpredDef, dcPredLocal, hc]
    have h22 : sP.locals 22 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdc)) := by
      rw [hupd 22 (by decide)]
      simpa [hpred22] using hlpred
    have h23 : sP.locals 23 = s.locals 23 := by
      rw [hupd 23 (by decide)]
      exact hLocPre23 (by omega)
    have h24 : sP.locals 24 = s.locals 24 := by
      rw [hupd 24 (by decide)]
      exact hLocPre24 (by omega)
    have hdj0 : dj'.pd0 = pdc := by
      rw [hdj']; simp [dcStoreDJ, hpre0, hc]
    have hdj1 : dj'.pd1 = dj.pd1 := by
      rw [hdj']; simp [dcStoreDJ, hpre1, hc]
    have hdj2 : dj'.pd2 = dj.pd2 := by
      rw [hdj']; simp [dcStoreDJ, hpre2, hc]
    refine ⟨?_, ?_, ?_⟩
    · rw [h22, hdj0]
    · rw [h23, hdj1]; exact hpd1
    · rw [h24, hdj2]; exact hpd2
  · have hpred23 : pred = 23 := by simp [hpredDef, dcPredLocal, hc]
    have h22 : sP.locals 22 = s.locals 22 := by
      rw [hupd 22 (by decide)]
      exact hLocPre22 (by omega)
    have h23 : sP.locals 23 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdc)) := by
      rw [hupd 23 (by decide)]
      simpa [hpred23] using hlpred
    have h24 : sP.locals 24 = s.locals 24 := by
      rw [hupd 24 (by decide)]
      exact hLocPre24 (by omega)
    have hdj0 : dj'.pd0 = dj.pd0 := by
      rw [hdj']; simp [dcStoreDJ, hpre0, hc]
    have hdj1 : dj'.pd1 = pdc := by
      rw [hdj']; simp [dcStoreDJ, hpre1, hc]
    have hdj2 : dj'.pd2 = dj.pd2 := by
      rw [hdj']; simp [dcStoreDJ, hpre2, hc]
    refine ⟨?_, ?_, ?_⟩
    · rw [h22, hdj0]; exact hpd0
    · rw [h23, hdj1]
    · rw [h24, hdj2]; exact hpd2
  · have hpred24 : pred = 24 := by simp [hpredDef, dcPredLocal, hc]
    have h22 : sP.locals 22 = s.locals 22 := by
      rw [hupd 22 (by decide)]
      exact hLocPre22 (by omega)
    have h23 : sP.locals 23 = s.locals 23 := by
      rw [hupd 23 (by decide)]
      exact hLocPre23 (by omega)
    have h24 : sP.locals 24 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdc)) := by
      rw [hupd 24 (by decide)]
      simpa [hpred24] using hlpred
    have hdj0 : dj'.pd0 = dj.pd0 := by
      rw [hdj']; simp [dcStoreDJ, hpre0, hc]
    have hdj1 : dj'.pd1 = dj.pd1 := by
      rw [hdj']; simp [dcStoreDJ, hpre1, hc]
    have hdj2 : dj'.pd2 = pdc := by
      rw [hdj']; simp [dcStoreDJ, hpre2, hc]
    refine ⟨?_, ?_, ?_⟩
    · rw [h22, hdj0]; exact hpd0
    · rw [h23, hdj1]; exact hpd1
    · rw [h24, hdj2]

end NANO.C.Proofs
