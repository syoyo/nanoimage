/-
  Shared concrete state/context invariants for JPEG block refinement.

  Local 33 carries the component's quant-table selector as a `u8`
  (`info[32 + sof_idx]`), so the quantizer load uses byte offset
  `39 + qtbl * 64 + k`.  The bit-reader model is the offset-0 `jbrBlockV`
  interface currently exposed by `NiJpegBrGetBits` / `NiJpegAcRefine`.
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
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeBlock
import NANO.C.Proofs.NiJpegHuffman
import NANO.C.Proofs.NiJpegHuffmanTop
import NANO.C.Proofs.NiJpegBlockWords
import NANO.C.Proofs.NiJpegBlockDc
import NANO.C.Proofs.NiJpegBrOffset

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Static information about one block decode (info block, scan payload,
    quantizer and Huffman selectors). -/
structure JpegBlockCtx where
  st : JpegSt
  ent : List UInt8
  esize : Nat
  qtbl : Nat
  c : Nat
  infoBlk : List UInt8
  bd : Nat
  off : Nat
  tail : List UInt8
  dataBlk : List UInt8
  dcTbl : Nat
  acTbl : Nat
  acSel : Nat
  hInfoLen : 3328 ≤ infoBlk.length
  hEntLen : esize ≤ ent.length
  hEsize64 : esize < 18446744073709551616
  hBdLt : bd < 4294967296
  hOff32 : off < 4294967295
  hDrop : dataBlk.drop off = ent
  hFullLe : off + esize ≤ dataBlk.length
  hQtblLt : qtbl < 4
  hQuantByte : ∀ i, i < 64 →
    byteAt infoBlk (39 + qtbl * 64 + i) = (st.quant.getD qtbl []).getD i 0
  hQuantLt : ∀ i, i < 64 → (st.quant.getD qtbl []).getD i 0 < 256
  hDcTblLt : dcTbl < 256
  hDcTblLe : dcTbl ≤ 7
  hc3 : c < 3
  hDcTblByte : byteAt infoBlk (3316 + c) = dcTbl
  hAcSelLt : acSel < 256
  hAcSelByte : byteAt infoBlk (3319 + c) = acSel
  hAcTblEq : acTbl = 4 + acSel
  hAcTblLe : acTbl ≤ 7

/-- Relation between a machine bit-reader block at `brPtr` and the spec
    `JBr` carried in `dj.br`.  The `value`/`sym` bytes are included so that
    call lemmas can decompose the machine block, but the spec `JBr` only reads
    `bytePos`, `bitbuf`, `bitcount`. -/
structure BrRel (bd off esize : Nat) (tail : List UInt8) (brPtr : Nat)
    (s : State) (br : JBr) : Type where
  bp : Nat
  bb : Nat
  bc : Nat
  saw : Nat
  val : Nat
  sym : Nat
  hbr : br = { bytePos := bp, bitbuf := bb, bitcount := bc }
  hmem : s.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail)
  hbp : bp ≤ esize
  hbc : bc ≤ 31
  hbb : bb < 2 ^ bc
  hval : val < 4294967296
  hsym : sym < 256
  hsaw : saw < 4294967296

/-- Concrete block-stage invariant shared by DC, AC and IDCT. -/
structure JpegStageInv (ctx : JpegBlockCtx) (base infoPtr blockPtr brPtr declkPtr tmpPtr : Nat)
    (s : State) (dj : DJ) : Type where
  bi : Nat
  hl2 : s.locals 2 = some (.ptr infoPtr 0)
  hl5 : s.locals 5 = some (.ptr blockPtr 0)
  hl6 : s.locals 6 = some (.ptr declkPtr 0)
  hl7 : s.locals 7 = some (.ptr tmpPtr 0)
  hl8 : s.locals 8 = some (.ptr brPtr 0)
  hl21 : s.locals 21 = some (.int ⟨8, false⟩ ctx.c)
  hl27 : s.locals 27 = some (.int ⟨8, false⟩ bi)
  hl33 : s.locals 33 = some (.int ⟨8, false⟩ ctx.qtbl)
  hcCases : ctx.c = 0 ∨ ctx.c = 1 ∨ ctx.c = 2
  hc256 : ctx.c < 256
  hbi256 : bi < 256
  hbase : base = (ctx.c * 4 + bi) * 64
  hbase64 : base + 64 < 18446744073709551616
  hro : s.ro = false
  hpd0 : s.locals 22 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj.pd0))
  hpd1 : s.locals 23 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj.pd1))
  hpd2 : s.locals 24 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj.pd2))
  hblocks : s.mem blockPtr = some (jpegBlockWordsBytes dj.blocks)
  hbaseLen : base + 64 ≤ dj.blocks.length
  hdec : s.mem declkPtr = some dj.dec
  hdeclen : base + 64 ≤ dj.dec.length
  htmp : ∃ tmpblk : List UInt8, s.mem tmpPtr = some tmpblk ∧ tmpblk.length = 512
  hinfo : s.mem infoPtr = some ctx.infoBlk
  hdata : s.mem ctx.bd = some ctx.dataBlk
  hHuffDc : HuffInfoHyp s.mem infoPtr ctx.st ctx.dcTbl
  hHuffAc : HuffInfoHyp s.mem infoPtr ctx.st ctx.acTbl
  hbr : BrRel ctx.bd ctx.off ctx.esize ctx.tail brPtr s dj.br
  hInfoNeBr : infoPtr ≠ brPtr
  hInfoNeBlk : infoPtr ≠ blockPtr
  hInfoNeDec : infoPtr ≠ declkPtr
  hInfoNeTmp : infoPtr ≠ tmpPtr
  hInfoNeBd : infoPtr ≠ ctx.bd
  hBrNeBlk : brPtr ≠ blockPtr
  hBrNeDec : brPtr ≠ declkPtr
  hBrNeTmp : brPtr ≠ tmpPtr
  hBrNeBd : brPtr ≠ ctx.bd
  hBlkNeDec : blockPtr ≠ declkPtr
  hBlkNeTmp : blockPtr ≠ tmpPtr
  hBlkNeBd : blockPtr ≠ ctx.bd
  hDecNeTmp : declkPtr ≠ tmpPtr
  hDecNeBd : declkPtr ≠ ctx.bd
  hTmpNeBd : tmpPtr ≠ ctx.bd

/-- Propositional wrapper around `JpegStageInv` (which carries the block-index
    data field `bi`). -/
def JpegStageInvP (ctx : JpegBlockCtx) (base infoPtr blockPtr brPtr declkPtr tmpPtr : Nat)
    (s : State) (dj : DJ) : Prop :=
  Nonempty (JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj)

/-- Component predictor local index. -/
def dcPredLocal (c : Nat) : Nat :=
  if c = 0 then 22 else if c = 1 then 23 else 24

theorem dcPredLocal_eq (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    dcPredLocal c = if c = 0 then 22 else if c = 1 then 23 else 24 := by
  rfl

/-- Signed range hypotheses needed only for the DC arithmetic of one block. -/
structure DcSignedRanges (dj : DJ) (c : Nat) : Prop where
  pdRange : -2147483648 ≤ jpegPd dj c ∧ jpegPd dj c ≤ 2147483647
  sumRange : ∀ e : Int, -2047 ≤ e → e ≤ 2047 →
    -2147483648 ≤ jpegPd dj c + e ∧ jpegPd dj c + e ≤ 2147483647
  prodRange : ∀ e : Int, -2047 ≤ e → e ≤ 2047 → ∀ q : Int,
    0 ≤ q → q < 256 →
      -2147483648 ≤ (jpegPd dj c + e) * q ∧
      (jpegPd dj c + e) * q ≤ 2147483647

/-- Component-general quantizer load at `39 + qtbl*64`, with local 33 being a
    `u8` quant-table selector. -/
theorem dc_quant_load_ev_g (s : State) (infoPtr : Nat) (infoBlk : List UInt8)
    (qtbl q0 : Nat)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl33 : s.locals 33 = some (.int ⟨8, false⟩ qtbl))
    (hinfo : s.mem infoPtr = some infoBlk)
    (hlen : 39 + qtbl * 64 + 1 ≤ infoBlk.length)
    (hbyte : byteAt infoBlk (39 + qtbl * 64) = q0)
    (hqLt : q0 < 256) :
    EvE Gen.prog s
      (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1))
      (.int ⟨8, false⟩ q0) := by
  have hf : EvE Gen.prog s (.field (.var 2) 39) (.ptr infoPtr 39) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hle : 39 + qtbl * 64 + 1 ≤ infoBlk.length := hlen
  have hi1 : EvE Gen.prog s
      (.index (.field (.var 2) 39) (.var 33) 64)
      (.ptr infoPtr (39 + qtbl * 64)) := by
    refine EvE.index (t := ⟨8, false⟩) (i := qtbl) hf (EvE.var hl33) ?_
    simp only [IntTy.signed, Bool.false_eq_true, ite_false]
    simp [ptrAddN, hinfo, show 39 + qtbl * 64 ≤ infoBlk.length by omega]
  have hconst : EvE Gen.prog s (.const (.int ⟨32, true⟩ 0))
      (.int ⟨32, true⟩ 0) := EvE.const _
  have hzero : IntTy.toInt ⟨32, true⟩ 0 = (0 : Int) := rfl
  have hi2 : EvE Gen.prog s
      (.index (.index (.field (.var 2) 39) (.var 33) 64)
        (.const (.int ⟨32, true⟩ 0)) 1)
      (.ptr infoPtr (39 + qtbl * 64)) := by
    refine EvE.index (t := ⟨32, true⟩) (i := 0) hi1 hconst ?_
    have hq : (0 : Int) ≤ (qtbl : Int) := by exact_mod_cast Nat.zero_le qtbl
    have hbaseLe : ((39 + qtbl * 64 : Nat) : Int) ≤ (infoBlk.length : Int) := by
      exact_mod_cast (by omega : 39 + qtbl * 64 ≤ infoBlk.length)
    have hsum : (39 : Int) + (qtbl : Int) * 64 + IntTy.toInt ⟨32, true⟩ 0 =
        ((39 + qtbl * 64 : Nat) : Int) := by
      simp [IntTy.toInt]
    have hcond : 0 ≤ (39 : Int) + (qtbl : Int) * 64 + IntTy.toInt ⟨32, true⟩ 0 ∧
        (39 : Int) + (qtbl : Int) * 64 + IntTy.toInt ⟨32, true⟩ 0 ≤
          (infoBlk.length : Int) := by
      constructor <;> rw [hsum] <;> omega
    have hnat : Int.toNat ((39 + qtbl * 64 : Nat) : Int) = 39 + qtbl * 64 :=
      Int.toNat_natCast _
    have hcond2 : 0 ≤ (39 : Int) + (qtbl : Int) * 64 ∧
        (39 : Int) + (qtbl : Int) * 64 ≤ (infoBlk.length : Int) := by
      constructor <;> omega
    simp [ptrAdd, hinfo, hcond, hcond2, hsum, hnat]
    have hsum2 : (39 : Int) + (qtbl : Int) * 64 = ((39 + qtbl * 64 : Nat) : Int) := by
      norm_num
    rw [hsum2]
    exact hnat
  refine EvE.load hi2 ?_
  have hl := load_u8_at s.mem infoPtr (39 + qtbl * 64) infoBlk hinfo (by omega)
  rw [hbyte] at hl
  exact hl

end NANO.C.Proofs
