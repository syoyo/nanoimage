/-
  Stage bridge lemmas: zeroed-block stage invariant, AC done invariant,
  AC-loop wrapped-block preservation, and exact block-word/IDCT helpers.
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
import NANO.C.Proofs.NiJpegDecodeBlock
import NANO.C.Proofs.NiJpegDecodeBlockCompose
import NANO.C.Proofs.NiJpegDecodeRowExact
import NANO.C.Proofs.NiJpegAcRefine
import NANO.C.Proofs.NiJpegBlockCtx
import NANO.C.Proofs.NiJpegBlockDc
import NANO.C.Proofs.NiJpegBlockDcRefine
import NANO.C.Proofs.NiJpegBlockDcMatch
import NANO.C.Proofs.NiJpegBlockWords
import NANO.C.Proofs.NiJpegBlockIdct
import NANO.C.Proofs.NiJpegBlockFacts

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

theorem upd_ne_val {l : Locals} (i j : Nat) (v : Val) (h : j ≠ i) :
    (l.upd i v) j = l j := by
  unfold Locals.upd
  simp [h]

theorem upd_self_val {l : Locals} (i : Nat) (v : Val) :
    (l.upd i v) i = some v := by
  unfold Locals.upd
  simp

theorem bridge_mem_upd_other (m : Mem) (b a : Nat) (x : Block) (h : a ≠ b) :
    (m.upd b x) a = m a := by
  unfold Mem.upd
  simp [h]

def brRel_same_mem {bd off esize : Nat} {tail : List UInt8} {brPtr : Nat}
    {s s' : State} {br : JBr} (hmem : s'.mem = s.mem)
    (b : BrRel bd off esize tail brPtr s br) :
    BrRel bd off esize tail brPtr s' br := by
  refine {
    bp := b.bp, bb := b.bb, bc := b.bc, saw := b.saw, val := b.val, sym := b.sym
    hbr := b.hbr
    hmem := ?_
    hbp := b.hbp, hbc := b.hbc, hbb := b.hbb
    hval := b.hval, hsym := b.hsym, hsaw := b.hsaw }
  rw [hmem]
  exact b.hmem

/-! ### AC loop wrapped-range preservation -/

theorem jpegAcLoop_wrapped
    (st : JpegSt) (ent : List UInt8) (esize qtbl base acTbl : Nat)
    (fuel k : Nat) (dj : DJ)
    (hlen : base + 64 ≤ dj.blocks.length)
    (hw : JpegRangeWrapped dj.blocks base) :
    match jpegAcLoop st ent esize qtbl base acTbl fuel k dj with
    | .ok djF =>
        JpegRangeWrapped djF.blocks base ∧ base + 64 ≤ djF.blocks.length
    | .error _ => True := by
  induction fuel generalizing k dj with
  | zero =>
      rw [jpegAcLoop_zero]
      trivial
  | succ n ih =>
      rw [jpegAcLoop_succ]
      by_cases hk : k ≥ 64
      · rw [if_pos hk]
        exact ⟨hw, hlen⟩
      · rw [if_neg hk]
        cases hH : jpegHuffDecode ent esize st acTbl dj.br with
        | none =>
            simp [hH]
        | some p =>
            rcases p with ⟨sym, br1⟩
            simp only [hH]
            by_cases hs0 : sym = 0
            · rw [if_pos hs0]
              exact ⟨hw, hlen⟩
            · rw [if_neg hs0]
              by_cases hz : sym = 0xF0
              · rw [if_pos hz]
                exact ih (k + 16) { dj with br := br1 } hlen hw
              · rw [if_neg hz]
                by_cases hbad :
                    (let run := sym / 16
                     let sz := sym % 16
                     let k := k + run
                     k ≥ 64 ∨ sz = 0 ∨ sz > 10)
                · rw [if_pos hbad]
                  trivial
                · rw [if_neg hbad]
                  cases hg : jpegGetBits ent esize (sym % 16)
                      { dj with br := br1 }.br with
                  | none =>
                      simp [hg]
                  | some q =>
                      rcases q with ⟨bval, br2⟩
                      simp only [hg]
                      let k1 := k + sym / 16
                      let w := jpegExtend bval (sym % 16) *
                        ((st.quant.getD qtbl []).getD k1 0 : Int)
                      let dj2 : DJ := { dj with
                        br := br2,
                        blocks := dj.blocks.set (base + jpegZigzagAt k1) (jpegWrapI16 w) }
                      have hzlt : jpegZigzagAt k1 < 64 := jpegZigzagAt_lt64 k1
                      have hlen2 : base + 64 ≤ dj2.blocks.length := by
                        dsimp [dj2]
                        rw [List.length_set]
                        exact hlen
                      have hw2 : JpegRangeWrapped dj2.blocks base := by
                        dsimp [dj2]
                        exact jpegRangeWrapped_set dj.blocks base hlen hw
                          (jpegZigzagAt k1) hzlt w
                      exact ih (k + sym / 16 + 1) dj2 hlen2 hw2

/-! ### Stage update by setting a low local (26) -/

def stage_set26 (ctx : JpegBlockCtx) (base infoPtr blockPtr brPtr declkPtr tmpPtr : Nat)
    (s : State) (dj : DJ)
    (i : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj) :
    JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr
      { s with locals := s.locals.upd 26 (.int ⟨32, false⟩ 1) } dj := by
  have hbr26 : BrRel ctx.bd ctx.off ctx.esize ctx.tail brPtr
      { s with locals := s.locals.upd 26 (.int ⟨32, false⟩ 1) } dj.br :=
    brRel_same_mem (s := s) (s' := { s with locals := s.locals.upd 26 (.int ⟨32, false⟩ 1) })
      (by rfl) i.hbr
  refine {
    bi := i.bi
    hl2 := ?_, hl5 := ?_, hl6 := ?_, hl7 := ?_, hl8 := ?_
    hl21 := ?_, hl27 := ?_, hl33 := ?_
    hcCases := i.hcCases, hc256 := i.hc256, hbi256 := i.hbi256
    hbase := i.hbase, hbase64 := i.hbase64, hro := i.hro
    hpd0 := ?_, hpd1 := ?_, hpd2 := ?_
    hblocks := i.hblocks, hbaseLen := i.hbaseLen
    hdec := i.hdec, hdeclen := i.hdeclen, htmp := i.htmp
    hinfo := i.hinfo, hdata := i.hdata
    hHuffDc := i.hHuffDc, hHuffAc := i.hHuffAc, hbr := hbr26
    hInfoNeBr := i.hInfoNeBr, hInfoNeBlk := i.hInfoNeBlk
    hInfoNeDec := i.hInfoNeDec, hInfoNeTmp := i.hInfoNeTmp
    hInfoNeBd := i.hInfoNeBd
    hBrNeBlk := i.hBrNeBlk, hBrNeDec := i.hBrNeDec
    hBrNeTmp := i.hBrNeTmp, hBrNeBd := i.hBrNeBd
    hBlkNeDec := i.hBlkNeDec, hBlkNeTmp := i.hBlkNeTmp
    hBlkNeBd := i.hBlkNeBd, hDecNeTmp := i.hDecNeTmp
    hDecNeBd := i.hDecNeBd, hTmpNeBd := i.hTmpNeBd }
  · change (s.locals.upd 26 (.int ⟨32, false⟩ 1)) 2 = _; rw [upd_ne_val 26 2 _ (by decide)]; exact i.hl2
  · change (s.locals.upd 26 (.int ⟨32, false⟩ 1)) 5 = _; rw [upd_ne_val 26 5 _ (by decide)]; exact i.hl5
  · change (s.locals.upd 26 (.int ⟨32, false⟩ 1)) 6 = _; rw [upd_ne_val 26 6 _ (by decide)]; exact i.hl6
  · change (s.locals.upd 26 (.int ⟨32, false⟩ 1)) 7 = _; rw [upd_ne_val 26 7 _ (by decide)]; exact i.hl7
  · change (s.locals.upd 26 (.int ⟨32, false⟩ 1)) 8 = _; rw [upd_ne_val 26 8 _ (by decide)]; exact i.hl8
  · change (s.locals.upd 26 (.int ⟨32, false⟩ 1)) 21 = _; rw [upd_ne_val 26 21 _ (by decide)]; exact i.hl21
  · change (s.locals.upd 26 (.int ⟨32, false⟩ 1)) 27 = _; rw [upd_ne_val 26 27 _ (by decide)]; exact i.hl27
  · change (s.locals.upd 26 (.int ⟨32, false⟩ 1)) 33 = _; rw [upd_ne_val 26 33 _ (by decide)]; exact i.hl33
  · change (s.locals.upd 26 (.int ⟨32, false⟩ 1)) 22 = _; rw [upd_ne_val 26 22 _ (by decide)]; exact i.hpd0
  · change (s.locals.upd 26 (.int ⟨32, false⟩ 1)) 23 = _; rw [upd_ne_val 26 23 _ (by decide)]; exact i.hpd1
  · change (s.locals.upd 26 (.int ⟨32, false⟩ 1)) 24 = _; rw [upd_ne_val 26 24 _ (by decide)]; exact i.hpd2

/-! ### Stage invariant after base-address store and zeroing -/

theorem mcuPostZero_locals_ne (s : State) (base bp : Nat) (blk : List UInt8)
    (j : Nat) (hj37 : j ≠ 37) (hj26 : j ≠ 26) :
    (mcuPostZero s base bp blk).locals j = s.locals j := by
  dsimp [mcuPostZero, zblkFinal]
  rw [upd_ne_val 26 j _ hj26, upd_ne_val 26 j _ hj26, upd_ne_val 37 j _ hj37]

theorem mcuPostZero_locals37 (s : State) (base bp : Nat) (blk : List UInt8) :
    (mcuPostZero s base bp blk).locals 37 = some (.int ⟨64, false⟩ base) := by
  dsimp [mcuPostZero, zblkFinal]
  rw [upd_ne_val 26 37 _ (by decide)]
  exact (upd_self_val (l := s.locals) 37 (.int ⟨64, false⟩ base))

theorem mcuPostZero_mem_ne (s : State) (base bp : Nat) (blk : List UInt8)
    (a : Nat) (ha : a ≠ bp) :
    (mcuPostZero s base bp blk).mem a = s.mem a := by
  dsimp [mcuPostZero, zblkFinal]
  exact bridge_mem_upd_other s.mem bp a (zblkBytes blk base 0 (64 - 0)) ha

def stage_after_zero
    (ctx : JpegBlockCtx) (base infoPtr blockPtr brPtr declkPtr tmpPtr : Nat)
    (s : State) (dj : DJ)
    (i : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj) :
    JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr
      (mcuPostZero s base blockPtr (jpegBlockWordsBytes dj.blocks))
      (jpegZeroDJ dj base) := by
  let blk := jpegBlockWordsBytes dj.blocks
  let sZ := mcuPostZero s base blockPtr blk
  let ws := dj.blocks
  have hzbytes : zblkBytes blk base 0 64 =
      jpegBlockWordsBytes (jpegZeroedBlocks dj base) := by
    have hlenz : base + 0 + 64 ≤ ws.length := by
      change base + 0 + 64 ≤ dj.blocks.length
      have := i.hbaseLen; omega
    rw [zblkBytes_eq_jpegBlockWordsBytes ws base 0 64 hlenz]
    have hz : jpegZeroAt ws (base + 0) 64 = jpegZeroedBlocks dj base := by
      rw [Nat.add_zero, jpegZeroedBlocks_eq_foldl dj base]
      simpa [ws] using jpegZeroAt64_eq_zeroBlock dj.blocks base
    rw [hz]
  have hlocZ : ∀ j, j ≠ 37 → j ≠ 26 → sZ.locals j = s.locals j :=
    fun j h37 h26 => mcuPostZero_locals_ne s base blockPtr blk j h37 h26
  have hmemZ : ∀ a, a ≠ blockPtr → sZ.mem a = s.mem a :=
    fun a ha => mcuPostZero_mem_ne s base blockPtr blk a ha
  have hblocksZ : sZ.mem blockPtr =
      some (jpegBlockWordsBytes (jpegZeroedBlocks dj base)) := by
    have hbase : sZ.mem blockPtr = some (zblkBytes blk base 0 64) := by
      dsimp [sZ, mcuPostZero, zblkFinal]
      rw [Mem.upd_same]
    rw [hbase]
    exact congrArg some hzbytes
  have hmemDecl : sZ.mem declkPtr = some (jpegZeroDJ dj base).dec := by
    rw [jpegZeroDJ_dec]
    rw [hmemZ declkPtr (Ne.symm i.hBlkNeDec)]
    exact i.hdec
  have hdeclenZ : base + 64 ≤ (jpegZeroDJ dj base).dec.length := by
    rw [jpegZeroDJ_dec]
    exact i.hdeclen
  have hlenZblocks : (jpegZeroDJ dj base).blocks.length = dj.blocks.length := by
    rw [jpegZeroDJ_blocks, jpegZeroedBlocks_length]
  have hdjZblocks : (jpegZeroDJ dj base).blocks = jpegZeroedBlocks dj base :=
    jpegZeroDJ_blocks dj base
  have hmemTmp : ∃ tb, sZ.mem tmpPtr = some tb ∧ tb.length = 512 := by
    rcases i.htmp with ⟨tmpblk, htmpmem, htlen⟩
    refine ⟨tmpblk, ?_, htlen⟩
    rw [hmemZ tmpPtr (Ne.symm i.hBlkNeTmp)]
    exact htmpmem
  have hmemInfo : sZ.mem infoPtr = some ctx.infoBlk := by
    rw [hmemZ infoPtr i.hInfoNeBlk]
    exact i.hinfo
  have hmemData : sZ.mem ctx.bd = some ctx.dataBlk := by
    rw [hmemZ ctx.bd (Ne.symm i.hBlkNeBd)]
    exact i.hdata
  have hinfoEq : sZ.mem infoPtr = s.mem infoPtr :=
    hmemZ infoPtr i.hInfoNeBlk
  let b := i.hbr
  have hdjZbr : (jpegZeroDJ dj base).br = dj.br := by rw [jpegZeroDJ_br]
  have hbrZ : BrRel ctx.bd ctx.off ctx.esize ctx.tail brPtr sZ (jpegZeroDJ dj base).br := by
    refine {
      bp := b.bp, bb := b.bb, bc := b.bc, saw := b.saw, val := b.val, sym := b.sym
      hbr := by rw [hdjZbr]; exact b.hbr
      hmem := ?_
      hbp := b.hbp, hbc := b.hbc, hbb := b.hbb
      hval := b.hval, hsym := b.hsym, hsaw := b.hsaw }
    rw [hmemZ brPtr i.hBrNeBlk]
    exact b.hmem
  have hroZ : sZ.ro = false := by
    have hroEq : sZ.ro = s.ro := by
      dsimp [sZ, mcuPostZero, zblkFinal]
    exact hroEq.trans i.hro
  exact {
    bi := i.bi
    hl2 := (hlocZ 2 (by decide) (by decide)).trans i.hl2
    hl5 := (hlocZ 5 (by decide) (by decide)).trans i.hl5
    hl6 := (hlocZ 6 (by decide) (by decide)).trans i.hl6
    hl7 := (hlocZ 7 (by decide) (by decide)).trans i.hl7
    hl8 := (hlocZ 8 (by decide) (by decide)).trans i.hl8
    hl21 := (hlocZ 21 (by decide) (by decide)).trans i.hl21
    hl27 := (hlocZ 27 (by decide) (by decide)).trans i.hl27
    hl33 := (hlocZ 33 (by decide) (by decide)).trans i.hl33
    hcCases := i.hcCases, hc256 := i.hc256, hbi256 := i.hbi256
    hbase := i.hbase, hbase64 := i.hbase64, hro := hroZ
    hpd0 := (hlocZ 22 (by decide) (by decide)).trans i.hpd0
    hpd1 := (hlocZ 23 (by decide) (by decide)).trans i.hpd1
    hpd2 := (hlocZ 24 (by decide) (by decide)).trans i.hpd2
    hblocks := by rw [hdjZblocks]; exact hblocksZ
    hbaseLen := by rw [hlenZblocks]; exact i.hbaseLen
    hdec := hmemDecl, hdeclen := hdeclenZ
    htmp := hmemTmp, hinfo := hmemInfo, hdata := hmemData
    hHuffDc := huffInfoHyp_of_same_info i.hHuffDc hinfoEq
    hHuffAc := huffInfoHyp_of_same_info i.hHuffAc hinfoEq
    hbr := hbrZ
    hInfoNeBr := i.hInfoNeBr, hInfoNeBlk := i.hInfoNeBlk
    hInfoNeDec := i.hInfoNeDec, hInfoNeTmp := i.hInfoNeTmp
    hInfoNeBd := i.hInfoNeBd
    hBrNeBlk := i.hBrNeBlk, hBrNeDec := i.hBrNeDec
    hBrNeTmp := i.hBrNeTmp, hBrNeBd := i.hBrNeBd
    hBlkNeDec := i.hBlkNeDec, hBlkNeTmp := i.hBlkNeTmp
    hBlkNeBd := i.hBlkNeBd, hDecNeTmp := i.hDecNeTmp
    hDecNeBd := i.hDecNeBd, hTmpNeBd := i.hTmpNeBd }

/-! ### AcDoneInv from a stage invariant -/

def acDoneInv_of_stage
    (ctx : JpegBlockCtx) (base infoPtr blockPtr brPtr declkPtr tmpPtr : Nat)
    (s : State) (dj : DJ)
    (i : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj)
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ 1))
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base)) :
    AcDoneInv ctx.st ctx.ent ctx.esize ctx.qtbl base ctx.acTbl ctx.c
      infoPtr blockPtr brPtr 1 s dj := by
  let b := i.hbr
  have hinfoLen : 3320 + ctx.c ≤ ctx.infoBlk.length := by
    have := ctx.hInfoLen; have := ctx.hc3; omega
  exact {
    inv := {
      hl2 := i.hl2, hl5 := i.hl5, hl8 := i.hl8, hl21 := i.hl21
      hl26 := hl26
      qtbl := ctx.qtbl, hqtblLt := ctx.hQtblLt, hl33 := i.hl33
      hl37 := hl37, hro := i.hro
      blk := jpegBlockWordsBytes dj.blocks, hblk := i.hblocks
      off := ctx.off, bd := ctx.bd, esize := ctx.esize
      bp := b.bp, bb := b.bb, bc := b.bc, saw := b.saw, val := b.val, sym := b.sym
      tail := ctx.tail
      hbr := by simpa [b] using b.hmem
      infoBlk := ctx.infoBlk, hinfo := i.hinfo }
    hblocks := rfl
    hbaseLen := i.hbaseLen
    hbase64 := i.hbase64
    hbr := b.hbr
    hqtbl := rfl
    infoLen := hinfoLen
    acSel := ctx.acSel
    hacSelByte := ctx.hAcSelByte
    hacSelLt := ctx.hAcSelLt
    hacTblEq := ctx.hAcTblEq
    hacTblLe := ctx.hAcTblLe
    hHuff := i.hHuffAc
    infoNeBr := i.hInfoNeBr
    infoNeBlk := i.hInfoNeBlk
    brNeBlk := i.hBrNeBlk
    hesEq := rfl
    hbd := ctx.hBdLt
    hoff32 := ctx.hOff32
    hbdne := i.hBrNeBd.symm
    bdNeBlk := i.hBlkNeBd.symm
    data := ctx.dataBlk
    hmdata := i.hdata
    hdrop := ctx.hDrop
    hfullLe := ctx.hFullLe
    hsizeLe := ctx.hEntLen
    hsize64 := ctx.hEsize64
    hsaw := b.hsaw
    hbp := b.hbp
    hbc := b.hbc
    hbbpow := b.hbb
    hval := b.hval
    hsym := b.hsym
    hquantByte := ctx.hQuantByte
    hquantLt := ctx.hQuantLt
    decPtr := declkPtr
    tmpPtr := tmpPtr
    hl6 := i.hl6, hl7 := i.hl7
    hl22 := i.hpd0, hl23 := i.hpd1, hl24 := i.hpd2
    hdeclen := i.hdeclen
    hmDec := i.hdec
    hmTmp := i.htmp
    decNeBr := i.hBrNeDec.symm
    decNeBlk := i.hBlkNeDec.symm
    tmpNeBr := i.hBrNeTmp.symm
    tmpNeBlk := i.hBlkNeTmp.symm }


/-! ### Decomposing `jpegDecodeBlock` into its DC and AC stages -/

theorem jpegDecodeBlock_eq_stages
    (st : JpegSt) (ent : List UInt8) (esize : Nat) (dj : DJ)
    (c base qtbl dcTbl acTbl : Nat) :
    jpegDecodeBlock st ent esize dj c base qtbl dcTbl acTbl =
      match jpegDecodeDc st ent esize (jpegZeroDJ dj base) c base qtbl dcTbl with
      | .error e => .error e
      | .ok dj1 =>
        match jpegAcLoop st ent esize qtbl base acTbl 128 1 dj1 with
        | .error e => .error e
        | .ok dj2 =>
          let inp := (List.range 64).map (fun i => dj2.blocks.getD (base + i) 0)
          let out := jpegIdct inp
          let dec := (List.range 64).foldl (fun b i => b.set (base + i) (out.getD i 0)) dj2.dec
          .ok { dj2 with dec := dec } := by
  unfold jpegDecodeBlock jpegDecodeDc
  rw [jpegZeroDJ_eq_foldl]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExcept.throw, MonadExceptOf.throw]
  cases hH : jpegHuffDecode ent esize st dcTbl dj.br with
  | none => simp [hH]
  | some p =>
    rcases p with ⟨sym, br1⟩
    simp only [hH]
    by_cases hgt : sym > 11
    · simp [hgt]
    · have hgtn : ¬ sym > 11 := hgt
      simp [hgtn]
      by_cases h0 : sym = 0
      · simp [h0]
        split_ifs <;> simp only <;> split <;> simp_all
      · have h0n : sym ≠ 0 := h0
        simp [h0n]
        cases hG : jpegGetBits ent esize sym br1 with
        | none => simp [hG]
        | some q =>
          rcases q with ⟨bval, br2⟩
          simp [hG]
          split_ifs <;> simp only <;> split <;> simp_all


/-! ### Point-memory BrRel update and post-IDCT stage -/

def brRel_same_point {bd off esize : Nat} {tail : List UInt8} {brPtr : Nat}
    {s s' : State} {br : JBr} (hmem : s'.mem brPtr = s.mem brPtr)
    (b : BrRel bd off esize tail brPtr s br) :
    BrRel bd off esize tail brPtr s' br := by
  refine {
    bp := b.bp, bb := b.bb, bc := b.bc, saw := b.saw, val := b.val, sym := b.sym
    hbr := b.hbr
    hmem := ?_
    hbp := b.hbp, hbc := b.hbc, hbb := b.hbb
    hval := b.hval, hsym := b.hsym, hsaw := b.hsaw }
  rw [hmem]
  exact b.hmem

def stage_of_idct
    (ctx : JpegBlockCtx) (base infoPtr blockPtr brPtr declkPtr tmpPtr : Nat)
    (sAc sFinal : State) (djAc dj' : DJ) (tmpEnc : List UInt8)
    (i : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr sAc djAc)
    (hblocksEq : dj'.blocks = djAc.blocks)
    (hbrEq : dj'.br = djAc.br)
    (hp0eq : dj'.pd0 = djAc.pd0)
    (hp1eq : dj'.pd1 = djAc.pd1)
    (hp2eq : dj'.pd2 = djAc.pd2)
    (hloc : sFinal.locals = sAc.locals)
    (hroEq : sFinal.ro = sAc.ro)
    (hmemBlock : sFinal.mem blockPtr = sAc.mem blockPtr)
    (hmemDec : sFinal.mem declkPtr = some dj'.dec)
    (hdeclen : base + 64 ≤ dj'.dec.length)
    (hmemTmp : sFinal.mem tmpPtr = some tmpEnc)
    (htmpEncLen : tmpEnc.length = 512)
    (hmemInfo : sFinal.mem infoPtr = sAc.mem infoPtr)
    (hmemData : sFinal.mem ctx.bd = sAc.mem ctx.bd)
    (hmemBr : sFinal.mem brPtr = sAc.mem brPtr) :
    JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr sFinal dj' := by
  have hl2 : sFinal.locals 2 = sAc.locals 2 := by rw [hloc]
  have hl5 : sFinal.locals 5 = sAc.locals 5 := by rw [hloc]
  have hl6 : sFinal.locals 6 = sAc.locals 6 := by rw [hloc]
  have hl7 : sFinal.locals 7 = sAc.locals 7 := by rw [hloc]
  have hl8 : sFinal.locals 8 = sAc.locals 8 := by rw [hloc]
  have hl21 : sFinal.locals 21 = sAc.locals 21 := by rw [hloc]
  have hl27 : sFinal.locals 27 = sAc.locals 27 := by rw [hloc]
  have hl33 : sFinal.locals 33 = sAc.locals 33 := by rw [hloc]
  have hp0 : sFinal.locals 22 = sAc.locals 22 := by rw [hloc]
  have hp1 : sFinal.locals 23 = sAc.locals 23 := by rw [hloc]
  have hp2 : sFinal.locals 24 = sAc.locals 24 := by rw [hloc]
  have hblocks : sFinal.mem blockPtr = some (jpegBlockWordsBytes dj'.blocks) := by
    rw [hmemBlock, hblocksEq]
    exact i.hblocks
  have hinfo : sFinal.mem infoPtr = some ctx.infoBlk := by
    rw [hmemInfo]; exact i.hinfo
  have hdata : sFinal.mem ctx.bd = some ctx.dataBlk := by
    rw [hmemData]; exact i.hdata
  have hinfoEq : sFinal.mem infoPtr = sAc.mem infoPtr := hmemInfo
  let b := i.hbr
  have hbr : BrRel ctx.bd ctx.off ctx.esize ctx.tail brPtr sFinal dj'.br := by
    have hb := brRel_same_point hmemBr b
    rw [hbrEq]
    exact hb
  exact {
    bi := i.bi
    hl2 := by rw [hl2]; exact i.hl2
    hl5 := by rw [hl5]; exact i.hl5
    hl6 := by rw [hl6]; exact i.hl6
    hl7 := by rw [hl7]; exact i.hl7
    hl8 := by rw [hl8]; exact i.hl8
    hl21 := by rw [hl21]; exact i.hl21
    hl27 := by rw [hl27]; exact i.hl27
    hl33 := by rw [hl33]; exact i.hl33
    hcCases := i.hcCases, hc256 := i.hc256, hbi256 := i.hbi256
    hbase := i.hbase, hbase64 := i.hbase64, hro := by rw [hroEq]; exact i.hro
    hpd0 := by rw [hp0, hp0eq]; exact i.hpd0
    hpd1 := by rw [hp1, hp1eq]; exact i.hpd1
    hpd2 := by rw [hp2, hp2eq]; exact i.hpd2
    hblocks := hblocks
    hbaseLen := by rw [hblocksEq]; exact i.hbaseLen
    hdec := hmemDec, hdeclen := hdeclen
    htmp := ⟨tmpEnc, hmemTmp, htmpEncLen⟩
    hinfo := hinfo, hdata := hdata
    hHuffDc := huffInfoHyp_of_same_info i.hHuffDc (by rw [hinfoEq])
    hHuffAc := huffInfoHyp_of_same_info i.hHuffAc (by rw [hinfoEq])
    hbr := hbr
    hInfoNeBr := i.hInfoNeBr, hInfoNeBlk := i.hInfoNeBlk
    hInfoNeDec := i.hInfoNeDec, hInfoNeTmp := i.hInfoNeTmp
    hInfoNeBd := i.hInfoNeBd
    hBrNeBlk := i.hBrNeBlk, hBrNeDec := i.hBrNeDec
    hBrNeTmp := i.hBrNeTmp, hBrNeBd := i.hBrNeBd
    hBlkNeDec := i.hBlkNeDec, hBlkNeTmp := i.hBlkNeTmp
    hBlkNeBd := i.hBlkNeBd, hDecNeTmp := i.hDecNeTmp
    hDecNeBd := i.hDecNeBd, hTmpNeBd := i.hTmpNeBd }


/-! ### Base-address local store for one block -/

def jpegBlockSet37State (s : State) (base : Nat) : State :=
  { s with locals := s.locals.upd 37 (.int ⟨64, false⟩ base) }

theorem jpegBlock_set37_exs
    (ctx : JpegBlockCtx) (base infoPtr blockPtr brPtr declkPtr tmpPtr : Nat)
    (s : State) (dj : DJ)
    (i : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj) :
    ExS Gen.prog s (.set 37 jpegBlockBaseExpr) .normal (jpegBlockSet37State s base) := by
  apply ExS.set
  dsimp [jpegBlockBaseExpr]
  have hc4lt : ctx.c * 4 < 18446744073709551616 := by
    have := ctx.hc3; omega
  have hbaselt : ctx.c * 4 + i.bi < 18446744073709551616 := by
    have := ctx.hc3; have := i.hbi256; omega
  have hc64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 21)) (.int ⟨64, false⟩ ctx.c) :=
    EvE.cast (EvE.var i.hl21) (bodies_cast_u8_u64 ctx.c i.hc256)
  have hfour : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))
      (.int ⟨64, false⟩ 4) :=
    EvE.cast (EvE.const (p := Gen.prog) (s := s) (v := .int ⟨32, false⟩ 4))
      bodies_cast_u32_u64_c4
  have hmulc : EvE Gen.prog s
      (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
      (.int ⟨64, false⟩ (ctx.c * 4)) :=
    EvE.bin hc64 hfour (bin_u64_mul ctx.c 4 hc4lt)
  have hbi64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 27)) (.int ⟨64, false⟩ i.bi) :=
    EvE.cast (EvE.var i.hl27) (bodies_cast_u8_u64 i.bi i.hbi256)
  have hsum : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
        (.cast ⟨64, false⟩ (.var 27)))
      (.int ⟨64, false⟩ (ctx.c * 4 + i.bi)) :=
    EvE.bin hmulc hbi64 (bin_u64_add (ctx.c * 4) i.bi hbaselt)
  have hs64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 64)))
      (.int ⟨64, false⟩ 64) :=
    EvE.cast (EvE.const (p := Gen.prog) (s := s) (v := .int ⟨32, false⟩ 64))
      bodies_cast_u32_u64_c64
  have hmul64 := EvE.bin hsum hs64
    (bin_u64_mul (ctx.c * 4 + i.bi) 64 (by
      have hb := i.hbase64; rw [i.hbase] at hb; omega))
  simpa [i.hbase, jpegBlockSet37State] using hmul64

theorem jpegBlock_set37_state_locals_ne (s : State) (base j : Nat) (hj : j ≠ 37) :
    (jpegBlockSet37State s base).locals j = s.locals j := by
  unfold jpegBlockSet37State
  exact upd_ne_val 37 j (.int ⟨64, false⟩ base) hj

theorem jpegBlock_set37_state_locals37 (s : State) (base : Nat) :
    (jpegBlockSet37State s base).locals 37 = some (.int ⟨64, false⟩ base) := by
  unfold jpegBlockSet37State
  exact upd_self_val (l := s.locals) 37 (.int ⟨64, false⟩ base)


/-! ### Post-AC stage invariant from an `AcDoneInv` -/

def stageAc_of_ac
    (ctx : JpegBlockCtx) (base infoPtr blockPtr brPtr declkPtr tmpPtr : Nat)
    (sA sAc : State) (djDc djAc : DJ) (k : Nat)
    (iA : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr sA djDc)
    (ac : AcDoneInv ctx.st ctx.ent ctx.esize ctx.qtbl base ctx.acTbl ctx.c
      infoPtr blockPtr brPtr k sAc djAc)
    (hlowAc : ∀ j, j < 19 → j ≠ 4 → sAc.locals j = sA.locals j)
    (hl27 : sAc.locals 27 = sA.locals 27)
    (hmemAc : ∀ a, a ≠ blockPtr → a ≠ brPtr → sAc.mem a = sA.mem a)
    (hbdEq : ac.inv.bd = ctx.bd)
    (hoffEq : ac.inv.off = ctx.off)
    (htailEq : ac.inv.tail = ctx.tail) :
    JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr sAc djAc := by
  have hl2 : sAc.locals 2 = some (.ptr infoPtr 0) :=
    (hlowAc 2 (by norm_num) (by decide)).trans iA.hl2
  have hl5 : sAc.locals 5 = some (.ptr blockPtr 0) :=
    (hlowAc 5 (by norm_num) (by decide)).trans iA.hl5
  have hl6 : sAc.locals 6 = some (.ptr declkPtr 0) :=
    (hlowAc 6 (by norm_num) (by decide)).trans iA.hl6
  have hl7 : sAc.locals 7 = some (.ptr tmpPtr 0) :=
    (hlowAc 7 (by norm_num) (by decide)).trans iA.hl7
  have hl8 : sAc.locals 8 = some (.ptr brPtr 0) :=
    (hlowAc 8 (by norm_num) (by decide)).trans iA.hl8
  have hdecPtr : ac.decPtr = declkPtr := by
    have h1 := ac.hl6
    have h2 : sAc.locals 6 = some (.ptr declkPtr 0) := hl6
    have hval : Val.ptr ac.decPtr 0 = Val.ptr declkPtr 0 :=
      Option.some.inj (h1.symm.trans h2)
    have hp := congrArg (fun v : Val => match v with | .ptr b _ => b | _ => 0) hval
    simpa using hp
  have htmpPtr : ac.tmpPtr = tmpPtr := by
    have h1 := ac.hl7
    have h2 : sAc.locals 7 = some (.ptr tmpPtr 0) := hl7
    have hval : Val.ptr ac.tmpPtr 0 = Val.ptr tmpPtr 0 :=
      Option.some.inj (h1.symm.trans h2)
    have hp := congrArg (fun v : Val => match v with | .ptr b _ => b | _ => 0) hval
    simpa using hp
  have hmemDecA : sAc.mem declkPtr = some djAc.dec := by
    have h := ac.hmDec
    rwa [hdecPtr] at h
  have hmemDecDc : sAc.mem declkPtr = some djDc.dec := by
    rw [hmemAc declkPtr (Ne.symm iA.hBlkNeDec) (Ne.symm iA.hBrNeDec)]
    exact iA.hdec
  have hdecEq : djAc.dec = djDc.dec :=
    Option.some.inj (hmemDecA.symm.trans hmemDecDc)
  have hdec : sAc.mem declkPtr = some djAc.dec := by
    rw [hdecEq]
    exact hmemDecDc
  have htmp : ∃ tb, sAc.mem tmpPtr = some tb ∧ tb.length = 512 := by
    rcases ac.hmTmp with ⟨tb, hmem, hlen⟩
    refine ⟨tb, ?_, hlen⟩
    rwa [htmpPtr] at hmem
  have hinfo : sAc.mem infoPtr = some ctx.infoBlk := by
    rw [hmemAc infoPtr iA.hInfoNeBlk iA.hInfoNeBr]
    exact iA.hinfo
  have hdata : sAc.mem ctx.bd = some ctx.dataBlk := by
    rw [hmemAc ctx.bd (Ne.symm iA.hBlkNeBd) (Ne.symm iA.hBrNeBd)]
    exact iA.hdata
  have hinfoEq : sAc.mem infoPtr = sA.mem infoPtr :=
    hmemAc infoPtr iA.hInfoNeBlk iA.hInfoNeBr
  have hblocks : sAc.mem blockPtr = some (jpegBlockWordsBytes djAc.blocks) := by
    rw [← ac.hblocks]
    exact ac.inv.hblk
  let b := ac.inv
  have hbrRel : BrRel ctx.bd ctx.off ctx.esize ctx.tail brPtr sAc djAc.br := by
    refine {
      bp := b.bp, bb := b.bb, bc := b.bc, saw := b.saw, val := b.val, sym := b.sym
      hbr := ac.hbr
      hmem := ?_
      hbp := ?_, hbc := ac.hbc, hbb := ac.hbbpow
      hval := ac.hval, hsym := ac.hsym, hsaw := ac.hsaw }
    · have h := b.hbr
      rw [hbdEq, hoffEq, htailEq, ac.hesEq] at h
      exact h
    · rw [← ac.hesEq]
      exact ac.hbp
  exact {
    bi := iA.bi
    hl2 := hl2, hl5 := hl5, hl6 := hl6, hl7 := hl7, hl8 := hl8
    hl21 := ac.inv.hl21
    hl27 := hl27.trans iA.hl27
    hl33 := by simpa [ac.hqtbl] using ac.inv.hl33
    hcCases := iA.hcCases, hc256 := iA.hc256, hbi256 := iA.hbi256
    hbase := iA.hbase, hbase64 := iA.hbase64, hro := ac.inv.hro
    hpd0 := ac.hl22, hpd1 := ac.hl23, hpd2 := ac.hl24
    hblocks := hblocks
    hbaseLen := ac.hbaseLen
    hdec := hdec, hdeclen := ac.hdeclen
    htmp := htmp
    hinfo := hinfo, hdata := hdata
    hHuffDc := huffInfoHyp_of_same_info iA.hHuffDc hinfoEq
    hHuffAc := huffInfoHyp_of_same_info iA.hHuffAc hinfoEq
    hbr := hbrRel
    hInfoNeBr := iA.hInfoNeBr, hInfoNeBlk := iA.hInfoNeBlk
    hInfoNeDec := iA.hInfoNeDec, hInfoNeTmp := iA.hInfoNeTmp
    hInfoNeBd := iA.hInfoNeBd
    hBrNeBlk := iA.hBrNeBlk, hBrNeDec := iA.hBrNeDec
    hBrNeTmp := iA.hBrNeTmp, hBrNeBd := iA.hBrNeBd
    hBlkNeDec := iA.hBlkNeDec, hBlkNeTmp := iA.hBlkNeTmp
    hBlkNeBd := iA.hBlkNeBd, hDecNeTmp := iA.hDecNeTmp
    hDecNeBd := iA.hDecNeBd, hTmpNeBd := iA.hTmpNeBd }

end NANO.C.Proofs
