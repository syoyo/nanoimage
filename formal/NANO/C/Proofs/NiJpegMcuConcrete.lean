/-
  Concrete per-MCU refinement for `ni_jpeg_decode_into` and the resulting
  `JpegMcuRun` callback, built from the concrete block theorem
  `NiJpegBlockRefine.jpeg_block_body_spec` and the existing loop-4/5/6
  pixel/output proofs.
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
import NANO.C.Proofs.NiJpegDecodeOuter
import NANO.C.Proofs.NiJpegDecodeOutputSpec
import NANO.C.Proofs.NiJpegBlockCtx
import NANO.C.Proofs.NiJpegBlockFacts
import NANO.C.Proofs.NiJpegBlockRefine
import NANO.C.Proofs.NiJpegBlockBridge
import NANO.C.Proofs.NiJpegDecodeLoop2Exact
import NANO.C.Proofs.NiJpegDecodeExactLoops
import NANO.C.Proofs.NiJpegBlockMemFrame
import NANO.C.Proofs.NiJpegHeaderHuffBridge

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Recover the byte at `i` from a one-byte slice equal to `encodeLE 1 v`. -/
theorem byteAt_of_take1 (blk : List UInt8) (i v : Nat)
    (h : (blk.drop i).take 1 = encodeLE 1 v) (hv : v < 256) :
    byteAt blk i = v := by
  unfold byteAt
  have hget := congrArg (fun l : List UInt8 => l.getD 0 0) h
  have htake : ((blk.drop i).take 1).getD 0 0 = (blk.drop i).getD 0 0 := by
    cases hb : blk.drop i with
    | nil => simp [hb]
    | cons x xs => simp [hb]
  rw [htake] at hget
  have hdrop : (blk.drop i).getD 0 0 = blk.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hto : ((encodeLE 1 v).getD 0 0).toNat = v := by
    simp [encodeLE, Nat.mod_eq_of_lt hv]
  rw [← hdrop, hget]
  exact hto

/-- Static block context derived from the decoder context and component `c`. -/
noncomputable def mkBlockCtx (ctx : JpegCtx) (c : Nat) (hc : c < ctx.st.nscan) :
    JpegBlockCtx :=
  let sofIdx := ctx.st.scanComp.getD c 0
  let qtbl := ctx.st.sofQ.getD sofIdx 0
  let dcTbl := ctx.st.scanDc.getD c 0
  let acSel := ctx.st.scanAc.getD c 0
  let acTbl := 4 + acSel
  have hcompLt : sofIdx < ctx.st.sofIds.length := ctx.hLayout.scanComp_lt c hc
  have hqtblLt : qtbl < 4 := by
    have := ctx.hInfoM.sofQ3 sofIdx hcompLt; omega
  have hdcBound : dcTbl < 16 := ctx.hInfoM.layout.scanDcBound c hc
  have hdcLe : dcTbl ≤ 7 := le_trans (ctx.hLayout.scanDc_le3 c hc) (by norm_num)
  have hacBound : acSel < 16 := ctx.hInfoM.layout.scanAcBound c hc
  have hacLe : acSel ≤ 3 := ctx.hLayout.scanAc_le3 c hc
  have hc3 : c < 3 := by
    have := ctx.hLayout.nscan_1or3
    have := ctx.hLayout.channels_eq
    omega
  have hesLen : ctx.size - ctx.st.scanOffset ≤
      (ctx.data.drop ctx.st.scanOffset).length := by
    rw [List.length_drop]
    have hS := ctx.hScanSize
    have hL := ctx.hSizeLe
    omega
  have hfullLe : ctx.st.scanOffset + (ctx.size - ctx.st.scanOffset) ≤ ctx.data.length := by
    have hS := ctx.hScanSize
    have hL := ctx.hSizeLe
    omega
  { st := ctx.st
    ent := ctx.data.drop ctx.st.scanOffset
    esize := ctx.size - ctx.st.scanOffset
    qtbl := qtbl
    c := c
    infoBlk := ctx.infoBlk
    bd := ctx.p.bd
    off := ctx.st.scanOffset
    tail := ctx.data
    dataBlk := ctx.data
    dcTbl := dcTbl
    acTbl := acTbl
    acSel := acSel
    hInfoLen := by have := ctx.hInfoM.hlen; omega
    hEntLen := hesLen
    hEsize64 := by
      have hS := ctx.hSize64
      omega
    hBdLt := ctx.hBd32
    hOff32 := ctx.hScan32
    hDrop := rfl
    hFullLe := hfullLe
    hQtblLt := hqtblLt
    hQuantByte := fun i hi => ctx.hInfoM.quantMatch qtbl hqtblLt i hi
    hQuantLt := fun i hi => by
      rw [← ctx.hInfoM.quantMatch qtbl hqtblLt i hi]
      exact byteAt_lt _ _
    hDcTblLt := by omega
    hDcTblLe := hdcLe
    hc3 := hc3
    hDcTblByte := byteAt_of_take1 ctx.infoBlk (3316 + c) dcTbl
      (ctx.hInfoM.layout.scanDcSlice c hc) (by omega)
    hAcSelLt := by omega
    hAcSelByte := byteAt_of_take1 ctx.infoBlk (3319 + c) acSel
      (ctx.hInfoM.layout.scanAcSlice c hc) (by omega)
    hAcTblEq := rfl
    hAcTblLe := by omega }


/-- Component index in the scan component list. -/
def jpegCompId (ctx : JpegCtx) (c : Nat) : Nat := ctx.st.scanComp.getD c 0
/-- Quantizer-table selector of component `c`. -/
def jpegCompQtbl (ctx : JpegCtx) (c : Nat) : Nat :=
  ctx.st.sofQ.getD (jpegCompId ctx c) 0
/-- Horizontal sampling factor of component `c`. -/
def jpegCompH (ctx : JpegCtx) (c : Nat) : Nat :=
  ctx.st.sofH.getD (jpegCompId ctx c) 1
/-- Vertical sampling factor of component `c`. -/
def jpegCompV (ctx : JpegCtx) (c : Nat) : Nat :=
  ctx.st.sofV.getD (jpegCompId ctx c) 1
/-- Number of blocks in component `c`. -/
def jpegCompBound (ctx : JpegCtx) (c : Nat) : Nat :=
  jpegCompH ctx c * jpegCompV ctx c
/-- DC Huffman-table selector of component `c`. -/
def jpegCompDc (ctx : JpegCtx) (c : Nat) : Nat := ctx.st.scanDc.getD c 0
/-- AC Huffman-table selector of component `c`. -/
def jpegCompAc (ctx : JpegCtx) (c : Nat) : Nat := 4 + ctx.st.scanAc.getD c 0

/-- Convert a `JpegBlockPost` into the outer MDU state correspondence. -/
def corr_after_block (ctx : JpegCtx) (s0 s : State) (dj dj' : DJ)
    (outS outM : List UInt8) (c base qtbl dcTbl acTbl : Nat)
    (corr : JpegStateCorr ctx s0 dj outS outM)
    (post : JpegBlockPost ctx.st (ctx.data.drop ctx.st.scanOffset)
      (ctx.size - ctx.st.scanOffset) c base qtbl dcTbl acTbl
      ctx.p.infoPtr ctx.p.blockPtr ctx.p.declkPtr ctx.p.tmpPtr ctx.p.brPtr s0 s dj')
    (hspec : jpegDecodeBlock ctx.st (ctx.data.drop ctx.st.scanOffset)
      (ctx.size - ctx.st.scanOffset) dj c base qtbl dcTbl acTbl = .ok dj')
    (hpostBd : post.ctx.bd = ctx.p.bd)
    (hpostOff : post.ctx.off = ctx.st.scanOffset)
    (hpostEs : post.ctx.esize = ctx.size - ctx.st.scanOffset)
    (hpostTail : post.ctx.tail = ctx.data) :
    JpegStateCorr ctx s dj' outS outM := by
  have hlen := jpegDecodeBlock_ok_lengths ctx.st (ctx.data.drop ctx.st.scanOffset)
    (ctx.size - ctx.st.scanOffset) dj c base qtbl dcTbl acTbl dj' hspec
  have hwrap' := jpegDecodeBlock_ok_preserves_global_wrap ctx.st
    (ctx.data.drop ctx.st.scanOffset) (ctx.size - ctx.st.scanOffset)
    dj c base qtbl dcTbl acTbl dj' hspec corr.hwrap
  have hinfoEq := post.hmem ctx.p.infoPtr
    ctx.hPtrDist.infoPtr_blockPtr ctx.hPtrDist.infoPtr_brPtr
    ctx.hPtrDist.infoPtr_declkPtr ctx.hPtrDist.infoPtr_tmpPtr
  have hdataEq := post.hmem ctx.p.bd
    ctx.hPtrDist.blockPtr_bd.symm ctx.hPtrDist.brPtr_bd.symm
    ctx.hPtrDist.declkPtr_bd.symm ctx.hPtrDist.tmpPtr_bd.symm
  have houtEq := post.hmem ctx.p.outPtr
    ctx.hPtrDist.blockPtr_outPtr.symm ctx.hPtrDist.brPtr_outPtr.symm
    ctx.hPtrDist.declkPtr_outPtr.symm ctx.hPtrDist.tmpPtr_outPtr.symm
  refine {
    g := {
      hinfo := by rw [hinfoEq]; exact corr.g.hinfo
      hdata := by rw [hdataEq]; exact corr.g.hdata
      hro := post.stage.hro
      hl0 := by rw [post.hlow 0 (by omega) (by decide)]; exact corr.g.hl0
      hl1 := by rw [post.hlow 1 (by omega) (by decide)]; exact corr.g.hl1
      hl2 := by rw [post.hlow 2 (by omega) (by decide)]; exact corr.g.hl2
      hl3 := by rw [post.hlow 3 (by omega) (by decide)]; exact corr.g.hl3
      hl5 := by rw [post.hlow 5 (by omega) (by decide)]; exact corr.g.hl5
      hl6 := by rw [post.hlow 6 (by omega) (by decide)]; exact corr.g.hl6
      hl7 := by rw [post.hlow 7 (by omega) (by decide)]; exact corr.g.hl7
      hl8 := by rw [post.hlow 8 (by omega) (by decide)]; exact corr.g.hl8
      hl9 := by rw [post.hlow 9 (by omega) (by decide)]; exact corr.g.hl9
      hl10 := by rw [post.hlow 10 (by omega) (by decide)]; exact corr.g.hl10
      hl11 := by rw [post.hlow 11 (by omega) (by decide)]; exact corr.g.hl11
      hl12 := by rw [post.hlow 12 (by omega) (by decide)]; exact corr.g.hl12
      hl13 := by rw [post.hlow 13 (by omega) (by decide)]; exact corr.g.hl13
      hl14 := by rw [post.hlow 14 (by omega) (by decide)]; exact corr.g.hl14
      hl15 := by rw [post.hlow 15 (by omega) (by decide)]; exact corr.g.hl15
      hl16 := by rw [post.hlow 16 (by omega) (by decide)]; exact corr.g.hl16
      hl17 := by rw [post.hlow 17 (by omega) (by decide)]; exact corr.g.hl17
      hl18 := by rw [post.hlow 18 (by omega) (by decide)]; exact corr.g.hl18 }
    hblocks := post.stage.hblocks
    hblocksLen := by rw [hlen.1]; exact corr.hblocksLen
    hwrap := by intro i hi; exact hwrap' i hi
    hdec := post.stage.hdec
    hdecLen := by rw [hlen.2]; exact corr.hdecLen
    houtM := by rw [houtEq]; exact corr.houtM
    houtSlen := corr.houtSlen
    houtMlen := corr.houtMlen
    htmp := post.stage.htmp
    hbr := by
      obtain ⟨bp, bb, bc, saw, val, sym, hbreq, hbmem, hbp0, hbc0, hbb0, hval0, hsym0, hsaw0⟩ :=
        post.stage.hbr
      have hbmem' : s.mem ctx.p.brPtr = some
          (jbrBlockVO ctx.p.bd ctx.st.scanOffset (ctx.size - ctx.st.scanOffset)
            bp bb bc saw val sym ctx.data) := by
        rw [hpostBd, hpostOff, hpostEs, hpostTail] at hbmem
        exact hbmem
      have hbp0' : bp ≤ ctx.size - ctx.st.scanOffset := by
        rw [hpostEs] at hbp0; exact hbp0
      refine {
        bd := ctx.p.bd
        esize := ctx.size - ctx.st.scanOffset
        saw := saw
        val := val
        sym := sym
        tail := ctx.data
        hmem := ?_
        hbd := rfl
        hes := rfl
        hbp := ?_
        hbc := ?_
        hbb := ?_
        hval := hval0
        hsym := hsym0
        hsaw := hsaw0
        htail := rfl }
      · rw [hbreq]; exact hbmem'
      · rw [hbreq]; exact hbp0'
      · rw [hbreq]; exact hbc0
      · rw [hbreq]; exact hbb0
    hpd0 := post.stage.hpd0
    hpd1 := post.stage.hpd1
    hpd2 := post.stage.hpd2 }


/-- Build an `EvE` for a byte load through an indexed info-block field. -/
theorem ev_load_info_index (s : State) (ip off idx k val : Nat) (blk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr ip 0))
    (hlidx : s.locals idx = some (.int ⟨8, false⟩ k))
    (hinfo : s.mem ip = some blk)
    (hlen : off + k + 1 ≤ blk.length)
    (hload : load s.mem (.int ⟨8, false⟩) (.ptr ip (off + k)) =
      .ok (.int ⟨8, false⟩ val)) :
    EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.field (.var 2) off) (.var idx) 1))
      (.int ⟨8, false⟩ val) := by
  have hfield : EvE Gen.prog s (.field (.var 2) off) (.ptr ip off) := by
    refine EvE.field (EvE.var hl2) ?_
    simpa using (ptrAddN_ok (m := s.mem) (b := ip) (o := 0) (k := off) hinfo (by omega))
  have hidx : EvE Gen.prog s
      (.index (.field (.var 2) off) (.var idx) 1) (.ptr ip (off + k)) := by
    refine EvE.index hfield (EvE.var hlidx) ?_
    simpa [Nat.mul_one] using
      (ptrAddN_ok (m := s.mem) (b := ip) (o := off) (k := k) hinfo (by omega))
  exact EvE.load hidx hload

/-- Load a plain `u8` field of the info block. -/
theorem ev_load_info_field (s : State) (ip off val : Nat) (blk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr ip 0))
    (hinfo : s.mem ip = some blk) (hlen : off + 1 ≤ blk.length)
    (hload : load s.mem (.int ⟨8, false⟩) (.ptr ip off) =
      .ok (.int ⟨8, false⟩ val)) :
    EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 2) off))
      (.int ⟨8, false⟩ val) := by
  have hfield : EvE Gen.prog s (.field (.var 2) off) (.ptr ip off) := by
    refine EvE.field (EvE.var hl2) ?_
    simpa using (ptrAddN_ok (m := s.mem) (b := ip) (o := 0) (k := off) hinfo (by omega))
  exact EvE.load hfield hload

/-- The block body never writes caller local 19 or 20. -/
theorem jpegBlockBody_noSet19 (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    stmtNoSetAt 19 (jpegBlockBodyWith (dcStmtOfNat c)) := by
  rcases hc with h | h | h
  · subst c
    simp [dcRangeGate, stmtNoSetAt, jpegBlockBodyWith, niJpegDecodePrologueAux, dcStmtOfNat,
      niJpegDecodeDcStmtC0, dcStmtListC0, dcInnerStmtC0, jpegIdctCallStmt,
      Gen.ni_jpeg_decode_into_loop0, Gen.ni_jpeg_decode_into_loop1]
  · subst c
    simp [dcRangeGate, stmtNoSetAt, jpegBlockBodyWith, niJpegDecodePrologueAux, dcStmtOfNat,
      niJpegDecodeDcStmtC1, dcStmtListC1, dcInnerStmtC1, jpegIdctCallStmt,
      Gen.ni_jpeg_decode_into_loop0, Gen.ni_jpeg_decode_into_loop1]
  · subst c
    simp [dcRangeGate, stmtNoSetAt, jpegBlockBodyWith, niJpegDecodePrologueAux, dcStmtOfNat,
      niJpegDecodeDcStmtC2, dcStmtListC2, dcInnerStmtC2, jpegIdctCallStmt,
      Gen.ni_jpeg_decode_into_loop0, Gen.ni_jpeg_decode_into_loop1]

theorem jpegBlockBody_noSet20 (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    stmtNoSetAt 20 (jpegBlockBodyWith (dcStmtOfNat c)) := by
  rcases hc with h | h | h
  · subst c
    simp [dcRangeGate, stmtNoSetAt, jpegBlockBodyWith, niJpegDecodePrologueAux, dcStmtOfNat,
      niJpegDecodeDcStmtC0, dcStmtListC0, dcInnerStmtC0, jpegIdctCallStmt,
      Gen.ni_jpeg_decode_into_loop0, Gen.ni_jpeg_decode_into_loop1]
  · subst c
    simp [dcRangeGate, stmtNoSetAt, jpegBlockBodyWith, niJpegDecodePrologueAux, dcStmtOfNat,
      niJpegDecodeDcStmtC1, dcStmtListC1, dcInnerStmtC1, jpegIdctCallStmt,
      Gen.ni_jpeg_decode_into_loop0, Gen.ni_jpeg_decode_into_loop1]
  · subst c
    simp [dcRangeGate, stmtNoSetAt, jpegBlockBodyWith, niJpegDecodePrologueAux, dcStmtOfNat,
      niJpegDecodeDcStmtC2, dcStmtListC2, dcInnerStmtC2, jpegIdctCallStmt,
      Gen.ni_jpeg_decode_into_loop0, Gen.ni_jpeg_decode_into_loop1]

/-- Loop-2 invariant for one component: machine/spec correspondence plus the
    remaining `bs` computation and its DC-safety predicate. -/
structure JpegBlockLoopInv (ctx : JpegCtx) (row col c bound qtbl dcTbl acTbl : Nat)
    (outS outM : List UInt8) (djComp : DJ) (bi : Nat) (s : State) : Type where
  dj : DJ
  corr : JpegStateCorr ctx s dj outS outM
  hl19 : s.locals 19 = some (.int ⟨64, false⟩ col)
  hl20 : s.locals 20 = some (.int ⟨64, false⟩ row)
  hl21 : s.locals 21 = some (.int ⟨8, false⟩ c)
  hl27 : s.locals 27 = some (.int ⟨8, false⟩ bi)
  hl33 : s.locals 33 = some (.int ⟨8, false⟩ qtbl)
  hl36 : s.locals 36 = some (.int ⟨8, false⟩ bound)
  hbs : NANO.jpegMCU.cs.bs ctx.st (ctx.data.drop ctx.st.scanOffset)
    (ctx.size - ctx.st.scanOffset) c qtbl bound dcTbl acTbl
    (bound - bi + 1) bi dj = .ok djComp
  hsafe : JpegBsDcSafe ctx.st (ctx.data.drop ctx.st.scanOffset)
    (ctx.size - ctx.st.scanOffset) c qtbl bound dcTbl acTbl
    (bound - bi + 1) bi dj

/-- Convert a loop-2 invariant into the concrete block precondition. -/
noncomputable def blockInv_of_loop (ctx : JpegCtx) (row col c bound qtbl dcTbl acTbl : Nat)
    (outS outM : List UInt8) (djComp : DJ) (bi : Nat) (s : State)
    (I : JpegBlockLoopInv ctx row col c bound qtbl dcTbl acTbl outS outM djComp bi s)
    (hc : c < ctx.st.nscan) (hbi : bi < bound)
    (hboundle : bound ≤ 4)
    (hqtblE : (mkBlockCtx ctx c hc).qtbl = qtbl)
    (hdcE : (mkBlockCtx ctx c hc).dcTbl = dcTbl)
    (hacE : (mkBlockCtx ctx c hc).acTbl = acTbl)
    (hr : DcSignedRanges I.dj c) :
    JpegBlockInv ctx.st (ctx.data.drop ctx.st.scanOffset)
      (ctx.size - ctx.st.scanOffset) c ((c * 4 + bi) * 64) qtbl dcTbl acTbl
      ctx.p.infoPtr ctx.p.blockPtr ctx.p.declkPtr ctx.p.tmpPtr ctx.p.brPtr
      s I.dj := by
  let dj := I.dj
  let base := (c * 4 + bi) * 64
  have hc3 : c < 3 := by
    have h1 := ctx.hLayout.nscan_1or3
    omega
  have hcCases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  have hc256 : c < 256 := by omega
  have hbi256 : bi < 256 := by omega
  have hbase64 : base + 64 < 18446744073709551616 := by omega
  have hbaseLen : base + 64 ≤ dj.blocks.length := by
    have h := I.corr.hblocksLen
    rw [h]
    omega
  have hdeclen : base + 64 ≤ dj.dec.length := by
    have h := I.corr.hdecLen
    rw [h]
    omega
  let bc := mkBlockCtx ctx c hc
  have hdcLe : bc.dcTbl ≤ 7 := by
    dsimp [bc, mkBlockCtx]
    have := ctx.hInfoM.layout.scanDcBound c hc
    have := ctx.hLayout.scanDc_le3 c hc
    omega
  have hacLe : bc.acTbl ≤ 7 := by
    dsimp [bc, mkBlockCtx]
    have := ctx.hLayout.scanAc_le3 c hc
    omega
  have hHd : HuffInfoHyp s.mem ctx.p.infoPtr ctx.st bc.dcTbl :=
    huffInfoHyp_of_matches s.mem ctx.p.infoPtr ctx.infoBlk ctx.st bc.dcTbl
      I.corr.g.hinfo ctx.hInfoM (by omega)
  have hHa : HuffInfoHyp s.mem ctx.p.infoPtr ctx.st bc.acTbl :=
    huffInfoHyp_of_matches s.mem ctx.p.infoPtr ctx.infoBlk ctx.st bc.acTbl
      I.corr.g.hinfo ctx.hInfoM (by omega)
  have hbrRel : BrRel ctx.p.bd ctx.st.scanOffset
      (ctx.size - ctx.st.scanOffset) ctx.data ctx.p.brPtr s dj.br := by
    let r := I.corr.hbr
    refine {
      bp := dj.br.bytePos, bb := dj.br.bitbuf, bc := dj.br.bitcount,
      saw := r.saw, val := r.val, sym := r.sym
      hbr := rfl
      hmem := ?_
      hbp := by have h := r.hbp; rw [r.hes] at h; exact h, hbc := r.hbc, hbb := r.hbb
      hval := r.hval, hsym := r.hsym, hsaw := r.hsaw }
    have hmem := r.hmem
    rw [r.hbd, r.hes, r.htail] at hmem
    exact hmem
  exact {
    ctx := bc
    hst := rfl
    hent := rfl
    hes := rfl
    hc := rfl
    hqtbl := hqtblE
    hdc := hdcE
    hac := hacE
    stage := {
      bi := bi
      hl2 := I.corr.g.hl2
      hl5 := I.corr.g.hl5
      hl6 := I.corr.g.hl6
      hl7 := I.corr.g.hl7
      hl8 := I.corr.g.hl8
      hl21 := I.hl21
      hl27 := I.hl27
      hl33 := by rw [hqtblE]; exact I.hl33
      hcCases := hcCases
      hc256 := hc256
      hbi256 := hbi256
      hbase := rfl
      hbase64 := hbase64
      hro := I.corr.g.hro
      hpd0 := I.corr.hpd0
      hpd1 := I.corr.hpd1
      hpd2 := I.corr.hpd2
      hblocks := I.corr.hblocks
      hbaseLen := hbaseLen
      hdec := I.corr.hdec
      hdeclen := hdeclen
      htmp := I.corr.htmp
      hinfo := I.corr.g.hinfo
      hdata := I.corr.g.hdata
      hHuffDc := hHd
      hHuffAc := hHa
      hbr := hbrRel
      hInfoNeBr := ctx.hPtrDist.infoPtr_brPtr
      hInfoNeBlk := ctx.hPtrDist.infoPtr_blockPtr
      hInfoNeDec := ctx.hPtrDist.infoPtr_declkPtr
      hInfoNeTmp := ctx.hPtrDist.infoPtr_tmpPtr
      hInfoNeBd := ctx.hPtrDist.infoPtr_bd
      hBrNeBlk := ctx.hPtrDist.blockPtr_brPtr.symm
      hBrNeDec := ctx.hPtrDist.declkPtr_brPtr.symm
      hBrNeTmp := ctx.hPtrDist.tmpPtr_brPtr.symm
      hBrNeBd := ctx.hPtrDist.brPtr_bd
      hBlkNeDec := ctx.hPtrDist.blockPtr_declkPtr
      hBlkNeTmp := ctx.hPtrDist.blockPtr_tmpPtr
      hBlkNeBd := ctx.hPtrDist.blockPtr_bd
      hDecNeTmp := ctx.hPtrDist.declkPtr_tmpPtr
      hDecNeBd := ctx.hPtrDist.declkPtr_bd
      hTmpNeBd := ctx.hPtrDist.tmpPtr_bd }
    hw := by
      exact jpegRangeWrapped_of_blocksWrapped dj.blocks base hbaseLen
        (show JpegBlocksWrapped dj.blocks from I.corr.hwrap)
    hr := hr }


theorem blockInv_of_loop_ctx
    (ctx : JpegCtx) (row col c bound qtbl dcTbl acTbl : Nat)
    (outS outM : List UInt8) (djComp : DJ) (bi : Nat) (s : State)
    (I : JpegBlockLoopInv ctx row col c bound qtbl dcTbl acTbl outS outM djComp bi s)
    (hc : c < ctx.st.nscan) (hbi : bi < bound)
    (hboundle : bound ≤ 4)
    (hqtblE : (mkBlockCtx ctx c hc).qtbl = qtbl)
    (hdcE : (mkBlockCtx ctx c hc).dcTbl = dcTbl)
    (hacE : (mkBlockCtx ctx c hc).acTbl = acTbl)
    (hr : DcSignedRanges I.dj c) :
    (blockInv_of_loop ctx row col c bound qtbl dcTbl acTbl outS outM djComp
      bi s I hc hbi hboundle hqtblE hdcE hacE hr).ctx = mkBlockCtx ctx c hc :=
  rfl

/-- Update a non-predictor local `i = 4 ∨ i ≥ 19` of `JpegStateCorr`. -/
def JpegStateCorr.updGe19_ne (ctx : JpegCtx) (s : State) (dj : DJ)
    (outS outM : List UInt8) (c : JpegStateCorr ctx s dj outS outM)
    (i : Nat) (v : Val) (hi : i = 4 ∨ 19 ≤ i)
    (h22 : i ≠ 22) (h23 : i ≠ 23) (h24 : i ≠ 24) :
    JpegStateCorr ctx { s with locals := s.locals.upd i v } dj outS outM where
  g := JpegGlobal.upd_locals ctx s c.g i v hi
  hblocks := c.hblocks
  hblocksLen := c.hblocksLen
  hwrap := c.hwrap
  hdec := c.hdec
  hdecLen := c.hdecLen
  houtM := c.houtM
  houtSlen := c.houtSlen
  houtMlen := c.houtMlen
  htmp := c.htmp
  hbr := ⟨c.hbr.bd, c.hbr.esize, c.hbr.saw, c.hbr.val, c.hbr.sym,
    c.hbr.tail, c.hbr.hmem, c.hbr.hbd, c.hbr.hes, c.hbr.hbp, c.hbr.hbc,
    c.hbr.hbb, c.hbr.hval, c.hbr.hsym, c.hbr.hsaw, c.hbr.htail⟩
  hpd0 := by
    have hne : (22 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using c.hpd0
  hpd1 := by
    have hne : (23 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using c.hpd1
  hpd2 := by
    have hne : (24 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using c.hpd2

/-- Exact loop-2 run for one component, from a `JpegBlockLoopInv` to the
    completed spec component state `djComp`. -/
theorem jpegBlockLoop_exact (ctx : JpegCtx) (row col c bound qtbl dcTbl acTbl : Nat)
    (outS outM : List UInt8) (djComp : DJ) (s : State)
    (hc : c < ctx.st.nscan) (hboundle : bound ≤ 4)
    (hqtblE : (mkBlockCtx ctx c hc).qtbl = qtbl)
    (hdcE : (mkBlockCtx ctx c hc).dcTbl = dcTbl)
    (hacE : (mkBlockCtx ctx c hc).acTbl = acTbl)
    (I0 : JpegBlockLoopInv ctx row col c bound qtbl dcTbl acTbl outS outM djComp 0 s) :
    ∃ sF : State,
      ExS Gen.prog s Gen.ni_jpeg_decode_into_loop2 .normal sF ∧
      Nonempty (JpegStateCorr ctx sF djComp outS outM) ∧
      sF.locals 19 = some (.int ⟨64, false⟩ col) ∧
      sF.locals 20 = some (.int ⟨64, false⟩ row) ∧
      sF.locals 21 = some (.int ⟨8, false⟩ c) ∧
      sF.locals 33 = some (.int ⟨8, false⟩ qtbl) ∧
      sF.locals 36 = some (.int ⟨8, false⟩ bound) := by
  let Inv : Nat → State → Prop := fun kk s' =>
    Nonempty (JpegBlockLoopInv ctx row col c bound qtbl dcTbl acTbl outS outM djComp kk s')
  have hLoc27 : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 27 = some (.int ⟨8, false⟩ kk) := by
    intro kk s' h; rcases h with ⟨I⟩; exact I.hl27
  have hLoc21 : ∀ (kk : Nat) (s' : State), Inv kk s' →
      ∃ c' : Nat, (c' = 0 ∨ c' = 1 ∨ c' = 2) ∧ c' < 256 ∧
        s'.locals 21 = some (.int ⟨8, false⟩ c') := by
    intro kk s' h; rcases h with ⟨I⟩
    have hc3 : c < 3 := by have := ctx.hLayout.nscan_1or3; omega
    exact ⟨c, by omega, by omega, I.hl21⟩
  have hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ c' : Nat, ∃ sDc sAfter : State,
        (c' = 0 ∨ c' = 1 ∨ c' = 2) ∧ c' < 256 ∧
        s'.locals 21 = some (.int ⟨8, false⟩ c') ∧
        ExS Gen.prog s' (jpegBlockBodyWith (dcStmtOfNat c')) .normal sDc ∧
        ExS Gen.prog sDc loop2Step .normal sAfter ∧ Inv (kk + 1) sAfter := by
    intro s' kk hklt hInv
    rcases hInv with ⟨I⟩
    have hc3 : c < 3 := by have := ctx.hLayout.nscan_1or3; omega
    have hb := I.hbs
    rw [jpegMcuBS_succ] at hb
    rw [if_neg (by omega : ¬ kk ≥ bound)] at hb
    cases hspec : jpegDecodeBlock ctx.st (ctx.data.drop ctx.st.scanOffset)
        (ctx.size - ctx.st.scanOffset) I.dj c ((c * 4 + kk) * 64)
        qtbl dcTbl acTbl with
    | error e =>
        rw [hspec] at hb
        simp [Except.bind] at hb
    | ok dj1 =>
        rw [hspec] at hb
        have hbsNext : NANO.jpegMCU.cs.bs ctx.st (ctx.data.drop ctx.st.scanOffset)
            (ctx.size - ctx.st.scanOffset) c qtbl bound dcTbl acTbl
            (bound - kk) (kk + 1) dj1 = .ok djComp := by
          simpa [Except.bind] using hb
        have hs := I.hsafe
        unfold JpegBsDcSafe at hs
        rw [if_neg (by omega : ¬ kk ≥ bound), hspec] at hs
        obtain ⟨hr, hsafeNext⟩ := hs
        let hInvBlock := blockInv_of_loop ctx row col c bound qtbl dcTbl acTbl
          outS outM djComp kk s' I hc hklt hboundle hqtblE hdcE hacE hr
        have hBodySpec := jpeg_block_body_spec_ctx ctx.st
          (ctx.data.drop ctx.st.scanOffset) (ctx.size - ctx.st.scanOffset)
          c ((c * 4 + kk) * 64) qtbl dcTbl acTbl
          ctx.p.infoPtr ctx.p.blockPtr ctx.p.declkPtr ctx.p.tmpPtr ctx.p.brPtr
          s' I.dj hInvBlock
        rw [hspec] at hBodySpec
        obtain ⟨sDc, post, hpostCtx, hpostBi, hBlockExs⟩ := hBodySpec
        have hctxmk : hInvBlock.ctx = mkBlockCtx ctx c hc :=
          blockInv_of_loop_ctx ctx row col c bound qtbl dcTbl acTbl outS outM
            djComp kk s' I hc hklt hboundle hqtblE hdcE hacE hr
        have hpostCtx2 : post.ctx = mkBlockCtx ctx c hc := hpostCtx.trans hctxmk
        have hpostBd : post.ctx.bd = ctx.p.bd := by rw [hpostCtx2]; rfl
        have hpostOff : post.ctx.off = ctx.st.scanOffset := by rw [hpostCtx2]; rfl
        have hpostEs : post.ctx.esize = ctx.size - ctx.st.scanOffset := by rw [hpostCtx2]; rfl
        have hpostTail : post.ctx.tail = ctx.data := by rw [hpostCtx2]; rfl
        have hcorr := corr_after_block ctx s' sDc I.dj dj1 outS outM
          c ((c * 4 + kk) * 64) qtbl dcTbl acTbl I.corr post hspec
          hpostBd hpostOff hpostEs hpostTail
        have hcCases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
        have h27frame : sDc.locals 27 = s'.locals 27 :=
          exs_locals_preserve_at (p := Gen.prog) hBlockExs 27
            (jpegBlockBody_noSet27 c hcCases)
        have h27Dc : sDc.locals 27 = some (.int ⟨8, false⟩ kk) := h27frame.trans I.hl27
        have hinc := jpeg_u8_inc_exs sDc 27 kk (by omega) (by omega) h27Dc
        let sAfter := { sDc with locals := sDc.locals.upd 27 (.int ⟨8, false⟩ (kk + 1)) }
        have hAfterExs : ExS Gen.prog sDc loop2Step .normal sAfter := by
          have hstepEq : loop2Step = .set 27 (.cast ⟨8, false⟩
              (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 27))
                (.const (.int ⟨32, true⟩ 1)))) := by rfl
          rw [hstepEq]
          exact hinc
        have hl19After : sAfter.locals 19 = some (.int ⟨64, false⟩ col) := by
          have hcCases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
          have hframe : sDc.locals 19 = s'.locals 19 :=
            exs_locals_preserve_at (p := Gen.prog) hBlockExs 19
              (jpegBlockBody_noSet19 c hcCases)
          simpa [sAfter, Locals.upd, hframe] using I.hl19
        have hl20After : sAfter.locals 20 = some (.int ⟨64, false⟩ row) := by
          have hcCases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
          have hframe : sDc.locals 20 = s'.locals 20 :=
            exs_locals_preserve_at (p := Gen.prog) hBlockExs 20
              (jpegBlockBody_noSet20 c hcCases)
          simpa [sAfter, Locals.upd, hframe] using I.hl20
        have hl21After : sAfter.locals 21 = some (.int ⟨8, false⟩ c) := by
          have h := post.stage.hl21
          rw [post.hc] at h
          simpa [sAfter, Locals.upd] using h
        have hl27After : sAfter.locals 27 = some (.int ⟨8, false⟩ (kk + 1)) := by
          simp [sAfter]
        have hl33After : sAfter.locals 33 = some (.int ⟨8, false⟩ qtbl) := by
          have h := post.stage.hl33
          rw [post.hqtbl] at h
          simpa [sAfter, Locals.upd] using h
        have hl36After : sAfter.locals 36 = some (.int ⟨8, false⟩ bound) := by
          have hp : sDc.locals 36 = s'.locals 36 := post.hl36
          have h := hp.trans (congrArg (fun x => x) I.hl36)
          simpa [sAfter, Locals.upd] using h
        have hbsNext' : NANO.jpegMCU.cs.bs ctx.st (ctx.data.drop ctx.st.scanOffset)
            (ctx.size - ctx.st.scanOffset) c qtbl bound dcTbl acTbl
            (bound - (kk + 1) + 1) (kk + 1) dj1 = .ok djComp := by
          have hf : bound - (kk + 1) + 1 = bound - kk := by omega
          rw [hf]; exact hbsNext
        have hsafeNext' : JpegBsDcSafe ctx.st (ctx.data.drop ctx.st.scanOffset)
            (ctx.size - ctx.st.scanOffset) c qtbl bound dcTbl acTbl
            (bound - (kk + 1) + 1) (kk + 1) dj1 := by
          have hf : bound - (kk + 1) + 1 = bound - kk := by omega
          rw [hf]; exact hsafeNext
        have hcorrAfter : JpegStateCorr ctx sAfter dj1 outS outM :=
          JpegStateCorr.updGe19_ne ctx sDc dj1 outS outM hcorr 27
            (.int ⟨8, false⟩ (kk + 1)) (Or.inr (by omega)) (by decide) (by decide) (by decide)
        have hInvNext : Inv (kk + 1) sAfter :=
          Nonempty.intro {
            dj := dj1
            corr := hcorrAfter
            hl19 := hl19After
            hl20 := hl20After
            hl21 := hl21After
            hl27 := hl27After
            hl33 := hl33After
            hl36 := hl36After
            hbs := hbsNext'
            hsafe := hsafeNext' }
        exact ⟨c, sDc, sAfter, by omega, by omega, I.hl21,
          hBlockExs, hAfterExs, hInvNext⟩
  have hinv0 : Inv 0 s := Nonempty.intro I0
  have hcond2 : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals 27 = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop2Body) (boolVal (decide (kk < bound))) := by
    intro s' kk hkkle hInv hl27
    rcases hInv with ⟨I⟩
    exact loop2_cond_of_invariant s' kk bound (by omega) (by omega) hl27 I.hl36
  have hstep2 : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ s1 s2 : State,
        ExS Gen.prog s' loop2Body .normal s1 ∧
        ExS Gen.prog s1 loop2Step .normal s2 ∧ Inv (kk + 1) s2 := by
    intro s' kk hklt hInv
    obtain ⟨c', sDc, sAfter, hcC, hc256, hl21, hBlock, hInc, hNext⟩ :=
      hstep s' kk hklt hInv
    have hcondTrue : EvE Gen.prog s' (loopCondOf loop2Body) (boolVal true) := by
      rcases hInv with ⟨I⟩
      have hc := loop2_cond_of_invariant s' kk bound (by omega) (by omega) I.hl27 I.hl36
      simpa [decide_eq_true hklt] using hc
    have hThen : ExS Gen.prog s' loop2Then .normal sDc :=
      loop2Then_of_block_with c' hc256 (dcStmtOfNat c') (dcCongrOfNat c' hcC)
        s' sDc hl21 hBlock
    have hBody : ExS Gen.prog s' loop2Body .normal sDc := by
      rw [loop2Body_shape]
      exact ExS.ite hcondTrue (truthy_boolVal true) hThen
    exact ⟨sDc, sAfter, hBody, hInc, hNext⟩
  obtain ⟨sF, hLoop2, hInvF⟩ :=
    mcu_exs_loop_u8_exact Gen.ni_jpeg_decode_into_loop2 loop2Body loop2Step
      loop2_body_eq loop2Body_shape Inv 27 hLoc27 s 0 bound hinv0 (by omega)
      hcond2 hstep2
  rcases hInvF with ⟨IF⟩
  have hbF := IF.hbs
  have h1 : bound - bound + 1 = 1 := by omega
  rw [h1, jpegMcuBS_succ] at hbF
  rw [if_pos (by omega : bound ≥ bound)] at hbF
  simp only [Except.ok.injEq] at hbF
  refine ⟨sF, hLoop2, ?_, IF.hl19, IF.hl20, IF.hl21, IF.hl33, IF.hl36⟩
  exact Nonempty.intro (by rw [← hbF]; exact IF.corr)


/-- Quantizer-table selector byte load from the info block. -/
theorem infoLoad_sofQ (m : Mem) (ip : Nat) (blk : List UInt8) (st : JpegSt)
    (hinfo : m ip = some blk) (hm : StateInv.InfoMatches blk st)
    (j : Nat) (hj : j < st.sofIds.length) :
    load m (.int ⟨8, false⟩) (.ptr ip (32 + j)) =
      .ok (.int ⟨8, false⟩ (st.sofQ.getD j 0)) := by
  have hlt : st.sofQ.getD j 0 < 256 := hm.sofQ8 j
  apply jpeg_load_u8_at m ip (32 + j) (st.sofQ.getD j 0) blk hinfo
  · have hlen := hm.hlen
    have hcomp3 := hm.comp3
    omega
  · have hs := hm.sofQSlice j hj
    have he : encodeLE 1 (st.sofQ.getD j 0) = [(st.sofQ.getD j 0).toUInt8] := by
      unfold encodeLE
      simp only [Nat.mod_eq_of_lt hlt]
      rfl
    rw [he]; exact hs
  · exact hlt

/-- Loop-3 condition evaluation from the info-block `nscan` load. -/
theorem mcuComp_cond_of_load (s : State) (c nscan : Nat)
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    (hloadN : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))
      (.int ⟨8, false⟩ nscan))
    (hc256 : c < 256) (hnscan256 : nscan < 256) :
    EvE Gen.prog s (loopCondOf mcuCompBody) (boolVal (decide (c < nscan))) := by
  rw [mcuCompBody_cond_eq]
  refine EvE.bin (EvE.cast (EvE.var hl21) (cast_u8_i32 c hc256))
    (EvE.cast hloadN (cast_u8_i32 nscan hnscan256)) ?_
  rw [bin_i32_lt, toInt_i32_small (lt_trans hc256 (by norm_num)),
    toInt_i32_small (lt_trans hnscan256 (by norm_num))]
  have hlt : ((c : Int) < (nscan : Int)) ↔ c < nscan := by omega
  simp [hlt]

/-- Cast an unsigned `u32`-typed small value to `u8`. -/
theorem evalCast_u32_u8_small (n : Nat) (hn : n < 256) :
    evalCast ⟨8, false⟩ (.int ⟨32, false⟩ n) = .ok (.int ⟨8, false⟩ n) := by
  unfold evalCast
  simp only [IntTy.signed, Bool.false_eq_true, ite_false, IntTy.modulus,
    Nat.mod_eq_of_lt hn]

/-- Cast a signed `i32` small value to `u8`. -/
theorem evalCast_i32_u8_small (n : Nat) (hn : n < 256) :
    evalCast ⟨8, false⟩ (.int ⟨32, true⟩ n) = .ok (.int ⟨8, false⟩ n) := by
  unfold evalCast
  simp only [IntTy.signed, Bool.true_eq, ite_true]
  have hto : IntTy.toInt ⟨32, true⟩ n = (n : Int) := toInt_i32_small (lt_trans hn (by norm_num : 256 < 2147483648))
  rw [hto]
  have hw : IntTy.wrap ⟨8, false⟩ (n : Int) = n := by
    change (((n : Int) % (256 : Int)).toNat) = n
    have hmod : (n : Int) % 256 = (n : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    simp
  rw [hw]

/-- The six component setup statements before `loop2`. -/
def jpegCompSetupStmt : Stmt :=
  .seq (.set 32 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3313) (.var 21) 1)))
  (.seq (.set 33 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 32) (.var 32) 1)))
  (.seq (.set 34 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 26) (.var 32) 1)))
  (.seq (.set 35 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 29) (.var 32) 1)))
  (.seq (.set 36 (.cast ⟨8, false⟩ (.bin .mul (some ⟨32, true⟩)
    (.cast ⟨32, true⟩ (.var 34)) (.cast ⟨32, true⟩ (.var 35)))))
  (.set 27 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0))))))))

/-- The then-branch statement of the component body. -/
def jpegCompThen : Stmt :=
  match mcuCompBody with
  | .ite _ a _ => a
  | _ => .skip

theorem jpegCompThen_eq :
    jpegCompThen =
      .seq (.set 32 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3313) (.var 21) 1)))
      (.seq (.set 33 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 32) (.var 32) 1)))
      (.seq (.set 34 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 26) (.var 32) 1)))
      (.seq (.set 35 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 29) (.var 32) 1)))
      (.seq (.set 36 (.cast ⟨8, false⟩ (.bin .mul (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 34)) (.cast ⟨32, true⟩ (.var 35)))))
      (.seq (.set 27 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0))))
        Gen.ni_jpeg_decode_into_loop2))))) := by
  rfl

/-- Run the six component setup statements (loads of component id, quantizer
    selector, H, V, block bound, and loop-2 reset) from the outer state
    correspondence. -/
theorem jpegComponent_setup_exact (ctx : JpegCtx) (row col c : Nat)
    (outS outM : List UInt8) (dj : DJ) (s : State)
    (hc : c < ctx.st.nscan)
    (hl19 : s.locals 19 = some (.int ⟨64, false⟩ col))
    (hl20 : s.locals 20 = some (.int ⟨64, false⟩ row))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    (hcorr : JpegStateCorr ctx s dj outS outM) :
    ∃ s1 s2 s3 s4 s5 s6 : State,
      ExS Gen.prog s
        (.set 32 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3313) (.var 21) 1)))
        .normal s1 ∧
      ExS Gen.prog s1
        (.set 33 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 32) (.var 32) 1)))
        .normal s2 ∧
      ExS Gen.prog s2
        (.set 34 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 26) (.var 32) 1)))
        .normal s3 ∧
      ExS Gen.prog s3
        (.set 35 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 29) (.var 32) 1)))
        .normal s4 ∧
      ExS Gen.prog s4
        (.set 36 (.cast ⟨8, false⟩ (.bin .mul (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.var 34)) (.cast ⟨32, true⟩ (.var 35)))))
        .normal s5 ∧
      ExS Gen.prog s5
        (.set 27 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s6 ∧
      Nonempty (JpegStateCorr ctx s6 dj outS outM) ∧
      s6.locals 19 = some (.int ⟨64, false⟩ col) ∧
      s6.locals 20 = some (.int ⟨64, false⟩ row) ∧
      s6.locals 21 = some (.int ⟨8, false⟩ c) ∧
      s6.locals 27 = some (.int ⟨8, false⟩ 0) ∧
      s6.locals 33 = some (.int ⟨8, false⟩ (jpegCompQtbl ctx c)) ∧
      s6.locals 36 = some (.int ⟨8, false⟩ (jpegCompBound ctx c)) := by
  let compId := jpegCompId ctx c
  let qtbl := jpegCompQtbl ctx c
  let h := jpegCompH ctx c
  let v := jpegCompV ctx c
  let bound := jpegCompBound ctx c
  have hcomp3 : ctx.st.sofIds.length ≤ 3 := ctx.hInfoM.comp3
  have hn3 : ctx.st.nscan ≤ 3 := ctx.hLayout.nscan_le3
  have hcompLt : compId < ctx.st.sofIds.length := by
    dsimp [compId, jpegCompId]; exact ctx.hLayout.scanComp_lt c hc
  have hh256 : h < 256 := by
    dsimp [h, jpegCompH]
    exact ctx.hInfoM.layout.sofHBound (ctx.st.scanComp.getD c 0)
      (ctx.hLayout.scanComp_lt c hc)
  have hv256 : v < 256 := by
    dsimp [v, jpegCompV]
    exact ctx.hInfoM.layout.sofVBound (ctx.st.scanComp.getD c 0)
      (ctx.hLayout.scanComp_lt c hc)
  have hq256 : qtbl < 256 := by
    dsimp [qtbl, jpegCompQtbl, compId, jpegCompId]
    exact ctx.hInfoM.sofQ8 (ctx.st.scanComp.getD c 0)
  have hb256 : bound < 256 := by
    have hb4 := ctx.hLayout.block_le4 c hc
    dsimp [bound, jpegCompBound, h, jpegCompH, v, jpegCompV, compId, jpegCompId] at hb4 ⊢
    omega
  have hinfoLen : 3328 ≤ ctx.infoBlk.length := by
    have := ctx.hInfoM.hlen; omega
  have hloads := infoLoad_of_matches s.mem ctx.p.infoPtr ctx.infoBlk ctx.st
    hcorr.g.hinfo ctx.hInfoM
  let s1 := { s with locals := s.locals.upd 32 (.int ⟨8, false⟩ compId) }
  let s2 := { s1 with locals := s1.locals.upd 33 (.int ⟨8, false⟩ qtbl) }
  let s3 := { s2 with locals := s2.locals.upd 34 (.int ⟨8, false⟩ h) }
  let s4 := { s3 with locals := s3.locals.upd 35 (.int ⟨8, false⟩ v) }
  let s5 := { s4 with locals := s4.locals.upd 36 (.int ⟨8, false⟩ bound) }
  let s6 := { s5 with locals := s5.locals.upd 27 (.int ⟨8, false⟩ 0) }
  have c1 : JpegStateCorr ctx s1 dj outS outM :=
    JpegStateCorr.updGe19_ne ctx s dj outS outM hcorr 32 (.int ⟨8, false⟩ compId)
      (Or.inr (by omega)) (by decide) (by decide) (by decide)
  have c2 : JpegStateCorr ctx s2 dj outS outM :=
    JpegStateCorr.updGe19_ne ctx s1 dj outS outM c1 33 (.int ⟨8, false⟩ qtbl)
      (Or.inr (by omega)) (by decide) (by decide) (by decide)
  have c3 : JpegStateCorr ctx s3 dj outS outM :=
    JpegStateCorr.updGe19_ne ctx s2 dj outS outM c2 34 (.int ⟨8, false⟩ h)
      (Or.inr (by omega)) (by decide) (by decide) (by decide)
  have c4 : JpegStateCorr ctx s4 dj outS outM :=
    JpegStateCorr.updGe19_ne ctx s3 dj outS outM c3 35 (.int ⟨8, false⟩ v)
      (Or.inr (by omega)) (by decide) (by decide) (by decide)
  have c5 : JpegStateCorr ctx s5 dj outS outM :=
    JpegStateCorr.updGe19_ne ctx s4 dj outS outM c4 36 (.int ⟨8, false⟩ bound)
      (Or.inr (by omega)) (by decide) (by decide) (by decide)
  have c6 : JpegStateCorr ctx s6 dj outS outM :=
    JpegStateCorr.updGe19_ne ctx s5 dj outS outM c5 27 (.int ⟨8, false⟩ 0)
      (Or.inr (by omega)) (by decide) (by decide) (by decide)
  have h1 : ExS Gen.prog s
      (.set 32 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3313) (.var 21) 1)))
      .normal s1 := by
    apply ExS.set
    exact ev_load_info_index s ctx.p.infoPtr 3313 21 c compId ctx.infoBlk
      hcorr.g.hl2 hl21 hcorr.g.hinfo (by omega)
      (by simpa [compId, jpegCompId] using hloads.scanComp c hc)
  have h2 : ExS Gen.prog s1
      (.set 33 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 32) (.var 32) 1)))
      .normal s2 := by
    apply ExS.set
    have hloadQ := infoLoad_sofQ s.mem ctx.p.infoPtr ctx.infoBlk ctx.st
      hcorr.g.hinfo ctx.hInfoM compId hcompLt
    refine ev_load_info_index s1 ctx.p.infoPtr 32 32 compId qtbl ctx.infoBlk
      c1.g.hl2 (by simp [s1]) c1.g.hinfo ?_ ?_
    · omega
    · simpa [s1, compId, jpegCompId, qtbl, jpegCompQtbl] using hloadQ
  have h3 : ExS Gen.prog s2
      (.set 34 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 26) (.var 32) 1)))
      .normal s3 := by
    apply ExS.set
    refine ev_load_info_index s2 ctx.p.infoPtr 26 32 compId h ctx.infoBlk
      c2.g.hl2 (by simp [s2, s1]) c2.g.hinfo ?_ ?_
    · omega
    · simpa [s2, s1, compId, jpegCompId, h, jpegCompH] using hloads.sofH compId hcompLt
  have h4 : ExS Gen.prog s3
      (.set 35 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 29) (.var 32) 1)))
      .normal s4 := by
    apply ExS.set
    refine ev_load_info_index s3 ctx.p.infoPtr 29 32 compId v ctx.infoBlk
      c3.g.hl2 (by simp [s3, s2, s1]) c3.g.hinfo ?_ ?_
    · omega
    · simpa [s3, s2, s1, compId, jpegCompId, v, jpegCompV] using hloads.sofV compId hcompLt
  have h5 : ExS Gen.prog s4
      (.set 36 (.cast ⟨8, false⟩ (.bin .mul (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 34)) (.cast ⟨32, true⟩ (.var 35)))))
      .normal s5 := by
    apply ExS.set
    have hl34 : s4.locals 34 = some (.int ⟨8, false⟩ h) := by simp [s4, s3, s2, s1]
    have hl35 : s4.locals 35 = some (.int ⟨8, false⟩ v) := by simp [s4, s3, s2, s1]
    have hprod : h * v < 256 := by
      dsimp [bound, jpegCompBound] at hb256; exact hb256
    have hh32 : h < 2147483648 := by omega
    have hv32 : v < 2147483648 := by omega
    have hbin : EvE Gen.prog s4
        (.bin .mul (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.var 34)) (.cast ⟨32, true⟩ (.var 35)))
        (.int ⟨32, true⟩ bound) := by
      have hm := ev_mul_i32_small
        (EvE.cast (EvE.var hl34) (cast_u8_i32 h hh256))
        (EvE.cast (EvE.var hl35) (cast_u8_i32 v hv256))
        hh32 hv32 (by have := hprod; omega)
      dsimp [bound, jpegCompBound]
      exact hm
    exact EvE.cast hbin (evalCast_i32_u8_small bound hb256)
  have h6 : ExS Gen.prog s5
      (.set 27 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s6 := by
    apply ExS.set
    exact EvE.cast (EvE.const _) (evalCast_u32_u8_small 0 (by norm_num))
  refine ⟨s1, s2, s3, s4, s5, s6, h1, h2, h3, h4, h5, h6, Nonempty.intro c6,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [s6, s5, s4, s3, s2, s1, Locals.upd] using hl19
  · simpa [s6, s5, s4, s3, s2, s1, Locals.upd] using hl20
  · simpa [s6, s5, s4, s3, s2, s1, Locals.upd] using hl21
  · simp [s6, Locals.upd]
  · have h33 : s2.locals 33 = some (.int ⟨8, false⟩ qtbl) := by simp [s2]
    simpa [s6, s5, s4, s3, Locals.upd] using h33
  · have h36 : s5.locals 36 = some (.int ⟨8, false⟩ bound) := by simp [s5]
    simpa [s6, Locals.upd] using h36


/-- Loop-3 invariant for one component: machine/spec correspondence plus the
    remaining `cs` computation and its DC-safety predicate. -/
structure JpegCompInv (ctx : JpegCtx) (row col c : Nat)
    (outS outM : List UInt8) (djComp : DJ) (s : State) : Type where
  dj : DJ
  corr : JpegStateCorr ctx s dj outS outM
  hl19 : s.locals 19 = some (.int ⟨64, false⟩ col)
  hl20 : s.locals 20 = some (.int ⟨64, false⟩ row)
  hl21 : s.locals 21 = some (.int ⟨8, false⟩ c)
  hcs : NANO.jpegMCU.cs ctx.st (ctx.data.drop ctx.st.scanOffset)
    (ctx.size - ctx.st.scanOffset) (ctx.st.nscan - c + 1) c dj = .ok djComp
  hcsSafe : JpegCsDcSafe ctx.st (ctx.data.drop ctx.st.scanOffset)
    (ctx.size - ctx.st.scanOffset) (ctx.st.nscan - c + 1) c dj

/-- The `u8` increment statement of the component loop. -/
def jpegCompStepStmt : Stmt :=
  .set 21 (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
    (.cast ⟨32, true⟩ (.var 21)) (.const (.int ⟨32, true⟩ 1))))

/-- One component iteration: setup + loop2 + loop3 exit condition + counter
    increment. -/
theorem jpegComponent_step_exact (ctx : JpegCtx) (row col c : Nat)
    (outS outM : List UInt8) (djComp : DJ) (s : State)
    (I : JpegCompInv ctx row col c outS outM djComp s)
    (hc : c < ctx.st.nscan) :
    ∃ (sF sNext : State),
      ExS Gen.prog s mcuCompBody .normal sF ∧
      ExS Gen.prog sF jpegCompStepStmt .normal sNext ∧
      Nonempty (JpegCompInv ctx row col (c + 1) outS outM djComp sNext) := by
  let st := ctx.st
  let ent := ctx.data.drop ctx.st.scanOffset
  let esize := ctx.size - ctx.st.scanOffset
  let compId := st.scanComp.getD c 0
  let qtbl := st.sofQ.getD compId 0
  let h := st.sofH.getD compId 1
  let v := st.sofV.getD compId 1
  let bound := h * v
  let dcTbl := st.scanDc.getD c 0
  let acTbl := 4 + st.scanAc.getD c 0
  have hcompLt : compId < st.sofIds.length := ctx.hLayout.scanComp_lt c hc
  have hboundle : bound ≤ 4 := ctx.hLayout.block_le4 c hc
  -- Split the remaining `cs` computation
  have hcs := I.hcs
  rw [jpegMcuCS_succ] at hcs
  rw [if_neg (by omega : ¬ c ≥ ctx.st.nscan)] at hcs
  dsimp only [ent, esize, compId, qtbl, h, v, bound, dcTbl, acTbl] at hcs
  cases hb : NANO.jpegMCU.cs.bs ctx.st (ctx.data.drop ctx.st.scanOffset)
      (ctx.size - ctx.st.scanOffset) c
      (ctx.st.sofQ.getD (ctx.st.scanComp.getD c 0) 0)
      (ctx.st.sofH.getD (ctx.st.scanComp.getD c 0) 1 *
        ctx.st.sofV.getD (ctx.st.scanComp.getD c 0) 1)
      (ctx.st.scanDc.getD c 0) (4 + ctx.st.scanAc.getD c 0)
      (ctx.st.sofH.getD (ctx.st.scanComp.getD c 0) 1 *
        ctx.st.sofV.getD (ctx.st.scanComp.getD c 0) 1 + 1) 0 I.dj with
  | error e =>
      rw [hb] at hcs
      simp [Except.bind] at hcs
  | ok djB =>
      have hcsNext0 : NANO.jpegMCU.cs ctx.st ent esize (ctx.st.nscan - c)
          (c + 1) djB = .ok djComp := by
        rw [hb] at hcs
        simpa [Except.bind, ent, esize] using hcs
      have hs := I.hcsSafe
      unfold JpegCsDcSafe at hs
      rw [if_neg (by omega : ¬ c ≥ ctx.st.nscan)] at hs
      dsimp only [ent, esize, compId, qtbl, h, v, bound, dcTbl, acTbl] at hs
      rw [hb] at hs
      obtain ⟨hsafeBs, hsafeNext0⟩ := hs
      -- Setup the six statements
      obtain ⟨s1c, s2c, s3c, s4c, s5c, s6, h1c, h2c, h3c, h4c, h5c, h6c,
        ⟨c6⟩, hl19_6, hl20_6, hl21_6, hl27_6, hl33_6, hl36_6⟩ :=
        jpegComponent_setup_exact ctx row col c outS outM I.dj s hc I.hl19 I.hl20 I.hl21 I.corr
      -- Build loop2 initial invariant
      have hbsI0 : NANO.jpegMCU.cs.bs ctx.st ent esize c
          (ctx.st.sofQ.getD (ctx.st.scanComp.getD c 0) 0)
          (ctx.st.sofH.getD (ctx.st.scanComp.getD c 0) 1 *
            ctx.st.sofV.getD (ctx.st.scanComp.getD c 0) 1)
          (ctx.st.scanDc.getD c 0) (4 + ctx.st.scanAc.getD c 0)
          (h * v - 0 + 1) 0 I.dj = .ok djB := by
        have hf : h * v - 0 + 1 = bound + 1 := by omega
        rw [hf]; exact hb
      have hsafeI0 : JpegBsDcSafe ctx.st ent esize c
          (ctx.st.sofQ.getD (ctx.st.scanComp.getD c 0) 0)
          (ctx.st.sofH.getD (ctx.st.scanComp.getD c 0) 1 *
            ctx.st.sofV.getD (ctx.st.scanComp.getD c 0) 1)
          (ctx.st.scanDc.getD c 0) (4 + ctx.st.scanAc.getD c 0)
          (h * v - 0 + 1) 0 I.dj := by
        have hf : h * v - 0 + 1 = bound + 1 := by omega
        rw [hf]; exact hsafeBs
      let I0 : JpegBlockLoopInv ctx row col c bound qtbl dcTbl acTbl outS outM djB 0 s6 := {
        dj := I.dj
        corr := c6
        hl19 := hl19_6
        hl20 := hl20_6
        hl21 := hl21_6
        hl27 := by simpa using hl27_6
        hl33 := hl33_6
        hl36 := hl36_6
        hbs := hbsI0
        hsafe := hsafeI0 }
      have hqtblE : (mkBlockCtx ctx c hc).qtbl = qtbl := by
        dsimp [qtbl, jpegCompQtbl, jpegCompId, mkBlockCtx]
      have hdcE : (mkBlockCtx ctx c hc).dcTbl = dcTbl := by
        dsimp [dcTbl, jpegCompDc, mkBlockCtx]
      have hacE : (mkBlockCtx ctx c hc).acTbl = acTbl := by
        dsimp [acTbl, jpegCompAc, mkBlockCtx]
      obtain ⟨sF, hLoop2, ⟨corrF⟩, hl19F, hl20F, hl21F, hl33F, hl36F⟩ :=
        jpegBlockLoop_exact ctx row col c bound qtbl dcTbl acTbl outS outM djB s6
          hc hboundle hqtblE hdcE hacE I0
      -- Evaluate the component loop condition at `s`
      have hloadN := (infoLoad_of_matches s.mem ctx.p.infoPtr ctx.infoBlk ctx.st
        I.corr.g.hinfo ctx.hInfoM).nscan
      have hloadNEv : EvE Gen.prog s
          (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))
          (.int ⟨8, false⟩ ctx.st.nscan) :=
        ev_load_info_field s ctx.p.infoPtr 3312 ctx.st.nscan ctx.infoBlk
          I.corr.g.hl2 I.corr.g.hinfo (by have := ctx.hInfoM.hlen; omega) hloadN
      have hnscan256 : ctx.st.nscan < 256 := by
        have := ctx.hLayout.nscan_le3; omega
      have hc256 : c < 256 := by omega
      have hcond0 := mcuComp_cond_of_load s c ctx.st.nscan I.hl21 hloadNEv hc256 hnscan256
      have hcond : EvE Gen.prog s (loopCondOf mcuCompBody) (boolVal true) := by
        simpa [decide_eq_true hc] using hcond0
      have hThen : ExS Gen.prog s jpegCompThen .normal sF := by
        rw [jpegCompThen_eq]
        exact ExS.seq h1c (ExS.seq h2c (ExS.seq h3c
          (ExS.seq h4c (ExS.seq h5c (ExS.seq h6c hLoop2)))))
      have hBody : ExS Gen.prog s mcuCompBody .normal sF :=
        loop_body_exact_normal hcond hThen mcuCompBody_shape
      -- Increment local 21
      have hc1 : c + 1 < 256 := by omega
      have hinc := jpeg_u8_inc_exs sF 21 c hc256 hc1 hl21F
      let sNext := { sF with locals := sF.locals.upd 21 (.int ⟨8, false⟩ (c + 1)) }
      have hInc : ExS Gen.prog sF jpegCompStepStmt .normal sNext := by
        simpa [jpegCompStepStmt, sNext] using hinc
      have corrNext : JpegStateCorr ctx sNext djB outS outM :=
        JpegStateCorr.updGe19_ne ctx sF djB outS outM corrF 21
          (.int ⟨8, false⟩ (c + 1)) (Or.inr (by omega)) (by decide) (by decide) (by decide)
      have hl21Next : sNext.locals 21 = some (.int ⟨8, false⟩ (c + 1)) := by
        simp [sNext]
      have hcsNext : NANO.jpegMCU.cs ctx.st ent esize
          (ctx.st.nscan - (c + 1) + 1) (c + 1) djB = .ok djComp := by
        have hf : ctx.st.nscan - (c + 1) + 1 = ctx.st.nscan - c := by omega
        rw [hf]; exact hcsNext0
      have hsafeNext : JpegCsDcSafe ctx.st ent esize
          (ctx.st.nscan - (c + 1) + 1) (c + 1) djB := by
        have hf : ctx.st.nscan - (c + 1) + 1 = ctx.st.nscan - c := by omega
        rw [hf]; exact hsafeNext0
      have hl19Next : sNext.locals 19 = some (.int ⟨64, false⟩ col) := by
        simpa [sNext, Locals.upd] using hl19F
      have hl20Next : sNext.locals 20 = some (.int ⟨64, false⟩ row) := by
        simpa [sNext, Locals.upd] using hl20F
      have hInvNext : Nonempty (JpegCompInv ctx row col (c + 1) outS outM djComp sNext) :=
        Nonempty.intro {
          dj := djB
          corr := corrNext
          hl19 := hl19Next
          hl20 := hl20Next
          hl21 := hl21Next
          hcs := hcsNext
          hcsSafe := hsafeNext }
      exact ⟨sF, sNext, hBody, hInc, hInvNext⟩

/-- Exact component-loop (loop 3) run with the spec final block state. -/
theorem jpegComponentLoop_exact (ctx : JpegCtx) (row col : Nat)
    (outS outM : List UInt8) (djComp : DJ) (s : State)
    (I0 : JpegCompInv ctx row col 0 outS outM djComp s) :
    ∃ sF : State,
      ExS Gen.prog s Gen.ni_jpeg_decode_into_loop3 .normal sF ∧
      Nonempty (JpegStateCorr ctx sF djComp outS outM) ∧
      sF.locals 19 = some (.int ⟨64, false⟩ col) ∧
      sF.locals 20 = some (.int ⟨64, false⟩ row) ∧
      sF.locals 21 = some (.int ⟨8, false⟩ ctx.st.nscan) := by
  let Inv : Nat → State → Prop := fun c s' =>
    Nonempty (JpegCompInv ctx row col c outS outM djComp s')
  have hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) := by
    intro kk s' h; rcases h with ⟨I⟩; exact I.hl21
  have hnscan256 : ctx.st.nscan < 256 := by
    have := ctx.hLayout.nscan_le3; omega
  have hcond : ∀ (s' : State) (kk : Nat), kk ≤ ctx.st.nscan →
      Inv kk s' →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s'
        (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))))
        (boolVal (decide (kk < ctx.st.nscan))) := by
    intro s' kk hle hInv hl21
    rcases hInv with ⟨I⟩
    have hloadN := (infoLoad_of_matches s'.mem ctx.p.infoPtr ctx.infoBlk ctx.st
      I.corr.g.hinfo ctx.hInfoM).nscan
    have hloadNEv : EvE Gen.prog s'
        (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))
        (.int ⟨8, false⟩ ctx.st.nscan) :=
      ev_load_info_field s' ctx.p.infoPtr 3312 ctx.st.nscan ctx.infoBlk
        I.corr.g.hl2 I.corr.g.hinfo (by have := ctx.hInfoM.hlen; omega) hloadN
    have hc256 : kk < 256 := by omega
    exact mcuComp_cond_of_load s' kk ctx.st.nscan hl21 hloadNEv hc256 hnscan256
  have hstep : ∀ (s' : State) (kk : Nat), kk < ctx.st.nscan → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' mcuCompBody .normal s1 ∧
        ExS Gen.prog s1 jpegCompStepStmt .normal s2 ∧
        Inv (kk + 1) s2 := by
    intro s' kk hklt hInv
    rcases hInv with ⟨I⟩
    obtain ⟨s1, s2, hBody, hInc, hInv'⟩ :=
      jpegComponent_step_exact ctx row col kk outS outM djComp s' I hklt
    exact ⟨s1, s2, hBody, hInc, hInv'⟩
  obtain ⟨sF, hLoop3, hInvF⟩ :=
    ni_jpeg_decode_mcu_exact Inv hLoc s 0 ctx.st.nscan (Nonempty.intro I0)
      (by omega) hcond hstep
  rcases hInvF with ⟨IF⟩
  have hcsF := IF.hcs
  have hf : ctx.st.nscan - ctx.st.nscan + 1 = 1 := by omega
  rw [hf, jpegMcuCS_succ] at hcsF
  rw [if_pos (by omega : ctx.st.nscan ≥ ctx.st.nscan)] at hcsF
  simp only [Except.ok.injEq] at hcsF
  refine ⟨sF, hLoop3, ?_, IF.hl19, IF.hl20, IF.hl21⟩
  exact Nonempty.intro (by rw [← hcsF]; exact IF.corr)



/-- Cast of the zero `u32` constant to `u64`. -/
theorem evalCast_u32_u64_zero :
    evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 0) = .ok (.int ⟨64, false⟩ 0) := by
  simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]

/-- The concrete per-MCU callback: run one complete MCU (set21, loop3,
    set40, loop6), match the spec `jpegMCU`, and update the output prefix. -/
theorem jpegMcuRun_concrete (ctx : JpegCtx) : JpegMcuRun ctx := by
  intro row col sA dj outS outM hReady hSpec
  rcases hReady with ⟨hcorrN, hl19A, hl20A, hrowlt, hcol, hprefix, hCsSafe⟩
  rcases hcorrN with ⟨hcorrA⟩
  rcases hSpec with ⟨djS, outSS, hMCUok⟩
  let st := ctx.st
  let ent := ctx.data.drop ctx.st.scanOffset
  let esize := ctx.size - ctx.st.scanOffset
  -- Decompose the spec MCU into blocks and output
  have hMCUeq := hMCUok
  rw [jpegMCU_eq_spec] at hMCUeq
  cases hBlocks : jpegMcuBlocks ctx.st ent esize dj with
  | error e =>
      rw [hBlocks] at hMCUeq
      cases hMCUeq
  | ok dj1 =>
      rw [hBlocks] at hMCUeq
      let outS1 := jpegMcuOut ctx.st dj1 outS row col
      let outM1 := jpegMcuOutFixed ctx.st dj1 outM row col
      have hSpecMCU : jpegMCU ctx.st ent esize dj outS row col = .ok (dj1, outS1) := by
        rw [jpegMCU_eq_spec, hBlocks]
      -- Step 1: set local 21 = 0
      let s0 : State := { sA with locals := sA.locals.upd 21 (.int ⟨8, false⟩ 0) }
      have hSet21 : ExS Gen.prog sA
          (.set 21 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s0 := by
        apply ExS.set
        exact EvE.cast (EvE.const _) (evalCast_u32_u8_small 0 (by norm_num))
      have hcorr0 : JpegStateCorr ctx s0 dj outS outM :=
        JpegStateCorr.updGe19_ne ctx sA dj outS outM hcorrA 21
          (.int ⟨8, false⟩ 0) (Or.inr (by omega)) (by decide) (by decide) (by decide)
      have hl21_0 : s0.locals 21 = some (.int ⟨8, false⟩ 0) := by simp [s0]
      have hl19_0 : s0.locals 19 = some (.int ⟨64, false⟩ col) := by
        simpa [s0, Locals.upd] using hl19A
      have hl20_0 : s0.locals 20 = some (.int ⟨64, false⟩ row) := by
        simpa [s0, Locals.upd] using hl20A
      have hcs0 : NANO.jpegMCU.cs ctx.st ent esize (ctx.st.nscan - 0 + 1) 0 dj = .ok dj1 := by
        have hf : ctx.st.nscan - 0 + 1 = ctx.st.nscan + 1 := by omega
        rw [hf]
        simpa [jpegMcuBlocks] using hBlocks
      have hsafe0 : JpegCsDcSafe ctx.st ent esize (ctx.st.nscan - 0 + 1) 0 dj := by
        have hf : ctx.st.nscan - 0 + 1 = ctx.st.nscan + 1 := by omega
        rw [hf]; exact hCsSafe
      let I0 : JpegCompInv ctx row col 0 outS outM dj1 s0 := {
        dj := dj
        corr := hcorr0
        hl19 := hl19_0
        hl20 := hl20_0
        hl21 := hl21_0
        hcs := hcs0
        hcsSafe := hsafe0 }
      -- Step 2: loop 3
      obtain ⟨sB2, hLoop3, ⟨hcorrB⟩, hl19B, hl20B, hl21B⟩ :=
        jpegComponentLoop_exact ctx row col outS outM dj1 s0 I0
      -- Step 3: set local 40 = 0
      let sC : State := { sB2 with locals := sB2.locals.upd 40 (.int ⟨64, false⟩ 0) }
      have hSet40 : ExS Gen.prog sB2
          (.set 40 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal sC := by
        apply ExS.set
        exact EvE.cast (EvE.const _) evalCast_u32_u64_zero
      -- Build the row invariant for loop 6
      have hgC : JpegGlobal ctx sC := by
        have h := JpegGlobal.upd_locals ctx sB2 hcorrB.g 40
          (.int ⟨64, false⟩ 0) (Or.inr (by omega))
        simpa [sC] using h
      have hl19C : sC.locals 19 = some (.int ⟨64, false⟩ col) := by
        simpa [sC, Locals.upd] using hl19B
      have hl20C : sC.locals 20 = some (.int ⟨64, false⟩ row) := by
        simpa [sC, Locals.upd] using hl20B
      have hl40C : sC.locals 40 = some (.int ⟨64, false⟩ 0) := by simp [sC]
      have houtC : sC.mem ctx.p.outPtr = some outM := by simpa [sC] using hcorrB.houtM
      let invRow : JpegRowInv ctx dj1 col row 0 outM sC := {
        g := hgC
        hdec := hcorrB.hdec
        hdeclen := hcorrB.hdecLen
        hl19 := hl19C
        hl20 := hl20C
        hl40 := hl40C
        hout := houtC
        houtlen := hcorrB.houtMlen
        hyyle := Nat.zero_le _
        hbxlt := by simpa [jpegMcuX, jpegStMcuX] using hcol
        hrowlt := by simpa [jpegMcuY, jpegStMcuY] using hrowlt
        hheightpos := ctx.hLayout.height_pos }
      -- Step 4: loop 6
      obtain ⟨sD, hLoop6, hRowDone⟩ :=
        jpegRow_loop_exact ctx dj1 col row 0 outM sC invRow
      have hl3C : sC.locals 3 = some (.ptr ctx.p.outPtr 0) := by
        simpa [sC, Locals.upd] using hcorrB.g.hl3
      have hframe := ni_jpeg_decode_into_loop6_frame sC sD .normal ctx.p.outPtr hLoop6 hl3C
      have hframeMem : ∀ a, a ≠ ctx.p.outPtr → sD.mem a = sB2.mem a := by
        intro a ha
        have h1 := hframe.2.2.2 a ha
        have h2 : sC.mem a = sB2.mem a := by simp [sC]
        exact h1.trans h2
      have houtD : sD.mem ctx.p.outPtr = some outM1 := by
        have h := hRowDone.hout
        have hzero : ctx.st.maxV * 8 - 0 = ctx.st.maxV * 8 := by omega
        have hfix : jpegYSFixed ctx.st dj1 row col (ctx.st.maxV * 8 - 0) 0 outM =
            outM1 := by
          dsimp [outM1, jpegMcuOutFixed]
        rw [hfix] at h
        exact h
      have htmpD : ∃ tmpblk : List UInt8,
          sD.mem ctx.p.tmpPtr = some tmpblk ∧ tmpblk.length = 512 := by
        rcases hcorrB.htmp with ⟨tmpblk, hmem, hlen⟩
        refine ⟨tmpblk, ?_, hlen⟩
        rw [hframeMem ctx.p.tmpPtr ctx.hPtrDist.tmpPtr_outPtr]
        exact hmem
      have hbrD : JpegBrMatch ctx sD dj1.br := by
        let r := hcorrB.hbr
        refine {
          bd := r.bd, esize := r.esize, saw := r.saw, val := r.val, sym := r.sym,
          tail := r.tail
          hmem := ?_
          hbd := r.hbd, hes := r.hes, hbp := r.hbp, hbc := r.hbc, hbb := r.hbb,
          hval := r.hval, hsym := r.hsym, hsaw := r.hsaw, htail := r.htail }
        rw [hframeMem ctx.p.brPtr ctx.hPtrDist.brPtr_outPtr]
        exact r.hmem
      have hcorrD : JpegStateCorr ctx sD dj1 outS1 outM1 := by
        have houtSlen : outS1.length = ctx.st.width * ctx.st.channels * ctx.st.height := by
          dsimp [outS1]
          rw [jpegMcuOut_length]
          exact hcorrB.houtSlen
        have houtMlen : outM1.length = ctx.st.width * ctx.st.channels * ctx.st.height := by
          dsimp [outM1]
          rw [jpegMcuOutFixed_length]
          exact hcorrB.houtMlen
        refine {
          g := hRowDone.g
          hblocks := ?_
          hblocksLen := hcorrB.hblocksLen
          hwrap := hcorrB.hwrap
          hdec := hRowDone.hdec
          hdecLen := hRowDone.hdeclen
          houtM := houtD
          houtSlen := houtSlen
          houtMlen := houtMlen
          htmp := htmpD
          hbr := hbrD
          hpd0 := ?_
          hpd1 := ?_
          hpd2 := ?_ }
        · rw [hframeMem ctx.p.blockPtr ctx.hPtrDist.blockPtr_outPtr]
          exact hcorrB.hblocks
        · have hC : sC.locals 22 = sB2.locals 22 := by simp [sC, Locals.upd]
          have hloc : sD.locals 22 = sB2.locals 22 := hframe.1.trans hC
          rw [hloc]; exact hcorrB.hpd0
        · have hC : sC.locals 23 = sB2.locals 23 := by simp [sC, Locals.upd]
          have hloc : sD.locals 23 = sB2.locals 23 := hframe.2.1.trans hC
          rw [hloc]; exact hcorrB.hpd1
        · have hC : sC.locals 24 = sB2.locals 24 := by simp [sC, Locals.upd]
          have hloc : sD.locals 24 = sB2.locals 24 := hframe.2.2.1.trans hC
          rw [hloc]; exact hcorrB.hpd2
      -- Assemble loop7Then
      have hThen := loop7_step_exs sA s0 sB2 sC sD hSet21 hLoop3 hSet40 hLoop6
      have hprefix1 : JpegOutPrefix ctx row (col + 1) outM1 outS1 := by
        have h := jpegMcuOut_prefix_step ctx dj1 row col outM outS
          hcorrB.houtMlen hcorrB.houtSlen hprefix
        simpa [outM1, outS1] using h
      refine ⟨sD, dj1, outS1, outM1, hThen, hSpecMCU, Nonempty.intro hcorrD,
        hRowDone.hl19, hRowDone.hl20, hprefix1⟩

end NANO.C.Proofs
