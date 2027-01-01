/-
  Concrete no-provider outer decode assembly for `ni_jpeg_decode_into` (fid 43).

  This module constructs the `JpegCtx` used by `NiJpegDecodeOuter`, runs the
  verified prologue to loop 8, and composes with `jpegDecodeLoop_spec` and the
  concrete MCU callback (`hMcuRun`).
  The checked predictor invariant supplies the signed arithmetic bounds.
-/
import Mathlib
import NANO.C.Proofs.NiJpegPredictors
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Mono
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeTop6
import NANO.C.Proofs.NiJpegDecodeOuter
import NANO.C.Proofs.NiJpegDecodeOutputSpec
import NANO.C.Proofs.NiJpegBlockCtx
import NANO.C.Proofs.NiJpegBlockRefine
import NANO.C.Proofs.NiJpegMcuConcrete

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Fixed decoder pointers in the order used by the load shell. -/
def jpegPtrsOf (bd ip op bp dp tp brp : Nat) : JpegPtrs :=
  { infoPtr := ip, blockPtr := bp, declkPtr := dp, tmpPtr := tp,
    brPtr := brp, outPtr := op, bd := bd }


/-- Build the fixed decoder context from the static header/memory facts. -/
def mkJpegCtx (st : JpegSt) (size : Nat) (data infoBlk : List UInt8)
    (bd ip op bp dp tp brp : Nat)
    (hInfoM : StateInv.InfoMatches infoBlk st)
    (hLayout : JpegLayout st)
    (hPtrDist : JpegPtrDistinct (jpegPtrsOf bd ip op bp dp tp brp))
    (hScanLe : st.scanOffset ≤ data.length)
    (hScanSize : st.scanOffset ≤ size)
    (hSizeLe : size ≤ data.length)
    (hBd32 : bd < 4294967296)
    (hScan32 : st.scanOffset < 4294967295)
    (hSize64 : size < 18446744073709551616)
    (hScan64 : st.scanOffset < 18446744073709551616) : JpegCtx :=
  { st := st
    size := size
    data := data
    infoBlk := infoBlk
    p := jpegPtrsOf bd ip op bp dp tp brp
    hInfoM := hInfoM
    hLayout := hLayout
    hPtrDist := hPtrDist
    hScanLe := hScanLe
    hScanSize := hScanSize
    hSizeLe := hSizeLe
    hBd32 := hBd32
    hScan32 := hScan32
    hSize64 := hSize64
    hScan64 := hScan64 }

/-- `InfoMatches` slice at 18 expressed with `encodeLE 1`. -/
theorem info_channelsSlice_enc {blk : List UInt8} {st : JpegSt}
    (hm : StateInv.InfoMatches blk st) :
    (blk.drop 18).take 1 = encodeLE 1 st.channels := by
  rw [hm.channelsSlice]
  simp [encodeLE, Nat.mod_eq_of_lt hm.channels8]

/-- `InfoMatches` slice at 3322 expressed with `encodeLE 1`. -/
theorem info_haveRestartSlice_enc {blk : List UInt8} {st : JpegSt}
    (hm : StateInv.InfoMatches blk st) :
    (blk.drop 3322).take 1 =
      encodeLE 1 (if st.haveRestart then 1 else 0) := by
  rw [hm.haveRestartSlice]
  have hlt : (if st.haveRestart then 1 else 0 : Nat) < 256 := by split <;> omega
  simp [encodeLE, Nat.mod_eq_of_lt hlt]

/-- Extract the successful-path guards from `jpegDecodeInto = .ok`. -/
theorem jpegDecodeInto_ok_guards (st : JpegSt) (size : Nat) (d : List UInt8)
    (outCap : Nat) (out : List UInt8)
    (h : jpegDecodeInto st size d outCap = .ok out) :
    st.width * st.channels ≠ 0 ∧
    st.width * st.channels * st.height ≤ outCap ∧
    ¬ (st.haveRestart = true ∧ st.restart ≠ 0) := by
  rw [jpegDecodeInto_eq_go] at h
  by_cases h1 : st.width * st.channels = 0
  · rw [if_pos h1] at h; cases h
  by_cases h2 : outCap < st.width * st.channels * st.height
  · rw [if_neg h1, if_pos h2] at h; cases h
  by_cases h3 : st.haveRestart = true ∧ st.restart ≠ 0
  · rw [if_neg h1, if_neg h2, if_pos h3] at h; cases h
  rw [if_neg h1, if_neg h2, if_neg h3] at h
  exact ⟨h1, by omega, h3⟩

/-- Concrete decode body refinement from a prepared `JpegCtx`, a spec-level
    DC-safety predicate, and the concrete per-MCU callback. -/
def jpegResultCode : Except Nat (List UInt8) → Nat
  | .ok _ => 0
  | .error e => e

theorem ni_jpeg_decode_into_exs_of_ctx (ctx : JpegCtx) (m : Mem) (ro : Bool)
    (hro : ro = false) (tmpblk : List UInt8) (result : Except Nat (List UInt8)) (outCap : Nat)
    (esize0 bp0 bb0 bc0 saw0 val0 sym0 : Nat)
    (hInfo : m ctx.p.infoPtr = some ctx.infoBlk)
    (hData : m ctx.p.bd = some ctx.data)
    (hOutMem : m ctx.p.outPtr = some (jpegInitOut ctx.st))
    (hBlkMem : m ctx.p.blockPtr = some
      (jpegBlockWordsBytes (jpegDecodeInitDJ ctx.st).blocks))
    (hDecMem : m ctx.p.declkPtr = some (jpegDecodeInitDJ ctx.st).dec)
    (hTmpMem : m ctx.p.tmpPtr = some tmpblk) (hTmpLen : tmpblk.length = 512)
    (hBrInit : m ctx.p.brPtr = some
      (jbrBlockVO ctx.p.bd 0 esize0 bp0 bb0 bc0 saw0 val0 sym0 jpegReaderPadding))
    (hval0 : val0 < 4294967296) (hsym0 : sym0 < 256) (hsaw0 : saw0 < 4294967296)
    (hbdne : ctx.p.bd ≠ 0) (hipne : ctx.p.infoPtr ≠ 0)
    (hopne : ctx.p.outPtr ≠ 0) (hbpne : ctx.p.blockPtr ≠ 0)
    (hdpne : ctx.p.declkPtr ≠ 0) (htpne : ctx.p.tmpPtr ≠ 0)
    (hbrpne : ctx.p.brPtr ≠ 0)
    (hsoLe : ctx.st.scanOffset ≤ ctx.size)
    (hsoBytes : ctx.st.scanOffset ≤ ctx.data.length)
    (hcap : ctx.st.width * ctx.st.channels * ctx.st.height ≤ outCap)
    (hcap64 : outCap < 18446744073709551616)
    (hrestart : ¬ (ctx.st.haveRestart = true ∧ ctx.st.restart ≠ 0))
    (hDec : jpegDecodeInto ctx.st ctx.size ctx.data outCap = result)
    (hDcSafe : JpegGoDcSafe ctx.st (ctx.data.drop ctx.st.scanOffset)
      (ctx.size - ctx.st.scanOffset) ((jpegMcuList ctx.st).length + 1)
      (jpegMcuList ctx.st) (jpegDecodeInitDJ ctx.st) (jpegInitOut ctx.st))
    (hMcuRun : JpegMcuRun ctx) :
    ∃ s', ExS Gen.prog
      (jpegEntryState ctx.p.bd ctx.size ctx.p.infoPtr ctx.p.outPtr
        ctx.p.blockPtr ctx.p.declkPtr ctx.p.tmpPtr ctx.p.brPtr outCap m ro)
      Gen.ni_jpeg_decode_into.body (.ret (some (.int ⟨32, true⟩ (jpegResultCode result)))) s' ∧
      ∀ outBlk, result = .ok outBlk → s'.mem ctx.p.outPtr = some outBlk ∧ s'.ro = ro := by
  let p := ctx.p
  let st := ctx.st
  let s0 : State := jpegEntryState p.bd ctx.size p.infoPtr p.outPtr
    p.blockPtr p.declkPtr p.tmpPtr p.brPtr outCap m ro
  have hwpos : 0 < st.width := by
    have hs := ctx.hLayout.stride_pos
    by_contra h
    have : st.width = 0 := by omega
    rw [this] at hs; simp at hs
  have hhpos : 0 < st.height := ctx.hLayout.height_pos
  let brTail : List UInt8 := encodeLE 4 val0 ++ encodeLE 1 sym0 ++ jpegReaderPadding
  have hbrPrologue : m p.brPtr = some
      (jbrBlock ctx.p.bd esize0 bp0 bb0 bc0 saw0 brTail) := by
    simpa [brTail, jbrBlockVO, jbrBlockO, jbrBlock] using hBrInit
  have hInfoLen : 3323 ≤ ctx.infoBlk.length := by
    have := ctx.hInfoM.hlen; omega
  have hPrologue0 := ni_jpeg_decode_into_prologue_nobx_left_exs_gen m ro hro
    p.bd ctx.size p.infoPtr p.outPtr p.blockPtr p.declkPtr p.tmpPtr p.brPtr
    outCap st ctx.infoBlk ctx.data brTail esize0 bp0 bb0 bc0 saw0
    hbdne hipne hopne hbpne hdpne htpne hbrpne hInfo hInfoLen
    ctx.hInfoM.scanOffsetSlice (ctx.hInfoM.widthSlice (Nat.ne_of_gt hwpos))
    (ctx.hInfoM.heightSlice (Nat.ne_of_gt hhpos))
    (info_channelsSlice_enc ctx.hInfoM) ctx.hInfoM.restartSlice
    (info_haveRestartSlice_enc ctx.hInfoM)
    (ctx.hInfoM.layout.maxHSlice (Nat.ne_of_gt hwpos))
    (ctx.hInfoM.layout.maxVSlice (Nat.ne_of_gt hwpos))
    ctx.hInfoM.scanOffset64 ctx.hScan32 hsoLe
    ctx.hInfoM.width32 ctx.hInfoM.height32 ctx.hInfoM.channels8 ctx.hInfoM.restart16
    ctx.hInfoM.layout.maxH8 ctx.hInfoM.layout.maxV8
    ctx.hLayout.maxH_pos ctx.hLayout.maxV_pos
    (Nat.ne_of_gt ctx.hLayout.stride_pos)
    ctx.hLayout.height_cap hcap hrestart hData hsoBytes hbrPrologue
    (ctx.hPtrDist.infoPtr_brPtr.symm) ctx.hPtrDist.brPtr_bd ctx.hBd32 ctx.hSize64
    hcap64
  let sMid : State :=
    { locals := jpegEntryFinalLocalsNoBx s0 st
        (st.width * st.channels) (st.maxH * 8) (st.maxV * 8)
        ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))
        ((st.height + st.maxV * 8 - 1) / (st.maxV * 8)),
      mem := m.upd p.brPtr
        (jbrBlock' p.bd st.scanOffset (ctx.size - st.scanOffset) 0 0 0 0 brTail),
      ro := ro }
  have hPrologue : ExS Gen.prog s0 niJpegDecodePrologueNoBxLeft .normal sMid := by
    simpa [sMid, s0, st] using hPrologue0
  have hPrologueFlat : ExS Gen.prog s0
      (foldlSeq flatPrologueStmt flatPrologueTail) .normal sMid :=
    (prologueLeft_exs_flat_iff Gen.prog s0 .normal sMid).1 hPrologue
  have hCast0_64 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 0) =
      .ok (.int ⟨64, false⟩ 0) := by
    simp [evalCast, IntTy.modulus]
  let sSet20 : State := { sMid with locals := sMid.locals.upd 20 (.int ⟨64, false⟩ 0) }
  have hSet20 : ExS Gen.prog sMid
      (.set 20 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal sSet20 := by
    exact ExS.set (EvE.cast (EvE.const _) hCast0_64)
  have hmid_info : sSet20.mem p.infoPtr = some ctx.infoBlk := by
    simp [sSet20, sMid, Mem.upd, p, ctx.hPtrDist.infoPtr_brPtr, hInfo]
  have hmid_data : sSet20.mem p.bd = some ctx.data := by
    simp [sSet20, sMid, Mem.upd, p, ctx.hPtrDist.brPtr_bd.symm, hData]
  have hl0 : sSet20.locals 0 = some (.ptr p.bd 0) := by
    rfl
  have hl1 : sSet20.locals 1 = some (.int ⟨64, false⟩ ctx.size) := by
    rfl
  have hl2 : sSet20.locals 2 = some (.ptr p.infoPtr 0) := by
    rfl
  have hl3 : sSet20.locals 3 = some (.ptr p.outPtr 0) := by
    rfl
  have hl5 : sSet20.locals 5 = some (.ptr p.blockPtr 0) := by
    rfl
  have hl6 : sSet20.locals 6 = some (.ptr p.declkPtr 0) := by
    rfl
  have hl7 : sSet20.locals 7 = some (.ptr p.tmpPtr 0) := by
    rfl
  have hl8 : sSet20.locals 8 = some (.ptr p.brPtr 0) := by
    rfl
  have hl9 : sSet20.locals 9 = some (.int ⟨32, false⟩ st.width) := by
    rfl
  have hl10 : sSet20.locals 10 = some (.int ⟨32, false⟩ st.height) := by
    rfl
  have hl11 : sSet20.locals 11 = some (.int ⟨8, false⟩ st.channels) := by
    rfl
  have hl12 : sSet20.locals 12 = some (.int ⟨64, false⟩ (st.width * st.channels)) := by
    rfl
  have hl13 : sSet20.locals 13 = some (.int ⟨64, false⟩ st.maxH) := by
    rfl
  have hl14 : sSet20.locals 14 = some (.int ⟨64, false⟩ st.maxV) := by
    rfl
  have hl15 : sSet20.locals 15 = some (.int ⟨64, false⟩ (st.maxH * 8)) := by
    rfl
  have hl16 : sSet20.locals 16 = some (.int ⟨64, false⟩ (st.maxV * 8)) := by
    rfl
  have hl17 : sSet20.locals 17 = some (.int ⟨64, false⟩
      ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))) := by
    rfl
  have hl18 : sSet20.locals 18 = some (.int ⟨64, false⟩
      ((st.height + st.maxV * 8 - 1) / (st.maxV * 8))) := by
    rfl
  have hl20 : sSet20.locals 20 = some (.int ⟨64, false⟩ 0) := by
    rfl
  have hl22 : sSet20.locals 22 = some (.int ⟨32, true⟩ 0) := by
    rfl
  have hl23 : sSet20.locals 23 = some (.int ⟨32, true⟩ 0) := by
    rfl
  have hl24 : sSet20.locals 24 = some (.int ⟨32, true⟩ 0) := by
    rfl
  have hg : JpegGlobal ctx sSet20 :=
    { hinfo := hmid_info
      hdata := hmid_data
      hro := hro
      hl0 := hl0
      hl1 := hl1
      hl2 := hl2
      hl3 := hl3
      hl5 := hl5
      hl6 := hl6
      hl7 := hl7
      hl8 := hl8
      hl9 := hl9
      hl10 := hl10
      hl11 := hl11
      hl12 := hl12
      hl13 := hl13
      hl14 := hl14
      hl15 := hl15
      hl16 := hl16
      hl17 := hl17
      hl18 := hl18 }
  have hblocks : sSet20.mem p.blockPtr = some
      (jpegBlockWordsBytes (jpegDecodeInitDJ st).blocks) := by
    simp [sSet20, sMid, Mem.upd, p, st, ctx.hPtrDist.blockPtr_brPtr, hBlkMem]
  have hdec : sSet20.mem p.declkPtr = some (jpegDecodeInitDJ st).dec := by
    simp [sSet20, sMid, Mem.upd, p, st, ctx.hPtrDist.declkPtr_brPtr, hDecMem]
  have hout : sSet20.mem p.outPtr = some (jpegInitOut st) := by
    simp [sSet20, sMid, Mem.upd, p, st, ctx.hPtrDist.brPtr_outPtr.symm, hOutMem]
  have htmp : ∃ tmpblk : List UInt8,
      sSet20.mem p.tmpPtr = some tmpblk ∧ tmpblk.length = 512 := by
    refine ⟨tmpblk, ?_, hTmpLen⟩
    simp [sSet20, sMid, Mem.upd, p, ctx.hPtrDist.tmpPtr_brPtr, hTmpMem]
  have hmemBr : sSet20.mem p.brPtr = some
      (jbrBlockVO p.bd st.scanOffset (ctx.size - st.scanOffset)
        0 0 0 0 val0 sym0 jpegReaderPadding) := by
    simp [sSet20, sMid, Mem.upd, p, st, jbrBlock', jbrBlockVO, jbrBlockO, brTail]
  have hbr : JpegBrMatch ctx sSet20 (jpegDecodeInitDJ st).br :=
    { bd := p.bd
      esize := ctx.size - st.scanOffset
      saw := 0
      val := val0
      sym := sym0
      tail := jpegReaderPadding
      hmem := by simpa [jpegDecodeInitDJ, st] using hmemBr
      hbd := rfl
      hes := rfl
      hbp := by simp [jpegDecodeInitDJ]
      hbc := by simp [jpegDecodeInitDJ]
      hbb := by simp [jpegDecodeInitDJ]
      hval := hval0
      hsym := hsym0
      hsaw := by norm_num
      htail := rfl }
  have hpd0 : sSet20.locals 22 =
      some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (jpegDecodeInitDJ st).pd0)) := by
    rw [hl22]
    have hw0 : IntTy.wrap ⟨32, true⟩ (jpegDecodeInitDJ st).pd0 = 0 := by
      simp [jpegDecodeInitDJ, IntTy.wrap, IntTy.modulus]
    simp [hw0]
  have hpd1 : sSet20.locals 23 =
      some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (jpegDecodeInitDJ st).pd1)) := by
    rw [hl23]
    have hw0 : IntTy.wrap ⟨32, true⟩ (jpegDecodeInitDJ st).pd1 = 0 := by
      simp [jpegDecodeInitDJ, IntTy.wrap, IntTy.modulus]
    simp [hw0]
  have hpd2 : sSet20.locals 24 =
      some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (jpegDecodeInitDJ st).pd2)) := by
    rw [hl24]
    have hw0 : IntTy.wrap ⟨32, true⟩ (jpegDecodeInitDJ st).pd2 = 0 := by
      simp [jpegDecodeInitDJ, IntTy.wrap, IntTy.modulus]
    simp [hw0]
  obtain ⟨sF, hLoop8Ex, post⟩ :=
    jpegDecodeLoop_spec ctx outCap result sSet20 hDec hcap hrestart hg hl20 hblocks hdec hout htmp
      hbr hpd0 hpd1 hpd2 hDcSafe hMcuRun
  have hTailRight : ExS Gen.prog sMid
      (.seq (.set 20 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
        (.seq Gen.ni_jpeg_decode_into_loop8
          (.ret (some (.const (.int ⟨32, true⟩ 0))))))
      (.ret (some (.int ⟨32, true⟩ (jpegResultCode result)))) sF :=
    by
      apply ExS.seq hSet20
      cases result with
      | ok out => exact ExS.seq hLoop8Ex (ExS.ret (EvE.const _))
      | error e => exact ExS.seq_ret hLoop8Ex
  have hTail : ExS Gen.prog sMid decodeTailStmt
      (.ret (some (.int ⟨32, true⟩ (jpegResultCode result)))) sF := by
    exact ExS.seq_assoc_symm hTailRight
  have hComp : ExS Gen.prog s0
      (.seq (foldlSeq flatPrologueStmt flatPrologueTail) decodeTailStmt)
      (.ret (some (.int ⟨32, true⟩ (jpegResultCode result)))) sF :=
    ExS.seq hPrologueFlat hTail
  have hCompLeft : ExS Gen.prog s0
      (foldlSeq flatPrologueStmt (flatPrologueTail ++ [decodeTailStmt]))
      (.ret (some (.int ⟨32, true⟩ (jpegResultCode result)))) sF := by
    simpa [foldlSeq_append_singleton] using hComp
  have hRot := (exs_foldlSeq_iff_seqList Gen.prog flatPrologueStmt
    (flatPrologueTail ++ [decodeTailStmt]) s0
    (.ret (some (.int ⟨32, true⟩ (jpegResultCode result)))) sF).1 hCompLeft
  have hWhole : ExS Gen.prog s0 Gen.ni_jpeg_decode_into.body
      (.ret (some (.int ⟨32, true⟩ (jpegResultCode result)))) sF := by
    simpa [decode_body_eq_seqList_append] using hRot
  refine ⟨sF, ?_, ?_⟩
  · simpa [s0, p, st] using hWhole
  · intro out eq
    obtain ⟨hmemF,hroF⟩ := post out eq
    exact ⟨hmemF,hroF.trans hro.symm⟩

/-- Concrete decode top theorem: the per-MCU callback is discharged by
    `jpegMcuRun_concrete`. Predictor safety follows from the DC guard. -/
theorem ni_jpeg_decode_into_exs_concrete (ctx : JpegCtx) (m : Mem) (ro : Bool)
    (hro : ro = false) (tmpblk : List UInt8) (result : Except Nat (List UInt8)) (outCap : Nat)
    (esize0 bp0 bb0 bc0 saw0 val0 sym0 : Nat)
    (hInfo : m ctx.p.infoPtr = some ctx.infoBlk)
    (hData : m ctx.p.bd = some ctx.data)
    (hOutMem : m ctx.p.outPtr = some (jpegInitOut ctx.st))
    (hBlkMem : m ctx.p.blockPtr = some
      (jpegBlockWordsBytes (jpegDecodeInitDJ ctx.st).blocks))
    (hDecMem : m ctx.p.declkPtr = some (jpegDecodeInitDJ ctx.st).dec)
    (hTmpMem : m ctx.p.tmpPtr = some tmpblk) (hTmpLen : tmpblk.length = 512)
    (hBrInit : m ctx.p.brPtr = some
      (jbrBlockVO ctx.p.bd 0 esize0 bp0 bb0 bc0 saw0 val0 sym0 jpegReaderPadding))
    (hval0 : val0 < 4294967296) (hsym0 : sym0 < 256) (hsaw0 : saw0 < 4294967296)
    (hbdne : ctx.p.bd ≠ 0) (hipne : ctx.p.infoPtr ≠ 0)
    (hopne : ctx.p.outPtr ≠ 0) (hbpne : ctx.p.blockPtr ≠ 0)
    (hdpne : ctx.p.declkPtr ≠ 0) (htpne : ctx.p.tmpPtr ≠ 0)
    (hbrpne : ctx.p.brPtr ≠ 0)
    (hsoLe : ctx.st.scanOffset ≤ ctx.size)
    (hsoBytes : ctx.st.scanOffset ≤ ctx.data.length)
    (hcap : ctx.st.width * ctx.st.channels * ctx.st.height ≤ outCap)
    (hcap64 : outCap < 18446744073709551616)
    (hrestart : ¬ (ctx.st.haveRestart = true ∧ ctx.st.restart ≠ 0))
    (hDec : jpegDecodeInto ctx.st ctx.size ctx.data outCap = result) :
    ∃ s', ExS Gen.prog
      (jpegEntryState ctx.p.bd ctx.size ctx.p.infoPtr ctx.p.outPtr
        ctx.p.blockPtr ctx.p.declkPtr ctx.p.tmpPtr ctx.p.brPtr outCap m ro)
      Gen.ni_jpeg_decode_into.body (.ret (some (.int ⟨32, true⟩ (jpegResultCode result)))) s' ∧
      ∀ outBlk, result = .ok outBlk → s'.mem ctx.p.outPtr = some outBlk ∧ s'.ro = ro :=
  ni_jpeg_decode_into_exs_of_ctx ctx m ro hro tmpblk result outCap
    esize0 bp0 bb0 bc0 saw0 val0 sym0
    hInfo hData hOutMem hBlkMem hDecMem hTmpMem hTmpLen hBrInit
    hval0 hsym0 hsaw0 hbdne hipne hopne hbpne hdpne htpne hbrpne
    hsoLe hsoBytes hcap hcap64 hrestart hDec (jpeg_predictors_safe _ _ _) (jpegMcuRun_concrete ctx)

end NANO.C.Proofs
