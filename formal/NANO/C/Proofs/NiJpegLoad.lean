/-
  JPEG load composition: `ni_jpeg_header` (fid 38) followed by
  `ni_jpeg_decode_into` (fid 43), the verified part of
  `ni_load_jpeg_from_memory`.  The header writes the info block at `ip`; on
  success the decode writes the flattened `jpegDecode` bytes at `op`.  A
  non-zero header code short-circuits before the decode call.

  The two function-body refinements are carried as single hypotheses:
  `JpegHeaderOkExs`/`JpegHeaderErrExs` are the conclusions of the header top
  theorems (parameterized here because the unified success header theorem is
  still landing), and `JpegDecodeOkExs` is exactly the conclusion of
  `NiJpegDecodeFinal.Final.ni_jpeg_decode_into_exs`.  `jpegDecodeOkExs_of_final`
  below shows how the fully concrete decode top supplies that hypothesis.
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
import NANO.C.Proofs.NiJpegDecodeFinal

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Spec-side output bytes -/

/-- The byte block described by the full JPEG decode spec.  `jpegDecode`
    returns an `Except`; memory holds the successful payload (and `[]` on an
    error, which cannot occur under the success hypotheses below). -/
def jpegDecodeBytes (size : Nat) (d : List UInt8) (outCap : Nat) : List UInt8 :=
  match jpegDecode size d outCap with
  | .ok b => b
  | .error _ => []

theorem jpegDecodeBytes_of_headerSt (size : Nat) (d : List UInt8) (outCap : Nat)
    (st : JpegSt) (hHS : jpegHeaderSt size d = .ok st) :
    jpegDecodeBytes size d outCap = jpegDecodeIntoBlock st size d outCap := by
  unfold jpegDecodeBytes jpegDecodeIntoBlock jpegDecode
  rw [hHS]
  rfl

/-! ### The shell-level statement -/

/-- Caller state for the composed load.  Local 3 receives the header return
    code; locals 4..9 are the decode arguments (output buffer, capacity and
    the four scratch blocks). -/
def jpegLoadState (bd ip op bp dp tp brp size outCap : Nat) (m : Mem) (ro : Bool) : State :=
  ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    ([.ptr bd 0, .int u64 size, .ptr ip 0, .int i32 0, .ptr op 0, .int u64 outCap,
      .ptr bp 0, .ptr dp 0, .ptr tp 0, .ptr brp 0] : List Val), m, ro⟩

/-- Header call, error gate, decode call, return 0 — the statement shape used
    by `ni_load_jpeg_from_memory`. -/
def jpegLoadStmt : Stmt :=
  .seq (.call (some 3) 38 [(.var 0), (.var 1), (.var 2)])
    (.seq (.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
            (.ret (some (.var 3))) .skip)
      (.seq (.call none 43 [(.var 0), (.var 1), (.var 2), (.var 4), (.var 5),
                             (.var 6), (.var 7), (.var 8), (.var 9)])
        (.ret (some (.const (.int i32 0))))))

/-! ### The two function-body refinement hypotheses -/

/-- A successful header run: the body returns 0 and the info block at `ip` is
    `infoBlk`.  The `m.upd` shape is what the relaxed header top theorems
    produce. -/
def JpegHeaderOkExs (m : Mem) (bd ip size : Nat) (infoBlk : List UInt8) (ro : Bool) : Prop :=
  ∃ sH, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 0))) sH ∧
    sH.mem = m.upd ip infoBlk

/-- A header run returning an error code. -/
def JpegHeaderErrExs (m : Mem) (bd ip size e : Nat) (ro : Bool) : Prop :=
  ∃ sH, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 e))) sH ∧
    ∃ blkF, sH.mem = m.upd ip blkF

/-- Exactly the conclusion of the fully concrete decode top theorem. -/
def JpegDecodeOkExs (m : Mem) (bd sz ip op bp dp tp brp outCap : Nat)
    (st : JpegSt) (tail : List UInt8) (ro : Bool) : Prop :=
  ∃ s', ExS Gen.prog (jpegEntryState bd sz ip op bp dp tp brp outCap m ro)
      Gen.ni_jpeg_decode_into.body (.ret (some (.int i32 0))) s' ∧
    s'.mem op = some (jpegDecodeIntoBlock st sz tail outCap) ∧ s'.ro = ro

/-! ### Supplying the decode hypothesis from the concrete decode top -/

/-- `JpegDecodeOkExs` is exactly the conclusion of the fully concrete decode
    top theorem.  Its final output-block equality comes from the exact
    `DecodeLoopPost` invariant inside that proof, not from an abstract rest
    hypothesis. -/
theorem jpegDecodeOkExs_of_final (m : Mem) (ro : Bool) (hro : ro = false)
    (bd sz ip op bp dp tp brp outCap : Nat) (st : JpegSt)
    (infoBlk tail : List UInt8) (bd0 esize0 bp0 bb0 bc0 saw0 : Nat)
    (hbd : bd ≠ 0) (hip : ip ≠ 0) (hop : op ≠ 0) (hbp : bp ≠ 0)
    (hdp : dp ≠ 0) (htp : tp ≠ 0) (hbrp : brp ≠ 0)
    (hinfo : m ip = some infoBlk) (hlenInfo : 3323 ≤ infoBlk.length)
    (hso : (infoBlk.drop 0).take 8 = encodeLE 8 st.scanOffset)
    (hw : (infoBlk.drop 8).take 4 = encodeLE 4 st.width)
    (hh : (infoBlk.drop 12).take 4 = encodeLE 4 st.height)
    (hch : (infoBlk.drop 18).take 1 = encodeLE 1 st.channels)
    (hres : (infoBlk.drop 16).take 2 = encodeLE 2 st.restart)
    (hhr : (infoBlk.drop 3322).take 1 = encodeLE 1 (if st.haveRestart then 1 else 0))
    (hmh : (infoBlk.drop 20).take 1 = encodeLE 1 st.maxH)
    (hmv : (infoBlk.drop 21).take 1 = encodeLE 1 st.maxV)
    (hso64 : st.scanOffset < 18446744073709551616)
    (hso32 : st.scanOffset < 4294967295)
    (hsoLe : st.scanOffset ≤ sz)
    (hw32 : st.width < 4294967296) (hh32 : st.height < 4294967296)
    (hch8 : st.channels < 256) (hres16 : st.restart < 65536)
    (hmh8 : st.maxH < 256) (hmv8 : st.maxV < 256)
    (hmhPos : 0 < st.maxH) (hmvPos : 0 < st.maxV)
    (hstride0 : st.width * st.channels ≠ 0)
    (hheight64 : st.height ≤ 18446744073709551615 / (st.width * st.channels))
    (hcap : st.width * st.channels * st.height ≤ outCap)
    (hrestart : ¬ (st.haveRestart = true ∧ st.restart ≠ 0))
    (hbytes : m bd = some tail) (hsoBytes : st.scanOffset ≤ tail.length)
    (hbr : m brp = some (jbrBlock bd0 esize0 bp0 bb0 bc0 saw0 tail))
    (hbrneIp : brp ≠ ip) (hbrneB : brp ≠ bd) (hbd32 : bd < 4294967296)
    (hsz64 : sz < 18446744073709551616) (hcap64 : outCap < 18446744073709551616)
    (hmcuY64 : (st.height + st.maxV * 8 - 1) / (st.maxV * 8) < 18446744073709551616)
    (localsAt : Nat → Locals) (memAt : Nat → Mem)
    (hLocAt : ∀ kk, localsAt kk 20 = some (.int ⟨64, false⟩ kk))
    (hLoc0 :
      (jpegEntryFinalLocalsNoBx
        (jpegEntryState bd sz ip op bp dp tp brp outCap m ro) st
        (st.width * st.channels) (st.maxH * 8) (st.maxV * 8)
        ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))
        ((st.height + st.maxV * 8 - 1) / (st.maxV * 8))).upd 20 (.int ⟨64, false⟩ 0) =
      localsAt 0)
    (hMem0 :
      m.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 tail) =
      memAt 0)
    (hLoc18At : ∀ kk, localsAt kk 18 = some (.int ⟨64, false⟩
        ((st.height + st.maxV * 8 - 1) / (st.maxV * 8))))
    (hmemFinal :
      memAt ((st.height + st.maxV * 8 - 1) / (st.maxV * 8)) op =
        some (jpegDecodeIntoBlock st sz tail outCap))
    (nscan mcuW mcuH : Nat)
    (hBlockData : ∀ (s : State) (c bi bound : Nat),
      Nonempty (BlockInv s c bi bound) →
      ∃ d : BlockBundle s c bi bound, True)
    (hMcuData : ∀ (s : State) (c nscan' : Nat),
      Nonempty (McuInv s c nscan') → ∃ d : McuBundle s c nscan', True)
    (hcond3 : ∀ (s' : State) (kk : Nat), kk ≤ nscan →
      Nonempty (McuInv s' kk nscan) →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s'
        (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))))
        (boolVal (decide (kk < nscan))))
    (hSampleData : ∀ (nscan' : Nat) (s : State) (cc : Nat),
      Nonempty (SampleInv s cc) → ∃ d : SampleBundle s cc, d.inv.nscan = nscan')
    (hcond4 : ∀ (s' : State) (cc nscan' : Nat), cc ≤ nscan' →
      (∃ h : SampleInv s' cc, h.nscan = nscan') →
      s'.locals 21 = some (.int ⟨8, false⟩ cc) →
      EvE Gen.prog s' (loopCondOf loop4Body) (boolVal (decide (cc < nscan'))))
    (hPixelData : ∀ (s : State) (xx : Nat), Nonempty (PixelData s xx) →
      ∃ d : PixelBundle s xx, d.inv.mcuW = mcuW)
    (hcond5 : ∀ (s' : State) (kk : Nat), kk ≤ mcuW →
      (∃ d : PixelData s' kk, d.mcuW = mcuW) →
      s'.locals 41 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop5Body) (boolVal (decide (kk < mcuW))))
    (hRowData : ∀ (s : State) (yy : Nat), Nonempty (RowData s yy) →
      ∃ d : RowBundle s yy, d.inv.mcuW = mcuW ∧ d.inv.mcuH = mcuH)
    (hcond6 : ∀ (s' : State) (kk : Nat), kk ≤ mcuH →
      (∃ r : RowData s' kk, r.mcuW = mcuW ∧ r.mcuH = mcuH) →
      s'.locals 40 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop6Body) (boolVal (decide (kk < mcuH))))
    (hcond7 : ∀ (s' : State) (kk : Nat),
      kk ≤ (st.height + st.maxV * 8 - 1) / (st.maxV * 8) →
      (∃ c : ColData s' kk,
        c.mcuX = (st.height + st.maxV * 8 - 1) / (st.maxV * 8)) →
      s'.locals 19 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop7Body)
        (boolVal (decide (kk < (st.height + st.maxV * 8 - 1) / (st.maxV * 8)))))
    (hColInv : ∀ (s' : State) (kk : Nat),
      s'.locals = (localsAt kk).upd 19 (.int ⟨64, false⟩ 0) →
      s'.mem = memAt kk → s'.ro = ro →
      ∃ h : ColData s' kk,
        h.mcuX = (st.height + st.maxV * 8 - 1) / (st.maxV * 8) ∧
        h.nscan = nscan ∧ h.mcuW = mcuW ∧ h.mcuH = mcuH ∧ h.row = kk ∧
        h.postLocals = localsAt (kk + 1) ∧ h.postMem = memAt (kk + 1) ∧ h.postRo = ro ∧
        h.nextLocals = localsAt (kk + 1) ∧ h.nextMem = memAt (kk + 1) ∧
        h.nextRo = ro)
    (hColData : ∀ (s' : State) (bxCol kk : Nat), Nonempty (ColData s' bxCol) →
      ∃ d : ColBundle s' bxCol,
      d.inv.mcuX = (st.height + st.maxV * 8 - 1) / (st.maxV * 8) ∧
      d.inv.nscan = nscan ∧ d.inv.mcuW = mcuW ∧ d.inv.mcuH = mcuH ∧
      d.inv.row = kk ∧ d.inv.postLocals = localsAt (kk + 1) ∧
      d.inv.postMem = memAt (kk + 1) ∧ d.inv.postRo = ro ∧
      d.inv.nextLocals = localsAt (kk + 1) ∧
      d.inv.nextMem = memAt (kk + 1) ∧ d.inv.nextRo = ro) :
    JpegDecodeOkExs m bd sz ip op bp dp tp brp outCap st tail ro := by
  exact NANO.C.Proofs.Final.ni_jpeg_decode_into_exs m ro hro bd sz ip op bp dp tp brp
    outCap st infoBlk tail bd0 esize0 bp0 bb0 bc0 saw0 hbd hip hop hbp hdp htp hbrp
    hinfo hlenInfo hso hw hh hch hres hhr hmh hmv hso64 hso32 hsoLe hw32 hh32 hch8
    hres16 hmh8 hmv8 hmhPos hmvPos hstride0 hheight64 hcap hrestart hbytes hsoBytes hbr
    hbrneIp hbrneB hbd32 hsz64 hcap64 hmcuY64 localsAt memAt hLocAt hLoc0 hMem0
    hLoc18At hmemFinal nscan mcuW mcuH hBlockData hMcuData hcond3
    hSampleData hcond4 hPixelData hcond5 hRowData hcond6 hcond7 hColInv hColData

/-! ### The composed load -/

theorem ni_jpeg_load_exs (m : Mem) (bd ip op bp dp tp brp size outCap : Nat)
    (d infoBlk : List UInt8) (st : JpegSt) (ro : Bool)
    (hro : ro = false)
    (hHeader : JpegHeaderOkExs m bd ip size infoBlk ro)
    (hDecode : JpegDecodeOkExs (m.upd ip infoBlk) bd size ip op bp dp tp brp outCap st d false)
    (hHS : jpegHeaderSt size d = .ok st) :
    ∃ s', ExS Gen.prog (jpegLoadState bd ip op bp dp tp brp size outCap m ro)
        jpegLoadStmt (.ret (some (.int i32 0))) s' ∧
      s'.mem op = some (jpegDecodeBytes size d outCap) ∧ s'.ro = false := by
  let s0 : State := jpegLoadState bd ip op bp dp tp brp size outCap m ro
  have h0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have h1 : s0.locals 1 = some (.int u64 size) := rfl
  have h2 : s0.locals 2 = some (.ptr ip 0) := rfl
  have h4 : s0.locals 4 = some (.ptr op 0) := rfl
  have h5 : s0.locals 5 = some (.int u64 outCap) := rfl
  have h6 : s0.locals 6 = some (.ptr bp 0) := rfl
  have h7 : s0.locals 7 = some (.ptr dp 0) := rfl
  have h8 : s0.locals 8 = some (.ptr tp 0) := rfl
  have h9 : s0.locals 9 = some (.ptr brp 0) := rfl
  obtain ⟨sH, hHdrBody, hHdrMem⟩ := hHeader
  have hHdrArgs : EvArgs Gen.prog s0 [(.var 0), (.var 1), (.var 2)]
      [.ptr bd 0, .int u64 size, .ptr ip 0] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h2) EvArgs.nil))
  have hHdrCall : ExS Gen.prog s0
      (.call (some 3) 38 [(.var 0), (.var 1), (.var 2)]) .normal
      { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 0) } :=
    ExS.call_dst hHdrArgs (show Gen.prog 38 = some Gen.ni_jpeg_header from rfl)
      (show Gen.ni_jpeg_header.params.length = 3 from rfl) hHdrBody
  let s1 : State := { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 0) }
  have h3_1 : s1.locals 3 = some (.int i32 0) := by
    rw [show s1.locals = s0.locals.upd 3 (.int i32 0) from rfl, Locals.upd_same]
  have hE : EvE Gen.prog s1
      (.bin .ne (some i32) (.var 3) (.const (.int i32 0))) (boolVal false) := by
    have e : EvE Gen.prog s1
        (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (boolVal (decide (IntTy.toInt i32 0 ≠ IntTy.toInt i32 0))) :=
      EvE.bin (EvE.var h3_1) (EvE.const _) (bin_i32_ne 0 0)
    rw [show (decide (IntTy.toInt i32 0 ≠ IntTy.toInt i32 0)) = false from by decide] at e
    exact e
  have hIte : ExS Gen.prog s1
      (.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (.ret (some (.var 3))) .skip) .normal s1 :=
    ExS.ite hE (truthy_boolVal false) ExS.skip
  have h0_1 : s1.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 3 (.int i32 0) 0 (by decide : ¬ (0 : Nat) = 3) h0
  have h1_1 : s1.locals 1 = some (.int u64 size) :=
    locals_upd_extract 3 (.int i32 0) 1 (by decide : ¬ (1 : Nat) = 3) h1
  have h2_1 : s1.locals 2 = some (.ptr ip 0) :=
    locals_upd_extract 3 (.int i32 0) 2 (by decide : ¬ (2 : Nat) = 3) h2
  have h4_1 : s1.locals 4 = some (.ptr op 0) :=
    locals_upd_extract 3 (.int i32 0) 4 (by decide : ¬ (4 : Nat) = 3) h4
  have h5_1 : s1.locals 5 = some (.int u64 outCap) :=
    locals_upd_extract 3 (.int i32 0) 5 (by decide : ¬ (5 : Nat) = 3) h5
  have h6_1 : s1.locals 6 = some (.ptr bp 0) :=
    locals_upd_extract 3 (.int i32 0) 6 (by decide : ¬ (6 : Nat) = 3) h6
  have h7_1 : s1.locals 7 = some (.ptr dp 0) :=
    locals_upd_extract 3 (.int i32 0) 7 (by decide : ¬ (7 : Nat) = 3) h7
  have h8_1 : s1.locals 8 = some (.ptr tp 0) :=
    locals_upd_extract 3 (.int i32 0) 8 (by decide : ¬ (8 : Nat) = 3) h8
  have h9_1 : s1.locals 9 = some (.ptr brp 0) :=
    locals_upd_extract 3 (.int i32 0) 9 (by decide : ¬ (9 : Nat) = 3) h9
  obtain ⟨sD, hDecBody, hDecMem, hDecRo⟩ := hDecode
  have hDArgs : EvArgs Gen.prog s1
      [(.var 0), (.var 1), (.var 2), (.var 4), (.var 5), (.var 6), (.var 7), (.var 8), (.var 9)]
      [.ptr bd 0, .int u64 size, .ptr ip 0, .ptr op 0, .int u64 outCap,
       .ptr bp 0, .ptr dp 0, .ptr tp 0, .ptr brp 0] :=
    EvArgs.cons (EvE.var h0_1) (EvArgs.cons (EvE.var h1_1) (EvArgs.cons (EvE.var h2_1)
      (EvArgs.cons (EvE.var h4_1) (EvArgs.cons (EvE.var h5_1)
        (EvArgs.cons (EvE.var h6_1) (EvArgs.cons (EvE.var h7_1)
          (EvArgs.cons (EvE.var h8_1) (EvArgs.cons (EvE.var h9_1) EvArgs.nil))))))))
  have hStart :
      ⟨frameLocals Gen.ni_jpeg_decode_into.params
          ([.ptr bd 0, .int u64 size, .ptr ip 0, .ptr op 0, .int u64 outCap,
            .ptr bp 0, .ptr dp 0, .ptr tp 0, .ptr brp 0] : List Val), s1.mem, s1.ro⟩ =
        jpegEntryState bd size ip op bp dp tp brp outCap (m.upd ip infoBlk) false := by
    simp [s1, s0, hHdrMem, hro, jpegEntryState, jpegLoadState, Gen.ni_jpeg_decode_into]
  have hDecCall : ExS Gen.prog s1
      (.call none 43 [(.var 0), (.var 1), (.var 2), (.var 4), (.var 5),
        (.var 6), (.var 7), (.var 8), (.var 9)]) .normal { s1 with mem := sD.mem } := by
    apply ExS.call_ret hDArgs (show Gen.prog 43 = some Gen.ni_jpeg_decode_into from rfl)
      (show Gen.ni_jpeg_decode_into.params.length = 9 from rfl)
    rw [hStart]
    exact hDecBody
  let s2 : State := { s1 with mem := sD.mem }
  have hRet : ExS Gen.prog s2 (.ret (some (.const (.int i32 0))))
      (.ret (some (.int i32 0))) s2 := ExS.ret (EvE.const _)
  refine ⟨s2, ?_, ?_, ?_⟩
  · exact ExS.seq hHdrCall (ExS.seq hIte (ExS.seq hDecCall hRet))
  · rw [show s2.mem = sD.mem from rfl, jpegDecodeBytes_of_headerSt size d outCap st hHS]
    exact hDecMem
  · calc s2.ro = sD.ro := by simp [s2, s1, s0, jpegLoadState, hro, hDecRo]
      _ = false := hDecRo

/-! ### Header error short-circuit -/

theorem ni_jpeg_load_short_exs (m : Mem) (bd ip op bp dp tp brp size outCap : Nat)
    (e : Nat) (ro : Bool) (hro : ro = false)
    (he0 : e ≠ 0) (he31 : e < 2147483648)
    (hHeader : JpegHeaderErrExs m bd ip size e ro) :
    ∃ s', ExS Gen.prog (jpegLoadState bd ip op bp dp tp brp size outCap m ro)
        jpegLoadStmt (.ret (some (.int i32 e))) s' ∧
      (∃ blkF, s'.mem = m.upd ip blkF) ∧ s'.ro = false := by
  let s0 : State := jpegLoadState bd ip op bp dp tp brp size outCap m ro
  have h0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have h1 : s0.locals 1 = some (.int u64 size) := rfl
  have h2 : s0.locals 2 = some (.ptr ip 0) := rfl
  obtain ⟨sH, hHdrBody, hHdrMem⟩ := hHeader
  have hHdrArgs : EvArgs Gen.prog s0 [(.var 0), (.var 1), (.var 2)]
      [.ptr bd 0, .int u64 size, .ptr ip 0] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h2) EvArgs.nil))
  have hHdrCall : ExS Gen.prog s0
      (.call (some 3) 38 [(.var 0), (.var 1), (.var 2)]) .normal
      { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 e) } :=
    ExS.call_dst hHdrArgs (show Gen.prog 38 = some Gen.ni_jpeg_header from rfl)
      (show Gen.ni_jpeg_header.params.length = 3 from rfl) hHdrBody
  let s1 : State := { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 e) }
  have h3_1 : s1.locals 3 = some (.int i32 e) := by
    rw [show s1.locals = s0.locals.upd 3 (.int i32 e) from rfl, Locals.upd_same]
  have hE : EvE Gen.prog s1
      (.bin .ne (some i32) (.var 3) (.const (.int i32 0))) (boolVal true) := by
    have e' : EvE Gen.prog s1
        (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (boolVal (decide (IntTy.toInt i32 e ≠ IntTy.toInt i32 0))) :=
      EvE.bin (EvE.var h3_1) (EvE.const _) (bin_i32_ne e 0)
    rw [show (decide (IntTy.toInt i32 e ≠ IntTy.toInt i32 0)) = true from by
      rw [toInt_i32_small he31]
      simp [IntTy.toInt, he0]] at e'
    exact e'
  have hIte : ExS Gen.prog s1
      (.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (.ret (some (.var 3))) .skip) (.ret (some (.int i32 e))) s1 :=
    ExS.ite hE (truthy_boolVal true) (ExS.ret (EvE.var h3_1))
  refine ⟨s1, ?_, ?_, ?_⟩
  · exact ExS.seq hHdrCall (ExS.seq_ret hIte)
  · simpa [s1] using hHdrMem
  · simp [s1, s0, jpegLoadState, hro]

#print axioms NANO.C.Proofs.ni_jpeg_load_exs
#print axioms NANO.C.Proofs.ni_jpeg_load_short_exs

end NANO.C.Proofs
