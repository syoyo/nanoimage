/-
  Top-level composition of `ni_jpeg_decode_into` (fid 43).

  The prologue is proved concretely in `NiJpegDecodeEntry`; the remaining
  MCU/output engine (`decodeRest`) is supplied as an exact ExS hypothesis
  until the entropy and color-stage instantiations are completed.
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
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeBlockCompose
import NANO.C.Proofs.NiJpegDecodeMcu
import NANO.C.Proofs.NiJpegDecodeOutputLoops

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- The statement following the prologue in the generated body. -/
def decodeRest : Stmt :=
  match Gen.ni_jpeg_decode_into.body with
  | .seq _ rest => rest
  | _ => .skip

/-- The generated prologue statement. -/
def decodePrefix : Stmt :=
  match Gen.ni_jpeg_decode_into.body with
  | .seq pref _ => pref
  | _ => .skip

theorem ni_jpeg_decode_into_body_eq :
    Gen.ni_jpeg_decode_into.body = .seq decodePrefix decodeRest := by
  rfl

/-- Top-level success: prologue + rest of body returns 0. -/
theorem ni_jpeg_decode_into_exs (m : Mem) (ro : Bool) (hro : ro = false)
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
    (hprefixEq : decodePrefix = niJpegDecodePrologueNoBxLeft)
    (sFinal : State)
    (hRest : ExS Gen.prog
      { locals := jpegEntryFinalLocalsNoBx
          (jpegEntryState bd sz ip op bp dp tp brp outCap m ro) st
          (st.width * st.channels) (st.maxH * 8) (st.maxV * 8)
          ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))
          ((st.height + st.maxV * 8 - 1) / (st.maxV * 8)),
        mem := m.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 tail),
        ro := ro }
      decodeRest (.ret (some (.int ⟨32, true⟩ 0))) sFinal)
    (hFinalRo : sFinal.ro = ro) :
    ∃ s', ExS Gen.prog
      (jpegEntryState bd sz ip op bp dp tp brp outCap m ro)
      Gen.ni_jpeg_decode_into.body (.ret (some (.int ⟨32, true⟩ 0))) s' ∧
      s'.ro = ro := by
  have hPrologue := ni_jpeg_decode_into_prologue_nobx_left_exs m ro hro bd sz ip op bp dp tp brp outCap
    st infoBlk tail bd0 esize0 bp0 bb0 bc0 saw0 hbd hip hop hbp hdp htp hbrp hinfo hlenInfo
    hso hw hh hch hres hhr hmh hmv hso64 hso32 hsoLe hw32 hh32 hch8 hres16 hmh8 hmv8
    hmhPos hmvPos hstride0 hheight64 hcap hrestart hbytes hsoBytes hbr hbrneIp hbrneB
    hbd32 hsz64 hcap64
  let sMid : State :=
    { locals := jpegEntryFinalLocalsNoBx
        (jpegEntryState bd sz ip op bp dp tp brp outCap m ro) st
        (st.width * st.channels) (st.maxH * 8) (st.maxV * 8)
        ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))
        ((st.height + st.maxV * 8 - 1) / (st.maxV * 8)),
      mem := m.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 tail),
      ro := ro }
  have hPrologue' : ExS Gen.prog
      (jpegEntryState bd sz ip op bp dp tp brp outCap m ro)
      decodePrefix .normal sMid := by
    simpa [hprefixEq] using hPrologue
  refine ⟨sFinal, ?_, ?_⟩
  · rw [ni_jpeg_decode_into_body_eq]
    exact ExS.seq hPrologue' hRest
  · exact hFinalRo

end NANO.C.Proofs
