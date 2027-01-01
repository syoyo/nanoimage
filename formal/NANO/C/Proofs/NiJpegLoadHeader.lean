/-
  Header-success layer for the composed JPEG load: supply `JpegHeaderOkExs`
  from the unconditional header top theorem (`jpegHeaderOkExs_of_spec`) and
  build the `JpegDecodeReady` contract of the concrete no-bundle decode top,
  with the pointer layout, initial memory and spec success stated explicitly.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegHeaderOk
import NANO.C.Proofs.NiJpegLoad

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.StateInv

/-- Spec-level header success yields `JpegHeaderOkExs` together with the final
    info block `JpegSt` and `InfoMatches`. -/
theorem jpegHeaderOkExs_of_spec (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (hbdne : bd ≠ ip)
    (blk0 : List UInt8) (hip0 : m ip = some blk0)
    (hinfo0 : InfoMatches blk0 ({} : JpegSt))
    (hvalid : Trace.headerTablesFit d size (size + 1) 2 {})
    (hdr : JpegHdr) (hspec : jpegHeader size d = .ok hdr) :
    ∃ infoBlk stF,
      JpegHeaderOkExs m bd ip size infoBlk ro ∧
      jpegHeaderSt size d = .ok stF ∧ InfoMatches infoBlk stF := by
  obtain ⟨s', blkF, stF, hbody, hmem, hHS, hinfoF⟩ :=
    SuccessFull.jpegHeaderOkExs_of_spec m bd ip size d ro hro hm hsl hlen hsize2
      hbdne blk0 hip0 hinfo0 hvalid hdr hspec
  refine ⟨blkF, stF, ⟨s', ?_, hmem⟩, hHS, hinfoF⟩
  simpa [hro] using hbody

/-- Composed JPEG load with the concrete (no-bundle) decode theorem.  All
    decode-side inputs are explicit:

    * `hHS` fixes the header state `st`; the header's own output state `stF`
      is identified with `st` by `jpegHeaderSt` determinism.
    * `InfoMatches` and `JpegLayout` come from the header theorem and
      `jpegLayout_of_headerSt`; `scanOffset` bounds and puzzle-sized memory
      arithmetic are explicit where the header does not provide them.
    * `hPtrDist` gives pairwise distinct decoder buffers; the output and
      scratch blocks are required to be initialised in the pre-header memory
      `m` (the header only writes `ip`, so they survive into the decode call).
    * The decoder result is computed directly by the specification. -/
theorem ni_jpeg_load_result_of_spec (m : Mem) (bd ip op bp dp tp brp size outCap : Nat)
    (d : List UInt8) (st : JpegSt) (ro : Bool) (hro : ro = false)
    (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (blk0 : List UInt8) (hip0 : m ip = some blk0)
    (hinfo0 : InfoMatches blk0 ({} : JpegSt))
    (hvalid : Trace.headerTablesFit d size (size + 1) 2 {})
    (hHS : jpegHeaderSt size d = .ok st)
    (hPtrDist : JpegPtrDistinct (jpegPtrsOf bd ip op bp dp tp brp))
    (hbd : bd ≠ 0) (hip : ip ≠ 0) (hop : op ≠ 0) (hbp : bp ≠ 0)
    (hdp : dp ≠ 0) (htp : tp ≠ 0) (hbrp : brp ≠ 0)
    (hbd32 : bd < 4294967296)
    (hsoLe : st.scanOffset ≤ size)
    (hso32 : st.scanOffset < 4294967295)
    (hcap64 : outCap < 18446744073709551616)
    (tmpblk : List UInt8) (hTmp : m tp = some tmpblk)
    (hTmpLen : tmpblk.length = 512)
    (esize0 bp0 bb0 bc0 saw0 val0 sym0 : Nat)
    (hval0 : val0 < 4294967296) (hsym0 : sym0 < 256)
    (hsaw0 : saw0 < 4294967296)
    (hOut : m op = some (jpegInitOut st))
    (hBlk : m bp = some (jpegBlockWordsBytes (jpegDecodeInitDJ st).blocks))
    (hDecMem : m dp = some (jpegDecodeInitDJ st).dec)
    (hBr : m brp = some
      (jbrBlockVO bd 0 esize0 bp0 bb0 bc0 saw0 val0 sym0 jpegReaderPadding))
    :
    ∃ s', ExS Gen.prog (jpegLoadState bd ip op bp dp tp brp size outCap m ro)
        jpegLoadStmt (.ret (some (.int i32 (jpegResultCode (jpegDecodeInto st size d outCap))))) s' ∧
      ∀ outBlk, jpegDecodeInto st size d outCap = .ok outBlk → s'.mem op = some (jpegDecodeBytes size d outCap) ∧ s'.ro = false := by
  have hbdne : bd ≠ ip := hPtrDist.infoPtr_bd.symm
  let hdr : JpegHdr :=
    { width := st.width, height := st.height, channels := st.channels,
      maxH := st.maxH, maxV := st.maxV, scanOffset := st.scanOffset }
  have hspec : jpegHeader size d = .ok hdr := by
    unfold jpegHeader
    rw [hHS]
    rfl
  obtain ⟨infoBlk, stF, hHeader, hHSF, hinfoF⟩ :=
    jpegHeaderOkExs_of_spec m bd ip size d ro hro hm hsl hlen hsize2 hbdne
      blk0 hip0 hinfo0 hvalid hdr hspec
  have hstF : stF = st := by
    rw [hHS] at hHSF
    exact (Except.ok.inj hHSF).symm
  have hInfoM : InfoMatches infoBlk st := by
    rw [hstF] at hinfoF
    exact hinfoF
  have hLayout : JpegLayout st :=
    jpegLayout_of_headerSt size d st (by omega) hHS
  have hsize64 : size < 18446744073709551616 := by omega
  have hscan64 : st.scanOffset < 18446744073709551616 := hInfoM.scanOffset64
  have hReady : JpegDecodeReady m bd size ip op bp dp tp brp outCap st d tmpblk := {
    layout := hLayout
    dataMem := hm
    outInit := hOut
    blkInit := hBlk
    decInit := hDecMem
    tmpInit := hTmp
    tmpLen := hTmpLen
    brInit := ⟨esize0, bp0, bb0, bc0, saw0, val0, sym0,
      hval0, hsym0, hsaw0, hBr⟩
    ptrNonzero := ⟨hbd, hip, hop, hbp, hdp, htp, hbrp⟩
    ptrDist := hPtrDist
    bounds := ⟨hsoLe, hsl, hcap64, hsize64, hbd32, hso32, hscan64⟩
    }
  exact ni_jpeg_load_result_exs m bd ip op bp dp tp brp size outCap d infoBlk tmpblk _
    st ro hro hHeader hInfoM hReady rfl hHS

theorem ni_jpeg_load_exs_of_spec (m : Mem) (bd ip op bp dp tp brp size outCap : Nat)
    (d : List UInt8) (st : JpegSt) (ro : Bool) (hro : ro = false)
    (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (blk0 : List UInt8) (hip0 : m ip = some blk0)
    (hinfo0 : InfoMatches blk0 ({} : JpegSt))
    (hvalid : Trace.headerTablesFit d size (size + 1) 2 {})
    (hHS : jpegHeaderSt size d = .ok st)
    (hPtrDist : JpegPtrDistinct (jpegPtrsOf bd ip op bp dp tp brp))
    (hbd : bd ≠ 0) (hip : ip ≠ 0) (hop : op ≠ 0) (hbp : bp ≠ 0)
    (hdp : dp ≠ 0) (htp : tp ≠ 0) (hbrp : brp ≠ 0)
    (hbd32 : bd < 4294967296)
    (hsoLe : st.scanOffset ≤ size)
    (hso32 : st.scanOffset < 4294967295)
    (hcap64 : outCap < 18446744073709551616)
    (tmpblk : List UInt8) (hTmp : m tp = some tmpblk)
    (hTmpLen : tmpblk.length = 512)
    (outBlk : List UInt8)
    (esize0 bp0 bb0 bc0 saw0 val0 sym0 : Nat)
    (hval0 : val0 < 4294967296) (hsym0 : sym0 < 256)
    (hsaw0 : saw0 < 4294967296)
    (hOut : m op = some (jpegInitOut st))
    (hBlk : m bp = some (jpegBlockWordsBytes (jpegDecodeInitDJ st).blocks))
    (hDecMem : m dp = some (jpegDecodeInitDJ st).dec)
    (hBr : m brp = some
      (jbrBlockVO bd 0 esize0 bp0 bb0 bc0 saw0 val0 sym0 jpegReaderPadding))
    (hDec : jpegDecodeInto st size d outCap = .ok outBlk) :
    ∃ s', ExS Gen.prog (jpegLoadState bd ip op bp dp tp brp size outCap m ro)
        jpegLoadStmt (.ret (some (.int i32 0))) s' ∧
      s'.mem op = some (jpegDecodeBytes size d outCap) ∧ s'.ro = false := by
  obtain ⟨t,ret,post⟩ := ni_jpeg_load_result_of_spec m bd ip op bp dp tp brp size outCap
    d st ro hro hm hsl hlen hsize2 blk0 hip0 hinfo0 hvalid hHS hPtrDist
    hbd hip hop hbp hdp htp hbrp hbd32 hsoLe hso32 hcap64 tmpblk hTmp hTmpLen
    esize0 bp0 bb0 bc0 saw0 val0 sym0 hval0 hsym0 hsaw0 hOut hBlk hDecMem hBr
  rw [hDec] at ret
  exact ⟨t,ret,post _ hDec⟩

end NANO.C.Proofs
