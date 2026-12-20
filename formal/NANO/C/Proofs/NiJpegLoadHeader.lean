/-
  Header-success layer for the composed JPEG load: supply `JpegHeaderOkExs`
  from the unconditional header top theorem (`jpegHeaderOkExs_of_spec`).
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
    (hvalid : ∀ base : Nat,
      dhtBuildValid ((List.range 16).map (fun i => byteAt d (base + i))) 16 1 0 0)
    (hdr : JpegHdr) (hspec : jpegHeader size d = .ok hdr) :
    ∃ infoBlk stF,
      JpegHeaderOkExs m bd ip size infoBlk ro ∧
      jpegHeaderSt size d = .ok stF ∧ InfoMatches infoBlk stF := by
  obtain ⟨s', blkF, stF, hbody, hmem, hHS, hinfoF⟩ :=
    SuccessFull.jpegHeaderOkExs_of_spec m bd ip size d ro hro hm hsl hlen hsize2
      hbdne blk0 hip0 hinfo0 hvalid hdr hspec
  refine ⟨blkF, stF, ⟨s', ?_, hmem⟩, hHS, hinfoF⟩
  simpa [hro] using hbody

/-- Composed JPEG load once the decode side is supplied for any header output
    block compatible with the spec state.  The header hypothesis of
    `ni_jpeg_load_exs` is discharged by `jpegHeaderOkExs_of_spec`. -/
theorem ni_jpeg_load_exs_of_spec (m : Mem) (bd ip op bp dp tp brp size outCap : Nat)
    (d : List UInt8) (st : JpegSt) (ro : Bool) (hro : ro = false)
    (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (hbdne : bd ≠ ip)
    (blk0 : List UInt8) (hip0 : m ip = some blk0)
    (hinfo0 : InfoMatches blk0 ({} : JpegSt))
    (hvalid : ∀ base : Nat,
      dhtBuildValid ((List.range 16).map (fun i => byteAt d (base + i))) 16 1 0 0)
    (hdr : JpegHdr) (hspec : jpegHeader size d = .ok hdr)
    (hHS : jpegHeaderSt size d = .ok st)
    (hDecode : ∀ (infoBlk : List UInt8) (stF : JpegSt),
      InfoMatches infoBlk stF → jpegHeaderSt size d = .ok stF →
      JpegDecodeOkExs (m.upd ip infoBlk) bd size ip op bp dp tp brp outCap st d false) :
    ∃ s', ExS Gen.prog (jpegLoadState bd ip op bp dp tp brp size outCap m ro)
        jpegLoadStmt (.ret (some (.int i32 0))) s' ∧
      s'.mem op = some (jpegDecodeBytes size d outCap) ∧ s'.ro = false := by
  obtain ⟨infoBlk, stF, hHeader, hHSF, hinfoF⟩ :=
    jpegHeaderOkExs_of_spec m bd ip size d ro hro hm hsl hlen hsize2 hbdne
      blk0 hip0 hinfo0 hvalid hdr hspec
  exact ni_jpeg_load_exs m bd ip op bp dp tp brp size outCap d infoBlk st ro hro
    hHeader (hDecode infoBlk stF hinfoF hHSF) hHS

end NANO.C.Proofs
