/-
  JPEG header success target theorem (M2), exposed in the `SuccessFull`
  namespace alongside the previous conditional top theorem.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegHeaderTraceBuild

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs.SuccessFull
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.StateInv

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
    ∃ s' blkF stF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 0))) s' ∧
      s'.mem = m.upd ip blkF ∧
      jpegHeaderSt size d = .ok stF ∧ InfoMatches blkF stF :=
  Trace.jpegHeaderOkExs_of_spec m bd ip size d ro hro hm hsl hlen hsize2 hbdne
    blk0 hip0 hinfo0 hvalid hdr hspec

/-- Entry-block corollary for a zero-initialised info block. -/
theorem jpegHeaderOkExs_of_spec_zero (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (hbdne : bd ≠ ip)
    (hip0 : m ip = some (List.replicate 3328 0))
    (hvalid : ∀ base : Nat,
      dhtBuildValid ((List.range 16).map (fun i => byteAt d (base + i))) 16 1 0 0)
    (hdr : JpegHdr) (hspec : jpegHeader size d = .ok hdr) :
    ∃ s' blkF stF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 0))) s' ∧
      s'.mem = m.upd ip blkF ∧
      jpegHeaderSt size d = .ok stF ∧ InfoMatches blkF stF :=
  jpegHeaderOkExs_of_spec m bd ip size d ro hro hm hsl hlen hsize2 hbdne
    (List.replicate 3328 0) hip0 infoMatches_zero hvalid hdr hspec

end NANO.C.Proofs.SuccessFull
