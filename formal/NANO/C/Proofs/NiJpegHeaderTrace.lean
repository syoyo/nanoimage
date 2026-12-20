/-
  Info-block-carrying walk trace for the JPEG header success branch (M2).

  `WalkTraceSuccessG` (in `NiJpegHeaderSuccessFull`) already composes the
  generated walk from caller data.  Here we pair every segment with the
  `InfoMatches` fact its callee run establishes, erase to the existing trace
  (so the `ExS` lift is reused unchanged), and prove that the trace threads
  `InfoMatches` from the entry block to the final block.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegHeaderInfo
import NANO.C.Proofs.NiJpegHeaderSuccessFull
import NANO.C.Proofs.NiJpegHeaderStateInv
import NANO.C.Proofs.NiJpegSegMarker
import NANO.C.Proofs.NiJpegDhtExtract
import NANO.C.Proofs.NiJpegHeaderLoopEq

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs.Trace
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.Full NANO.C.Proofs.Success
  NANO.C.Proofs.SuccessFull

/-- A non-terminal segment step plus the info-block invariant its callee run
    establishes. -/
structure WalkSegI (bd ip size : Nat) (d : List UInt8) (ro : Bool) (m : Mem)
    (off mk segLen : Nat) (st st' : JpegSt) : Type where
  w : WalkSegG bd ip size d ro m off mk segLen st st'
  hinfoF : StateInv.InfoMatches w.blkF st'

/-- A terminal SOS step plus the info-block invariant its callee run
    establishes. -/
structure WalkSosI (bd ip size : Nat) (d : List UInt8) (ro : Bool) (m : Mem)
    (fuel off mk : Nat) (st stF : JpegSt) : Type where
  w : WalkSosG bd ip size d ro m fuel off mk st stF
  hinfoF : StateInv.InfoMatches w.blkF stF

/-- The info-carrying walk trace. -/
inductive WalkTraceInfo (bd ip size : Nat) (d : List UInt8) (ro : Bool) :
    Mem → Nat → Nat → JpegSt → JpegSt → Prop where
  | seg : ∀ (m : Mem) (fuel off mk segLen : Nat) (st st' stF : JpegSt)
      (hs : WalkSegI bd ip size d ro m off mk segLen st st'),
      0 < fuel →
      jpegHeaderLoop fuel d size off st =
        jpegHeaderLoop (fuel - 1) d size (SuccessFull.nextOffOf off segLen) st' →
      WalkTraceInfo bd ip size d ro (m.upd ip hs.w.blkF) (fuel - 1)
        (SuccessFull.nextOffOf off segLen) st' stF →
      WalkTraceInfo bd ip size d ro m fuel off st stF
  | sos : ∀ (m : Mem) (fuel off mk : Nat) (st stF : JpegSt)
      (hs : WalkSosI bd ip size d ro m fuel off mk st stF),
      WalkTraceInfo bd ip size d ro m fuel off st stF

/-- Erase the info invariant: every info trace is a walk trace. -/
theorem WalkTraceInfo.toG {bd ip size : Nat} {d : List UInt8} {ro : Bool} :
    ∀ {m : Mem} {fuel off : Nat} {st stF : JpegSt},
      WalkTraceInfo bd ip size d ro m fuel off st stF →
      WalkTraceSuccessG bd ip size d ro m fuel off st stF
  | m, fuel, off, st, stF, .seg _ _ _ _ _ _ _ _ hs hf heq ih =>
      @WalkTraceSuccessG.seg bd ip size d ro m fuel off _ _ st _ stF hs.w hf heq
        (WalkTraceInfo.toG ih)
  | m, fuel, off, st, stF, .sos _ _ _ _ _ _ hs =>
      @WalkTraceSuccessG.sos bd ip size d ro m fuel off _ st stF hs.w

/-- Threading `InfoMatches` through an info trace: from the entry block the
    final block satisfies the invariant at the final spec state. -/
theorem WalkTraceInfo.info {bd ip size : Nat} {d : List UInt8} {ro : Bool} :
    ∀ {m : Mem} {fuel off : Nat} {st stF : JpegSt},
      WalkTraceInfo bd ip size d ro m fuel off st stF →
      ∀ (blk : List UInt8), m ip = some blk → StateInv.InfoMatches blk st →
        ∃ blkF, StateInv.InfoMatches blkF stF
  | _, _, _, _, _, .seg _ _ _ _ _ _ _ _ hs hf heq ih => by
      intro blk hblk hinfo
      exact WalkTraceInfo.info ih hs.w.blkF (by simp [Mem.upd]) hs.hinfoF
  | _, _, _, _, _, .sos _ _ _ _ _ _ hs => by
      intro blk hblk hinfo
      exact ⟨hs.w.blkF, hs.hinfoF⟩

/-! ### Segment constructors -/

/-- DRI segment step carrying the info-block invariant. -/
def dri_segment_ok_info (m : Mem) (bd ip size off segLen restart : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (hsl : size ≤ d.length) (hlen : d.length < 18446744073709551616)
    (hinfo : m ip = some blk) (hblklen : blk.length = 3328)
    (hbdne : bd ≠ ip) (hr16 : restart < 65536)
    (hltoff : off + 1 < size) (hmark : byteAt d off = 221)
    (hnotTrunc : ¬ off + 3 > size)
    (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hseg2 : 2 ≤ segLen) (hseg16 : segLen < 65536)
    (hoff3 : off + 3 < 18446744073709551616) (hoff4 : off + 4 < 18446744073709551616)
    (hoffseg : off + 3 + segLen < 18446744073709551616)
    (hval : rd16be d (off + 3) = restart) (hsdl2 : segLen - 2 = 2)
    (st : JpegSt) (hinfoInv : StateInv.InfoMatches blk st) :
    WalkSegI bd ip size d ro m off 221 segLen st
      ({ st with restart := restart, haveRestart := true } : JpegSt) := by
  refine ⟨dri_segment_ok m bd ip size off segLen restart d blk ro hro hm hsl hlen
    hinfo hblklen hbdne hr16 hltoff hmark hnotTrunc hSegLen hnotBad hseg2 hseg16 hoff3 hoff4
    hoffseg hval hsdl2 st, ?_⟩
  exact StateInv.dri_preserves blk st restart hinfoInv hr16

end NANO.C.Proofs.Trace
