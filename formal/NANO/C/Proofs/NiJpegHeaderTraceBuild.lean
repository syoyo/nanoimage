/-
  Construct the skip-aware walk trace from a successful `jpegHeaderLoop`, and
  derive the unconditional JPEG header success theorem.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegLoopMark
import NANO.C.Proofs.NiJpegHeaderTraceLift
import NANO.C.Proofs.NiJpegTraceStepSeg
import NANO.C.Proofs.NiJpegTraceStepSof
import NANO.C.Proofs.NiJpegTraceStepSos
import NANO.C.Proofs.NiJpegSosData
import NANO.C.Proofs.NiJpegSosFields
import NANO.C.Proofs.NiJpegHeaderSpecOk

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 16000000

namespace NANO.C.Proofs.Trace
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.Full NANO.C.Proofs.Success
  NANO.C.Proofs.SuccessFull NANO.C.Proofs.StateInv NANO.C.Proofs.LoopMark
  NANO.C.Proofs.SosData NANO.C.Proofs.SosFields

/-- Follow successful non-SOS segments, imposing the table representation
    condition only on the DHT payloads the header parser actually visits. -/
def headerTablesFit (d : List UInt8) (size : Nat) : Nat → Nat → JpegSt → Prop
  | 0, _, _ => True
  | n+1, off, st =>
    let marker := jpegSkipFF (size+1) d size off
    let mk := byteAt d marker
    let len := rd16be d (marker+1) - 2
    (mk = 196 → DhtExtract.tablesFit d (marker+3) len (len+1) 0) ∧
      (mk ≠ 218 → ∀ next pos, jpegSeg d size mk (marker+1) st = .ok (next,pos) →
        headerTablesFit d size n pos next)

/-- One successful segment before either another marker or end of input. -/
noncomputable def build_segment (m : Mem) (bd ip size off1 mk segLen : Nat) (d blk : Block)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616) (hsize2 : size + 2 < 18446744073709551616)
    (hip : m ip = some blk) (hbdne : bd ≠ ip) (hltoff1 : off1 + 1 < size)
    (hmark : byteAt d off1 = mk) (hmk255 : mk ≠ 255) (hmk217 : mk ≠ 217)
    (hmk218 : mk ≠ 218) (hSegLen : rd16be d (off1 + 1) = segLen)
    {st st' : JpegSt}
    (hseg' : jpegSeg d size mk (off1+1) st = .ok (st', SuccessFull.nextOffOf off1 segLen))
    (hinfo : InfoMatches blk st)
    (fit : mk = 196 → DhtExtract.tablesFit d (off1+3) (segLen-2) (segLen-2+1) 0) :
    WalkSegI bd ip size d ro m off1 mk segLen st st' := by
  by_cases hm219 : mk = 219
  · have hmarkB : byteAt d off1 = 219 := by rw [hmark, hm219]
    have hsegB : jpegSeg d size 219 (off1 + 1) st = .ok (st', SuccessFull.nextOffOf off1 segLen) := by
      simpa [hm219] using hseg'
    have h := dqt_segment_step_of_spec m bd ip size off1 segLen d blk ro hro hm hsl
      hlen hsize2 hip hbdne hltoff1 hmarkB hSegLen hsegB hinfo
    simpa [hm219] using h
  by_cases hm192 : mk = 192
  · have hmarkB : byteAt d off1 = 192 := by rw [hmark, hm192]
    have hsegB : jpegSeg d size 192 (off1 + 1) st = .ok (st', SuccessFull.nextOffOf off1 segLen) := by
      simpa [hm192] using hseg'
    have h := sof_segment_step_of_spec m bd ip size off1 segLen d blk ro hro hm hsl
      hlen hsize2 hip hbdne hltoff1 hmarkB hSegLen hsegB hinfo
    simpa [hm192] using h
  by_cases hm196 : mk = 196
  · have hmarkB : byteAt d off1 = 196 := by rw [hmark, hm196]
    have hsegB : jpegSeg d size 196 (off1 + 1) st = .ok (st', SuccessFull.nextOffOf off1 segLen) := by
      simpa [hm196] using hseg'
    have h := dht_segment_step_of_spec m bd ip size off1 segLen d blk ro hro hm hsl
      hlen hsize2 hip hbdne hltoff1 hmarkB (fit hm196) hSegLen hsegB hinfo
    simpa [hm196] using h
  by_cases hm221 : mk = 221
  · have hmarkB : byteAt d off1 = 221 := by rw [hmark, hm221]
    have hsegB : jpegSeg d size 221 (off1 + 1) st = .ok (st', SuccessFull.nextOffOf off1 segLen) := by
      simpa [hm221] using hseg'
    have h := dri_segment_step_of_spec m bd ip size off1 segLen d blk ro hro hm hsl
      hlen hsize2 hip hbdne hltoff1 hmarkB hSegLen hsegB hinfo
    simpa [hm221] using h
  · exact skip_segment_step_of_spec m bd ip size off1 segLen mk d blk ro hro hm
      hsl hlen hsize2 hip hbdne hltoff1 hmark hm219 hm192 hm196 hm221 hmk255
      hmk217 hmk218 hSegLen hseg' hinfo

theorem walkTraceLoopI_of_loop (bd ip size : Nat) (d : List UInt8) (ro : Bool)
    (hro : ro = false) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (hbdne : bd ≠ ip)
    :
    ∀ (fuel : Nat) (m : Mem) (off : Nat) (st stF : JpegSt) (blk : List UInt8),
      headerTablesFit d size fuel off st → m bd = some d → m ip = some blk → InfoMatches blk st →
      jpegHeaderLoop fuel d size off st = .ok stF →
      WalkTraceLoopI bd ip size d ro m fuel off st stF := by
  intro fuel
  induction fuel with
  | zero =>
      intro m off st stF blk hvalid hm hip hinfo hloop
      simp [jpegHeaderLoop] at hloop
  | succ n ih =>
      intro m off st stF blk hvalid hm hip hinfo hloop
      obtain ⟨off1, mk, hoff, hskip, hoff1, hmark, hmk255, hmk217, hbranch⟩ :=
        loop_step_mark (n + 1) size off d st stF (by omega) hloop
      simp only [headerTablesFit,hskip,hmark] at hvalid
      rcases hbranch with ⟨hmk218eq, hsos⟩ | ⟨hmk218, st', noff, hseg, hnoff, hcont, hglobaleq⟩
      · -- Terminal SOS step
        have hmark218 : byteAt d off1 = 218 := hmark.trans hmk218eq
        have hsize64 : size < 18446744073709551616 := by omega
        have hsosp := (sos_bounds d size (off1 + 1) st stF hsize64 hsos).1
        have hltoff1 : off1 + 1 < size := by omega
        have hoff3 : off1 + 3 < 18446744073709551616 := by omega
        have hloopOff1 : jpegHeaderLoop (n + 1) d size off1 st = .ok stF :=
          jpegHeaderLoop_skip_ok d size off off1 (n + 1) st stF hskip hloop
        have wsos : WalkSosI bd ip size d ro m (n + 1) off1 218 st stF :=
          sos_segment_step_of_spec m bd ip size off1 (n + 1) d blk ro hro hm hsl hlen
            hsize2 hbdne hip st stF hltoff1 hmark218 hoff3 hsos hloopOff1 hinfo
        exact WalkTraceLoopI.sos m (n + 1) off 218 st stF ⟨off1, hskip, hoff, wsos⟩
      · -- Non-terminal segment step
        let segLen := rd16be d (off1 + 1)
        have hSegLen : rd16be d (off1 + 1) = segLen := rfl
        have hseg' : jpegSeg d size mk (off1 + 1) st = .ok (st', SuccessFull.nextOffOf off1 segLen) := by
          have h := hseg
          rw [hnoff] at h
          exact h
        obtain ⟨htr, _, _⟩ := SpecOk.jpegSeg_gate_facts d size mk (off1 + 1) st st' noff hseg
        have hltoff1 : off1 + 1 < size := by omega
        have hbuild := build_segment m bd ip size off1 mk segLen d blk ro hro hm hsl
          hlen hsize2 hip hbdne hltoff1 hmark hmk255 hmk217 hmk218 hSegLen hseg' hinfo hvalid.1
        have hcontN : jpegHeaderLoop n d size noff st' = .ok stF := by simpa using hcont
        have hih0 := ih (m.upd ip hbuild.w.blkF) noff st' stF hbuild.w.blkF
          (hvalid.2 hmk218 st' noff hseg) (by simp [Mem.upd, hbdne, hm]) (by simp [Mem.upd]) hbuild.hinfoF hcontN
        have hih : WalkTraceLoopI bd ip size d ro (m.upd ip hbuild.w.blkF) n
            (SuccessFull.nextOffOf off1 segLen) st' stF := by
          rw [← hnoff]
          exact hih0
        refine WalkTraceLoopI.seg m (n + 1) off mk segLen st st' stF
          ⟨off1, hskip, hoff, hbuild⟩ (by omega) ?_ hih
        simpa [hnoff] using hglobaleq

/-- Unconditional JPEG header success: from `jpegHeader = .ok hdr` derive an
    `ExS` body run and the final info-block invariant. -/
theorem jpegHeaderOkExs_of_spec (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (hbdne : bd ≠ ip)
    (blk0 : List UInt8) (hip0 : m ip = some blk0)
    (hinfo0 : InfoMatches blk0 ({} : JpegSt))
    (hvalid : headerTablesFit d size (size + 1) 2 {})
    (hdr : JpegHdr) (hspec : jpegHeader size d = .ok hdr) :
    ∃ s' blkF stF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 0))) s' ∧
      s'.mem = m.upd ip blkF ∧
      jpegHeaderSt size d = .ok stF ∧ InfoMatches blkF stF := by
  classical
  obtain ⟨hsize4, hd0, hd1, stF, hloop⟩ := SpecOk.jpegHeaderLoop_of_ok hspec
  have hloopTrace : WalkTraceLoopI bd ip size d ro m (size + 1) 2 ({} : JpegSt) stF :=
    walkTraceLoopI_of_loop bd ip size d ro hro hsl hlen hsize2 hbdne (size + 1)
      m 2 ({} : JpegSt) stF blk0 hvalid hm hip0 hinfo0 hloop
  obtain ⟨s', blkF, hbody, hmem, hinfoF, _⟩ :=
    ni_jpeg_header_trace_exs_info m bd ip size d ro hro hm hsl hlen hsize2 hdr hspec
      hsize4 hd0 hd1 stF (size + 1) hloopTrace
  refine ⟨s', blkF, stF, hbody, hmem, ?_, hinfoF⟩
  unfold jpegHeaderSt
  have hbad : ¬ (size < 4 ∨ byteAt d 0 ≠ 255 ∨ byteAt d 1 ≠ 216) := by
    intro h; rcases h with h|h|h <;> omega
  rw [if_neg hbad]
  exact hloop

end NANO.C.Proofs.Trace
