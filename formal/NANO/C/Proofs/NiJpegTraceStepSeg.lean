/-
  Build non-terminal walk steps directly from successful `jpegSeg` verdicts.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegHeaderTrace
import NANO.C.Proofs.NiJpegDhtExtract

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs.Trace
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.Full NANO.C.Proofs.Success
  NANO.C.Proofs.SuccessFull NANO.C.Proofs.StateInv NANO.C.Proofs.DhtExtract

private theorem seg_gate_pack (d : List UInt8) (size off segLen mk : Nat)
    (st st' : JpegSt) (noff : Nat)
    (hlen : d.length < 18446744073709551616) (hsl : size ≤ d.length)
    (hsize2 : size + 2 < 18446744073709551616)
    (hSegLen : rd16be d (off + 1) = segLen)
    (hspec : jpegSeg d size mk (off + 1) st = .ok (st', noff)) :
    ¬ off + 3 > size ∧
    ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size) ∧
    2 ≤ segLen ∧ segLen < 65536 ∧
    off + 3 < 18446744073709551616 ∧ off + 4 < 18446744073709551616 ∧
    off + 3 + segLen < 18446744073709551616 := by
  obtain ⟨h0, h2, hb⟩ := SegMarker.jpegSeg_gates d size mk (off + 1) st st' noff hspec
  have hsize64 : size < 18446744073709551616 := by omega
  have hb' : off + 3 + segLen - 2 ≤ size := by omega
  have h2' : 2 ≤ segLen := by omega
  refine ⟨by omega, by omega, h2', ?_, by omega, by omega, by omega⟩
  · simpa [hSegLen] using (rd16be_lt d (off + 1))

noncomputable def dri_segment_step_of_spec
    (m : Mem) (bd ip size off segLen : Nat) (d blk : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (hinfo : m ip = some blk) (hbdne : bd ≠ ip)
    (hltoff : off + 1 < size) (hmark : byteAt d off = 221)
    (hSegLen : rd16be d (off + 1) = segLen)
    (hspec : jpegSeg d size 221 (off + 1) st = .ok (st', SuccessFull.nextOffOf off segLen))
    (hinfoInv : InfoMatches blk st) :
    WalkSegI bd ip size d ro m off 221 segLen st st' := by
  classical
  obtain ⟨hnotTrunc, hnotBad, hseg2, hseg16, hoff3, hoff4, hoffseg⟩ :=
    seg_gate_pack d size off segLen 221 st st' (SuccessFull.nextOffOf off segLen) hlen hsl hsize2 hSegLen hspec
  obtain ⟨hsdl, hst', _⟩ :=
    SegMarker.jpegSeg_dri_ok d size (off + 1) st st' (SuccessFull.nextOffOf off segLen) hspec
  have hst'' : st' = { st with restart := rd16be d (off + 3), haveRestart := true } := by
    simpa [show off + 1 + 2 = off + 3 by omega] using hst'
  have hsdl2 : segLen - 2 = 2 := by omega
  rw [hst''] at hspec
  rw [hst'']
  refine dri_segment_ok_info m bd ip size off segLen (rd16be d (off + 3)) d blk ro hro hm hsl
    hlen hinfo (by rw [hinfoInv.hlen]) hbdne (rd16be_lt d (off + 3)) hltoff hmark
    hnotTrunc hSegLen hnotBad hseg2 hseg16 hoff3 hoff4 hoffseg rfl hsdl2 st hinfoInv

noncomputable def skip_segment_step_of_spec
    (m : Mem) (bd ip size off segLen mk : Nat) (d blk : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (hinfo : m ip = some blk) (hbdne : bd ≠ ip)
    (hltoff : off + 1 < size) (hmark : byteAt d off = mk)
    (hmk219 : mk ≠ 219) (hmk192 : mk ≠ 192) (hmk196 : mk ≠ 196)
    (hmk221 : mk ≠ 221) (hmk255 : mk ≠ 255) (hmk217 : mk ≠ 217)
    (hmk218 : mk ≠ 218)
    (hSegLen : rd16be d (off + 1) = segLen)
    (hspec : jpegSeg d size mk (off + 1) st = .ok (st', SuccessFull.nextOffOf off segLen))
    (hinfoInv : InfoMatches blk st) :
    WalkSegI bd ip size d ro m off mk segLen st st' := by
  classical
  obtain ⟨hnotTrunc, hnotBad, hseg2, hseg16, hoff3, hoff4, hoffseg⟩ :=
    seg_gate_pack d size off segLen mk st st' (SuccessFull.nextOffOf off segLen) hlen hsl hsize2 hSegLen hspec
  have hnotEnc := jpegSeg_not_enc d size (off + 1) mk st st' (SuccessFull.nextOffOf off segLen) hspec
  obtain ⟨hst', _⟩ := SegMarker.jpegSeg_other_ok d size (off + 1) mk st st'
    (SuccessFull.nextOffOf off segLen) hmk219 hmk192 hmk196 hmk221 (by simpa using hnotEnc) hspec
  have hspecSt : jpegSeg d size mk (off + 1) st = .ok (st, SuccessFull.nextOffOf off segLen) := by
    rw [hst'] at hspec
    exact hspec
  rw [hst']
  exact skip_segment_ok_info m bd ip size off segLen mk d blk ro hro hm hsl hlen hinfo
    (by rw [hinfoInv.hlen]) hbdne hltoff hmark hnotTrunc hSegLen hnotBad hseg2 hseg16
    hoff3 hoff4 hoffseg hmk219 hmk192 hmk196 hmk221 hmk255 hmk217 hmk218 st hspecSt hinfoInv

noncomputable def dqt_segment_step_of_spec
    (m : Mem) (bd ip size off segLen : Nat) (d blk : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (hinfo : m ip = some blk) (hbdne : bd ≠ ip)
    (hltoff : off + 1 < size) (hmark : byteAt d off = 219)
    (hSegLen : rd16be d (off + 1) = segLen)
    (hspec : jpegSeg d size 219 (off + 1) st = .ok (st', SuccessFull.nextOffOf off segLen))
    (hinfoInv : InfoMatches blk st) :
    WalkSegI bd ip size d ro m off 219 segLen st st' := by
  classical
  obtain ⟨hnotTrunc, hnotBad, hseg2, hseg16, hoff3, hoff4, hoffseg⟩ :=
    seg_gate_pack d size off segLen 219 st st' (SuccessFull.nextOffOf off segLen) hlen hsl hsize2 hSegLen hspec
  let hex := SegMarker.jpegSeg_dqt_ok d size (off + 1) st st'
    (SuccessFull.nextOffOf off segLen) hspec
  let stD := Classical.choose hex
  have hspecHex := Classical.choose_spec hex
  have hdqt := hspecHex.1
  have hst' := hspecHex.2.1
  have hdqt' : jpegDQT d (segLen - 2) (off + 3) st = .ok stD := by
    simpa [hSegLen, show off + 1 + 2 = off + 3 by omega, stD] using hdqt
  let blkF := (dqtRunFrom d (segLen - 2) (off + 3) st blk 0).2
  have hrun1 : (dqtRunFrom d (segLen - 2) (off + 3) st blk 0).1 = .ok stD := by
    rw [dqtRun_spec]
    exact hdqt'
  have hres : dqtRunFrom d (segLen - 2) (off + 3) st blk 0 = (.ok stD, blkF) := by
    apply Prod.ext
    · exact hrun1
    · rfl
  have hst'' : st' = stD := hst'
  rw [hst''] at hspec
  rw [hst'']
  exact dqt_segment_ok_info m bd ip size off segLen d blk ro hro hm hsl hlen hinfo
    hbdne (by rw [hinfoInv.hlen]) hltoff hmark hnotTrunc hSegLen hnotBad hseg2 hseg16
    hoff3 hoff4 hoffseg st stD stD blkF hspec hdqt' hres hinfoInv
    (by have := hinfoInv.haveQuantLen; omega)
    (by have := hinfoInv.quantLen; omega)

noncomputable def dht_segment_step_of_spec
    (m : Mem) (bd ip size off segLen : Nat) (d blk : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (hinfo : m ip = some blk) (hbdne : bd ≠ ip)
    (hltoff : off + 1 < size) (hmark : byteAt d off = 196)
    (hvalid : ∀ base : Nat,
      dhtBuildValid ((List.range 16).map (fun i => byteAt d (base + i))) 16 1 0 0)
    (hSegLen : rd16be d (off + 1) = segLen)
    (hspec : jpegSeg d size 196 (off + 1) st = .ok (st', SuccessFull.nextOffOf off segLen))
    (hinfoInv : InfoMatches blk st) :
    WalkSegI bd ip size d ro m off 196 segLen st st' := by
  classical
  obtain ⟨hnotTrunc, hnotBad, hseg2, hseg16, hoff3, hoff4, hoffseg⟩ :=
    seg_gate_pack d size off segLen 196 st st' (SuccessFull.nextOffOf off segLen) hlen hsl hsize2 hSegLen hspec
  let hex := SegMarker.jpegSeg_dht_ok d size (off + 1) st st'
    (SuccessFull.nextOffOf off segLen) hspec
  let stD := Classical.choose hex
  have hspecHex := Classical.choose_spec hex
  have hdht := hspecHex.1
  have hst' := hspecHex.2.1
  have hdht' : jpegDHT d (segLen - 2) (off + 3) st = .ok stD := by
    simpa [hSegLen, show off + 1 + 2 = off + 3 by omega, stD] using hdht
  obtain ⟨h0, h2, hb⟩ := SegMarker.jpegSeg_gates d size 196 (off + 1) st st'
    (SuccessFull.nextOffOf off segLen) hspec
  have hinst : off + 3 + (segLen - 2) ≤ d.length := by omega
  have hvalid' : ∀ p, p < segLen - 2 →
      dhtBuildValid ((List.range 16).map (fun i => byteAt d (off + 3 + p + 1 + i))) 16 1 0 0 := by
    intro p hp
    have h := hvalid (off + 3 + p + 1)
    simpa [Nat.add_assoc] using h
  let hsegsEx := dhtSegs_of_ok d (off + 3) (segLen - 2) st stD
    hinst hlen hvalid' hdht'
  let segs := Classical.choose hsegsEx
  have hsegs := Classical.choose_spec hsegsEx
  have hst'' : st' = stD := hst'
  rw [hst''] at hspec
  rw [hst'']
  exact dht_segment_ok_info m bd ip size off segLen d blk ro hro hm hsl hlen hinfo
    hbdne (by rw [hinfoInv.hlen]) hltoff hmark hnotTrunc hSegLen hnotBad hseg2 hseg16
    hoff3 hoff4 hoffseg segs hsegs st stD hspec hinfoInv

end NANO.C.Proofs.Trace
