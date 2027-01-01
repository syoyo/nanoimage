/-
  Build the terminal SOS walk step directly from a successful `jpegSOS`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegHeaderTrace
import NANO.C.Proofs.NiJpegSosFields
import NANO.C.Proofs.NiJpegSosData
import NANO.C.Proofs.NiJpegSosCall
import NANO.C.Proofs.NiJpegSosGoC

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs.Trace
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.Full NANO.C.Proofs.Success
  NANO.C.Proofs.SuccessFull NANO.C.Proofs.SosFields NANO.C.Proofs.SosData
  NANO.C.Proofs.SosCall NANO.C.Proofs.SosGoC NANO.C.Proofs.StateInv

noncomputable def sos_segment_step_of_spec
    (m : Mem) (bd ip size off fuel : Nat) (d blk : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hdlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (hbdne : bd ≠ ip) (hip : m ip = some blk)
    (st stF : JpegSt)
    (hltoff : off + 1 < size) (hmark : byteAt d off = 218)
    (hoff3 : off + 3 < 18446744073709551616)
    (hspecSos : jpegSOS d size (off + 1) st = .ok stF)
    (hspecLoop : jpegHeaderLoop fuel d size off st = .ok stF)
    (hinfoInv : StateInv.InfoMatches blk st) :
    WalkSosI bd ip size d ro m fuel off 218 st stF := by
  classical
  let offS := off + 1
  let segLen := rd16be d offS
  let nscan := byteAt d (offS + 2)
  let sofIdx := sosSofIdx d offS st
  let sel := sosSel d offS
  let hrun := jpegSOS_success_run m bd ip size offS d blk st stF ro hro hm hsl hdlen hsize2
    hbdne hip hinfoInv hspecSos
  let sF := Classical.choose hrun
  have hrunSpec := Classical.choose_spec hrun
  have hsExs : ExS Gen.prog (sosInit bd ip size offS m ro) Gen.ni_jpeg_header_sos.body
      (.ret (some (.int i32 0))) sF := hrunSpec.1
  have hpost : SosPost ip m
      (sosFinalBlock blk (offS + 2 + (rd16be d offS - 2)) (byteAt d (offS + 2))
        (sosSofIdx d offS st) (sosSel d offS))
      (.ret (some (.int i32 0))) sF := hrunSpec.2
  let blkF := sosFinalBlock blk (offS + 2 + (rd16be d offS - 2))
    (byteAt d (offS + 2)) sofIdx sel
  have hpost' : SosPost ip m blkF (.ret (some (.int i32 0))) sF := hpost
  obtain ⟨h_w, h_h, h_restart, h_haveRestart, h_sofIds, h_sofQ, h_haveQuant, h_quant,
    h_haveHuff, h_channels, h_nscan, h_n13, h_ch13, h_scanOff, h_off2, h_6, h_bound,
    h_scanOff64, h_hrgood, h_spD, h_nle3, h_gate, h_goC, h_wnz, h_hnz, h_nch⟩ :=
    jpegSOS_fields d size offS st stF (by omega) hspecSos
  have hshift : offS + 2 + (rd16be d offS - 2) = SuccessFull.nextOffOf off segLen := by
    unfold SuccessFull.nextOffOf; dsimp [offS, segLen]; try omega
  have hblkF : blkF = sosFinalBlock blk (SuccessFull.nextOffOf off segLen) nscan sofIdx sel := by
    dsimp [blkF, nscan, sofIdx, sel]
    rw [hshift]
  have hbody : ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .int u64 size, .ptr ip 0, .int u64 (off + 1)], m, false⟩
      Gen.ni_jpeg_header_sos.body (.ret (some (.int i32 0))) sF := by
    have h1 : ExS Gen.prog (sosInit bd ip size offS m ro)
        Gen.ni_jpeg_header_sos.body (.ret (some (.int sosI32 0))) sF := hsExs
    have hro' : ro = false := hro
    dsimp [offS, sosI32] at h1 ⊢
    simpa [sosInit, hro'] using h1
  have hnscan3 : nscan ≤ 3 := by simpa [nscan, offS] using h_nle3
  have hnscan8 : nscan < 256 := by
    have := byteAt_lt d (offS + 2)
    omega
  have hchannels : stF.channels = nscan := h_channels.trans h_nscan
  have hmemBd : sF.mem bd = some d := by
    rw [hpost'.2.2 bd hbdne]
    exact hm
  obtain ⟨eMaxH, eMaxV, eSofH, eSofV, eHuffBits, eHuffVals, eNscan, eScanComp,
    eScanDc, eScanAc⟩ :=
    jpegSOS_fields_extra d size offS st stF (by omega) hspecSos
  have hnscanE : stF.nscan = nscan := by simpa [nscan] using eNscan
  have hscanCompLen : stF.scanComp.length = nscan := by
    rw [eScanComp]; simp [nscan]
  have hscanDcLen : stF.scanDc.length = nscan := by
    rw [eScanDc]; simp [nscan]
  have hscanAcLen : stF.scanAc.length = nscan := by
    rw [eScanAc]; simp [nscan]
  have hscanCompGet : ∀ c, c < nscan → stF.scanComp.getD c 0 = sofIdx c := by
    intro c hc
    have hlt : c < byteAt d (offS + 2) := by simpa [nscan] using hc
    obtain ⟨_, _, _, _, i, hfind, _⟩ :=
      jpegSOS_goC_component_good d (offS + 2) nscan 0 st st h_goC c hc
    rw [eScanComp, List.getD_eq_getElem?_getD]
    simp [List.getElem?_map, List.getElem?_range, hlt]
    have hfind' : st.sofIds.findIdx? (fun x => x = byteAt d (offS + 2 + 1 + c * 2)) = some i := by
      simpa using hfind
    rw [hfind']
    have hfindSof : st.sofIds.findIdx? (fun x => x = sosCompId d offS c) = some i := by
      unfold sosCompId
      simpa only [Nat.zero_add] using hfind
    have hsof : sofIdx c = i := by
      show (st.sofIds.findIdx? (fun x => x = sosCompId d offS c)).getD 0 = i
      rw [hfindSof]
      rfl
    exact hsof.symm
  have hscanDcGet : ∀ c, c < nscan → stF.scanDc.getD c 0 = sel c / 16 := by
    intro c hc
    have hlt : c < byteAt d (offS + 2) := by simpa [nscan] using hc
    rw [eScanDc, List.getD_eq_getElem?_getD]
    simp [List.getElem?_map, List.getElem?_range, hlt]
    dsimp [sel, sosSel]
  have hscanAcGet : ∀ c, c < nscan → stF.scanAc.getD c 0 = sel c % 16 := by
    intro c hc
    have hlt : c < byteAt d (offS + 2) := by simpa [nscan] using hc
    rw [eScanAc, List.getD_eq_getElem?_getD]
    simp [List.getElem?_map, List.getElem?_range, hlt]
    dsimp [sel, sosSel]
  have hscanCompLt : ∀ c, c < nscan → sofIdx c < 256 := by
    intro c hc
    have h1 := (sos_findIdx_facts d size offS st stF (by omega) hspecSos c hc).1
    have h3 := hinfoInv.comp3
    dsimp [sofIdx]
    omega
  have hselDcLt : ∀ c, c < nscan → sel c / 16 < 16 := by
    intro c hc
    obtain ⟨h1, _, _, _, _⟩ :=
      jpegSOS_goC_component_good d (offS + 2) nscan 0 st st h_goC c hc
    have h1' : byteAt d (offS + 2 + 2 + c * 2) / 16 ≤ 3 := by simpa using h1
    dsimp [sel, sosSel]
    omega
  have hselAcLt : ∀ c, c < nscan → sel c % 16 < 16 := by
    intro c hc
    obtain ⟨_, h1, _, _, _⟩ :=
      jpegSOS_goC_component_good d (offS + 2) nscan 0 st st h_goC c hc
    have h1' : byteAt d (offS + 2 + 2 + c * 2) % 16 ≤ 3 := by simpa using h1
    dsimp [sel, sosSel]
    omega
  have hinfoF : StateInv.InfoMatches blkF stF := by
    rw [hblkF]
    have hscanOffEq : stF.scanOffset = SuccessFull.nextOffOf off segLen := by
      rw [h_scanOff, hshift]
    exact sos_preserves_info blk (SuccessFull.nextOffOf off segLen) nscan sofIdx sel st stF
      hinfoInv hnscan3 hnscan8 h_w h_h h_restart h_haveRestart hchannels h_sofIds h_sofQ
      h_haveQuant h_quant h_haveHuff eMaxH eMaxV eSofH eSofV hnscanE hscanCompLen
      hscanDcLen hscanAcLen hscanCompGet hscanDcGet hscanAcGet hscanCompLt hselDcLt
      hselAcLt eHuffBits eHuffVals hscanOffEq h_scanOff64
  refine sos_segment_ok_info m bd ip size off segLen fuel nscan d blk ro hro hm hsl
    hdlen hltoff hmark hoff3 st stF hspecSos hspecLoop sofIdx sel blkF sF
    hblkF hbody hpost'.1 hpost'.2.1 hpost'.2.2 hmemBd hinfoF

end NANO.C.Proofs.Trace
