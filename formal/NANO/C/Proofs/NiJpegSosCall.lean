/-
  Instantiation of the generated SOS helper's success theorem from a
  successful `jpegSOS` and the info-block invariant.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegHeaderSosTop3
import NANO.C.Proofs.NiJpegSosData

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs.SosCall
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.SosFields NANO.C.Proofs.SosData
  NANO.C.Proofs.StateInv

theorem jpegSOS_success_run (m : Mem) (bd ip size off : Nat) (d blk : List UInt8)
    (st stF : JpegSt) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hdlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (hbdne : bd ≠ ip) (hip : m ip = some blk)
    (hinfo : InfoMatches blk st)
    (hspec : jpegSOS d size off st = .ok stF) :
    ∃ sF : State,
      ExS Gen.prog (sosInit bd ip size off m ro) Gen.ni_jpeg_header_sos.body
        (.ret (some (.int i32 0))) sF ∧
      SosPost ip m
        (sosFinalBlock blk (off + 2 + (rd16be d off - 2))
          (byteAt d (off + 2)) (sosSofIdx d off st) (sosSel d off))
        (.ret (some (.int i32 0))) sF := by
  obtain ⟨h_w, h_h, h_restart, h_haveRestart, h_sofIds, h_sofQ, h_haveQuant, h_quant,
    h_haveHuff, h_channels, h_nscan, h_n13, h_ch13, h_scanOff, h_off2, h_6, h_bound,
    h_scanOff64, h_hrgood, h_spD, h_nle3, h_gate, h_goC, h_wnz, h_hnz, h_nch⟩ :=
    jpegSOS_fields d size off st stF (by omega) hspec
  let segLen := rd16be d off
  let nscan := byteAt d (off + 2)
  let sofN := st.sofIds.length
  let compId := sosCompId d off
  let sel := sosSel d off
  let sofIdx := sosSofIdx d off st
  let qIdx := sosQIdx d off st
  have hsize64 : size < 18446744073709551616 := by omega
  have hoff64 : off < 18446744073709551616 := by omega
  have hseg : rd16be d off = segLen := rfl
  have hseg64 : off + segLen < 18446744073709551616 := by omega
  have hseg64plus : off + 2 + segLen < 18446744073709551616 := by omega
  have hsegGood : 6 ≤ segLen ∧ off + segLen ≤ size := ⟨h_6, by omega⟩
  have hseg2 : 2 ≤ segLen := by omega
  have hnpos : 0 < nscan := by rcases h_n13 with h | h <;> omega
  have hnscan3 : nscan ≤ 3 := by omega
  have hnscan7 : nscan ≤ 7 := by omega
  have hns8 : nscan < 256 := by
    have := byteAt_lt d (off + 2)
    omega
  have hnsslice : (d.drop (off + 2)).take 1 = [(nscan).toUInt8] := by
    have hbound6 : off + 6 ≤ size := by omega
    have hidx : off + 2 < d.length := by omega
    have h0 : byteAt d (off + 2) = nscan := rfl
    simpa [nscan] using sos_slice1 d (off + 2) hidx
  have hgood7 : 1 + nscan * 2 + 3 ≤ segLen - 2 := h_gate
  have hsp64 : off + 2 + 1 + nscan * 2 + 2 < 18446744073709551616 := by
    have hb := sos_bounds d size off st stF hsize64 hspec
    have := hb.1
    omega
  have hspLen : off + 2 + 4 + nscan * 2 ≤ d.length :=
    (sos_tail_slice d size off st stF hsize64 hsl hspec).2.2.2
  have hspD :
      (d.drop (off + 2 + 1 + nscan * 2)).take 1 = [(0 : Nat).toUInt8] ∧
      (d.drop (off + 2 + 2 + nscan * 2)).take 1 = [(63 : Nat).toUInt8] ∧
      (d.drop (off + 2 + 3 + nscan * 2)).take 1 = [(0 : Nat).toUInt8] := by
    have ht := sos_tail_slice d size off st stF hsize64 hsl hspec
    refine ⟨ht.1, ?_, ?_⟩
    · have hsp1 : off + 2 + 2 + nscan * 2 = (off + 2 + 1 + nscan * 2) + 1 := by omega
      rw [hsp1]
      exact ht.2.1
    · have hsp2 : off + 2 + 3 + nscan * 2 = (off + 2 + 1 + nscan * 2) + 2 := by omega
      rw [hsp2]
      exact ht.2.2.1
  have hcompId2 : ∀ j, j < nscan →
      st.sofIds.getD (sofIdx j) 0 = compId j ∧
      (∀ t, t < sofIdx j → st.sofIds.getD t 0 ≠ compId j) ∧
      sofIdx j < sofN := by
    intro j hj
    obtain ⟨hlt, hva, hbe⟩ := sos_findIdx_facts d size off st stF (by omega) hspec j hj
    exact ⟨hva, hbe, hlt⟩
  have hselBounds : ∀ j, j < nscan →
      sel j / 16 ≤ 3 ∧ sel j % 16 ≤ 3 := by
    intro j hj
    obtain ⟨h1, h2, _, _, _⟩ := sos_component_good d size off st stF (by omega) hspec j hj
    exact ⟨h1, h2⟩
  have hPres : ∀ j, j < nscan →
      st.haveHuff.getD (sel j / 16) false = true ∧
      st.haveHuff.getD (4 + sel j % 16) false = true ∧
      st.haveQuant.getD (qIdx j) false = true := by
    intro j hj
    obtain ⟨_, _, h3, h4, h5⟩ := sos_component_good d size off st stF (by omega) hspec j hj
    exact ⟨h3, h4, h5⟩
  have hSlices := fun j (hj : j < nscan) =>
    sos_present_slices d size off st stF blk (by omega) hspec hinfo j hj
  have hne : st.sofIds ≠ [] := sos_sofIds_ne_nil d size off st stF (by omega) hspec
  have hneLen : sofN ≠ 0 := by
    intro hzero
    apply hne
    exact List.eq_nil_iff_length_eq_zero.mpr hzero
  have hsofN8 : sofN < 256 := hinfo.ncomp8
  have hlen := hinfo.hlen
  refine sos_success_full_exs m bd ip size off segLen nscan sofN d blk compId sel sofIdx qIdx
    st.sofIds st.width st.height st.channels st.restart st.haveRestart ro hro hm hsl hdlen
    hsize64 hoff64 h_off2 hseg hseg64 hseg64plus hsegGood hip hlen ?_ hinfo.width32 ?_
    hinfo.height32 hinfo.channelsSlice hinfo.channels8 h_wnz h_hnz h_ch13 hnsslice hns8
    h_nch hnscan7 hnscan3 hgood7 hbdne ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hinfo.ncompSlice hneLen) hsofN8
    ?_ hinfo.sofId8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun j hj => hinfo.sofQ8 (sofIdx j)) ?_ hsp64 hspD hspLen
    hinfo.restartSlice hinfo.restart16 hinfo.haveRestartSlice h_hrgood (by show off + 2 + (segLen - 2) < 18446744073709551616; omega) hseg2
  · exact hinfo.widthSlice h_wnz
  · exact hinfo.heightSlice h_hnz
  · intro j hj
    exact (sos_comp_slice d size off st stF (by omega) hsl hspec j hj)
  · intro j hj
    exact (sos_sel_slice d size off st stF (by omega) hsl hspec j hj)
  · intro j hj
    have := byteAt_lt d (off + 2 + 1 + j * 2)
    simpa [compId, sosCompId] using this
  · intro j hj
    have := byteAt_lt d (off + 2 + 2 + j * 2)
    simpa [sel, sosSel] using this
  · intro j hj
    have hb := sos_bounds d size off st stF hsize64 hspec
    have := (hb.2.2 j hj).1
    omega
  · intro j hj
    have hb := sos_bounds d size off st stF hsize64 hspec
    have := (hb.2.2 j hj).1
    omega
  · intro j hj
    have hb := sos_bounds d size off st stF hsize64 hspec
    have := (hb.2.2 j hj).2
    omega
  · intro j hj
    exact hinfo.sofIdSlice j hj
  · intro j hj
    exact (hcompId2 j hj).1
  · intro j t hj ht
    exact (hcompId2 j hj).2.1 t ht
  · intro j hj
    exact (hcompId2 j hj).2.2
  · intro j hj
    have hlt := (hcompId2 j hj).2.2
    omega
  · intro j hj
    exact (hselBounds j hj).1
  · intro j hj
    exact (hselBounds j hj).2
  · intro j hj
    have h1 := (hSlices j hj).1
    simpa [sel, sosSel] using h1
  · intro j hj
    have h2 := (hSlices j hj).2.1
    simpa [sel, sosSel, Nat.add_assoc] using h2
  · intro j hj
    simpa [qIdx, sosQIdx] using hinfo.sofQSlice (sofIdx j) (hcompId2 j hj).2.2
  · intro j hj
    have h3 := (hSlices j hj).2.2.1
    simpa [qIdx, sosQIdx] using h3

end NANO.C.Proofs.SosCall
