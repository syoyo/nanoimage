/-
  Data-level facts about a successful `jpegSOS` needed to instantiate the
  generated SOS callee theorem (`sos_success_full_exs`).
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegSosFields
import NANO.C.Proofs.NiJpegSosGoC
import NANO.C.Proofs.NiJpegHeaderInfo

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 6000000

namespace NANO.C.Proofs.SosData
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.SosFields NANO.C.Proofs.SosGoC
  NANO.C.Proofs.StateInv

/-- Component id byte of the SOS scan header stored at `off` (the segment
    length field offset). -/
def sosCompId (d : List UInt8) (off j : Nat) : Nat :=
  byteAt d (off + 2 + 1 + j * 2)

/-- Component selector byte. -/
def sosSel (d : List UInt8) (off j : Nat) : Nat :=
  byteAt d (off + 2 + 2 + j * 2)

/-- Index of the component in the SOF id list (0 if absent). -/
def sosSofIdx (d : List UInt8) (off : Nat) (st : JpegSt) (j : Nat) : Nat :=
  (st.sofIds.findIdx? (fun x => x = sosCompId d off j)).getD 0

/-- Quantisation table index for component `j`. -/
def sosQIdx (d : List UInt8) (off : Nat) (st : JpegSt) (j : Nat) : Nat :=
  st.sofQ.getD (sosSofIdx d off st j) 0

theorem sos_slice1 (d : List UInt8) (k : Nat) (hk : k < d.length) :
    (d.drop k).take 1 = [(byteAt d k).toUInt8] := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, List.getElem?_drop]
  by_cases hj : j < 1
  · have hj0 : j = 0 := by omega
    subst hj0
    simp [byteAt, List.getD_eq_getElem?_getD, hk]
  · simp [hj]

theorem getD_true_lt_length {l : List Bool} {i : Nat}
    (h : l.getD i false = true) : i < l.length := by
  by_contra hge
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
  simp at h

/-- Arithmetic bounds on the SOS scan header inside the input. -/
theorem sos_bounds (d : List UInt8) (size off : Nat) (st stF : JpegSt)
    (hsize : size < 18446744073709551616) (h : jpegSOS d size off st = .ok stF) :
    let n := byteAt d (off + 2);
    off + 2 + 1 + n * 2 + 2 < size ∧
    off + 2 + 4 + n * 2 ≤ size ∧
    ∀ j, j < n →
      off + 2 + 2 + j * 2 < size ∧ off + 2 + 3 + j * 2 ≤ size := by
  intro n
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h_n13, _, _, h_off2, h_6, h_bound, _,
    _, _, _, h_gate, _, _, _, _⟩ := jpegSOS_fields d size off st stF hsize h
  have hn1 : 1 ≤ n := by rcases h_n13 with h | h <;> omega
  have hbound' : off + rd16be d off ≤ size := by omega
  have hsp : off + 2 + 1 + n * 2 + 2 < size := by
    have hseg : 2 * n + 6 ≤ rd16be d off := by omega
    omega
  have hsple : off + 2 + 4 + n * 2 ≤ size := by omega
  refine ⟨hsp, hsple, ?_⟩
  intro j hj
  constructor <;> omega

/-- Slices of the component id bytes. -/
theorem sos_comp_slice (d : List UInt8) (size off : Nat) (st stF : JpegSt)
    (hsize : size < 18446744073709551616) (hsl : size ≤ d.length)
    (h : jpegSOS d size off st = .ok stF) :
    let n := byteAt d (off + 2);
    ∀ j, j < n →
      (d.drop (off + 2 + 1 + j * 2)).take 1 = [(sosCompId d off j).toUInt8] := by
  intro n j hj
  have hb := (sos_bounds d size off st stF hsize h).2.2 j hj
  exact sos_slice1 d _ (by omega)

/-- Slices of the selector bytes. -/
theorem sos_sel_slice (d : List UInt8) (size off : Nat) (st stF : JpegSt)
    (hsize : size < 18446744073709551616) (hsl : size ≤ d.length)
    (h : jpegSOS d size off st = .ok stF) :
    let n := byteAt d (off + 2);
    ∀ j, j < n →
      (d.drop (off + 2 + 2 + j * 2)).take 1 = [(sosSel d off j).toUInt8] := by
  intro n j hj
  have hb := (sos_bounds d size off st stF hsize h).2.2 j hj
  exact sos_slice1 d _ (by omega)

/-- Slices and length bound for the three trailing scan bytes. -/
theorem sos_tail_slice (d : List UInt8) (size off : Nat) (st stF : JpegSt)
    (hsize : size < 18446744073709551616) (hsl : size ≤ d.length)
    (h : jpegSOS d size off st = .ok stF) :
    let n := byteAt d (off + 2);
    let sp := off + 2 + 1 + n * 2;
    (d.drop sp).take 1 = [(0 : Nat).toUInt8] ∧
    (d.drop (sp + 1)).take 1 = [(63 : Nat).toUInt8] ∧
    (d.drop (sp + 2)).take 1 = [(0 : Nat).toUInt8] ∧
    off + 2 + 4 + n * 2 ≤ d.length := by
  intro n sp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h_n13, _, _, _, _, _, _, _, h_spD, _, _, _, _, _, _⟩ :=
    jpegSOS_fields d size off st stF hsize h
  have hb := sos_bounds d size off st stF hsize h
  have hsp : sp + 2 < size := hb.1
  have hle : off + 2 + 4 + n * 2 ≤ size := hb.2.1
  have h0 : byteAt d sp = 0 := by simpa [sp] using h_spD.1
  have h1 : byteAt d (sp + 1) = 63 := by simpa [sp] using h_spD.2.1
  have h2 : byteAt d (sp + 2) = 0 := by simpa [sp] using h_spD.2.2
  refine ⟨?_, ?_, ?_, by omega⟩
  · rw [sos_slice1 d sp (by omega)]
    simp [h0]
  · rw [sos_slice1 d (sp + 1) (by omega)]
    simp [h1]
  · rw [sos_slice1 d (sp + 2) (by omega)]
    simp [h2]

/-- Component indices: the found index is in range, hits the component id and
    is minimal. -/
theorem sos_findIdx_facts (d : List UInt8) (size off : Nat) (st stF : JpegSt)
    (hsize : size < 18446744073709551616)
    (h : jpegSOS d size off st = .ok stF) :
    let n := byteAt d (off + 2);
    ∀ j, j < n →
      sosSofIdx d off st j < st.sofIds.length ∧
      st.sofIds.getD (sosSofIdx d off st j) 0 = sosCompId d off j ∧
      (∀ t, t < sosSofIdx d off st j → st.sofIds.getD t 0 ≠ sosCompId d off j) := by
  intro n j hj
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h_n13, _, _, _, _, _, _, _, _, _, _, h_goC, _, _, _⟩ :=
    jpegSOS_fields d size off st stF hsize h
  have hn1 : 0 < n := by rcases h_n13 with h | h <;> omega
  obtain ⟨i, hfind, hval, hbefore⟩ :=
    jpegSOS_findIdx_spec d (off + 2) n 0 st st hn1 h_goC j hj
  have hfind' : st.sofIds.findIdx? (fun x => x = sosCompId d off j) = some i := by
    simpa [sosCompId, Nat.add_assoc] using hfind
  have hsofi : sosSofIdx d off st j = i := by
    simp [sosSofIdx, hfind']
  refine ⟨?_, ?_, ?_⟩
  · rw [hsofi]
    exact findIdx?_some_lt hfind'
  · rw [hsofi]
    simpa [sosCompId, Nat.add_assoc] using hval
  · intro t ht
    rw [hsofi] at ht
    simpa [sosCompId, Nat.add_assoc] using hbefore t ht

/-- Selector bounds and required table-presence flags for every component. -/
theorem sos_component_good (d : List UInt8) (size off : Nat) (st stF : JpegSt)
    (hsize : size < 18446744073709551616)
    (h : jpegSOS d size off st = .ok stF) :
    let n := byteAt d (off + 2);
    ∀ j, j < n →
      sosSel d off j / 16 ≤ 3 ∧ sosSel d off j % 16 ≤ 3 ∧
      st.haveHuff.getD (sosSel d off j / 16) false = true ∧
      st.haveHuff.getD (4 + sosSel d off j % 16) false = true ∧
      st.haveQuant.getD (sosQIdx d off st j) false = true := by
  intro n j hj
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h_n13, _, _, _, _, _, _, _, _, _, _, h_goC, _, _, _⟩ :=
    jpegSOS_fields d size off st stF hsize h
  have hn1 : 0 < n := by rcases h_n13 with h | h <;> omega
  obtain ⟨htd, hta, hhd, hha, i, hfind, hhq⟩ :=
    jpegSOS_goC_component_good d (off + 2) n 0 st st h_goC j hj
  have hfind' : st.sofIds.findIdx? (fun x => x = sosCompId d off j) = some i := by
    simpa [sosCompId, Nat.add_assoc] using hfind
  have hq : st.haveQuant.getD (sosQIdx d off st j) false = true := by
    rw [sosQIdx, sosSofIdx, hfind']
    simpa using hhq
  refine ⟨?_, ?_, ?_, ?_, hq⟩
  · simpa [sosSel, Nat.add_assoc] using htd
  · simpa [sosSel, Nat.add_assoc] using hta
  · simpa [sosSel, Nat.add_assoc] using hhd
  · simpa [sosSel, Nat.add_assoc] using hha

/-- Block slices for the Huffman/quant presence flags and the quant index
    bound. -/
theorem sos_present_slices (d : List UInt8) (size off : Nat) (st stF : JpegSt)
    (blk : List UInt8) (hsize : size < 18446744073709551616)
    (h : jpegSOS d size off st = .ok stF) (hinfo : InfoMatches blk st) :
    let n := byteAt d (off + 2);
    ∀ j, j < n →
      (blk.drop (295 + sosSel d off j / 16)).take 1 = [(1 : Nat).toUInt8] ∧
      (blk.drop (295 + 4 + sosSel d off j % 16)).take 1 = [(1 : Nat).toUInt8] ∧
      (blk.drop (35 + sosQIdx d off st j)).take 1 = [(1 : Nat).toUInt8] ∧
      sosQIdx d off st j < 256 := by
  intro n j hj
  obtain ⟨htd, hta, hhd, hha, hhq⟩ := sos_component_good d size off st stF hsize h j hj
  have hq4 : sosQIdx d off st j < 4 := by
    have := getD_true_lt_length hhq
    rwa [hinfo.haveQuantLen] at this
  have hq256 : sosQIdx d off st j < 256 := hinfo.sofQ8 (sosSofIdx d off st j)
  refine ⟨?_, ?_, ?_, hq256⟩
  · exact hinfo.haveHuffSlice (sosSel d off j / 16) (by omega) hhd
  · simpa only [show 295 + 4 + sosSel d off j % 16 = 295 + (4 + sosSel d off j % 16) by omega] using
      hinfo.haveHuffSlice (4 + sosSel d off j % 16) (by omega) hha
  · exact hinfo.haveQuantSlice (sosQIdx d off st j) hq4 hhq

/-- A successful SOS check has a non-empty SOF component list. -/
theorem sos_sofIds_ne_nil (d : List UInt8) (size off : Nat) (st stF : JpegSt)
    (hsize : size < 18446744073709551616)
    (h : jpegSOS d size off st = .ok stF) : st.sofIds ≠ [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h_n13, _, _, _, _, _, _, _, _, _, _, h_goC, _, _, _⟩ :=
    jpegSOS_fields d size off st stF hsize h
  apply jpegSOS_goC_sofIds_ne d (off + 2) (byteAt d (off + 2))
  · rcases h_n13 with h | h <;> omega
  · exact h_goC

end NANO.C.Proofs.SosData
