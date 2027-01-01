/-
  Extracting the concrete spec state and next offset from a successful
  `jpegSeg` call, per marker kind.  The walk-trace construction needs to know
  exactly which `JpegSt` record each segment produced (to preserve the info
  block invariant) and that the returned offset is `nextOffOf`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs.SegMarker
open NANO NANO.C

/-- Common length gates of a successful `jpegSeg`. -/
theorem jpegSeg_gates (d : List UInt8) (size mk off : Nat) (st st' : JpegSt) (noff : Nat)
    (hseg : jpegSeg d size mk off st = .ok (st', noff)) :
    off + 2 ≤ size ∧ 2 ≤ rd16be d off ∧ off + 2 + rd16be d off - 2 ≤ size := by
  unfold jpegSeg at hseg
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure,
    Except.pure] at hseg
  by_cases h1 : off + 2 > size
  · simp [h1] at hseg
  have h2 : ¬ (rd16be d off < 2 ∨ off + 2 + rd16be d off - 2 > size) := by
    intro hbad
    rw [if_neg h1, if_pos hbad] at hseg
    exact absurd hseg (by simp)
  exact ⟨by omega, by omega, by omega⟩

/-- A successful DQT segment. -/
theorem jpegSeg_dqt_ok (d : List UInt8) (size off : Nat) (st st' : JpegSt) (noff : Nat)
    (hseg : jpegSeg d size 219 off st = .ok (st', noff)) :
    ∃ stD, jpegDQT d (rd16be d off - 2) (off + 2) st = .ok stD ∧
      st' = stD ∧ noff = off + 2 + (rd16be d off - 2) := by
  obtain ⟨hsz, hseg2, hbound⟩ := jpegSeg_gates d size 219 off st st' noff hseg
  unfold jpegSeg at hseg
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure,
    Except.pure] at hseg
  rw [if_neg (by omega), if_neg (by omega)] at hseg
  cases hdqt : jpegDQT d (rd16be d off - 2) (off + 2) st with
  | error e =>
    rw [hdqt] at hseg
    exact absurd hseg (by simp)
  | ok stD =>
    rw [hdqt] at hseg
    simp only [Res.bind_ok] at hseg
    injection hseg with h1
    injection h1 with hst hnoff
    exact ⟨stD, rfl, hst.symm, hnoff.symm⟩

/-- A successful DHT segment. -/
theorem jpegSeg_dht_ok (d : List UInt8) (size off : Nat) (st st' : JpegSt) (noff : Nat)
    (hseg : jpegSeg d size 196 off st = .ok (st', noff)) :
    ∃ stD, jpegDHT d (rd16be d off - 2) (off + 2) st = .ok stD ∧
      st' = stD ∧ noff = off + 2 + (rd16be d off - 2) := by
  obtain ⟨hsz, hseg2, hbound⟩ := jpegSeg_gates d size 196 off st st' noff hseg
  unfold jpegSeg at hseg
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure,
    Except.pure] at hseg
  rw [if_neg (by omega), if_neg (by omega)] at hseg
  rw [if_neg (by omega : (196 : Nat) ≠ 219)] at hseg
  rw [if_neg (by omega : (196 : Nat) ≠ 192)] at hseg
  cases hdht : jpegDHT d (rd16be d off - 2) (off + 2) st with
  | error e =>
    rw [hdht] at hseg
    exact absurd hseg (by simp)
  | ok stD =>
    rw [hdht] at hseg
    simp only [Res.bind_ok] at hseg
    injection hseg with h1
    injection h1 with hst hnoff
    exact ⟨stD, rfl, hst.symm, hnoff.symm⟩

/-- A successful DRI segment. -/
theorem jpegSeg_dri_ok (d : List UInt8) (size off : Nat) (st st' : JpegSt) (noff : Nat)
    (hseg : jpegSeg d size 221 off st = .ok (st', noff)) :
    rd16be d off - 2 = 2 ∧
      st' = { st with restart := rd16be d (off + 2), haveRestart := true } ∧
      noff = off + 2 + (rd16be d off - 2) := by
  obtain ⟨hsz, hseg2, hbound⟩ := jpegSeg_gates d size 221 off st st' noff hseg
  unfold jpegSeg at hseg
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure,
    Except.pure] at hseg
  rw [if_neg (by omega), if_neg (by omega)] at hseg
  rw [if_neg (by omega : (221 : Nat) ≠ 219)] at hseg
  rw [if_neg (by omega : (221 : Nat) ≠ 192)] at hseg
  rw [if_neg (by omega : (221 : Nat) ≠ 196)] at hseg
  rw [if_neg (by decide : ¬ ((221 ≥ 193 ∧ 221 ≤ 207 ∧ 221 ≠ 196 ∧ 221 ≠ 200 ∧ 221 ≠ 204) ∨ 221 = 194))] at hseg
  simp only [if_true] at hseg
  by_cases hsdl : rd16be d off - 2 = 2
  · rw [if_neg (by simp [hsdl])] at hseg
    injection hseg with h1
    injection h1 with hst hnoff
    refine ⟨hsdl, ?_, ?_⟩
    · rw [← hst]
    · rw [hnoff]
  · rw [if_pos (by simp [hsdl])] at hseg
    exact absurd hseg (by simp)

/-- A successful segment with a marker that is neither DQT/SOF/DHT/DRI nor an
    encoding marker: the state is unchanged. -/
theorem jpegSeg_other_ok (d : List UInt8) (size off mk : Nat) (st st' : JpegSt) (noff : Nat)
    (hmk219 : mk ≠ 219) (hmk192 : mk ≠ 192) (hmk196 : mk ≠ 196) (hmk221 : mk ≠ 221)
    (hmkEnc : ¬ ((mk ≥ 0xC1 ∧ mk ≤ 0xCF ∧ mk ≠ 0xC4 ∧ mk ≠ 0xC8 ∧ mk ≠ 0xCC) ∨ mk = 0xC2))
    (hseg : jpegSeg d size mk off st = .ok (st', noff)) :
    st' = st ∧ noff = off + 2 + (rd16be d off - 2) := by
  obtain ⟨hsz, hseg2, hbound⟩ := jpegSeg_gates d size mk off st st' noff hseg
  unfold jpegSeg at hseg
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure,
    Except.pure] at hseg
  rw [if_neg (by omega), if_neg (by omega)] at hseg
  rw [if_neg hmk219, if_neg hmk192, if_neg hmk196, if_neg hmk221] at hseg
  rw [if_neg hmkEnc] at hseg
  injection hseg with h1
  injection h1 with hst hnoff
  exact ⟨hst.symm, hnoff.symm⟩

/-- A successful SOF0 segment: the spec state is the component record. -/
theorem jpegSeg_sof_ok (d : List UInt8) (size off : Nat) (st st' : JpegSt) (noff : Nat)
    (hseg : jpegSeg d size 192 off st = .ok (st', noff)) :
    st' = { st with
      width := rd16be d (off + 5),
      height := rd16be d (off + 3),
      precision := byteAt d (off + 2),
      channels := (if st.channels = 0 then byteAt d (off + 7) else st.channels),
      sofIds := (List.range (byteAt d (off + 7))).map (fun i => byteAt d (off + 2 + 6 + i * 3)),
      sofH := (List.range (byteAt d (off + 7))).map (fun i => byteAt d (off + 2 + 7 + i * 3) / 16),
      sofV := (List.range (byteAt d (off + 7))).map (fun i => byteAt d (off + 2 + 7 + i * 3) % 16),
      sofQ := (List.range (byteAt d (off + 7))).map (fun i => byteAt d (off + 2 + 8 + i * 3)),
      maxH := ((List.range (byteAt d (off + 7))).map
        (fun i => byteAt d (off + 2 + 7 + i * 3) / 16)).foldl max 1,
      maxV := ((List.range (byteAt d (off + 7))).map
        (fun i => byteAt d (off + 2 + 7 + i * 3) % 16)).foldl max 1 } ∧
      noff = off + 2 + (rd16be d off - 2) := by
  obtain ⟨hsz, hseg2, hbound⟩ := jpegSeg_gates d size 192 off st st' noff hseg
  unfold jpegSeg at hseg
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure,
    Except.pure] at hseg
  rw [if_neg (by omega), if_neg (by omega)] at hseg
  rw [if_neg (by omega : (192 : Nat) ≠ 219)] at hseg
  rw [if_neg (by omega : (192 : Nat) ≠ 196)] at hseg
  rw [if_neg (by omega : (192 : Nat) ≠ 221)] at hseg
  simp only [if_true] at hseg
  by_cases h1 : rd16be d off - 2 < 6
  · rw [if_pos h1] at hseg
    exact absurd hseg (by simp)
  rw [if_neg h1] at hseg
  by_cases h2 : byteAt d (off + 2) ≠ 8 ∨ rd16be d (off + 2 + 3) = 0 ∨ rd16be d (off + 2 + 1) = 0
  · rw [if_pos h2] at hseg
    exact absurd hseg (by simp)
  rw [if_neg h2] at hseg
  by_cases h3 : byteAt d (off + 2 + 5) ≠ 1 ∧ byteAt d (off + 2 + 5) ≠ 3
  · rw [if_pos h3] at hseg
    exact absurd hseg (by simp)
  rw [if_neg h3] at hseg
  by_cases h4 : rd16be d off - 2 < 6 + 3 * byteAt d (off + 2 + 5)
  · rw [if_pos h4] at hseg
    exact absurd hseg (by simp)
  rw [if_neg h4] at hseg
  by_cases h5 : (List.range (byteAt d (off + 2 + 5))).any (fun i =>
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 8 + j * 3))).getD i 0 > 3 ∨
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 7 + j * 3) / 16)).getD i 0 = 0 ∨
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 7 + j * 3) % 16)).getD i 0 = 0 ∨
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 7 + j * 3) / 16)).getD i 0 > 2 ∨
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 7 + j * 3) % 16)).getD i 0 > 2)
  · rw [if_pos h5] at hseg
    exact absurd hseg (by simp)
  rw [if_neg h5] at hseg
  injection hseg with h1'
  injection h1' with hst hnoff
  refine ⟨?_, ?_⟩
  · rw [hst]
  · rw [hnoff]

end NANO.C.Proofs.SegMarker
