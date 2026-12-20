/-
  Spec-side loop steps at the actual marker-code offset, including the
  `0xFF` fill-byte skip that precedes every marker in standard JPEG data.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegHeaderSpecOk
import NANO.C.Proofs.NiJpegHeaderLoopEq
import NANO.C.Proofs.NiJpegHeaderWalk3

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs.LoopMark
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.SpecOk NANO.C.Proofs.LoopEq NANO.C.Proofs.SuccessFull

theorem jpegHeaderLoop_ok_guard (n : Nat) (d : List UInt8) (size off : Nat)
    (st stF : JpegSt) (h : jpegHeaderLoop (n + 1) d size off st = .ok stF) :
    off + 1 < size := by
  by_contra hg
  unfold jpegHeaderLoop at h
  rw [if_neg hg] at h
  simp at h

theorem jpegSOS_not_ok_of_gt (d : List UInt8) (size off : Nat) (st stF : JpegSt)
    (hgt : off + 2 > size) : jpegSOS d size off st ≠ .ok stF := by
  intro h
  unfold jpegSOS at h
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure,
    Except.pure] at h
  rw [if_pos hgt] at h
  simp at h

theorem jpegSeg_not_ok_of_gt (d : List UInt8) (size mk off : Nat) (st stF : JpegSt)
    (noff : Nat) (hgt : off + 2 > size) :
    jpegSeg d size mk off st ≠ .ok (stF, noff) := by
  intro h
  unfold jpegSeg at h
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure,
    Except.pure] at h
  rw [if_pos hgt] at h
  simp at h

/-- One loop step unfolded at the marker-code offset. -/
theorem jpegHeaderLoop_succ_skip (n : Nat) (d : List UInt8) (size off off1 : Nat)
    (st : JpegSt)
    (hoff : off + 1 < size)
    (hskip : jpegSkipFF (size + 1) d size off = off1)
    (hoff1 : off1 < size) :
    jpegHeaderLoop (n + 1) d size off st =
      let marker := byteAt d off1
      let off2 := off1 + 1
      if marker = 217 then .error 32
      else if marker = 218 then jpegSOS d size off2 st
      else
        match jpegSeg d size marker off2 st with
        | .error e => .error e
        | .ok (st', noff) => jpegHeaderLoop n d size noff st' := by
  rw [jpegHeaderLoop_succ n d size off st, if_pos hoff]
  dsimp only
  rw [hskip, if_pos hoff1]
  rfl

/-- A successful loop run is unchanged by taking one extra skip step within
    the declared input. -/
theorem jpegHeaderLoop_skip_ok (d : List UInt8) (size off off1 fuel : Nat)
    (st stF : JpegSt)
    (hskip : jpegSkipFF (size + 1) d size off = off1)
    (hloop : jpegHeaderLoop fuel d size off st = .ok stF) :
    jpegHeaderLoop fuel d size off1 st = .ok stF := by
  cases fuel with
  | zero => simp [jpegHeaderLoop] at hloop
  | succ n =>
    have hskip1 : jpegSkipFF (size + 1) d size off1 = off1 := by
      apply jpegSkipFF_of_not
      intro hcon
      exact jpegSkipFF_stop_ne_ff d size off (size + 1) off1 (by omega) hskip hcon.1 hcon.2
    have hoff : off + 1 < size := jpegHeaderLoop_ok_guard n d size off st stF hloop
    have hlt1 : off1 < size := by
      by_contra h
      rw [jpegHeaderLoop_succ n d size off st, if_pos hoff] at hloop
      dsimp only at hloop
      rw [hskip, if_neg h] at hloop
      simp at hloop
    have hstep := hloop
    rw [jpegHeaderLoop_succ_skip n d size off off1 st hoff hskip hlt1] at hstep
    dsimp only at hstep
    have hlt1s : off1 + 1 < size := by
      by_contra hge
      by_cases h217 : byteAt d off1 = 217
      · simp [h217] at hstep
      · by_cases h218 : byteAt d off1 = 218
        · rw [if_neg h217, if_pos h218] at hstep
          have hbad : (off1 + 1) + 2 > size := by omega
          exact jpegSOS_not_ok_of_gt d size (off1 + 1) st stF hbad hstep
        · cases hseg : jpegSeg d size (byteAt d off1) (off1 + 1) st with
          | error e =>
              rw [if_neg h217, if_neg h218, hseg] at hstep
              simp at hstep
          | ok p =>
              rw [if_neg h217, if_neg h218, hseg] at hstep
              obtain ⟨htr, _, _⟩ := SpecOk.jpegSeg_gate_facts d size (byteAt d off1) (off1 + 1) st p.1 p.2 hseg
              exact htr (by omega)
    rw [jpegHeaderLoop_succ_skip n d size off1 off1 st hlt1s hskip1 hlt1]
    dsimp only
    exact hstep

/-- Reverse skip transfer: a successful run at the skipped offset lifts to the
    original loop offset (when the loop guard holds there). -/
theorem jpegHeaderLoop_unskip_ok (d : List UInt8) (size off off1 fuel : Nat)
    (st stF : JpegSt)
    (hskip : jpegSkipFF (size + 1) d size off = off1)
    (hoff : off + 1 < size)
    (hloop1 : jpegHeaderLoop fuel d size off1 st = .ok stF) :
    jpegHeaderLoop fuel d size off st = .ok stF := by
  cases fuel with
  | zero => simp [jpegHeaderLoop] at hloop1
  | succ n =>
    have hskip1 : jpegSkipFF (size + 1) d size off1 = off1 := by
      apply jpegSkipFF_of_not
      intro hcon
      exact jpegSkipFF_stop_ne_ff d size off (size + 1) off1 (by omega) hskip hcon.1 hcon.2
    have hlt1s : off1 + 1 < size := jpegHeaderLoop_ok_guard n d size off1 st stF hloop1
    have hlt1 : off1 < size := by omega
    rw [jpegHeaderLoop_succ_skip n d size off off1 st hoff hskip hlt1]
    dsimp only
    rw [jpegHeaderLoop_succ_skip n d size off1 off1 st hlt1s hskip1 hlt1] at hloop1
    dsimp only at hloop1
    exact hloop1

/-- Unfolding a loop step at a marker-code offset (no `0xFF` skip left). -/
theorem jpegHeaderLoop_seg_eq (d : List UInt8) (n size off off1 mk : Nat)
    (st st' : JpegSt) (noff : Nat)
    (hoff : off + 1 < size)
    (hskip : jpegSkipFF (size + 1) d size off = off1)
    (hoff1 : off1 < size)
    (hmark : byteAt d off1 = mk)
    (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218)
    (hseg : jpegSeg d size mk (off1 + 1) st = .ok (st', noff)) :
    jpegHeaderLoop (n + 1) d size off st = jpegHeaderLoop n d size noff st' := by
  rw [jpegHeaderLoop_succ_skip n d size off off1 st hoff hskip hoff1]
  dsimp only
  rw [hmark]
  rw [if_neg (by intro h; exact hmk217 (by simpa using h))]
  rw [if_neg hmk218]
  simp [hseg]

/-- A successful loop step exposed at the marker-code offset. -/
theorem loop_step_mark (fuel size off : Nat) (d : List UInt8) (st stF : JpegSt)
    (hfuel : 0 < fuel)
    (hloop : jpegHeaderLoop fuel d size off st = .ok stF) :
    ∃ off1 mk : Nat,
      off + 1 < size ∧ jpegSkipFF (size + 1) d size off = off1 ∧ off1 < size ∧
      byteAt d off1 = mk ∧ mk ≠ 255 ∧ mk ≠ 217 ∧
      ((mk = 218 ∧ jpegSOS d size (off1 + 1) st = .ok stF) ∨
       (mk ≠ 218 ∧ ∃ st' noff,
          jpegSeg d size mk (off1 + 1) st = .ok (st', noff) ∧
          noff = nextOffOf off1 (rd16be d (off1 + 1)) ∧
          jpegHeaderLoop (fuel - 1) d size noff st' = .ok stF ∧
          jpegHeaderLoop fuel d size off st =
            jpegHeaderLoop (fuel - 1) d size noff st')) := by
  obtain ⟨off1, mk, hlt, hskip, hlt1, hmk, hmk255, hmk217, hbranch⟩ :=
    SpecOk.loop_step fuel size off d st stF hfuel hloop
  refine ⟨off1, mk, hlt, hskip, hlt1, hmk, hmk255, hmk217, ?_⟩
  rcases hbranch with ⟨hmk218, hsos⟩ | ⟨hmk218, st', noff, hseg, hcont⟩
  · exact Or.inl ⟨hmk218, hsos⟩
  · refine Or.inr ⟨hmk218, st', noff, hseg, ?_, ?_, ?_⟩
    · have hnext := SpecOk.jpegSeg_nextOff d size mk (off1 + 1) st st' noff hseg
      obtain ⟨_, _, hseg2⟩ := SpecOk.jpegSeg_gate_facts d size mk (off1 + 1) st st' noff hseg
      simp only [nextOffOf]
      omega
    · exact hcont
    · cases fuel with
      | zero => omega
      | succ n =>
        have hEq := jpegHeaderLoop_seg_eq d n size off off1 mk st st' noff
          hlt hskip hlt1 hmk hmk217 hmk218 hseg
        simpa using hEq

end NANO.C.Proofs.LoopMark
