/-
  Spec-side extraction for the unconditional JPEG header success refinement.

  These lemmas unfold a successful `jpegHeader`/`jpegHeaderLoop` fold and
  recover the gates, marker bytes, skipped offset, per-segment verdict and
  continuation needed to construct a `WalkTraceSuccessG` for
  `ni_jpeg_header_exs_ok_of_trace`.  The terminal SOS step additionally needs
  the generated SOS callee to succeed on the current info block; that fact is
  not a consequence of `jpegSOS = .ok` alone (the spec does not constrain the
  bytes the generated callee reads from the info block).
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderSofLoop2
import NANO.C.Proofs.NiJpegHeaderDhtTop3
import NANO.C.Proofs.NiJpegHeaderSuccess
import NANO.C.Proofs.NiJpegHeaderSuccessFull
import NANO.C.Mono

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 10000000

namespace NANO.C.Proofs.SpecOk
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.Full NANO.C.Proofs.Success NANO.C.Proofs.SuccessFull

abbrev U64MAX : Nat := 18446744073709551616

private theorem res_bind_ok {α β γ} (x : Except α β) (f : β → Except α γ) {r : γ}
    (h : x.bind f = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error e =>
      change Except.error e = Except.ok r at h
      contradiction
  | ok a =>
      refine ⟨a, rfl, ?_⟩
      change f a = .ok r at h
      exact h

theorem jpegHeaderSt_of_ok {size : Nat} {d : List UInt8} {hdr : JpegHdr}
    (h : jpegHeader size d = .ok hdr) :
    ∃ st : JpegSt, jpegHeaderSt size d = .ok st ∧
      { width := st.width, height := st.height, channels := st.channels,
        maxH := st.maxH, maxV := st.maxV, scanOffset := st.scanOffset } = hdr := by
  unfold jpegHeader at h
  let mkHdr : JpegSt → JpegHdr := fun st =>
    { width := st.width, height := st.height, channels := st.channels,
      maxH := st.maxH, maxV := st.maxV, scanOffset := st.scanOffset }
  rcases res_bind_ok (jpegHeaderSt size d) (fun st => Except.ok (mkHdr st)) h with
    ⟨st, hs, hf⟩
  exact ⟨st, hs, by simpa using hf⟩

theorem jpegHeaderLoop_of_ok {size : Nat} {d : List UInt8} {hdr : JpegHdr}
    (h : jpegHeader size d = .ok hdr) :
    4 ≤ size ∧ byteAt d 0 = 255 ∧ byteAt d 1 = 216 ∧
    ∃ st : JpegSt, jpegHeaderLoop (size + 1) d size 2 ({} : JpegSt) = .ok st := by
  obtain ⟨st, hs, _⟩ := jpegHeaderSt_of_ok h
  have hbad : ¬ (size < 4 ∨ byteAt d 0 ≠ 255 ∨ byteAt d 1 ≠ 216) := by
    by_contra hb
    have he : jpegHeaderSt size d = .error 1 := by
      unfold jpegHeaderSt
      rw [if_pos hb]
      rfl
    rw [he] at hs
    contradiction
  have hle : 4 ≤ size := by omega
  have h0 : byteAt d 0 = 255 := by by_contra hc; exact hbad (Or.inr (Or.inl hc))
  have h1 : byteAt d 1 = 216 := by by_contra hc; exact hbad (Or.inr (Or.inr hc))
  have hs' : jpegHeaderLoop (size + 1) d size 2 ({} : JpegSt) = .ok st := by
    unfold jpegHeaderSt at hs
    rw [if_neg hbad] at hs
    exact hs
  exact ⟨hle, h0, h1, st, hs'⟩

/-- The `0xFF` skip stops at a non-`0xFF` byte when fuel exceeds the distance
    to the end of the declared input. -/
theorem jpegSkipFF_stop_ne_ff (d : List UInt8) (size off f off1 : Nat)
    (hfuel : size < f + off)
    (hres : jpegSkipFF f d size off = off1) (hlt : off1 < size) :
    byteAt d off1 ≠ 255 := by
  induction f generalizing off with
  | zero =>
      simp [jpegSkipFF] at hres
      subst off1
      omega
  | succ f ih =>
      by_cases h : off < size ∧ byteAt d off = 0xFF
      · have hres' : jpegSkipFF f d size (off + 1) = off1 := by
          simpa [jpegSkipFF, h] using hres
        exact ih (off + 1) (by omega) hres'
      · have hoff : off = off1 := by simpa [jpegSkipFF, h] using hres
        rw [← hoff] at hlt ⊢
        intro hb
        exact h ⟨hlt, hb⟩

/-- Generic length gates of a successful `jpegSeg`. -/
theorem jpegSeg_gate_facts (d : List UInt8) (size mk off : Nat) (st st' : JpegSt)
    (noff : Nat) (hseg : jpegSeg d size mk off st = .ok (st', noff)) :
    ¬ off + 2 > size ∧
    ¬ (rd16be d off < 2 ∨ off + 2 + rd16be d off - 2 > size) ∧
    2 ≤ rd16be d off := by
  have htr : ¬ off + 2 > size := by
    by_contra h2
    unfold jpegSeg at hseg
    rw [if_pos h2] at hseg
    change Except.error 2 = Except.ok (st', noff) at hseg
    contradiction
  have hbad : ¬ (rd16be d off < 2 ∨ off + 2 + rd16be d off - 2 > size) := by
    by_contra h2
    unfold jpegSeg at hseg
    rw [if_neg htr] at hseg
    dsimp only [Except.bind, Except.map, Prod.mk.injEq, Except.ok.injEq] at hseg
    rw [if_pos h2] at hseg
    change Except.error 3 = Except.ok (st', noff) at hseg
    contradiction
  exact ⟨htr, hbad, by omega⟩

/-- The returned offset of every successful `jpegSeg` branch. -/
theorem jpegSeg_nextOff (d : List UInt8) (size mk off : Nat) (st st' : JpegSt)
    (noff : Nat) (hseg : jpegSeg d size mk off st = .ok (st', noff)) :
    noff = off + 2 + (rd16be d off - 2) := by
  obtain ⟨htr, hbad, _⟩ := jpegSeg_gate_facts d size mk off st st' noff hseg
  unfold jpegSeg at hseg
  rw [if_neg htr] at hseg
  try dsimp at hseg
  rw [if_neg hbad] at hseg
  try dsimp at hseg
  by_cases h219 : mk = 219
  · rw [if_pos h219] at hseg
    try dsimp at hseg
    cases hdqt : jpegDQT d (rd16be d off - 2) (off + 2) st with
    | error e =>
        simp [hdqt] at hseg
    | ok stD =>
        simp [hdqt] at hseg
        omega
  · rw [if_neg h219] at hseg
    try dsimp at hseg
    by_cases h192 : mk = 192
    · rw [if_pos h192] at hseg
      try dsimp at hseg
      by_cases hsdl6 : rd16be d off - 2 < 6
      · rw [if_pos hsdl6] at hseg
        cases hseg
      · rw [if_neg hsdl6] at hseg
        try dsimp at hseg
        by_cases hbad22 : byteAt d (off + 2) ≠ 8 ∨ rd16be d (off + 2 + 3) = 0 ∨
            rd16be d (off + 2 + 1) = 0
        · rw [if_pos hbad22] at hseg
          cases hseg
        · rw [if_neg hbad22] at hseg
          try dsimp at hseg
          by_cases hncomp : byteAt d (off + 2 + 5) ≠ 1 ∧ byteAt d (off + 2 + 5) ≠ 3
          · rw [if_pos hncomp] at hseg
            cases hseg
          · rw [if_neg hncomp] at hseg
            try dsimp at hseg
            by_cases hsdl23 : rd16be d off - 2 < 6 + 3 * byteAt d (off + 2 + 5)
            · rw [if_pos hsdl23] at hseg
              cases hseg
            · rw [if_neg hsdl23] at hseg
              try dsimp at hseg
              by_cases hany : (List.range (byteAt d (off + 2 + 5))).any (fun i =>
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
              · rw [if_pos hany] at hseg
                cases hseg
              · rw [if_neg hany] at hseg
                try dsimp at hseg
                cases hseg
                rfl
    · rw [if_neg h192] at hseg
      try dsimp at hseg
      by_cases h196 : mk = 196
      · rw [if_pos h196] at hseg
        try dsimp at hseg
        cases hdht : jpegDHT d (rd16be d off - 2) (off + 2) st with
        | error e =>
            simp [hdht] at hseg
        | ok stD =>
            simp [hdht] at hseg
            omega
      · rw [if_neg h196] at hseg
        try dsimp at hseg
        by_cases h221 : mk = 221
        · rw [if_pos h221] at hseg
          try dsimp at hseg
          by_cases hsdl2 : rd16be d off - 2 ≠ 2
          · rw [if_pos hsdl2] at hseg
            cases hseg
          · rw [if_neg hsdl2] at hseg
            try dsimp at hseg
            cases hseg
            rfl
        · rw [if_neg h221] at hseg
          try dsimp at hseg
          by_cases hSOF : mk ≥ 193 ∧ mk ≤ 207 ∧ mk ≠ 196 ∧ mk ≠ 200 ∧ mk ≠ 204 ∨ mk = 194
          · rw [if_pos hSOF] at hseg
            cases hseg
          · rw [if_neg hSOF] at hseg
            try dsimp at hseg
            cases hseg
            rfl

theorem loop_step (fuel size off : Nat) (d : List UInt8) (st stF : JpegSt)
    (hfuel : 0 < fuel)
    (hloop : jpegHeaderLoop fuel d size off st = .ok stF) :
    ∃ off1 mk : Nat,
      off + 1 < size ∧ jpegSkipFF (size + 1) d size off = off1 ∧ off1 < size ∧
      byteAt d off1 = mk ∧ mk ≠ 255 ∧ mk ≠ 217 ∧
      ((mk = 218 ∧ jpegSOS d size (off1 + 1) st = .ok stF) ∨
       (mk ≠ 218 ∧ ∃ st' noff,
          jpegSeg d size mk (off1 + 1) st = .ok (st', noff) ∧
          jpegHeaderLoop (fuel - 1) d size noff st' = .ok stF)) := by
  cases fuel with
  | zero => omega
  | succ n =>
      unfold jpegHeaderLoop at hloop
      by_cases hlt : off + 1 < size
      · rw [if_pos hlt] at hloop
        let off1 := jpegSkipFF (size + 1) d size off
        by_cases hlt1 : off1 < size
        · rw [if_pos hlt1] at hloop
          let mk := byteAt d off1
          have hskipEq : jpegSkipFF (size + 1) d size off = off1 := rfl
          have hmk255 : mk ≠ 255 := by
            dsimp [mk]
            exact jpegSkipFF_stop_ne_ff d size off (size + 1) off1 (by omega) rfl hlt1
          by_cases hmk217 : mk = 217
          · rw [if_pos hmk217] at hloop
            cases hloop
          · rw [if_neg hmk217] at hloop
            by_cases hmk218 : mk = 218
            · rw [if_pos hmk218] at hloop
              refine ⟨off1, mk, hlt, rfl, hlt1, rfl, hmk255, hmk217, Or.inl ⟨hmk218, ?_⟩⟩
              simpa [mk] using hloop
            · rw [if_neg hmk218] at hloop
              cases hres : jpegSeg d size mk (off1 + 1) st with
              | error e =>
                  rw [hres] at hloop
                  cases hloop
              | ok ss =>
                  rcases ss with ⟨st', noff⟩
                  rw [hres] at hloop
                  refine ⟨off1, mk, hlt, rfl, hlt1, rfl, hmk255, hmk217, Or.inr ⟨hmk218, st', noff, ?_, ?_⟩⟩
                  · exact hres
                  · simpa using hloop
        · rw [if_neg hlt1] at hloop
          cases hloop
      · rw [if_neg hlt] at hloop
        cases hloop

end NANO.C.Proofs.SpecOk

#print axioms NANO.C.Proofs.SpecOk.jpegHeaderLoop_of_ok
#print axioms NANO.C.Proofs.SpecOk.jpegSeg_gate_facts
#print axioms NANO.C.Proofs.SpecOk.jpegSeg_nextOff
#print axioms NANO.C.Proofs.SpecOk.loop_step
