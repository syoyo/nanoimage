/-
  Loop-offset walk trace that carries the `0xFF` fill-byte skip explicitly,
  with the info-block invariant threaded through every step.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegHeaderTrace
import NANO.C.Proofs.NiJpegHeaderWalk3
import NANO.C.Proofs.NiJpegLoopMark

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs.Trace
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.Full NANO.C.Proofs.Success
  NANO.C.Proofs.SuccessFull NANO.C.Proofs.StateInv

/-- A segment step at a loop offset `off`, whose marker lives at `off1` after
    skipping `0xFF` fill bytes. -/
structure WalkSegL (bd ip size : Nat) (d : List UInt8) (ro : Bool) (m : Mem)
    (off mk segLen : Nat) (st st' : JpegSt) : Type where
  off1 : Nat
  hskip : jpegSkipFF (size + 1) d size off = off1
  hoff : off + 1 < size
  w : WalkSegI bd ip size d ro m off1 mk segLen st st'

/-- Terminal SOS step at a loop offset. -/
structure WalkSosL (bd ip size : Nat) (d : List UInt8) (ro : Bool) (m : Mem)
    (fuel off mk : Nat) (st stF : JpegSt) : Type where
  off1 : Nat
  hskip : jpegSkipFF (size + 1) d size off = off1
  hoff : off + 1 < size
  w : WalkSosI bd ip size d ro m fuel off1 mk st stF

/-- The skip-aware info-carrying walk trace, indexed by loop offsets. -/
inductive WalkTraceLoopI (bd ip size : Nat) (d : List UInt8) (ro : Bool) :
    Mem → Nat → Nat → JpegSt → JpegSt → Prop where
  | seg : ∀ (m : Mem) (fuel off mk segLen : Nat) (st st' stF : JpegSt)
      (hs : WalkSegL bd ip size d ro m off mk segLen st st'),
      0 < fuel →
      jpegHeaderLoop fuel d size off st =
        jpegHeaderLoop (fuel - 1) d size (SuccessFull.nextOffOf hs.off1 segLen) st' →
      WalkTraceLoopI bd ip size d ro (m.upd ip hs.w.w.blkF) (fuel - 1)
        (SuccessFull.nextOffOf hs.off1 segLen) st' stF →
      WalkTraceLoopI bd ip size d ro m fuel off st stF
  | sos : ∀ (m : Mem) (fuel off mk : Nat) (st stF : JpegSt)
      (hs : WalkSosL bd ip size d ro m fuel off mk st stF),
      WalkTraceLoopI bd ip size d ro m fuel off st stF

/-- Generalised prologue: run the fill-byte loop from `off` to `off1`, then
    load the marker and advance to `off1 + 1`. -/
theorem prologue_parts_from_skip
    (m : Mem) (bd ip size off off1 : Nat) (d : List UInt8) (ro : Bool)
    (sStart : State) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (hoff : off + 1 < size)
    (hskip : jpegSkipFF (size + 1) d size off = off1)
    (hoff1 : off1 < size)
    (mk : Nat) (hmark : byteAt d off1 = mk) (hmk255 : mk ≠ 255)
    (hoff3 : off1 + 3 < 18446744073709551616)
    (hs0 : StateAgree bd ip size off sStart) (hmStart : sStart.mem = m)
    (hl2Start : sStart.locals 2 = some (.ptr ip 0)) :
    ∃ sFF sM sP : State,
      ExS Gen.prog sStart Gen.ni_jpeg_header_walk_loop0 .normal sFF ∧
      ExS Gen.prog sFF NANO.C.Proofs.wGe .normal sFF ∧
      ExS Gen.prog sFF NANO.C.Proofs.wSetMarker .normal sM ∧
      ExS Gen.prog sM NANO.C.Proofs.wInc1 .normal sP ∧
      StateAgreeP bd ip size off1 mk sP ∧
      sP.mem = m ∧
      EvE Gen.prog sStart NANO.C.Proofs.wGuardExpr (boolVal true) := by
  classical
  rcases hs0 with ⟨hl0, hl1, hl2S, hl3, hroS⟩
  have hguard : EvE Gen.prog sStart NANO.C.Proofs.wGuardExpr (boolVal true) :=
    NANO.C.Proofs.w_guard_ev sStart size off hl3 hl1 (by omega) true
      (decide_eq_true hoff)
  obtain ⟨sFF, hFF, hmFFeq, hroFF, hFFl⟩ :=
    NANO.C.Proofs.walk_ff_loop_exs m bd ip size d off (size + 1) ro hro hm hsl hlen
      (by omega) sStart.locals hl0 hl1 hl3
  have hsStartEq : sStart = ⟨sStart.locals, m, false⟩ := by
    rcases sStart with ⟨lc, mm, rr⟩
    simp only at hmStart hroS
    subst mm
    subst rr
    rfl
  have hFF' : ExS Gen.prog sStart Gen.ni_jpeg_header_walk_loop0 .normal sFF := by
    have hFF0 := hFF
    rw [hro] at hFF0
    rw [hsStartEq]
    exact hFF0
  have hFFl' : sFF.locals = sStart.locals.upd 3 (.int u64 off1) := by
    simpa [hskip, hro] using hFFl
  have hmFF : sFF.mem bd = some d := by rw [hmFFeq]; exact hm
  have hl0FF : sFF.locals 0 = some (.ptr bd 0) := by
    rw [hFFl']; simpa using hl0
  have hl1FF : sFF.locals 1 = some (.int u64 size) := by
    rw [hFFl']; simpa using hl1
  have hl3FF : sFF.locals 3 = some (.int u64 off1) := by
    rw [hFFl']; simp
  have hgeE : EvE Gen.prog sFF NANO.C.Proofs.wGeExpr (boolVal false) :=
    NANO.C.Proofs.w_ge_ev sFF size off1 hl3FF hl1FF false
      (decide_eq_false (by omega : ¬ size ≤ off1))
  have hGe : ExS Gen.prog sFF NANO.C.Proofs.wGe .normal sFF :=
    ExS.ite hgeE (truthy_boolVal false) ExS.skip
  have hp : EvE Gen.prog sFF (.index (.var 0) (.var 3) 1) (.ptr bd off1) := by
    refine EvE.index (EvE.var hl0FF) (EvE.var hl3FF) ?_
    simpa [ptrAddN] using
      (ptrAddN_ok (m := sFF.mem) (b := bd) (o := 0) (k := off1) hmFF (by omega))
  have hb : EvE Gen.prog sFF
      (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)) (.int ⟨8, false⟩ mk) := by
    have h := EvE.load hp (load_u8_at sFF.mem bd off1 d hmFF (by omega))
    simpa [hmark] using h
  let sM : State := ⟨sFF.locals.upd 4 (.int ⟨8, false⟩ mk), m, false⟩
  have hSet4 : ExS Gen.prog sFF NANO.C.Proofs.wSetMarker .normal sM := by
    dsimp [sM, NANO.C.Proofs.wSetMarker]
    simpa [sM, NANO.C.Proofs.wSetMarker, hmFFeq, hroFF] using (ExS.set hb)
  have hl3M : sM.locals 3 = some (.int u64 off1) := by
    simp [sM, hFFl']
  have hinc1E : EvE Gen.prog sM NANO.C.Proofs.wInc1Expr (.int u64 (off1 + 1)) :=
    NANO.C.Proofs.w_inc1_ev sM off1 hl3M hoff3
  let sP : State := ⟨sM.locals.upd 3 (.int u64 (off1 + 1)), m, false⟩
  have hInc1 : ExS Gen.prog sM NANO.C.Proofs.wInc1 .normal sP := by
    dsimp [NANO.C.Proofs.wInc1, NANO.C.Proofs.wInc1Expr] at hinc1E ⊢
    simpa [sP, sM] using (ExS.set hinc1E)
  have hlocalsP : sP.locals =
      (sFF.locals.upd 4 (.int ⟨8, false⟩ mk)).upd 3 (.int u64 (off1 + 1)) := by
    simp [sP, sM]
  have hmemP : sP.mem = m := by simp [sP, sM]
  have hroP : sP.ro = false := by simp [sP, sM]
  have hagreeP : StateAgreeP bd ip size off1 mk sP := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hroP⟩
    · rw [hlocalsP]; simp [hFFl', hl0]
    · rw [hlocalsP]; simp [hFFl', hl1]
    · rw [hlocalsP]; simp [hFFl', hl2S]
    · rw [hlocalsP]; simp [hFFl']
    · rw [hlocalsP]; simp [hFFl']
  exact ⟨sFF, sM, sP, hFF', hGe, hSet4, hInc1, hagreeP, hmemP, hguard⟩

/-- Lift a skip-aware loop trace to an `ExS` run of `loop1`, threading the
    final info-block invariant. -/
theorem walk_success_exs_from_loop (m : Mem) (bd ip size off : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (st stF : JpegSt) (fuel : Nat)
    (H : WalkTraceLoopI bd ip size d ro m fuel off st stF) :
    ∀ (sStart : State), StateAgree bd ip size off sStart → sStart.mem = m →
      sStart.locals 2 = some (.ptr ip 0) →
    ∃ s' blkF,
      ExS Gen.prog sStart Gen.ni_jpeg_header_walk_loop1 (.ret (some (.int i32 0))) s' ∧
      s'.mem = m.upd ip blkF ∧ s'.ro = false ∧
      jpegHeaderLoop fuel d size off st = .ok stF ∧
      InfoMatches blkF stF := by
  induction H with
  | seg m fuel off mk segLen st st' stF hs hf hloopEq ih ihRes =>
      intro sStart hsStart hmStart hl2Start
      obtain ⟨sFF, sM, sP, hFF, hGe, hSet4, hInc1, hagreeP, hmemP, hguard⟩ :=
        prologue_parts_from_skip m bd ip size off hs.off1 d ro sStart hro hm hsl hlen
          hsize2 hs.hoff hs.hskip (Nat.lt_of_succ_lt hs.w.w.hlt) mk hs.w.w.hmark hs.w.w.hmk255 hs.w.w.hoff3
          hsStart hmStart hl2Start
      obtain ⟨sEnd, htail, hagreeEnd, hmemEnd, hmemDEnd⟩ :=
        hs.w.w.run sP hagreeP hmemP
      have htail' : ExS Gen.prog sP Full.walkTailStmt .normal sEnd := by
        simpa [Full.walkTailStmt, Gen.ni_jpeg_header_walk_loop1] using htail
      have hbody : ExS Gen.prog sStart Full.walkBranchStmt .normal sEnd :=
        ExS.seq hFF (ExS.seq hGe (ExS.seq hSet4 (ExS.seq hInc1 htail')))
      have hfull : ExS Gen.prog sStart NANO.C.Proofs.walkOuterBody .normal sEnd := by
        dsimp [NANO.C.Proofs.walkOuterBody]
        exact ExS.ite hguard (truthy_boolVal true) hbody
      obtain ⟨sF, blkFF, hloopF, hmemF, hroF, hspecF, hinfoF⟩ :=
        ihRes (by rw [← hmemEnd]; exact hmemDEnd) sEnd hagreeEnd hmemEnd
          hagreeEnd.2.2.1
      have hmemF' : sF.mem = m.upd ip blkFF := by
        rw [hmemF]
        ext j
        by_cases hj : j = ip
        · subst j; simp [Mem.upd]
        · simp [Mem.upd, hj]
      have hloop : ExS Gen.prog sStart Gen.ni_jpeg_header_walk_loop1
          (.ret (some (.int i32 0))) sF := by
        dsimp [Gen.ni_jpeg_header_walk_loop1]
        exact ExS.loop_next
          (by simpa [NANO.C.Proofs.walkOuterBody, Gen.ni_jpeg_header_walk_loop1] using hfull)
          (Or.inl rfl) ExS.skip
          (by simpa [Gen.ni_jpeg_header_walk_loop1] using hloopF)
      refine ⟨sF, blkFF, hloop, hmemF', hroF, ?_, hinfoF⟩
      · rw [hloopEq]
        exact hspecF
  | sos m fuel off mk st stF hs =>
      intro sStart hsStart hmStart hl2Start
      obtain ⟨sFF, sM, sP, hFF, hGe, hSet4, hInc1, hagreeP, hmemP, hguard⟩ :=
        prologue_parts_from_skip m bd ip size off hs.off1 d ro sStart hro hm hsl hlen
          hsize2 hs.hoff hs.hskip (Nat.lt_of_succ_lt hs.w.w.hlt) mk hs.w.w.hmark hs.w.w.hmk255 hs.w.w.hoff3
          hsStart hmStart hl2Start
      obtain ⟨sEnd, htail, hagreeEnd, hmemEnd, hmemDEnd⟩ :=
        hs.w.w.run sP hagreeP hmemP
      have htail' : ExS Gen.prog sP Full.walkTailStmt (.ret (some (.int i32 0))) sEnd := by
        simpa [Full.walkTailStmt, Gen.ni_jpeg_header_walk_loop1] using htail
      have hbody : ExS Gen.prog sStart Full.walkBranchStmt (.ret (some (.int i32 0))) sEnd :=
        ExS.seq hFF (ExS.seq hGe (ExS.seq hSet4 (ExS.seq hInc1 htail')))
      have hfull : ExS Gen.prog sStart NANO.C.Proofs.walkOuterBody
          (.ret (some (.int i32 0))) sEnd := by
        dsimp [NANO.C.Proofs.walkOuterBody]
        exact ExS.ite hguard (truthy_boolVal true) hbody
      have hloop : ExS Gen.prog sStart Gen.ni_jpeg_header_walk_loop1
          (.ret (some (.int i32 0))) sEnd := by
        dsimp [Gen.ni_jpeg_header_walk_loop1]
        exact ExS.loop_ret (by
          simpa [NANO.C.Proofs.walkOuterBody, Gen.ni_jpeg_header_walk_loop1] using hfull)
      have hLoopOk : jpegHeaderLoop fuel d size off st = .ok stF :=
        NANO.C.Proofs.LoopMark.jpegHeaderLoop_unskip_ok d size off hs.off1 fuel st stF
          hs.hskip hs.hoff hs.w.w.hloop
      exact ⟨sEnd, hs.w.w.blkF, hloop, hmemEnd, hagreeEnd.2.2.2.2, hLoopOk,
        hs.w.hinfoF⟩

end NANO.C.Proofs.Trace
