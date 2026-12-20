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
import NANO.C.Proofs.NiJpegHeaderSpecOk
import NANO.C.Proofs.NiJpegDqtStrong
import NANO.C.Proofs.NiJpegHeaderDhtFold
import NANO.C.Proofs.NiJpegHeaderSosInv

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

/-! ### Boolean combinators for `EvE` -/

theorem EvE.land_boolVal {p : Prog} {s : State} {a b : Expr} {x y : Bool}
    (ha : EvE p s a (boolVal x)) (hb : EvE p s b (boolVal y)) :
    EvE p s (.land a b) (boolVal (x && y)) := by
  cases x with
  | false =>
      rw [show (false && y) = false from rfl]
      exact EvE.land_false ha (truthy_boolVal false)
  | true =>
      cases y with
      | false =>
          rw [show (true && false) = false from rfl]
          exact EvE.land_true ha (truthy_boolVal true) hb (truthy_boolVal false)
      | true =>
          rw [show (true && true) = true from rfl]
          exact EvE.land_true ha (truthy_boolVal true) hb (truthy_boolVal true)

theorem EvE.lor_boolVal {p : Prog} {s : State} {a b : Expr} {x y : Bool}
    (ha : EvE p s a (boolVal x)) (hb : EvE p s b (boolVal y)) :
    EvE p s (.lor a b) (boolVal (x || y)) := by
  cases x with
  | true =>
      rw [show (true || y) = true from rfl]
      exact EvE.lor_true ha (truthy_boolVal true)
  | false =>
      cases y with
      | false =>
          rw [show (false || false) = false from rfl]
          exact EvE.lor_false ha (truthy_boolVal false) hb (truthy_boolVal false)
      | true =>
          rw [show (false || true) = true from rfl]
          exact EvE.lor_false ha (truthy_boolVal false) hb (truthy_boolVal true)

/-- The encoding-marker test is false for a marker outside its range. -/
theorem w_enc_false (s : State) (mk : Nat)
    (hl4 : s.locals 4 = some (.int u8 mk)) (hmk32 : mk < 4294967296)
    (hnot : ¬ ((193 ≤ mk ∧ mk ≤ 207 ∧ mk ≠ 196 ∧ mk ≠ 200 ∧ mk ≠ 204) ∨ mk = 194)) :
    EvE Gen.prog s Full.wEncExpr (boolVal false) := by
  have hc : EvE Gen.prog s (.cast u32 (.var 4)) (.int u32 mk) :=
    EvE.cast (EvE.var hl4) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hmk32])
  have hge := EvE.bin hc (EvE.const _)
    (v := boolVal (decide (193 ≤ mk))) (by rw [Full.bin_u32_ge])
  have hle := EvE.bin hc (EvE.const _)
    (v := boolVal (decide (mk ≤ 207))) (by rw [bin_u32_le])
  have hn196 := EvE.bin hc (EvE.const _)
    (v := boolVal (decide (mk ≠ 196))) (by rw [bin_u32_ne])
  have hn200 := EvE.bin hc (EvE.const _)
    (v := boolVal (decide (mk ≠ 200))) (by rw [bin_u32_ne])
  have hn204 := EvE.bin hc (EvE.const _)
    (v := boolVal (decide (mk ≠ 204))) (by rw [bin_u32_ne])
  have h194 := EvE.bin hc (EvE.const _)
    (v := boolVal (decide (mk = 194))) (by rw [bin_u32_eq])
  have hA := EvE.land_boolVal (EvE.land_boolVal (EvE.land_boolVal
    (EvE.land_boolVal hge hle) hn196) hn200) hn204
  have hAll := EvE.lor_boolVal hA h194
  have hbf :
      (((((decide (193 ≤ mk) && decide (mk ≤ 207)) && decide (mk ≠ 196))
        && decide (mk ≠ 200)) && decide (mk ≠ 204)) || decide (mk = 194)) = false := by
    cases hb : (((((decide (193 ≤ mk) && decide (mk ≤ 207)) && decide (mk ≠ 196))
        && decide (mk ≠ 200)) && decide (mk ≠ 204)) || decide (mk = 194)) with
    | false => rfl
    | true =>
        exfalso
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
        rcases hb with hb | hb
        · exact hnot (Or.inl (by
            rcases hb with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
            exact ⟨h1, h2, h3, h4, h5⟩))
        · exact hnot (Or.inr hb)
  rw [hbf] at hAll
  exact hAll

/-- A successful `jpegSeg` for a marker outside the encoding range. -/
theorem jpegSeg_not_enc (d : List UInt8) (size off : Nat) (mk : Nat)
    (st st' : JpegSt) (noff : Nat)
    (hseg : jpegSeg d size mk off st = .ok (st', noff)) :
    ¬ ((mk ≥ 193 ∧ mk ≤ 207 ∧ mk ≠ 196 ∧ mk ≠ 200 ∧ mk ≠ 204) ∨ mk = 194) := by
  intro henc
  obtain ⟨hsz, hseg2, hbound⟩ := SegMarker.jpegSeg_gates d size mk off st st' noff hseg
  unfold jpegSeg at hseg
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure,
    Except.pure] at hseg
  rw [if_neg (by omega), if_neg (by omega)] at hseg
  have h219 : mk ≠ 219 := by
    rintro rfl; rcases henc with h | h <;> omega
  have h192 : mk ≠ 192 := by
    rintro rfl; rcases henc with h | h <;> omega
  have h196 : mk ≠ 196 := by
    rintro rfl; rcases henc with h | h <;> omega
  have h221 : mk ≠ 221 := by
    rintro rfl; rcases henc with h | h <;> omega
  rw [if_neg h219, if_neg h192, if_neg h196, if_neg h221] at hseg
  rw [if_pos henc] at hseg
  exact absurd hseg (by simp)

/-- Skip-marker segment step carrying the info-block invariant. -/
def skip_segment_ok_info (m : Mem) (bd ip size off segLen mk : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (hsl : size ≤ d.length) (hlen : d.length < 18446744073709551616)
    (hinfo : m ip = some blk) (hblklen : blk.length = 3328)
    (hbdne : bd ≠ ip)
    (hltoff : off + 1 < size) (hmark : byteAt d off = mk)
    (hnotTrunc : ¬ off + 3 > size)
    (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hseg2 : 2 ≤ segLen) (hseg16 : segLen < 65536)
    (hoff3 : off + 3 < 18446744073709551616) (hoff4 : off + 4 < 18446744073709551616)
    (hoffseg : off + 3 + segLen < 18446744073709551616)
    (hmk219 : mk ≠ 219) (hmk192 : mk ≠ 192) (hmk196 : mk ≠ 196) (hmk221 : mk ≠ 221)
    (hmk255 : mk ≠ 255) (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218)
    (st : JpegSt)
    (hspecSeg : jpegSeg d size mk (off + 1) st = .ok (st, SuccessFull.nextOffOf off segLen))
    (hinfoInv : StateInv.InfoMatches blk st) :
    WalkSegI bd ip size d ro m off mk segLen st st := by
  have hmkEnc := jpegSeg_not_enc d size (off + 1) mk st st
    (SuccessFull.nextOffOf off segLen) hspecSeg
  have hmk32 : mk < 4294967296 := by
    have := byteAt_lt d off
    omega
  refine ⟨⟨blk, hltoff, hmark, hmk255, hmk217, hmk218, hoff3, hnotTrunc,
    hSegLen, hnotBad, hseg2, hseg16, hoff4, hoffseg, ?_, hspecSeg⟩, ?_⟩
  · intro sP hagreeP hmemP
    have hagreePcopy := hagreeP
    rcases hagreeP with ⟨hl0P, hl1P, hl2P, hl3P, hl4P, hroP⟩
    let sSdl : State := ⟨((sP.locals.upd 6 (.int ⟨16, false⟩ segLen)).upd 3 (.int u64 (off + 3))).upd 7 (.int u64 (segLen - 2)), sP.mem, false⟩
    have hmemSdl : sSdl.mem = m := by simp [sSdl, hmemP]
    have hl4Sdl : sSdl.locals 4 = some (.int u8 mk) := by simp [sSdl, hl4P]
    have hEncF := w_enc_false sSdl mk hl4Sdl hmk32 hmkEnc
    have hEncSkip : ExS Gen.prog sSdl Full.wEncITE .normal sSdl := by
      dsimp [Full.wEncITE]
      exact ExS.ite hEncF (truthy_boolVal false) ExS.skip
    have hdqtF : EvE Gen.prog sSdl NANO.C.Proofs.wDqtExpr (boolVal false) :=
      NANO.C.Proofs.w_marker_ev sSdl mk hl4Sdl 219 hmk32 false (by simp [hmk219])
    have hsofF : EvE Gen.prog sSdl NANO.C.Proofs.wSofExpr (boolVal false) :=
      NANO.C.Proofs.w_marker_ev sSdl mk hl4Sdl 192 hmk32 false (by simp [hmk192])
    have hdhtF : EvE Gen.prog sSdl NANO.C.Proofs.wDhtExpr (boolVal false) :=
      NANO.C.Proofs.w_marker_ev sSdl mk hl4Sdl 196 hmk32 false (by simp [hmk196])
    have hdriF : EvE Gen.prog sSdl NANO.C.Proofs.wDriExpr (boolVal false) :=
      NANO.C.Proofs.w_marker_ev sSdl mk hl4Sdl 221 hmk32 false (by simp [hmk221])
    have hdisp : ExS Gen.prog sSdl Full.dispatchChain .normal sSdl := by
      dsimp [Full.dispatchChain]
      exact ExS.ite hdqtF (truthy_boolVal false)
        (ExS.ite hsofF (truthy_boolVal false)
          (ExS.ite hdhtF (truthy_boolVal false)
            (ExS.ite hdriF (truthy_boolVal false) hEncSkip)))
    obtain ⟨sEnd, htail, hagreeEnd, hmemEnd, _hroEnd⟩ :=
      walkTail_of_dispatch_from m bd ip size off mk segLen d ro hro hm hsl hlen
        hltoff hmark hnotTrunc hSegLen hnotBad hseg2 hseg16 hoff3 hoff4 hoffseg
        hmk32 (by omega) (by omega) (by omega) sP hagreePcopy hmemP
        sSdl
        (by simp [sSdl, hl0P])
        (by simp [sSdl, hl1P])
        (by simp [sSdl, hl2P])
        (by simp [sSdl])
        (by simp [sSdl])
        (by simp [sSdl])
        hdisp
    refine ⟨sEnd, htail, hagreeEnd, ?_, ?_⟩
    · rw [hmemEnd, hmemSdl]
      funext j
      by_cases hj : j = ip
      · subst hj
        simp [Mem.upd, hinfo]
      · simp [Mem.upd, hj]
    · rw [hmemEnd, hmemSdl]
      exact hm
  · exact hinfoInv

/-- DQT segment step carrying the info-block invariant, using the strong DQT
    block theorem (final block supplied with its run equation). -/
noncomputable def dqt_segment_ok_info (m : Mem) (bd ip size off segLen : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (hsl : size ≤ d.length) (hlen : d.length < 18446744073709551616)
    (hinfo : m ip = some blk) (hbdne : bd ≠ ip) (hblklen : blk.length = 3328)
    (hltoff : off + 1 < size) (hmark : byteAt d off = 219)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hseg2 : 2 ≤ segLen) (hseg16 : segLen < 65536)
    (hoff3 : off + 3 < 18446744073709551616) (hoff4 : off + 4 < 18446744073709551616)
    (hoffseg : off + 3 + segLen < 18446744073709551616)
    (st : JpegSt) (st' : JpegSt) (stD : JpegSt) (blkF : List UInt8)
    (hspecSeg : jpegSeg d size 219 (off + 1) st = .ok (st', SuccessFull.nextOffOf off segLen))
    (hstD : jpegDQT d (segLen - 2) (off + 3) st = .ok stD)
    (hres : dqtRunFrom d (segLen - 2) (off + 3) st blk 0 = (.ok stD, blkF))
    (hinfoInv : StateInv.InfoMatches blk st)
    (hhaveLen : 4 ≤ st.haveQuant.length) (hquantLen : 4 ≤ st.quant.length) :
    WalkSegI bd ip size d ro m off 219 segLen st st' := by
  classical
  let sdl := segLen - 2
  have hsdl64 : sdl + 65 < 18446744073709551616 := by dsimp [sdl]; omega
  have hinstDqt : off + 3 + sdl ≤ d.length := by dsimp [sdl]; omega
  let hex := SegMarker.jpegSeg_dqt_ok d size (off + 1) st st' (SuccessFull.nextOffOf off segLen) hspecSeg
  let stD' := Classical.choose hex
  have hDqt' : jpegDQT d (rd16be d (off + 1) - 2) (off + 1 + 2) st = .ok stD' :=
    (Classical.choose_spec hex).1
  have hst'Eq : st' = stD' := (Classical.choose_spec hex).2.1
  rw [hSegLen, show off + 1 + 2 = off + 3 by omega] at hDqt'
  rw [hstD] at hDqt'
  injection hDqt' with hEq
  have hstEq : st' = stD := by rw [hst'Eq, ← hEq]
  rw [hstEq] at hspecSeg ⊢
  have hres' : dqtRunFrom d sdl (off + 3) st blk 0 = (.ok stD, blkF) := hres
  refine ⟨⟨blkF, hltoff, hmark, by omega, by omega, by omega, hoff3, hnotTrunc,
    hSegLen, hnotBad, hseg2, hseg16, hoff4, hoffseg, ?_, hspecSeg⟩, ?_⟩
  · intro sP hagreeP hmemP
    have hagreePcopy := hagreeP
    rcases hagreeP with ⟨hl0P, hl1P, hl2P, hl3P, hl4P, hroP⟩
    have hres'' : dqtRunFrom d sdl (off + 3) st blk 0 =
        (.ok stD, (dqtRunFrom d sdl (off + 3) st blk 0).2) := by rw [hres']
    obtain ⟨sF, hbody0, hmIpF, hroF, hmemOther, _⟩ :=
      NANO.C.Proofs.DqtStrong.ni_jpeg_header_dqt_exs_strong m bd ip (off + 3) sdl d blk st stD
        hm hlen hsdl64 hinstDqt hinfo hblklen hbdne false rfl
        hhaveLen hquantLen hinfoInv.haveIff hinfoInv.quantMatch hres''
    have hbody : ExS Gen.prog
        ⟨frameLocals Gen.ni_jpeg_header_dqt.params
          [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 sdl], m, false⟩
        Gen.ni_jpeg_header_dqt.body (.ret (some (.int i32 0))) sF := by
      have hparams : Gen.ni_jpeg_header_dqt.params = [0, 1, 2, 3] := rfl
      rw [hparams]
      simpa [sdl] using hbody0
    let sSdl : State := ⟨((sP.locals.upd 6 (.int ⟨16, false⟩ segLen)).upd 3 (.int u64 (off + 3))).upd 7 (.int u64 sdl), sP.mem, false⟩
    let sCall : State := ⟨sSdl.locals.upd 8 (.int i32 0), sF.mem, false⟩
    have hargs : EvArgs Gen.prog sSdl [(.var 0), (.var 2), (.var 3), (.var 7)]
        [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 sdl] := by
      refine EvArgs.cons (EvE.var (by simp [sSdl, hl0P]))
        (EvArgs.cons (EvE.var (by simp [sSdl, hl2P]))
          (EvArgs.cons (EvE.var (by simp [sSdl]))
            (EvArgs.cons (EvE.var (by simp [sSdl, sdl])) EvArgs.nil)))
    have hcall0 : ExS Gen.prog sSdl
        (.call (some 8) 49 [(.var 0), (.var 2), (.var 3), (.var 7)]) .normal sCall := by
      have hc := ExS.call_dst (d := 8) (s' := sF) (v := .int i32 0) hargs
        (show Gen.prog 49 = some Gen.ni_jpeg_header_dqt from rfl)
        (show Gen.ni_jpeg_header_dqt.params.length = 4 from rfl)
        (by simpa [sSdl, hmemP] using hbody)
      simpa [sCall, sSdl, hmemP] using hc
    have hrcFalse : EvE Gen.prog sCall
        (.bin .ne (some i32) (.var 8) (.const (.int i32 0))) (boolVal false) := by
      have h := Full.w_rc_ne_ev sCall 0 (by simp [sCall]) (by omega) false (by norm_num)
      simpa using h
    have hcall : ExS Gen.prog sSdl Full.wDqtCall .normal sCall := by
      dsimp [Full.wDqtCall]
      exact ExS.seq hcall0 (ExS.ite hrcFalse (truthy_boolVal false) ExS.skip)
    have hmk32 : (219 : Nat) < 4294967296 := by omega
    have hdqtT : EvE Gen.prog sSdl NANO.C.Proofs.wDqtExpr (boolVal true) := by
      have h := NANO.C.Proofs.w_marker_ev sSdl 219 (by simp [sSdl, hl4P]) 219 hmk32
        (decide (219 = 219)) rfl
      simpa [NANO.C.Proofs.wDqtExpr] using h
    have hdisp : ExS Gen.prog sSdl Full.dispatchChain .normal sCall := by
      dsimp [Full.dispatchChain]
      exact ExS.ite hdqtT (truthy_boolVal true) hcall
    obtain ⟨sEnd, htail, hagreeEnd, hmemEnd, _hroEnd⟩ :=
      walkTail_of_dispatch_from m bd ip size off 219 segLen d ro hro hm hsl hlen
        hltoff hmark hnotTrunc hSegLen hnotBad hseg2 hseg16 hoff3 hoff4 hoffseg
        hmk32 (by omega) (by omega) (by omega) sP hagreePcopy hmemP
        sCall
        (by simp [sCall, sSdl, hl0P])
        (by simp [sCall, sSdl, hl1P])
        (by simp [sCall, sSdl, hl2P])
        (by simp [sCall, sSdl])
        (by simp [sCall, sSdl, sdl])
        (by simp [sCall])
        hdisp
    refine ⟨sEnd, htail, hagreeEnd, ?_, ?_⟩
    · rw [hmemEnd]
      change sF.mem = m.upd ip blkF
      have h1 : sF.mem ip = some blkF := by
        rw [hres'] at hmIpF
        exact hmIpF
      have h2 : ∀ j, j ≠ ip → sF.mem j = m j := hmemOther
      funext j
      by_cases hj : j = ip
      · subst hj
        simp [Mem.upd, h1]
      · simp [Mem.upd, hj, h2 j hj]
    · rw [hmemEnd]
      rw [hmemOther bd hbdne]
      exact hm
  · exact NANO.C.Proofs.DqtStrong.dqt_preserves_info d sdl (off + 3) st stD blk blkF hinfoInv
      hhaveLen hquantLen hinfoInv.comp3 hinfoInv.haveIff hinfoInv.quantMatch hres'

/-- DHT segment step carrying the info-block invariant. -/
noncomputable def dht_segment_ok_info (m : Mem) (bd ip size off segLen : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (hsl : size ≤ d.length) (hlen : d.length < 18446744073709551616)
    (hinfo : m ip = some blk) (hbdne : bd ≠ ip) (hblklen : blk.length = 3328)
    (hltoff : off + 1 < size) (hmark : byteAt d off = 196)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hseg2 : 2 ≤ segLen) (hseg16 : segLen < 65536)
    (hoff3 : off + 3 < 18446744073709551616) (hoff4 : off + 4 < 18446744073709551616)
    (hoffseg : off + 3 + segLen < 18446744073709551616)
    (segs : List DhtSegInfo) (hsegs : dhtSegsGood d (off + 3) (segLen - 2) 0 segs)
    (st : JpegSt) (st' : JpegSt)
    (hspecSeg : jpegSeg d size 196 (off + 1) st = .ok (st', SuccessFull.nextOffOf off segLen))
    (hinfoInv : StateInv.InfoMatches blk st) :
    WalkSegI bd ip size d ro m off 196 segLen st st' := by
  classical
  let sdl := segLen - 2
  let hex := SegMarker.jpegSeg_dht_ok d size (off + 1) st st'
    (SuccessFull.nextOffOf off segLen) hspecSeg
  let stD := Classical.choose hex
  have hDqt' : jpegDHT d (rd16be d (off + 1) - 2) (off + 1 + 2) st = .ok stD :=
    (Classical.choose_spec hex).1
  have hst'Eq : st' = stD := (Classical.choose_spec hex).2.1
  rw [hSegLen, show off + 1 + 2 = off + 3 by omega] at hDqt'
  let hex2 := dhtSpecApply_preserves_info d (off + 3) sdl segs hsegs st blk hinfoInv
  let stF := Classical.choose hex2
  have hDHT : jpegDHT d sdl (off + 3) st = .ok stF := (Classical.choose_spec hex2).1
  have hinfoF : StateInv.InfoMatches
      (dhtSpecApply blk (d.drop (off + 3)) (dhtSegsApply [] segs)) stF :=
    (Classical.choose_spec hex2).2
  have hstF : stF = stD := by
    rw [hDqt'] at hDHT
    injection hDHT with h
    exact h.symm
  have hstEq : st' = stF := by rw [hst'Eq, ← hstF]
  rw [hstEq] at hspecSeg ⊢
  refine ⟨dht_segment_ok m bd ip size off segLen d blk ro hro hm hsl hlen hinfo hbdne
    hblklen hltoff hmark hnotTrunc hSegLen hnotBad hseg2 hseg16 hoff3 hoff4 hoffseg
    segs hsegs st _ hspecSeg, ?_⟩
  exact hinfoF

/-- The SOF record written by `jpegSeg` is definitionally the record built by
    `sof_preserves` (the offsets and component lists are let-bound aliases). -/
theorem sof_record_eq (blk d : List UInt8) (st : JpegSt) (off : Nat) :
    (let ncomp := byteAt d (off + 1 + 7)
     let id : Nat → Nat := fun j => byteAt d (off + 1 + 2 + 6 + j * 3)
     let raw : Nat → Nat := fun j => byteAt d (off + 1 + 2 + 7 + j * 3)
     let q : Nat → Nat := fun j => byteAt d (off + 1 + 2 + 8 + j * 3)
     let mh : Nat := (List.range ncomp).map (fun i => raw i / 16) |>.foldl max 1
     let mv : Nat := (List.range ncomp).map (fun i => raw i % 16) |>.foldl max 1
     ({ st with width := rd16be d (off + 1 + 5), height := rd16be d (off + 1 + 3), channels := if st.channels = 0 then byteAt d (off + 1 + 7) else st.channels, precision := byteAt d (off + 1 + 2), maxH := List.foldl max 1 (List.map (fun i => byteAt d (off + 1 + 2 + 7 + i * 3) / 16) (List.range (byteAt d (off + 1 + 7)))), maxV := List.foldl max 1 (List.map (fun i => byteAt d (off + 1 + 2 + 7 + i * 3) % 16) (List.range (byteAt d (off + 1 + 7)))), sofIds := List.map (fun i => byteAt d (off + 1 + 2 + 6 + i * 3)) (List.range (byteAt d (off + 1 + 7))), sofH := List.map (fun i => byteAt d (off + 1 + 2 + 7 + i * 3) / 16) (List.range (byteAt d (off + 1 + 7))), sofV := List.map (fun i => byteAt d (off + 1 + 2 + 7 + i * 3) % 16) (List.range (byteAt d (off + 1 + 7))), sofQ := List.map (fun i => byteAt d (off + 1 + 2 + 8 + i * 3)) (List.range (byteAt d (off + 1 + 7))) } : JpegSt)) =
    (let ncomp := byteAt d (off + 1 + 7)
     let id : Nat → Nat := fun j => byteAt d (off + 1 + 2 + 6 + j * 3)
     let raw : Nat → Nat := fun j => byteAt d (off + 1 + 2 + 7 + j * 3)
     let q : Nat → Nat := fun j => byteAt d (off + 1 + 2 + 8 + j * 3)
     let mh : Nat := sfMaxAcc 1 (fun j => raw j / 16) ncomp
     let mv : Nat := sfMaxAcc 1 (fun j => raw j % 16) ncomp
     ({ st with width := rd16be d (off + 1 + 5), height := rd16be d (off + 1 + 3), channels := if st.channels = 0 then ncomp else st.channels, precision := byteAt d (off + 1 + 2), maxH := mh, maxV := mv, sofIds := List.map id (List.range ncomp), sofH := List.map (fun j => raw j / 16) (List.range ncomp), sofV := List.map (fun j => raw j % 16) (List.range ncomp), sofQ := List.map q (List.range ncomp) } : JpegSt)) := by
  simp [sfMaxAcc, List.foldl_map]

/-- SOF0 segment step carrying the info-block invariant.  The data-level facts
    are parameters; they are consequences of the successful `jpegSeg`. -/
def sof_segment_ok_info (m : Mem) (bd ip size off segLen : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (hsl : size ≤ d.length) (hlen : d.length < 18446744073709551616)
    (hinfo : m ip = some blk) (hbdne : bd ≠ ip) (hblklen : blk.length = 3328)
    (hltoff : off + 1 < size) (hmark : byteAt d off = 192)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hseg2 : 2 ≤ segLen) (hseg16 : segLen < 65536)
    (hoff3 : off + 3 < 18446744073709551616) (hoff4 : off + 4 < 18446744073709551616)
    (hoffseg : off + 3 + segLen < 18446744073709551616)
    (st : JpegSt) (st' : JpegSt)
    (hchan : (blk.drop 18).take 1 = [st.channels.toUInt8]) (hchan8 : st.channels < 256)
    (hID : (d.drop (off + 3)).take 1 = [(byteAt d (off + 1 + 2)).toUInt8])
    (hprec8 : byteAt d (off + 1 + 2) < 256)
    (hhgt : rd16be d (off + 3 + 1) = rd16be d (off + 1 + 3))
    (hhgt32 : rd16be d (off + 1 + 3) < 4294967296)
    (hwid : rd16be d (off + 3 + 3) = rd16be d (off + 1 + 5))
    (hwid32 : rd16be d (off + 1 + 5) < 4294967296)
    (hnc : (d.drop (off + 3 + 5)).take 1 = [(byteAt d (off + 1 + 7)).toUInt8])
    (hncomp8 : byteAt d (off + 1 + 7) < 256)
    (hoff6 : off + 3 + 6 ≤ d.length)
    (hprecEq : byteAt d (off + 1 + 2) = 8)
    (hwidNe : rd16be d (off + 1 + 5) ≠ 0) (hhgtNe : rd16be d (off + 1 + 3) ≠ 0)
    (hncompVal : byteAt d (off + 1 + 7) = 1 ∨ byteAt d (off + 1 + 7) = 3)
    (hsdl23 : 6 + 3 * byteAt d (off + 1 + 7) ≤ segLen - 2)
    (hcompLen : off + 3 + 6 + 3 * byteAt d (off + 1 + 7) ≤ d.length)
    (hId : ∀ j, j < byteAt d (off + 1 + 7) →
      (d.drop (off + 3 + 6 + j * 3)).take 1 = [(byteAt d (off + 1 + 2 + 6 + j * 3)).toUInt8])
    (hRaw : ∀ j, j < byteAt d (off + 1 + 7) →
      (d.drop (off + 3 + 7 + j * 3)).take 1 = [(byteAt d (off + 1 + 2 + 7 + j * 3)).toUInt8])
    (hQ : ∀ j, j < byteAt d (off + 1 + 7) →
      (d.drop (off + 3 + 8 + j * 3)).take 1 = [(byteAt d (off + 1 + 2 + 8 + j * 3)).toUInt8])
    (hgood : ∀ j, j < byteAt d (off + 1 + 7) →
      sfGood (fun j => byteAt d (off + 1 + 2 + 7 + j * 3))
        (fun j => byteAt d (off + 1 + 2 + 8 + j * 3)) j)
    (hspecSeg : jpegSeg d size 192 (off + 1) st = .ok (st', SuccessFull.nextOffOf off segLen))
    (hinfoInv: StateInv.InfoMatches blk st) :
    WalkSegI bd ip size d ro m off 192 segLen st st' := by
  let ncomp := byteAt d (off + 1 + 7)
  let id : Nat → Nat := fun j => byteAt d (off + 1 + 2 + 6 + j * 3)
  let raw : Nat → Nat := fun j => byteAt d (off + 1 + 2 + 7 + j * 3)
  let q : Nat → Nat := fun j => byteAt d (off + 1 + 2 + 8 + j * 3)
  let mh : Nat := sfMaxAcc 1 (fun i => raw i / 16) ncomp
  let mv : Nat := sfMaxAcc 1 (fun i => raw i % 16) ncomp
  have hst' := (SegMarker.jpegSeg_sof_ok d size (off + 1) st st'
    (SuccessFull.nextOffOf off segLen) hspecSeg).1
  have hrec := sof_record_eq blk d st off
  have hst'' : st' = _ := hst'.trans hrec
  rw [hst''] at hspecSeg ⊢
  refine ⟨sof_segment_ok m bd ip size off segLen d blk ro hro hm hsl hlen hinfo hbdne hblklen
    hltoff hmark hnotTrunc hSegLen hnotBad hseg2 hseg16 hoff3 hoff4 hoffseg
    (byteAt d (off + 1 + 2)) (rd16be d (off + 1 + 5)) (rd16be d (off + 1 + 3)) ncomp
    st.channels id raw q (by omega) hID hprec8 hhgt (rd16be_lt d _) hwid (rd16be_lt d _)
    hnc hncomp8 hoff6 hprecEq hwidNe hhgtNe hncompVal hsdl23 hcompLen
    (fun j _ => byteAt_lt d _) (fun j _ => byteAt_lt d _) (fun j _ => byteAt_lt d _)
    hId hRaw hQ hgood hchan hchan8 st _ hspecSeg, ?_⟩
  conv_lhs =>
    arg 1
    rw [sof_segment_ok]
  exact StateInv.sof_preserves blk st (byteAt d (off + 1 + 2)) (rd16be d (off + 1 + 3))
    (rd16be d (off + 1 + 5)) ncomp st.channels id raw q mh mv hinfoInv
    hprec8 hncomp8 (by omega) (fun j _ => byteAt_lt d _) (fun j _ => byteAt_lt d _)
    (fun j _ => byteAt_lt d _) (fun j hj => (hgood j hj).1) hchan8 hchan hwid32 hhgt32

/-- Terminal SOS step carrying the info-block invariant.  The callee body, its
    final block/memory facts and the spec-state field equalities are
    parameters (they come from `sos_success_full_exs` and `jpegSOS`). -/
def sos_segment_ok_info (m : Mem) (bd ip size off segLen fuel nscan : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (hsl : size ≤ d.length) (hdlen : d.length < 18446744073709551616)
    (hltoff : off + 1 < size) (hmark : byteAt d off = 218)
    (hoff3 : off + 3 < 18446744073709551616)
    (st stF : JpegSt)
    (hspecSos : jpegSOS d size (off + 1) st = .ok stF)
    (hspecLoop : jpegHeaderLoop fuel d size off st = .ok stF)
    (hinfoInv : StateInv.InfoMatches blk st)
    (sofIdx sel : Nat → Nat)
    (blkF : List UInt8) (sF : State)
    (hblkF : blkF = sosFinalBlock blk (SuccessFull.nextOffOf off segLen) nscan sofIdx sel)
    (hbody : ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .int u64 size, .ptr ip 0, .int u64 (off + 1)], m, false⟩
      Gen.ni_jpeg_header_sos.body (.ret (some (.int i32 0))) sF)
    (hmemIp : sF.mem ip = some blkF) (hroF : sF.ro = false)
    (hmemOther : ∀ j, j ≠ ip → sF.mem j = m j)
    (hmemBd : sF.mem bd = some d)
    (hnscan3 : nscan ≤ 3) (hnscan8 : nscan < 256)
    (hwidth : stF.width = st.width) (hheight : stF.height = st.height)
    (hrestart : stF.restart = st.restart) (hhaveRestart : stF.haveRestart = st.haveRestart)
    (hchannels : stF.channels = nscan) (hids : stF.sofIds = st.sofIds)
    (hqs : stF.sofQ = st.sofQ) (hquant : stF.haveQuant = st.haveQuant)
    (hquantVals : stF.quant = st.quant)
    (hhuff : stF.haveHuff = st.haveHuff) :
    WalkSosI bd ip size d ro m fuel off 218 st stF := by
  have hmk255 : (218 : Nat) ≠ 255 := by omega
  have hmk217 : (218 : Nat) ≠ 217 := by omega
  have hmk32 : (218 : Nat) < 4294967296 := by omega
  have hfuel : 0 < fuel := by
    cases fuel with
    | zero =>
        rw [show jpegHeaderLoop 0 d size off st = .error 32 from rfl] at hspecLoop
        exact absurd hspecLoop (by simp)
    | succ n => omega
  have hinfoF : StateInv.InfoMatches blkF stF := by
    rw [hblkF]
    exact sos_preserves_info blk (SuccessFull.nextOffOf off segLen) nscan
      sofIdx sel st stF hinfoInv hnscan3 hnscan8 hwidth hheight hrestart hhaveRestart
      hchannels hids hqs hquant hquantVals hhuff
  refine ⟨⟨blkF, hltoff, hmark, hmk255, hmk217, rfl, hoff3, hfuel, ?_, hspecSos, hspecLoop⟩, hinfoF⟩
  · intro sP hagreeP hmemP
    have hagreePcopy := hagreeP
    rcases hagreeP with ⟨hl0, hl1, hl2, hl3, hl4, hroP⟩
    have hl4' : sP.locals 4 = some (.int u8 218) := by simpa [hmark] using hl4
    have hEoi := Full.eoi_skip sP 218 hl4' hmk32 hmk217
    have hcast : EvE Gen.prog sP (.cast u32 (.var 4)) (.int u32 218) :=
      EvE.cast (EvE.var hl4') (by simp [evalCast, IntTy.modulus, show 218 < 4294967296 by omega])
    have hsosEv : EvE Gen.prog sP NANO.C.Proofs.wSosExpr (boolVal true) := by
      unfold NANO.C.Proofs.wSosExpr
      refine EvE.bin hcast (EvE.const _) ?_
      rw [bin_u32_eq]
      rfl
    have hargs : EvArgs Gen.prog sP [(.var 0), (.var 1), (.var 2), (.var 3)]
        [.ptr bd 0, .int u64 size, .ptr ip 0, .int u64 (off + 1)] :=
      EvArgs.cons (EvE.var hl0) (EvArgs.cons (EvE.var hl1)
        (EvArgs.cons (EvE.var hl2) (EvArgs.cons (EvE.var hl3) EvArgs.nil)))
    have hbody' : ExS Gen.prog
        ⟨frameLocals Gen.ni_jpeg_header_sos.params
          [.ptr bd 0, .int u64 size, .ptr ip 0, .int u64 (off + 1)], sP.mem, sP.ro⟩
        Gen.ni_jpeg_header_sos.body (.ret (some (.int i32 0))) sF := by
      have hparams : Gen.ni_jpeg_header_sos.params = [0, 1, 2, 3] := rfl
      simpa [hparams, hmemP, hroP] using hbody
    have hcall0 := ExS.call_dst (f := 52) (d := 5) (s := sP) (s' := sF)
      (v := .int i32 0) hargs (show Gen.prog 52 = some Gen.ni_jpeg_header_sos from rfl)
      (show Gen.ni_jpeg_header_sos.params.length = 4 from rfl) hbody'
    let sEnd : State := { sP with mem := sF.mem, locals := sP.locals.upd 5 (.int i32 0) }
    have hret5 : sEnd.locals 5 = some (.int i32 0) := by simp [sEnd, Locals.upd]
    have hret : ExS Gen.prog sEnd (.ret (some (.var 5)))
        (.ret (some (.int i32 0))) sEnd := ExS.ret (EvE.var hret5)
    have hcallSos : ExS Gen.prog sP NANO.C.Proofs.wSosCall
        (.ret (some (.int i32 0))) sEnd := ExS.seq hcall0 hret
    have hSosITE : ExS Gen.prog sP Full.wSosITE
        (.ret (some (.int i32 0))) sEnd :=
      ExS.ite hsosEv (truthy_boolVal true) hcallSos
    have htail : ExS Gen.prog sP Full.walkTailStmt
        (.ret (some (.int i32 0))) sEnd := by
      rw [Full.walkTailStmt_eq]
      exact ExS.seq hEoi (ExS.seq_ret hSosITE)
    refine ⟨sEnd, htail, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [sEnd, Locals.upd] using hl0
      · simpa [sEnd, Locals.upd] using hl1
      · simpa [sEnd, Locals.upd] using hl2
      · simpa [sEnd, Locals.upd] using hl3
      · simpa [sEnd, Locals.upd] using hroP
    · show sF.mem = m.upd ip blkF
      funext j
      by_cases hj : j = ip
      · subst hj
        simp [Mem.upd, hmemIp]
      · simp [Mem.upd, hj, hmemOther j hj]
    · show sF.mem bd = some d
      exact hmemBd

/-- A one-byte slice in range is the `toUInt8` of `byteAt`. -/
theorem slice1_of_byteAt (blk : List UInt8) (k : Nat) (hk : k < blk.length) :
    (blk.drop k).take 1 = [(byteAt blk k).toUInt8] := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, List.getElem?_drop]
  by_cases hj : j < 1
  · have hj0 : j = 0 := by omega
    subst hj0
    simp [byteAt, List.getD_eq_getElem?_getD, hk]
  · simp [hj]

/-- The invariant feeds the SOS helper's info-block interface (the two
    have-flag slices additionally need the converse zero facts). -/
theorem sosInfoHyp_of_infoMatches (m : Mem) (ip : Nat) (blk : List UInt8) (st : JpegSt)
    (hm : m ip = some blk) (h : StateInv.InfoMatches blk st)
    (hw : st.width ≠ 0) (hh : st.height ≠ 0)
    (hr : (blk.drop 16).take 2 = encodeLE 2 st.restart)
    (hn : st.sofIds.length ≠ 0)
    (hq : ∀ t, t < 4 → st.haveQuant.getD t false = false → byteAt blk (35 + t) = 0)
    (hhf : ∀ t, t < 8 → st.haveHuff.getD t false = false → byteAt blk (295 + t) = 0) :
    SosInfoHyp m ip blk st := by
  refine ⟨hm, h.hlen, h.widthSlice hw, h.width32, h.heightSlice hh, h.height32,
    hr, h.restart16, h.channelsSlice, h.channels8, h.ncompSlice hn, h.ncomp8,
    h.sofIdSlice, h.sofId8, h.sofQSlice, h.sofQ8, ?_, ?_, h.haveRestartSlice⟩
  · intro t ht
    by_cases hf : st.haveQuant.getD t false
    · have hs := h.haveQuantSlice t ht hf
      rw [if_pos hf]
      simpa using hs
    · have hf' : st.haveQuant.getD t false = false := by simpa using hf
      have hb := hq t ht hf'
      rw [if_neg hf]
      rw [slice1_of_byteAt blk (35 + t) (by rw [h.hlen]; omega), hb]
  · intro t ht
    by_cases hf : st.haveHuff.getD t false
    · have hs := h.haveHuffSlice t ht hf
      rw [if_pos hf]
      simpa using hs
    · have hf' : st.haveHuff.getD t false = false := by simpa using hf
      have hb := hhf t ht hf'
      rw [if_neg hf]
      rw [slice1_of_byteAt blk (295 + t) (by rw [h.hlen]; omega), hb]

/-- A successful loop reaching an SOS marker: positive fuel, in-range offset
    and the SOS spec verdict. -/
theorem loop_step_sos (d : List UInt8) (size off : Nat) (st stF : JpegSt) :
    ∀ (fuel : Nat), jpegHeaderLoop fuel d size off st = .ok stF →
      byteAt d off = 218 →
      0 < fuel ∧ off + 1 < size ∧ jpegSOS d size (off + 1) st = .ok stF
  | 0, hloop, _ => absurd hloop (by simp [jpegHeaderLoop])
  | n + 1, hloop, hmark => by
      have hstep := NANO.C.Proofs.SpecOk.loop_step (n + 1) size off d st stF (by omega) hloop
      obtain ⟨off1, mk, hlt, hskip, hlt1, hmk, hmk255, _, hbranch⟩ := hstep
      have hoff1 : off1 = off := by
        rw [← hskip]
        exact jpegSkipFF_of_not d size off (size + 1)
          (by rw [hmark]; norm_num)
      subst hoff1
      rw [hmark] at hmk
      subst hmk
      refine ⟨by omega, hlt, ?_⟩
      rcases hbranch with ⟨_, hsos⟩ | ⟨hne, _⟩
      · exact hsos
      · exact absurd rfl hne

end NANO.C.Proofs.Trace
