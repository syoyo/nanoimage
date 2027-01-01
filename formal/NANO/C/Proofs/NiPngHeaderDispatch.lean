/-
  Split out of `NiPngHeaderStep.lean` to keep per-module elaboration memory
  within budget.  Do not change proof content here without re-checking the split.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiPngHeaderInv
import NANO.C.Proofs.NiPngHeaderChunk
import NANO.C.Proofs.NiPngHeaderGates
import NANO.C.Proofs.NiPngCrc
import NANO.C.Proofs.NiPngHeaderArms

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000


namespace NANO.C.Proofs
open NANO NANO.C



/-! ### Fuel induction over the PNG chunk loop -/

/-- The C loop condition is `off + 12 <= size`. -/
private theorem pngGuard_true {off size : Nat} (h : off + 12 ≤ size) :
    truthy (boolVal (decide (off + 12 ≤ size))) = .ok true := by
  rw [truthy_boolVal]; simp [h]

/-- One body iteration: guard true, body normal (advance is inside pngBody), recurse. -/
theorem pngLoop_next {s s1 s3 : State} {off size : Nat} {r : Outcome}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hcond : off + 12 ≤ size) (hoff12 : off + 12 < 18446744073709551616)
    (hbody : ExS Gen.prog s pngBody .normal s1)
    (hrec : ExS Gen.prog s1 Gen.ni_png_header_loop0 r s3) :
    ExS Gen.prog s Gen.ni_png_header_loop0 r s3 := by
  have hcondEv := png_loop_guard_evE l3 l1 hoff12
  have hite : ExS Gen.prog s (.ite (.bin .le (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12))))
      (.var 1)) pngBody .brk) .normal s1 :=
    ExS.ite hcondEv (pngGuard_true hcond) hbody
  exact ExS.loop_next hite (Or.inl rfl) ExS.skip hrec

/-- Body returns error: loop returns error. -/
theorem pngLoop_ret {s s1 : State} {off size e : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hcond : off + 12 ≤ size) (hoff12 : off + 12 < 18446744073709551616)
    (hbody : ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ e))) s1) :
    ExS Gen.prog s Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s1 := by
  have hcondEv := png_loop_guard_evE l3 l1 hoff12
  have hite : ExS Gen.prog s (.ite (.bin .le (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12))))
      (.var 1)) pngBody .brk) (.ret (some (.int ⟨32, true⟩ e))) s1 :=
    ExS.ite hcondEv (pngGuard_true hcond) hbody
  exact ExS.loop_ret hite

/-- Body breaks (IEND): loop exits normally. -/
theorem pngLoop_brk {s s1 : State} {off size : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hcond : off + 12 ≤ size) (hoff12 : off + 12 < 18446744073709551616)
    (hbody : ExS Gen.prog s pngBody .brk s1) :
    ExS Gen.prog s Gen.ni_png_header_loop0 .normal s1 := by
  have hcondEv := png_loop_guard_evE l3 l1 hoff12
  have hite : ExS Gen.prog s (.ite (.bin .le (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12))))
      (.var 1)) pngBody .brk) .brk s1 :=
    ExS.ite hcondEv (pngGuard_true hcond) hbody
  exact ExS.loop_brk hite

/-- PngRanges is preserved by IHDR success. -/
private theorem pngRanges_ihdr {st : PngSt} {d : List UInt8} {off : Nat}
    (hr : PngRanges st) (hw : rd32be d (off + 8) < 4294967296) (hh : rd32be d (off + 12) < 4294967296)
    (hbd : byteAt d (off + 16) < 4294967296) (hct : byteAt d (off + 17) < 4294967296)
    (hil : byteAt d (off + 20) < 4294967296) :
    PngRanges (pngIhdrSt d off st) := by
  refine ⟨hw, hh, hbd, hct, hil, hr.palOff64, hr.palEntries32, hr.trnsOff64, hr.trnsCount32, hr.idatSize64⟩

private theorem pngRanges_plte {st : PngSt} {clen off : Nat}
    (hr : PngRanges st) (hoff : off + 8 < 18446744073709551616) (he : clen / 3 < 4294967296) :
    PngRanges (pngPlteSt clen off st) := by
  refine ⟨hr.width32, hr.height32, hr.bitDepth32, hr.colorType32, hr.interlace32, hoff, he, hr.trnsOff64, hr.trnsCount32, hr.idatSize64⟩

private theorem pngRanges_cgbi {st : PngSt} (hr : PngRanges st) : PngRanges (pngCgbiSt st) := by
  refine ⟨hr.width32, hr.height32, hr.bitDepth32, hr.colorType32, hr.interlace32, hr.palOff64, hr.palEntries32, hr.trnsOff64, hr.trnsCount32, hr.idatSize64⟩

private theorem pngRanges_trns {st : PngSt} {clen off : Nat}
    (hr : PngRanges st) (hoff : off + 8 < 18446744073709551616) (hc : clen < 4294967296) :
    PngRanges (pngTrnsSt clen off st) := by
  refine ⟨hr.width32, hr.height32, hr.bitDepth32, hr.colorType32, hr.interlace32, hr.palOff64, hr.palEntries32, hoff, hc, hr.idatSize64⟩

private theorem pngRanges_idat {st : PngSt} {clen : Nat}
    (hr : PngRanges st) (h : st.idatSize + clen < 18446744073709551616) :
    PngRanges (pngIdatSt clen st) := by
  refine ⟨hr.width32, hr.height32, hr.bitDepth32, hr.colorType32, hr.interlace32, hr.palOff64, hr.palEntries32, hr.trnsOff64, hr.trnsCount32, h⟩

private theorem pngRanges_iend {st : PngSt} (hr : PngRanges st) : PngRanges (pngIendSt st) := by
  refine ⟨hr.width32, hr.height32, hr.bitDepth32, hr.colorType32, hr.interlace32, hr.palOff64, hr.palEntries32, hr.trnsOff64, hr.trnsCount32, hr.idatSize64⟩

/-- Unknown-chunk dispatch: if no known kind matches, pngBDispatch is `.skip`. -/
private theorem pngBDispatch_unknown_exS {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 8 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hneIHDR : (d.drop (off + 4)).take 4 ≠ cIHDR)
    (hnePLTE : (d.drop (off + 4)).take 4 ≠ cPLTE)
    (hneCgBI : (d.drop (off + 4)).take 4 ≠ cCgBI)
    (hneTRNS : (d.drop (off + 4)).take 4 ≠ ctRNS)
    (hneIDAT : (d.drop (off + 4)).take 4 ≠ cIDAT)
    (hneIEND : (d.drop (off + 4)).take 4 ≠ cIEND) :
    ExS Gen.prog s pngBDispatch .normal s := by
  rw [pngBDispatch_eq]
  have hkI := kindtest_false_of_ne hm ho hlen l0 l3 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
    (by intro h; apply hneIHDR; simpa [cIHDR] using h)
  refine ExS.ite hkI (truthy_boolVal false) ?_
  rw [pngDPlte_eq]
  have hkP := kindtest_false_of_ne hm ho hlen l0 l3 80 76 84 69 (by decide) (by decide) (by decide) (by decide)
    (by intro h; apply hnePLTE; simpa [cPLTE] using h)
  refine ExS.ite hkP (truthy_boolVal false) ?_
  rw [pngDCgbi_eq]
  have hkC := kindtest_false_of_ne hm ho hlen l0 l3 67 103 66 73 (by decide) (by decide) (by decide) (by decide)
    (by intro h; apply hneCgBI; simpa [cCgBI] using h)
  refine ExS.ite hkC (truthy_boolVal false) ?_
  rw [pngDTrns_eq]
  have hkT := kindtest_false_of_ne hm ho hlen l0 l3 116 82 78 83 (by decide) (by decide) (by decide) (by decide)
    (by intro h; apply hneTRNS; simpa [ctRNS] using h)
  refine ExS.ite hkT (truthy_boolVal false) ?_
  rw [pngDIdat_eq]
  have hkD := kindtest_false_of_ne hm ho hlen l0 l3 73 68 65 84 (by decide) (by decide) (by decide) (by decide)
    (by intro h; apply hneIDAT; simpa [cIDAT] using h)
  refine ExS.ite hkD (truthy_boolVal false) ?_
  rw [pngDIend_eq]
  have hkE := kindtest_false_of_ne hm ho hlen l0 l3 73 69 78 68 (by decide) (by decide) (by decide) (by decide)
    (by intro h; apply hneIEND; simpa [cIEND] using h)
  exact ExS.ite hkE (truthy_boolVal false) ExS.skip


/-- Induction hypothesis used by the standalone chunk-arm lemmas. -/
def PngLoopIH (n bd size : Nat) (d : List UInt8) : Prop :=
  ∀ (off' : Nat) (st' : PngSt) (s' : State),
    s'.mem bd = some d → off' ≤ size →
    s'.locals 0 = some (.ptr bd 0) → s'.locals 1 = some (.int ⟨64, false⟩ size) →
    PngLocalsMatch off' st' s' → PngRanges st' → st'.idatSize ≤ off' → s'.ro = false →
    (∀ st'', pngHeaderLoop n d size off' st' = .ok st'' →
      ∃ off'' s'', ExS Gen.prog s' Gen.ni_png_header_loop0 .normal s'' ∧
        PngLocalsMatch off'' st'' s'' ∧ s''.mem = s'.mem ∧ s''.ro = false ∧
        PngRanges st'') ∧
    (∀ e, pngHeaderLoop n d size off' st' = .error e → e ≠ 99 →
      ∃ s'', ExS Gen.prog s' Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s'' ∧
        s''.mem = s'.mem ∧ s''.ro = false)

/-- `PngLocalsMatch` rebuilt after an unknown-chunk advance. -/
private theorem pngUnknownMatch
    (off total : Nat) (d : List UInt8) (st : PngSt) (s s2h s7 : State)
    (match_ : PngLocalsMatch off st s)
    (hfr2 : ∀ k, k ≠ 28 → k ≠ 29 → s2h.locals k = s.locals k)
    (hs7 : s7 = { s2h with locals := s2h.locals.upd 3 (.int ⟨64, false⟩ (off + (8 + rd32be d off + 4))) })
    (htotal_def : total = 8 + rd32be d off + 4) :
    PngLocalsMatch (off + total) st s7 := by
  have hmatch7' : PngLocalsMatch (off + (8 + rd32be d off + 4)) st s7 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hs7]
    · simp [hs7, Locals.upd_ne]; rw [hfr2 4 (by omega) (by omega)]; exact match_.sawIhdr
    · simp [hs7, Locals.upd_ne]; rw [hfr2 5 (by omega) (by omega)]; exact match_.sawPlte
    · simp [hs7, Locals.upd_ne]; rw [hfr2 6 (by omega) (by omega)]; exact match_.sawTrns
    · simp [hs7, Locals.upd_ne]; rw [hfr2 7 (by omega) (by omega)]; exact match_.sawIdat
    · simp [hs7, Locals.upd_ne]; rw [hfr2 8 (by omega) (by omega)]; exact match_.sawIend
    · simp [hs7, Locals.upd_ne]; rw [hfr2 9 (by omega) (by omega)]; exact match_.isCgbi
    · simp [hs7, Locals.upd_ne]; rw [hfr2 10 (by omega) (by omega)]; exact match_.width
    · simp [hs7, Locals.upd_ne]; rw [hfr2 11 (by omega) (by omega)]; exact match_.height
    · simp [hs7, Locals.upd_ne]; rw [hfr2 12 (by omega) (by omega)]; exact match_.bitDepth
    · simp [hs7, Locals.upd_ne]; rw [hfr2 13 (by omega) (by omega)]; exact match_.colorType
    · simp [hs7, Locals.upd_ne]; rw [hfr2 14 (by omega) (by omega)]; exact match_.interlace
    · simp [hs7, Locals.upd_ne]; rw [hfr2 15 (by omega) (by omega)]; exact match_.palOff
    · simp [hs7, Locals.upd_ne]; rw [hfr2 16 (by omega) (by omega)]; exact match_.palEntries
    · simp [hs7, Locals.upd_ne]; rw [hfr2 17 (by omega) (by omega)]; exact match_.trnsOff
    · simp [hs7, Locals.upd_ne]; rw [hfr2 18 (by omega) (by omega)]; exact match_.trnsCount
    · simp [hs7, Locals.upd_ne]; rw [hfr2 19 (by omega) (by omega)]; exact match_.idatSize
  rw [htotal_def]; exact hmatch7'

/-- Unknown-chunk arm, factored out of `ni_png_header_loop_dispatch`. -/
private theorem pngLoop_unknown_exS
    (n bd size off total : Nat) (d : List UInt8) (st : PngSt) (s : State) (k : List UInt8)
    (ih : PngLoopIH n bd size d)
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616) (hsz : size ≤ d.length)
    (h4 : off + 4 ≤ d.length) (h8 : off + 8 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0)) (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hranges : PngRanges st) (hidatOff : st.idatSize ≤ off) (hro : s.ro = false)
    (hcond : off + 12 ≤ size) (hoff12 : off + 12 < 18446744073709551616)
    (hk_def : k = (d.drop (off + 4)).take 4)
    (htotal_def : total = 8 + rd32be d off + 4)
    (htrunc : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcBound : off + 4 + (rd32be d off + 4) ≤ d.length)
    (hcrcBad : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (htotal_le : off + total ≤ size) (hoff_next : off + total < 18446744073709551616)
    (hkIHDR : k ≠ cIHDR) (hkPLTE : k ≠ cPLTE) (hkCgBI : k ≠ cCgBI)
    (hkTRNS : k ≠ ctRNS) (hkIDAT : k ≠ cIDAT) (hkIEND : k ≠ cIEND) :
    (∀ st', pngHeaderLoop (n + 1) d size off st = .ok st' →
      ∃ off' s', ExS Gen.prog s Gen.ni_png_header_loop0 .normal s' ∧
        PngLocalsMatch off' st' s' ∧ s'.mem = s.mem ∧ s'.ro = false ∧
        PngRanges st') ∧
    (∀ e, pngHeaderLoop (n + 1) d size off st = .error e → e ≠ 99 →
      ∃ s', ExS Gen.prog s Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s' ∧
        s'.mem = s.mem ∧ s'.ro = false) := by
  rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_neg hcrcBad]
  have hkIHDR' : (d.drop (off + 4)).take 4 ≠ cIHDR := by rwa [← hk_def]
  have hkPLTE' : (d.drop (off + 4)).take 4 ≠ cPLTE := by rwa [← hk_def]
  have hkCgBI' : (d.drop (off + 4)).take 4 ≠ cCgBI := by rwa [← hk_def]
  have hkTRNS' : (d.drop (off + 4)).take 4 ≠ ctRNS := by rwa [← hk_def]
  have hkIDAT' : (d.drop (off + 4)).take 4 ≠ cIDAT := by rwa [← hk_def]
  have hkIEND' : (d.drop (off + 4)).take 4 ≠ cIEND := by rwa [← hk_def]
  obtain ⟨s1h, s2h, h28, h29, htruncE, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrcBound l0 l1 match_.loff htrunc hcrcBad
  have hmem2h : s2h.mem bd = some d := by rw [hmem2']; exact hm
  have hdispU : ExS Gen.prog s2h pngBDispatch .normal s2h :=
    pngBDispatch_unknown_exS hmem2h h8 hlen
      (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff)
      hkIHDR' hkPLTE' hkCgBI' hkTRNS' hkIDAT' hkIEND'
  have l3_2h : s2h.locals 3 = some (.int ⟨64, false⟩ off) := by
    rw [hfr2 3 (by omega) (by omega)]; exact match_.loff
  have l29_2h : s2h.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) := l29_2
  let s7 : State := { s2h with locals := s2h.locals.upd 3 (.int ⟨64, false⟩ (off + (8 + rd32be d off + 4))) }
  have hadv : ExS Gen.prog s2h pngBAdv .normal s7 := by
    unfold pngBAdv
    have h := png_off_advance l3_2h l29_2h (by omega : off + (8 + rd32be d off + 4) < 18446744073709551616)
    simpa [s7] using h
  have hb : ExS Gen.prog s pngBody .normal s7 := by
    have hb' : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        .normal s7 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htruncE (ExS.seq hcrcE (ExS.seq hdispU hadv))))
    simpa [pngBody_eq] using hb'
  have hmatch7 : PngLocalsMatch (off + total) st s7 :=
    pngUnknownMatch off total d st s s2h s7 match_ hfr2 rfl htotal_def
  have hmem7 : s7.mem bd = some d := by simp [s7, hmem2', hm]
  have hl0_7 : s7.locals 0 = some (.ptr bd 0) := by simp [s7, Locals.upd_ne, hfr2, l0]
  have hl1_7 : s7.locals 1 = some (.int ⟨64, false⟩ size) := by simp [s7, Locals.upd_ne, hfr2, l1]
  have hidat7 : st.idatSize ≤ off + total := by omega
  have hro7 : s7.ro = false := by simp [s7, hro2', hro]
  have hrec : PngLoopIH n bd size d →
      (∀ st'', pngHeaderLoop n d size (off + total) st = .ok st'' →
        ∃ off'' s'', ExS Gen.prog s7 Gen.ni_png_header_loop0 .normal s'' ∧
          PngLocalsMatch off'' st'' s'' ∧ s''.mem = s7.mem ∧ s''.ro = false ∧
          PngRanges st'') ∧
      (∀ e, pngHeaderLoop n d size (off + total) st = .error e → e ≠ 99 →
        ∃ s'', ExS Gen.prog s7 Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s'' ∧
          s''.mem = s7.mem ∧ s''.ro = false) := by
    intro ih'
    exact ih' (off + total) st s7 hmem7 htotal_le hl0_7 hl1_7 hmatch7 hranges hidat7 hro7
  constructor
  · intro st' hok
    have hstepU : pngStep d ⟨(d.drop (off + 4)).take 4, off + 8, rd32be d off⟩ st = .ok st := by
      unfold pngStep
      simp only [hkIHDR', hkPLTE', hkCgBI', hkTRNS', hkIDAT', hkIEND', if_false, pure, Except.pure]
    have hkne' : (d.drop (off + 4)).take 4 ≠ cIEND := by rwa [← hk_def]
    have hkneIEND : ¬ (List.take 4 (List.drop (off + 4) d) = [73, 69, 78, 68]) := by
      intro heq; exact hkne' (by simpa [cIEND] using heq)
    simp only [hstepU, hkneIEND, ite_false] at hok
    have hok' : pngHeaderLoop n d size (off + total) st = .ok st' := by
      simpa [htotal_def] using hok
    obtain ⟨off', s', hloop, hmatch', hm', hr', hrg'⟩ := (hrec ih).1 st' hok'
    exact ⟨off', s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, hmatch', by rw [hm']; simp [s7, hmem2'], by rw [hr'], hrg'⟩
  · intro e herr hne
    have hstepU : pngStep d ⟨(d.drop (off + 4)).take 4, off + 8, rd32be d off⟩ st = .ok st := by
      unfold pngStep
      simp only [hkIHDR', hkPLTE', hkCgBI', hkTRNS', hkIDAT', hkIEND', if_false, pure, Except.pure]
    have hkne' : (d.drop (off + 4)).take 4 ≠ cIEND := by rwa [← hk_def]
    have hkneIEND : ¬ (List.take 4 (List.drop (off + 4) d) = [73, 69, 78, 68]) := by
      intro heq; exact hkne' (by simpa [cIEND] using heq)
    simp only [hstepU, hkneIEND, ite_false] at herr
    have herr' : pngHeaderLoop n d size (off + total) st = .error e := by
      simpa [htotal_def] using herr
    obtain ⟨s', hloop, hm', hr'⟩ := (hrec ih).2 e herr' hne
    exact ⟨s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, by rw [hm']; simp [s7, hmem2'], by rw [hr']⟩

/-! ### Per-kind dispatch branches

  Each lemma carries one branch of the old monolithic dispatch.

  The local `set`s and the kind facts reproduce the exact local context
  of the monolith, so the branch proofs are unchanged.
-/

/-- The pair of loop-induction conclusions for one body iteration. -/
private def PngLoopResult (n bd size off : Nat) (d : List UInt8) (st : PngSt) (s : State) : Prop :=
  (∀ st', pngHeaderLoop (n + 1) d size off st = .ok st' →
    ∃ off' s', ExS Gen.prog s Gen.ni_png_header_loop0 .normal s' ∧
      PngLocalsMatch off' st' s' ∧ s'.mem = s.mem ∧ s'.ro = false ∧
      PngRanges st') ∧
  (∀ e, pngHeaderLoop (n + 1) d size off st = .error e → e ≠ 99 →
    ∃ s', ExS Gen.prog s Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s' ∧
      s'.mem = s.mem ∧ s'.ro = false)

/-- Shared hypotheses of one PNG loop-iteration step. -/
structure PngLoopCtx (n bd size off : Nat) (d : List UInt8) (st : PngSt) (s : State) : Prop where
  ih : PngLoopIH n bd size d
  hm : s.mem bd = some d
  hlen : d.length < 18446744073709551616
  hsz : size ≤ d.length
  hszb : size + 4294967308 < 18446744073709551616
  hoff_le : off ≤ size
  l0 : s.locals 0 = some (.ptr bd 0)
  l1 : s.locals 1 = some (.int ⟨64, false⟩ size)
  match_ : PngLocalsMatch off st s
  hranges : PngRanges st
  hidatOff : st.idatSize ≤ off
  hro : s.ro = false
  hcond : off + 12 ≤ size
  hoff12 : off + 12 < 18446744073709551616
  h4 : off + 4 ≤ d.length
  h8 : off + 8 ≤ d.length
  htotal_bound : off + (8 + rd32be d off + 4) < 18446744073709551616
  htrunc : ¬ size < off + (8 + rd32be d off + 4)
  htotal_le_size : off + (8 + rd32be d off + 4) ≤ size
  hcrcBound : off + 4 + (rd32be d off + 4) ≤ d.length
  hcrcBad : ¬ (pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true

set_option maxRecDepth 100000000 in
private theorem pngLoop_dispatch_ihdr
    {n bd size off : Nat} {d : List UInt8} {st : PngSt} {s : State}
    (ctx : PngLoopCtx n bd size off d st s)
    (hkIHDRlit : (d.drop (off + 4)).take 4 = cIHDR)
    : PngLoopResult n bd size off d st s := by
  have ih := ctx.ih
  have hm := ctx.hm
  have hlen := ctx.hlen
  have hsz := ctx.hsz
  have hszb := ctx.hszb
  have hoff_le := ctx.hoff_le
  have l0 := ctx.l0
  have l1 := ctx.l1
  have match_ := ctx.match_
  have hranges := ctx.hranges
  have hidatOff := ctx.hidatOff
  have hro := ctx.hro
  have hcond := ctx.hcond
  have hoff12 := ctx.hoff12
  have h4 := ctx.h4
  have h8 := ctx.h8
  have htotal_bound := ctx.htotal_bound
  have htrunc := ctx.htrunc
  have htotal_le_size := ctx.htotal_le_size
  have hcrcBound := ctx.hcrcBound
  have hcrcBad := ctx.hcrcBad
  unfold PngLoopResult
  rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_neg hcrcBad]
  set k := (d.drop (off + 4)).take 4 with hk_def
  set clen := rd32be d off with hclen_def
  set total := 8 + clen + 4 with htotal_def
  have hclen32 : clen < 4294967296 := by rw [hclen_def]; exact rd32be_lt d off
  have htotal_le : off + total ≤ size := by rw [htotal_def, hclen_def]; exact htotal_le_size
  have hoff_next : off + total < 18446744073709551616 := by rw [htotal_def, hclen_def]; exact htotal_bound
  have hkIHDR : k = cIHDR := by rw [hk_def]; exact hkIHDRlit
  simp only [hkIHDR, hclen_def]
  rw [pngStep_ihdr]
  by_cases hg4 : st.sawIhdr = true ∨ clen ≠ 13
  · rw [if_pos hg4]; constructor
    · intro st' hok; simp at hok
    · intro e herr hne; simp at herr; subst herr
      have hbad4 : (if st.sawIhdr then 1 else 0) ≠ 0 ∨ rd32be d off ≠ 13 := by
        rcases hg4 with h1 | h2
        · left; simp [h1]
        · right; simpa [hclen_def] using h2
      obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_ihdr_ret4 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkIHDR hbad4 htrunc hcrcBad (by omega)
      exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
  · rw [if_neg hg4]; push_neg at hg4
    have hsawF : st.sawIhdr = false := by cases h : st.sawIhdr <;> simp_all
    have hclen13 : clen = 13 := by omega
    by_cases hg5 : rd32be d (off + 8) = 0 ∨ rd32be d (off + 12) = 0 ∨ rd32be d (off + 8) > 2147483647 ∨ rd32be d (off + 12) > 2147483647
    · rw [if_pos hg5]; constructor
      · intro st' hok; simp at hok
      · intro e herr hne; simp at herr; subst herr
        obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_ihdr_ret5 (st:=st) hm hlen hsz h4 hcrcBound (by omega) l0 l1 match_ hro hkIHDR hsawF hclen13 hg5 htrunc hcrcBad (by omega)
        exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
    · rw [if_neg hg5]
      by_cases hg6 : byteAt d (off + 18) ≠ 0 ∨ byteAt d (off + 19) ≠ 0
      · rw [if_pos hg6]; constructor
        · intro st' hok; simp at hok
        · intro e herr hne; simp at herr; subst herr
          obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_ihdr_ret6 (st:=st) hm hlen hsz h4 hcrcBound (by omega) l0 l1 match_ hro hkIHDR hsawF hclen13 hg5 hg6 htrunc hcrcBad (by omega)
          exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
      · rw [if_neg hg6]; push_neg at hg6
        by_cases hg7 : byteAt d (off + 20) ≠ 0 ∧ byteAt d (off + 20) ≠ 1
        · rw [if_pos hg7]; constructor
          · intro st' hok; simp at hok
          · intro e herr hne; simp at herr; subst herr
            obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_ihdr_ret7 (st:=st) hm hlen hsz h4 hcrcBound (by omega) l0 l1 match_ hro hkIHDR hsawF hclen13 hg5 ⟨hg6.1, hg6.2⟩ hg7 htrunc hcrcBad (by omega)
            exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
        · rw [if_neg hg7]
          have hinter : ¬ (byteAt d (off + 20) ≠ 0 ∧ byteAt d (off + 20) ≠ 1) := hg7
          obtain ⟨s1, hb, hmatch1, hm1, hr1, hl0_1, hl1_1⟩ :=
            pngBody_ihdr_exS (st:=st) hm hlen hsz h4 hcrcBound (by omega) l0 l1 match_ hro
              hkIHDR hsawF hclen13 hg5 ⟨hg6.1, hg6.2⟩ hinter htrunc hcrcBad hoff_next
          have hranges1 : PngRanges (pngIhdrSt d off st) :=
            pngRanges_ihdr hranges (by have := rd32be_lt d (off+8); omega) (by have := rd32be_lt d (off+12); omega)
              (by have := byteAt_lt d (off+16); omega) (by have := byteAt_lt d (off+17); omega)
              (by have := byteAt_lt d (off+20); omega)
          have hrec := ih (off + total) (pngIhdrSt d off st) s1
            (by rw [hm1]; exact hm) htotal_le (by rw [hl0_1]; exact l0) (by rw [hl1_1]; exact l1) hmatch1 hranges1 (by simp only [pngIhdrSt, pngPlteSt, pngCgbiSt, pngTrnsSt, pngIdatSt]; omega) hr1
          constructor
          · intro st' hok
            simp only [cIHDR] at hok
            have : (([73, 72, 68, 82] : List UInt8) == [73, 69, 78, 68]) = false := by decide
            simp only [this, ite_false, htotal_def, hclen_def] at hok
            obtain ⟨off', s', hloop, hmatch', hm', hr', hrg'⟩ := hrec.1 st' hok
            exact ⟨off', s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, hmatch', by rw [hm']; exact hm1, hr', hrg'⟩
          · intro e herr hne
            simp only [cIHDR] at herr
            have : (([73, 72, 68, 82] : List UInt8) == [73, 69, 78, 68]) = false := by decide
            simp only [this, ite_false, htotal_def, hclen_def] at herr
            obtain ⟨s', hloop, hm', hr'⟩ := hrec.2 e herr hne
            exact ⟨s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, by rw [hm']; exact hm1, hr'⟩

set_option maxRecDepth 100000000 in
private theorem pngLoop_dispatch_plte_hg8
    {n bd size off : Nat} {d : List UInt8} {st : PngSt} {s : State}
    (ctx : PngLoopCtx n bd size off d st s)
    (hkPLTElit : (d.drop (off + 4)).take 4 = cPLTE)
    (hnIHDR : ¬ ((d.drop (off + 4)).take 4 = cIHDR))
    (hg8 : st.sawIhdr = false ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ (rd32be d off) = 0 ∨ (rd32be d off) % 3 ≠ 0)
    : PngLoopResult n bd size off d st s := by
  have ih := ctx.ih
  have hm := ctx.hm
  have hlen := ctx.hlen
  have hsz := ctx.hsz
  have hszb := ctx.hszb
  have hoff_le := ctx.hoff_le
  have l0 := ctx.l0
  have l1 := ctx.l1
  have match_ := ctx.match_
  have hranges := ctx.hranges
  have hidatOff := ctx.hidatOff
  have hro := ctx.hro
  have hcond := ctx.hcond
  have hoff12 := ctx.hoff12
  have h4 := ctx.h4
  have h8 := ctx.h8
  have htotal_bound := ctx.htotal_bound
  have htrunc := ctx.htrunc
  have htotal_le_size := ctx.htotal_le_size
  have hcrcBound := ctx.hcrcBound
  have hcrcBad := ctx.hcrcBad
  unfold PngLoopResult
  rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_neg hcrcBad]
  have hclen32 : rd32be d off < 4294967296 := rd32be_lt d off
  have htotal_le : off + (8 + rd32be d off + 4) ≤ size := htotal_le_size
  have hoff_next : off + (8 + rd32be d off + 4) < 18446744073709551616 := htotal_bound
  have hkPLTE : (d.drop (off + 4)).take 4 = cPLTE := hkPLTElit
  have hkIHDR : ¬ (d.drop (off + 4)).take 4 = cIHDR := hnIHDR
  simp only [hkPLTE]
  rw [pngStep_plte]
  rw [if_pos hg8]; constructor
  · intro st' hok; simp at hok
  · intro e herr hne; simp at herr; subst herr
    obtain ⟨s1h, s2h, h28, h29, htruncE, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
      pngHead_exS (st := st) hm hlen hsz h4 hcrcBound l0 l1 match_.loff htrunc hcrcBad
    have hmem2h : s2h.mem bd = some d := by rw [hmem2']; exact hm
    have ho8b : off + 8 ≤ d.length := by omega
    have l4_2 : s2h.locals 4 = some (.int ⟨32, true⟩ (if st.sawIhdr then 1 else 0)) := by
      rw [hfr2 4 (by omega) (by omega)]; exact match_.sawIhdr
    have l5_2 : s2h.locals 5 = some (.int ⟨32, true⟩ (if st.sawPlte then 1 else 0)) := by
      rw [hfr2 5 (by omega) (by omega)]; exact match_.sawPlte
    have l7_2 : s2h.locals 7 = some (.int ⟨32, true⟩ (if st.sawIdat then 1 else 0)) := by
      rw [hfr2 7 (by omega) (by omega)]; exact match_.sawIdat
    have hsihdr' : (if st.sawIhdr then 1 else 0) = 0 ∨ (if st.sawIhdr then 1 else 0) = 1 := by by_cases h : st.sawIhdr <;> simp [h]
    have hsplte' : (if st.sawPlte then 1 else 0) = 0 ∨ (if st.sawPlte then 1 else 0) = 1 := by by_cases h : st.sawPlte <;> simp [h]
    have hsidat' : (if st.sawIdat then 1 else 0) = 0 ∨ (if st.sawIdat then 1 else 0) = 1 := by by_cases h : st.sawIdat <;> simp [h]
    have hbad8 : (if st.sawIhdr then 1 else 0) = 0 ∨ (if st.sawPlte then 1 else 0) ≠ 0 ∨ (if st.sawIdat then 1 else 0) ≠ 0 ∨ rd32be d off = 0 ∨ rd32be d off % 3 ≠ 0 := by
      rcases hg8 with h | h | h | h | h
      · left; simp [h]
      · right; left; simp [h]
      · right; right; left; simp [h]
      · right; right; right; left; simpa [] using h
      · right; right; right; right; simpa [] using h
    have harm8 := png_plte_arm_ret8 (off:=off) (ct:=st.colorType)
        (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) l28_2 l4_2 l5_2 l7_2
        (by have := rd32be_lt d off; omega) hsihdr' hsplte' hsidat' hbad8
    have hdisp8 : ExS Gen.prog s2h pngBDispatch (.ret (some (.int ⟨32, true⟩ 8))) s2h := by
      rw [pngBDispatch_eq]
      have hkI := kindtest_false_of_ne hmem2h ho8b hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
        (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
        (by rw [hkPLTE]; decide)
      have hkP := kindtest_true_of_eq hmem2h ho8b hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
        (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide)
        (by rw [hkPLTE]; rfl)
      refine ExS.ite hkI (truthy_boolVal false) ?_
      rw [pngDPlte_eq]
      exact ExS.ite hkP (truthy_boolVal true) harm8
    have hb : ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 8))) s2h := by
      have hb' : ExS Gen.prog s
          (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
          (.ret (some (.int ⟨32, true⟩ 8))) s2h :=
        ExS.seq h28 (ExS.seq h29 (ExS.seq htruncE (ExS.seq hcrcE (ExS.seq_ret hdisp8))))
      simpa [pngBody_eq] using hb'
    exact ⟨s2h, pngLoop_ret match_.loff l1 hcond hoff12 hb, by rw [hmem2'], by rw [hro2']; exact hro⟩

private theorem pngLoop_dispatch_plte_hg9
    {n bd size off : Nat} {d : List UInt8} {st : PngSt} {s : State}
    (ctx : PngLoopCtx n bd size off d st s)
    (hkPLTElit : (d.drop (off + 4)).take 4 = cPLTE)
    (hnIHDR : ¬ ((d.drop (off + 4)).take 4 = cIHDR))
    (hg8 : ¬ (st.sawIhdr = false ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ (rd32be d off) = 0 ∨ (rd32be d off) % 3 ≠ 0))
    (hg9 : st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6)
    : PngLoopResult n bd size off d st s := by
  have ih := ctx.ih
  have hm := ctx.hm
  have hlen := ctx.hlen
  have hsz := ctx.hsz
  have hszb := ctx.hszb
  have hoff_le := ctx.hoff_le
  have l0 := ctx.l0
  have l1 := ctx.l1
  have match_ := ctx.match_
  have hranges := ctx.hranges
  have hidatOff := ctx.hidatOff
  have hro := ctx.hro
  have hcond := ctx.hcond
  have hoff12 := ctx.hoff12
  have h4 := ctx.h4
  have h8 := ctx.h8
  have htotal_bound := ctx.htotal_bound
  have htrunc := ctx.htrunc
  have htotal_le_size := ctx.htotal_le_size
  have hcrcBound := ctx.hcrcBound
  have hcrcBad := ctx.hcrcBad
  unfold PngLoopResult
  rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_neg hcrcBad]
  have hclen32 : rd32be d off < 4294967296 := rd32be_lt d off
  have htotal_le : off + (8 + rd32be d off + 4) ≤ size := htotal_le_size
  have hoff_next : off + (8 + rd32be d off + 4) < 18446744073709551616 := htotal_bound
  have hkPLTE : (d.drop (off + 4)).take 4 = cPLTE := hkPLTElit
  have hkIHDR : ¬ (d.drop (off + 4)).take 4 = cIHDR := hnIHDR
  simp only [hkPLTE]
  rw [pngStep_plte]
  rw [if_neg hg8]; push_neg at hg8
  rw [if_pos hg9]; constructor
  · intro st' hok; simp at hok
  · intro e herr hne; simp at herr; subst herr
    have hct2 : st.colorType ≠ 2 := hg9.1
    have hct3 : st.colorType ≠ 3 := hg9.2.1
    have hct6 : st.colorType ≠ 6 := hg9.2.2
    have hsihdr9 : st.sawIhdr = true := by have := hg8.1; cases h : st.sawIhdr <;> simp_all
    have hsplte9 : st.sawPlte = false := by simpa using hg8.2.1
    have hsidat9 : st.sawIdat = false := by simpa using hg8.2.2.1
    have hg1ok9 : ¬ ((1:Nat) = 0 ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ rd32be d off = 0 ∨ rd32be d off % 3 ≠ 0) := by
      intro hc; rcases hc with hc | hc | hc | hc | hc
      · omega
      · exact hg8.2.1 hc
      · exact hg8.2.2.1 hc
      · exact hg8.2.2.2.1 (by simpa [] using hc)
      · exact hc (by simpa [] using hg8.2.2.2.2)
    obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_plte_ret9 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkPLTE
      hsihdr9 hsplte9 hsidat9 hg1ok9 hg9 htrunc hcrcBad hranges
    exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩

private theorem pngLoop_dispatch_plte_hg10
    {n bd size off : Nat} {d : List UInt8} {st : PngSt} {s : State}
    (ctx : PngLoopCtx n bd size off d st s)
    (hkPLTElit : (d.drop (off + 4)).take 4 = cPLTE)
    (hnIHDR : ¬ ((d.drop (off + 4)).take 4 = cIHDR))
    (hg8 : ¬ (st.sawIhdr = false ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ (rd32be d off) = 0 ∨ (rd32be d off) % 3 ≠ 0))
    (hg9 : ¬ (st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6))
    (hg10 : (rd32be d off) / 3 > 256)
    : PngLoopResult n bd size off d st s := by
  have ih := ctx.ih
  have hm := ctx.hm
  have hlen := ctx.hlen
  have hsz := ctx.hsz
  have hszb := ctx.hszb
  have hoff_le := ctx.hoff_le
  have l0 := ctx.l0
  have l1 := ctx.l1
  have match_ := ctx.match_
  have hranges := ctx.hranges
  have hidatOff := ctx.hidatOff
  have hro := ctx.hro
  have hcond := ctx.hcond
  have hoff12 := ctx.hoff12
  have h4 := ctx.h4
  have h8 := ctx.h8
  have htotal_bound := ctx.htotal_bound
  have htrunc := ctx.htrunc
  have htotal_le_size := ctx.htotal_le_size
  have hcrcBound := ctx.hcrcBound
  have hcrcBad := ctx.hcrcBad
  unfold PngLoopResult
  rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_neg hcrcBad]
  have hclen32 : rd32be d off < 4294967296 := rd32be_lt d off
  have htotal_le : off + (8 + rd32be d off + 4) ≤ size := htotal_le_size
  have hoff_next : off + (8 + rd32be d off + 4) < 18446744073709551616 := htotal_bound
  have hkPLTE : (d.drop (off + 4)).take 4 = cPLTE := hkPLTElit
  have hkIHDR : ¬ (d.drop (off + 4)).take 4 = cIHDR := hnIHDR
  simp only [hkPLTE]
  rw [pngStep_plte]
  rw [if_neg hg8]; push_neg at hg8
  rw [if_neg hg9]
  rw [if_pos hg10]; constructor
  · intro st' hok; simp at hok
  · intro e herr hne; simp at herr; subst herr
    have hsihdr10 : st.sawIhdr = true := by have := hg8.1; cases h : st.sawIhdr <;> simp_all
    have hsplte10 : st.sawPlte = false := by simpa using hg8.2.1
    have hsidat10 : st.sawIdat = false := by simpa using hg8.2.2.1
    have hg1ok10 : ¬ ((1:Nat) = 0 ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ rd32be d off = 0 ∨ rd32be d off % 3 ≠ 0) := by
      intro hc; rcases hc with hc | hc | hc | hc | hc
      · omega
      · exact hg8.2.1 hc
      · exact hg8.2.2.1 hc
      · exact hg8.2.2.2.1 (by simpa [] using hc)
      · exact hc (by simpa [] using hg8.2.2.2.2)
    have hg2ok10 : ¬ (st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6) := hg9
    obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_plte_ret10 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkPLTE
      hsihdr10 hsplte10 hsidat10 hg1ok10 hg2ok10 (by simpa [] using hg10) htrunc hcrcBad
    exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩

private theorem pngLoop_dispatch_plte_ok
    {n bd size off : Nat} {d : List UInt8} {st : PngSt} {s : State}
    (ctx : PngLoopCtx n bd size off d st s)
    (hkPLTElit : (d.drop (off + 4)).take 4 = cPLTE)
    (hnIHDR : ¬ ((d.drop (off + 4)).take 4 = cIHDR))
    (hg8 : ¬ (st.sawIhdr = false ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ (rd32be d off) = 0 ∨ (rd32be d off) % 3 ≠ 0))
    (hg9 : ¬ (st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6))
    (hg10 : ¬ ((rd32be d off) / 3 > 256))
    : PngLoopResult n bd size off d st s := by
  have ih := ctx.ih
  have hm := ctx.hm
  have hlen := ctx.hlen
  have hsz := ctx.hsz
  have hszb := ctx.hszb
  have hoff_le := ctx.hoff_le
  have l0 := ctx.l0
  have l1 := ctx.l1
  have match_ := ctx.match_
  have hranges := ctx.hranges
  have hidatOff := ctx.hidatOff
  have hro := ctx.hro
  have hcond := ctx.hcond
  have hoff12 := ctx.hoff12
  have h4 := ctx.h4
  have h8 := ctx.h8
  have htotal_bound := ctx.htotal_bound
  have htrunc := ctx.htrunc
  have htotal_le_size := ctx.htotal_le_size
  have hcrcBound := ctx.hcrcBound
  have hcrcBad := ctx.hcrcBad
  unfold PngLoopResult
  rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_neg hcrcBad]
  have hclen32 : rd32be d off < 4294967296 := rd32be_lt d off
  have htotal_le : off + (8 + rd32be d off + 4) ≤ size := htotal_le_size
  have hoff_next : off + (8 + rd32be d off + 4) < 18446744073709551616 := htotal_bound
  have hkPLTE : (d.drop (off + 4)).take 4 = cPLTE := hkPLTElit
  have hkIHDR : ¬ (d.drop (off + 4)).take 4 = cIHDR := hnIHDR
  simp only [hkPLTE]
  rw [pngStep_plte]
  rw [if_neg hg8]; push_neg at hg8
  rw [if_neg hg9]
  rw [if_neg hg10]
  obtain ⟨s1, hb, hmatch1, hm1, hr1, hl0_1, hl1_1⟩ :=
    pngBody_plte_exS (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkPLTE
      (by have := hg8.1; cases h : st.sawIhdr <;> simp_all)
      (by simpa using hg8.2.1) (by simpa using hg8.2.2.1)
      (by simpa [] using hg8.2.2.2.1)
      (by simpa [] using hg8.2.2.2.2)
      (by intro hc; apply hg9; exact hc)
      (by omega)
      htrunc hcrcBad hoff_next
  have hranges1 : PngRanges (pngPlteSt (rd32be d off) off st) :=
    pngRanges_plte hranges (by omega) (by omega)
  have hrec := ih (off + (8 + rd32be d off + 4)) (pngPlteSt (rd32be d off) off st) s1
    (by rw [hm1]; exact hm) htotal_le (by rw [hl0_1]; exact l0) (by rw [hl1_1]; exact l1) hmatch1 hranges1 (by simp only [pngIhdrSt, pngPlteSt, pngCgbiSt, pngTrnsSt, pngIdatSt]; omega) hr1
  constructor
  · intro st' hok
    simp only [cPLTE] at hok
    have hbeq : (([80,76,84,69] : List UInt8) == [73,69,78,68]) = false := by decide
    have hne : ([80,76,84,69] : List UInt8) ≠ [73,69,78,68] := by decide
    simp (config := { failIfUnchanged := false }) only [hbeq, ite_false, if_neg hne] at hok
    obtain ⟨off', s', hloop, hmatch', hm', hr', hrg'⟩ := hrec.1 st' hok
    exact ⟨off', s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, hmatch', by rw [hm']; exact hm1, hr', hrg'⟩
  · intro e herr hne
    simp only [cPLTE] at herr
    have hbeq : (([80,76,84,69] : List UInt8) == [73,69,78,68]) = false := by decide
    have hne' : ([80,76,84,69] : List UInt8) ≠ [73,69,78,68] := by decide
    simp (config := { failIfUnchanged := false }) only [hbeq, ite_false, if_neg hne'] at herr
    obtain ⟨s', hloop, hm', hr'⟩ := hrec.2 e herr hne
    exact ⟨s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, by rw [hm']; exact hm1, hr'⟩


private theorem pngLoop_dispatch_plte
    {n bd size off : Nat} {d : List UInt8} {st : PngSt} {s : State}
    (ctx : PngLoopCtx n bd size off d st s)
    (hkPLTElit : (d.drop (off + 4)).take 4 = cPLTE)
    (hnIHDR : ¬ ((d.drop (off + 4)).take 4 = cIHDR))
    : PngLoopResult n bd size off d st s := by
  have ih := ctx.ih
  have hm := ctx.hm
  have hlen := ctx.hlen
  have hsz := ctx.hsz
  have hszb := ctx.hszb
  have hoff_le := ctx.hoff_le
  have l0 := ctx.l0
  have l1 := ctx.l1
  have match_ := ctx.match_
  have hranges := ctx.hranges
  have hidatOff := ctx.hidatOff
  have hro := ctx.hro
  have hcond := ctx.hcond
  have hoff12 := ctx.hoff12
  have h4 := ctx.h4
  have h8 := ctx.h8
  have htotal_bound := ctx.htotal_bound
  have htrunc := ctx.htrunc
  have htotal_le_size := ctx.htotal_le_size
  have hcrcBound := ctx.hcrcBound
  have hcrcBad := ctx.hcrcBad
  by_cases hg8 : st.sawIhdr = false ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ (rd32be d off) = 0 ∨ (rd32be d off) % 3 ≠ 0
  · exact pngLoop_dispatch_plte_hg8 ctx hkPLTElit hnIHDR hg8
  · by_cases hg9 : st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6
    · exact pngLoop_dispatch_plte_hg9 ctx hkPLTElit hnIHDR hg8 hg9
    · by_cases hg10 : (rd32be d off) / 3 > 256
      · exact pngLoop_dispatch_plte_hg10 ctx hkPLTElit hnIHDR hg8 hg9 hg10
      · exact pngLoop_dispatch_plte_ok ctx hkPLTElit hnIHDR hg8 hg9 hg10
set_option maxRecDepth 100000000 in
private theorem pngLoop_dispatch_cgbi
    {n bd size off : Nat} {d : List UInt8} {st : PngSt} {s : State}
    (ctx : PngLoopCtx n bd size off d st s)
    (hkCgBIlit : (d.drop (off + 4)).take 4 = cCgBI)
    (hnIHDR : ¬ ((d.drop (off + 4)).take 4 = cIHDR))
    (hnPLTE : ¬ ((d.drop (off + 4)).take 4 = cPLTE))
    : PngLoopResult n bd size off d st s := by
  have ih := ctx.ih
  have hm := ctx.hm
  have hlen := ctx.hlen
  have hsz := ctx.hsz
  have hszb := ctx.hszb
  have hoff_le := ctx.hoff_le
  have l0 := ctx.l0
  have l1 := ctx.l1
  have match_ := ctx.match_
  have hranges := ctx.hranges
  have hidatOff := ctx.hidatOff
  have hro := ctx.hro
  have hcond := ctx.hcond
  have hoff12 := ctx.hoff12
  have h4 := ctx.h4
  have h8 := ctx.h8
  have htotal_bound := ctx.htotal_bound
  have htrunc := ctx.htrunc
  have htotal_le_size := ctx.htotal_le_size
  have hcrcBound := ctx.hcrcBound
  have hcrcBad := ctx.hcrcBad
  unfold PngLoopResult
  rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_neg hcrcBad]
  set k := (d.drop (off + 4)).take 4 with hk_def
  set clen := rd32be d off with hclen_def
  set total := 8 + clen + 4 with htotal_def
  have hclen32 : clen < 4294967296 := by rw [hclen_def]; exact rd32be_lt d off
  have htotal_le : off + total ≤ size := by rw [htotal_def, hclen_def]; exact htotal_le_size
  have hoff_next : off + total < 18446744073709551616 := by rw [htotal_def, hclen_def]; exact htotal_bound
  have hkIHDR : ¬ k = cIHDR := by rw [hk_def]; exact hnIHDR
  have hkPLTE : ¬ k = cPLTE := by rw [hk_def]; exact hnPLTE
  have hkCgBI : k = cCgBI := by rw [hk_def]; exact hkCgBIlit
  simp only [hkCgBI, hclen_def]
  rw [pngStep_cgbi]
  by_cases hg11 : st.sawIhdr = true ∨ st.cgbi = true
  · rw [if_pos hg11]; constructor
    · intro st' hok; simp at hok
    · intro e herr hne; simp at herr; subst herr
      obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_cgbi_ret11 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkCgBI hg11 htrunc hcrcBad
      exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
  · rw [if_neg hg11]
    have hsihdrF : st.sawIhdr = false := by cases h : st.sawIhdr <;> simp_all
    have hcgbiF : st.cgbi = false := by cases h : st.cgbi <;> simp_all
    obtain ⟨s1, hb, hmatch1, hm1, hr1, hl0_1, hl1_1⟩ :=
      pngBody_cgbi_exS (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkCgBI hsihdrF hcgbiF htrunc hcrcBad hoff_next
    have hranges1 : PngRanges (pngCgbiSt st) := pngRanges_cgbi hranges
    have hrec := ih (off + total) (pngCgbiSt st) s1
      (by rw [hm1]; exact hm) htotal_le (by rw [hl0_1]; exact l0) (by rw [hl1_1]; exact l1) hmatch1 hranges1 (by simp only [pngIhdrSt, pngPlteSt, pngCgbiSt, pngTrnsSt, pngIdatSt]; omega) hr1
    constructor
    · intro st' hok
      simp only [cCgBI] at hok
      have : (([67,103,66,73] : List UInt8) == [73,69,78,68]) = false := by decide
      simp only [this, ite_false, htotal_def, hclen_def] at hok
      obtain ⟨off', s', hloop, hmatch', hm', hr', hrg'⟩ := hrec.1 st' hok
      exact ⟨off', s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, hmatch', by rw [hm']; exact hm1, hr', hrg'⟩
    · intro e herr hne
      simp only [cCgBI] at herr
      have : (([67,103,66,73] : List UInt8) == [73,69,78,68]) = false := by decide
      simp only [this, ite_false, htotal_def, hclen_def] at herr
      obtain ⟨s', hloop, hm', hr'⟩ := hrec.2 e herr hne
      exact ⟨s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, by rw [hm']; exact hm1, hr'⟩

set_option maxRecDepth 100000000 in
private theorem pngLoop_dispatch_trns
    {n bd size off : Nat} {d : List UInt8} {st : PngSt} {s : State}
    (ctx : PngLoopCtx n bd size off d st s)
    (hkTRNSlit : (d.drop (off + 4)).take 4 = ctRNS)
    (hnIHDR : ¬ ((d.drop (off + 4)).take 4 = cIHDR))
    (hnPLTE : ¬ ((d.drop (off + 4)).take 4 = cPLTE))
    (hnCgBI : ¬ ((d.drop (off + 4)).take 4 = cCgBI))
    : PngLoopResult n bd size off d st s := by
  have ih := ctx.ih
  have hm := ctx.hm
  have hlen := ctx.hlen
  have hsz := ctx.hsz
  have hszb := ctx.hszb
  have hoff_le := ctx.hoff_le
  have l0 := ctx.l0
  have l1 := ctx.l1
  have match_ := ctx.match_
  have hranges := ctx.hranges
  have hidatOff := ctx.hidatOff
  have hro := ctx.hro
  have hcond := ctx.hcond
  have hoff12 := ctx.hoff12
  have h4 := ctx.h4
  have h8 := ctx.h8
  have htotal_bound := ctx.htotal_bound
  have htrunc := ctx.htrunc
  have htotal_le_size := ctx.htotal_le_size
  have hcrcBound := ctx.hcrcBound
  have hcrcBad := ctx.hcrcBad
  unfold PngLoopResult
  rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_neg hcrcBad]
  set k := (d.drop (off + 4)).take 4 with hk_def
  set clen := rd32be d off with hclen_def
  set total := 8 + clen + 4 with htotal_def
  have hclen32 : clen < 4294967296 := by rw [hclen_def]; exact rd32be_lt d off
  have htotal_le : off + total ≤ size := by rw [htotal_def, hclen_def]; exact htotal_le_size
  have hoff_next : off + total < 18446744073709551616 := by rw [htotal_def, hclen_def]; exact htotal_bound
  have hkIHDR : ¬ k = cIHDR := by rw [hk_def]; exact hnIHDR
  have hkPLTE : ¬ k = cPLTE := by rw [hk_def]; exact hnPLTE
  have hkCgBI : ¬ k = cCgBI := by rw [hk_def]; exact hnCgBI
  have hkTRNS : k = ctRNS := by rw [hk_def]; exact hkTRNSlit
  simp only [hkTRNS, hclen_def]
  rw [pngStep_trns]
  by_cases hg12 : st.sawIhdr = false ∨ st.sawTrns = true ∨ st.sawIdat = true
  · rw [if_pos hg12]; constructor
    · intro st' hok; simp at hok
    · intro e herr hne; simp at herr; subst herr
      obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_trns_ret12 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkTRNS hg12 htrunc hcrcBad
      exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
  · rw [if_neg hg12]; push_neg at hg12
    by_cases hg13 : st.colorType = 3 ∧ (st.palEntries = 0 ∨ clen > st.palEntries)
    · rw [if_pos hg13]; constructor
      · intro st' hok; simp at hok
      · intro e herr hne; simp at herr; subst herr
        have hct3 : st.colorType = 3 := hg13.1
        have hpe : st.palEntries = 0 ∨ st.palEntries < rd32be d off := by
          rcases hg13.2 with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [hclen_def] using h)
        obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_trns_ret13 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkTRNS
          (by have := hg12.1; cases h : st.sawIhdr <;> simp_all)
          (by simpa using hg12.2.1) (by simpa using hg12.2.2) ⟨hct3, hpe⟩ htrunc hcrcBad hranges
        exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
    · rw [if_neg hg13]
      obtain ⟨s1, hb, hmatch1, hm1, hr1, hl0_1, hl1_1⟩ :=
        pngBody_trns_exS (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkTRNS
          (by have := hg12.1; cases h : st.sawIhdr <;> simp_all)
          (by simpa using hg12.2.1) (by simpa using hg12.2.2)
          hranges.palEntries32 hranges.colorType32
          hg13 htrunc hcrcBad hoff_next
      have hranges1 : PngRanges (pngTrnsSt clen off st) :=
        pngRanges_trns hranges (by omega) hclen32
      have hrec := ih (off + total) (pngTrnsSt clen off st) s1
        (by rw [hm1]; exact hm) htotal_le (by rw [hl0_1]; exact l0) (by rw [hl1_1]; exact l1) hmatch1 hranges1 (by simp only [pngIhdrSt, pngPlteSt, pngCgbiSt, pngTrnsSt, pngIdatSt]; omega) hr1
      constructor
      · intro st' hok
        simp only [ctRNS] at hok
        have : (([116,82,78,83] : List UInt8) == [73,69,78,68]) = false := by decide
        simp only [this, ite_false, htotal_def, hclen_def] at hok
        obtain ⟨off', s', hloop, hmatch', hm', hr', hrg'⟩ := hrec.1 st' hok
        exact ⟨off', s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, hmatch', by rw [hm']; exact hm1, hr', hrg'⟩
      · intro e herr hne
        simp only [ctRNS] at herr
        have : (([116,82,78,83] : List UInt8) == [73,69,78,68]) = false := by decide
        simp only [this, ite_false, htotal_def, hclen_def] at herr
        obtain ⟨s', hloop, hm', hr'⟩ := hrec.2 e herr hne
        exact ⟨s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, by rw [hm']; exact hm1, hr'⟩

set_option maxRecDepth 100000000 in
private theorem pngLoop_dispatch_idat
    {n bd size off : Nat} {d : List UInt8} {st : PngSt} {s : State}
    (ctx : PngLoopCtx n bd size off d st s)
    (hkIDATlit : (d.drop (off + 4)).take 4 = cIDAT)
    (hnIHDR : ¬ ((d.drop (off + 4)).take 4 = cIHDR))
    (hnPLTE : ¬ ((d.drop (off + 4)).take 4 = cPLTE))
    (hnCgBI : ¬ ((d.drop (off + 4)).take 4 = cCgBI))
    (hnTRNS : ¬ ((d.drop (off + 4)).take 4 = ctRNS))
    : PngLoopResult n bd size off d st s := by
  have ih := ctx.ih
  have hm := ctx.hm
  have hlen := ctx.hlen
  have hsz := ctx.hsz
  have hszb := ctx.hszb
  have hoff_le := ctx.hoff_le
  have l0 := ctx.l0
  have l1 := ctx.l1
  have match_ := ctx.match_
  have hranges := ctx.hranges
  have hidatOff := ctx.hidatOff
  have hro := ctx.hro
  have hcond := ctx.hcond
  have hoff12 := ctx.hoff12
  have h4 := ctx.h4
  have h8 := ctx.h8
  have htotal_bound := ctx.htotal_bound
  have htrunc := ctx.htrunc
  have htotal_le_size := ctx.htotal_le_size
  have hcrcBound := ctx.hcrcBound
  have hcrcBad := ctx.hcrcBad
  unfold PngLoopResult
  rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_neg hcrcBad]
  set k := (d.drop (off + 4)).take 4 with hk_def
  set clen := rd32be d off with hclen_def
  set total := 8 + clen + 4 with htotal_def
  have hclen32 : clen < 4294967296 := by rw [hclen_def]; exact rd32be_lt d off
  have htotal_le : off + total ≤ size := by rw [htotal_def, hclen_def]; exact htotal_le_size
  have hoff_next : off + total < 18446744073709551616 := by rw [htotal_def, hclen_def]; exact htotal_bound
  have hkIHDR : ¬ k = cIHDR := by rw [hk_def]; exact hnIHDR
  have hkPLTE : ¬ k = cPLTE := by rw [hk_def]; exact hnPLTE
  have hkCgBI : ¬ k = cCgBI := by rw [hk_def]; exact hnCgBI
  have hkTRNS : ¬ k = ctRNS := by rw [hk_def]; exact hnTRNS
  have hkIDAT : k = cIDAT := by rw [hk_def]; exact hkIDATlit
  simp only [hkIDAT, hclen_def]
  rw [pngStep_idat]
  by_cases hg14 : st.sawIhdr = false
  · rw [if_pos hg14]; constructor
    · intro st' hok; simp at hok
    · intro e herr hne; simp at herr; subst herr
      obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_idat_ret14 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkIDAT hg14 htrunc hcrcBad
      exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
  · rw [if_neg hg14]
    have hsihdrT : st.sawIhdr = true := by cases h : st.sawIhdr <;> simp_all
    by_cases hidatOvf : st.idatSize + clen ≥ 18446744073709551616
    · exfalso; omega
    · push_neg at hidatOvf
      obtain ⟨s1, hb, hmatch1, hm1, hr1, hl0_1, hl1_1⟩ :=
        pngBody_idat_exS (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkIDAT hsihdrT hidatOvf htrunc hcrcBad hoff_next
      have hranges1 : PngRanges (pngIdatSt clen st) :=
        pngRanges_idat hranges hidatOvf
      have hrec := ih (off + total) (pngIdatSt clen st) s1
        (by rw [hm1]; exact hm) htotal_le (by rw [hl0_1]; exact l0) (by rw [hl1_1]; exact l1) hmatch1 hranges1 (by simp only [pngIhdrSt, pngPlteSt, pngCgbiSt, pngTrnsSt, pngIdatSt]; omega) hr1
      constructor
      · intro st' hok
        simp only [cIDAT] at hok
        have : (([73,68,65,84] : List UInt8) == [73,69,78,68]) = false := by decide
        simp only [this, ite_false, htotal_def, hclen_def] at hok
        obtain ⟨off', s', hloop, hmatch', hm', hr', hrg'⟩ := hrec.1 st' hok
        exact ⟨off', s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, hmatch', by rw [hm']; exact hm1, hr', hrg'⟩
      · intro e herr hne
        simp only [cIDAT] at herr
        have : (([73,68,65,84] : List UInt8) == [73,69,78,68]) = false := by decide
        simp only [this, ite_false, htotal_def, hclen_def] at herr
        obtain ⟨s', hloop, hm', hr'⟩ := hrec.2 e herr hne
        exact ⟨s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, by rw [hm']; exact hm1, hr'⟩

set_option maxRecDepth 100000000 in
private theorem pngLoop_dispatch_iend_hg16
    {n bd size off : Nat} {d : List UInt8} {st : PngSt} {s : State}
    (ctx : PngLoopCtx n bd size off d st s)
    (hkIENDlit : (d.drop (off + 4)).take 4 = cIEND)
    (hnIHDR : ¬ ((d.drop (off + 4)).take 4 = cIHDR))
    (hnPLTE : ¬ ((d.drop (off + 4)).take 4 = cPLTE))
    (hnCgBI : ¬ ((d.drop (off + 4)).take 4 = cCgBI))
    (hnTRNS : ¬ ((d.drop (off + 4)).take 4 = ctRNS))
    (hnIDAT : ¬ ((d.drop (off + 4)).take 4 = cIDAT))
    (hg16 : (rd32be d off) ≠ 0)
    : PngLoopResult n bd size off d st s := by
  have ih := ctx.ih
  have hm := ctx.hm
  have hlen := ctx.hlen
  have hsz := ctx.hsz
  have hszb := ctx.hszb
  have hoff_le := ctx.hoff_le
  have l0 := ctx.l0
  have l1 := ctx.l1
  have match_ := ctx.match_
  have hranges := ctx.hranges
  have hidatOff := ctx.hidatOff
  have hro := ctx.hro
  have hcond := ctx.hcond
  have hoff12 := ctx.hoff12
  have h4 := ctx.h4
  have h8 := ctx.h8
  have htotal_bound := ctx.htotal_bound
  have htrunc := ctx.htrunc
  have htotal_le_size := ctx.htotal_le_size
  have hcrcBound := ctx.hcrcBound
  have hcrcBad := ctx.hcrcBad
  unfold PngLoopResult
  rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_neg hcrcBad]
  have hclen32 : rd32be d off < 4294967296 := rd32be_lt d off
  have htotal_le : off + (8 + rd32be d off + 4) ≤ size := htotal_le_size
  have hoff_next : off + (8 + rd32be d off + 4) < 18446744073709551616 := htotal_bound
  have hkIEND : (d.drop (off + 4)).take 4 = cIEND := hkIENDlit
  have hkIHDR : ¬ (d.drop (off + 4)).take 4 = cIHDR := hnIHDR
  have hkPLTE : ¬ (d.drop (off + 4)).take 4 = cPLTE := hnPLTE
  have hkCgBI : ¬ (d.drop (off + 4)).take 4 = cCgBI := hnCgBI
  have hkTRNS : ¬ (d.drop (off + 4)).take 4 = ctRNS := hnTRNS
  have hkIDAT : ¬ (d.drop (off + 4)).take 4 = cIDAT := hnIDAT
  simp only [hkIEND]
  rw [pngStep_iend]
  rw [if_pos hg16]; constructor
  · intro st' hok; simp at hok
  · intro e herr hne; simp at herr; subst herr
    obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_iend_ret16 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkIEND (by simpa [] using hg16) htrunc hcrcBad
    exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩

private theorem pngLoop_dispatch_iend_ok
    {n bd size off : Nat} {d : List UInt8} {st : PngSt} {s : State}
    (ctx : PngLoopCtx n bd size off d st s)
    (hkIENDlit : (d.drop (off + 4)).take 4 = cIEND)
    (hnIHDR : ¬ ((d.drop (off + 4)).take 4 = cIHDR))
    (hnPLTE : ¬ ((d.drop (off + 4)).take 4 = cPLTE))
    (hnCgBI : ¬ ((d.drop (off + 4)).take 4 = cCgBI))
    (hnTRNS : ¬ ((d.drop (off + 4)).take 4 = ctRNS))
    (hnIDAT : ¬ ((d.drop (off + 4)).take 4 = cIDAT))
    (hg16 : ¬ ((rd32be d off) ≠ 0))
    : PngLoopResult n bd size off d st s := by
  have ih := ctx.ih
  have hm := ctx.hm
  have hlen := ctx.hlen
  have hsz := ctx.hsz
  have hszb := ctx.hszb
  have hoff_le := ctx.hoff_le
  have l0 := ctx.l0
  have l1 := ctx.l1
  have match_ := ctx.match_
  have hranges := ctx.hranges
  have hidatOff := ctx.hidatOff
  have hro := ctx.hro
  have hcond := ctx.hcond
  have hoff12 := ctx.hoff12
  have h4 := ctx.h4
  have h8 := ctx.h8
  have htotal_bound := ctx.htotal_bound
  have htrunc := ctx.htrunc
  have htotal_le_size := ctx.htotal_le_size
  have hcrcBound := ctx.hcrcBound
  have hcrcBad := ctx.hcrcBad
  unfold PngLoopResult
  rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_neg hcrcBad]
  have hclen32 : rd32be d off < 4294967296 := rd32be_lt d off
  have htotal_le : off + (8 + rd32be d off + 4) ≤ size := htotal_le_size
  have hoff_next : off + (8 + rd32be d off + 4) < 18446744073709551616 := htotal_bound
  have hkIEND : (d.drop (off + 4)).take 4 = cIEND := hkIENDlit
  have hkIHDR : ¬ (d.drop (off + 4)).take 4 = cIHDR := hnIHDR
  have hkPLTE : ¬ (d.drop (off + 4)).take 4 = cPLTE := hnPLTE
  have hkCgBI : ¬ (d.drop (off + 4)).take 4 = cCgBI := hnCgBI
  have hkTRNS : ¬ (d.drop (off + 4)).take 4 = ctRNS := hnTRNS
  have hkIDAT : ¬ (d.drop (off + 4)).take 4 = cIDAT := hnIDAT
  simp only [hkIEND]
  rw [pngStep_iend]
  rw [if_neg hg16]
  have hclen0 : (rd32be d off) = 0 := by omega
  obtain ⟨s1, hb, hmatch1, hm1, hr1, hl0_1, hl1_1⟩ :=
    pngBody_iend_exS (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkIEND hclen0 htrunc hcrcBad
  constructor
  · intro st' hok
    simp only [cIEND] at hok
    have hbeq : (([73,69,78,68] : List UInt8) == [73,69,78,68]) = true := by decide
    have heq : ([73,69,78,68] : List UInt8) = [73,69,78,68] := by decide
    simp (config := { failIfUnchanged := false }) only [hbeq, ite_true, if_pos heq] at hok
    have hok' : st' = pngIendSt st := by simpa using hok.symm
    subst hok'
    exact ⟨off, s1, pngLoop_brk match_.loff l1 hcond hoff12 hb, hmatch1, hm1, hr1, pngRanges_iend hranges⟩
  · intro e herr hne
    simp only [cIEND] at herr
    have hbeq : (([73,69,78,68] : List UInt8) == [73,69,78,68]) = true := by decide
    have heq : ([73,69,78,68] : List UInt8) = [73,69,78,68] := by decide
    simp (config := { failIfUnchanged := false }) only [hbeq, ite_true, if_pos heq] at herr
    simp at herr


private theorem pngLoop_dispatch_iend
    {n bd size off : Nat} {d : List UInt8} {st : PngSt} {s : State}
    (ctx : PngLoopCtx n bd size off d st s)
    (hkIENDlit : (d.drop (off + 4)).take 4 = cIEND)
    (hnIHDR : ¬ ((d.drop (off + 4)).take 4 = cIHDR))
    (hnPLTE : ¬ ((d.drop (off + 4)).take 4 = cPLTE))
    (hnCgBI : ¬ ((d.drop (off + 4)).take 4 = cCgBI))
    (hnTRNS : ¬ ((d.drop (off + 4)).take 4 = ctRNS))
    (hnIDAT : ¬ ((d.drop (off + 4)).take 4 = cIDAT))
    : PngLoopResult n bd size off d st s := by
  have ih := ctx.ih
  have hm := ctx.hm
  have hlen := ctx.hlen
  have hsz := ctx.hsz
  have hszb := ctx.hszb
  have hoff_le := ctx.hoff_le
  have l0 := ctx.l0
  have l1 := ctx.l1
  have match_ := ctx.match_
  have hranges := ctx.hranges
  have hidatOff := ctx.hidatOff
  have hro := ctx.hro
  have hcond := ctx.hcond
  have hoff12 := ctx.hoff12
  have h4 := ctx.h4
  have h8 := ctx.h8
  have htotal_bound := ctx.htotal_bound
  have htrunc := ctx.htrunc
  have htotal_le_size := ctx.htotal_le_size
  have hcrcBound := ctx.hcrcBound
  have hcrcBad := ctx.hcrcBad
  by_cases hg16 : (rd32be d off) ≠ 0
  · exact pngLoop_dispatch_iend_hg16 ctx hkIENDlit hnIHDR hnPLTE hnCgBI hnTRNS hnIDAT hg16
  · exact pngLoop_dispatch_iend_ok ctx hkIENDlit hnIHDR hnPLTE hnCgBI hnTRNS hnIDAT hg16
set_option maxRecDepth 100000000 in
private theorem pngLoop_dispatch_unknown
    {n bd size off : Nat} {d : List UInt8} {st : PngSt} {s : State}
    (ctx : PngLoopCtx n bd size off d st s)
    (hnIHDR : ¬ ((d.drop (off + 4)).take 4 = cIHDR))
    (hnPLTE : ¬ ((d.drop (off + 4)).take 4 = cPLTE))
    (hnCgBI : ¬ ((d.drop (off + 4)).take 4 = cCgBI))
    (hnTRNS : ¬ ((d.drop (off + 4)).take 4 = ctRNS))
    (hnIDAT : ¬ ((d.drop (off + 4)).take 4 = cIDAT))
    (hnIEND : ¬ ((d.drop (off + 4)).take 4 = cIEND))
    : PngLoopResult n bd size off d st s := by
  have ih := ctx.ih
  have hm := ctx.hm
  have hlen := ctx.hlen
  have hsz := ctx.hsz
  have hszb := ctx.hszb
  have hoff_le := ctx.hoff_le
  have l0 := ctx.l0
  have l1 := ctx.l1
  have match_ := ctx.match_
  have hranges := ctx.hranges
  have hidatOff := ctx.hidatOff
  have hro := ctx.hro
  have hcond := ctx.hcond
  have hoff12 := ctx.hoff12
  have h4 := ctx.h4
  have h8 := ctx.h8
  have htotal_bound := ctx.htotal_bound
  have htrunc := ctx.htrunc
  have htotal_le_size := ctx.htotal_le_size
  have hcrcBound := ctx.hcrcBound
  have hcrcBad := ctx.hcrcBad
  unfold PngLoopResult
  rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_neg hcrcBad]
  set k := (d.drop (off + 4)).take 4 with hk_def
  set clen := rd32be d off with hclen_def
  set total := 8 + clen + 4 with htotal_def
  have hclen32 : clen < 4294967296 := by rw [hclen_def]; exact rd32be_lt d off
  have htotal_le : off + total ≤ size := by rw [htotal_def, hclen_def]; exact htotal_le_size
  have hoff_next : off + total < 18446744073709551616 := by rw [htotal_def, hclen_def]; exact htotal_bound
  have hkIHDR : ¬ k = cIHDR := by rw [hk_def]; exact hnIHDR
  have hkPLTE : ¬ k = cPLTE := by rw [hk_def]; exact hnPLTE
  have hkCgBI : ¬ k = cCgBI := by rw [hk_def]; exact hnCgBI
  have hkTRNS : ¬ k = ctRNS := by rw [hk_def]; exact hnTRNS
  have hkIDAT : ¬ k = cIDAT := by rw [hk_def]; exact hnIDAT
  have hkIEND : ¬ k = cIEND := by rw [hk_def]; exact hnIEND
  -- unknown kind
  have htruncU : ¬ size < off + (8 + rd32be d off + 4) := by
    simpa [htotal_def, hclen_def] using htrunc
  have hcrcBadU : ¬ (pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4))
      != rd32be d (off + 8 + rd32be d off)) = true := by
    simpa [hclen_def] using hcrcBad
  simpa only [pngHeaderLoop.eq_2, if_pos hcond, if_neg htruncU, if_neg hcrcBadU,
    GT.gt, htotal_def, hclen_def, hk_def] using
    pngLoop_unknown_exS n bd size off total d st s k ih
      hm hlen hsz h4 h8 l0 l1 match_ hranges hidatOff hro hcond hoff12
      hk_def (by simpa [htotal_def, hclen_def]) htruncU hcrcBound hcrcBadU
      htotal_le hoff_next hkIHDR hkPLTE hkCgBI hkTRNS hkIDAT hkIEND

/-- Dispatch the loop body to the matching per-kind branch. -/
theorem ni_png_header_loop_dispatch
    (n bd size off : Nat) (d : List UInt8) (st : PngSt) (s : State)
    (ctx : PngLoopCtx n bd size off d st s) :
    PngLoopResult n bd size off d st s := by
  by_cases hkIHDR : (d.drop (off + 4)).take 4 = cIHDR
  · exact pngLoop_dispatch_ihdr ctx hkIHDR
  · by_cases hkPLTE : (d.drop (off + 4)).take 4 = cPLTE
    · exact pngLoop_dispatch_plte ctx hkPLTE hkIHDR
    · by_cases hkCgBI : (d.drop (off + 4)).take 4 = cCgBI
      · exact pngLoop_dispatch_cgbi ctx hkCgBI hkIHDR hkPLTE
      · by_cases hkTRNS : (d.drop (off + 4)).take 4 = ctRNS
        · exact pngLoop_dispatch_trns ctx hkTRNS hkIHDR hkPLTE hkCgBI
        · by_cases hkIDAT : (d.drop (off + 4)).take 4 = cIDAT
          · exact pngLoop_dispatch_idat ctx hkIDAT hkIHDR hkPLTE hkCgBI hkTRNS
          · by_cases hkIEND : (d.drop (off + 4)).take 4 = cIEND
            · exact pngLoop_dispatch_iend ctx hkIEND hkIHDR hkPLTE hkCgBI hkTRNS hkIDAT
            · exact pngLoop_dispatch_unknown ctx hkIHDR hkPLTE hkCgBI hkTRNS hkIDAT hkIEND

end NANO.C.Proofs
