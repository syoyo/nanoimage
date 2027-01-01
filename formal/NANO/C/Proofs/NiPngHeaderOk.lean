/-
  PNG header success refinement (M4): compose the phases and close the
  `.ok h` branch of `ni_png_header`.
-/
import Mathlib
import NANO.C.Proofs.NiPngHeaderDimensions
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiPngHeaderInv
import NANO.C.Proofs.NiPngInfoBlock
import NANO.C.Proofs.NiPngHeaderTop
import NANO.C.Proofs.NiPngHeaderArith
import NANO.C.Proofs.NiPngHeaderGeom
import NANO.C.Proofs.NiPngHeaderStores

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 16000000

namespace NANO.C.Proofs
open NANO NANO.C

def pngStmtNoSet (k : Nat) : Stmt → Prop
  | .skip => True
  | .set i _ => i ≠ k
  | .store _ _ _ => True
  | .eval _ => True
  | .call d _ _ => d ≠ some k
  | .seq a b => pngStmtNoSet k a ∧ pngStmtNoSet k b
  | .ite _ a b => pngStmtNoSet k a ∧ pngStmtNoSet k b
  | .loop a b => pngStmtNoSet k a ∧ pngStmtNoSet k b
  | .brk => True
  | .cont => True
  | .ret _ => True

def pngStmtNoSetB (k : Nat) : Stmt → Bool
  | .skip => true
  | .set i _ => i != k
  | .store _ _ _ => true
  | .eval _ => true
  | .call d _ _ => match d with | some j => j != k | none => true
  | .seq a b => pngStmtNoSetB k a && pngStmtNoSetB k b
  | .ite _ a b => pngStmtNoSetB k a && pngStmtNoSetB k b
  | .loop a b => pngStmtNoSetB k a && pngStmtNoSetB k b
  | .brk => true
  | .cont => true
  | .ret _ => true

private theorem pngStmtNoSet_of_B (k : Nat) :
    ∀ st : Stmt, pngStmtNoSetB k st = true → pngStmtNoSet k st := by
  intro st
  cases st with
  | skip => intro _; trivial
  | set i e =>
    intro h
    simp only [pngStmtNoSetB, bne_iff_ne] at h
    exact h
  | store ty a e => intro _; trivial
  | eval e => intro _; trivial
  | call d f args =>
    intro h
    simp only [pngStmtNoSetB] at h
    cases d with
    | none => intro hd; simp at hd
    | some j =>
      simp only [bne_iff_ne] at h
      intro hd
      have hjk : j = k := by simpa using hd
      subst hjk
      exact h rfl
  | seq a b =>
    intro h
    simp only [pngStmtNoSetB, Bool.and_eq_true] at h
    exact ⟨pngStmtNoSet_of_B k a h.1, pngStmtNoSet_of_B k b h.2⟩
  | ite c a b =>
    intro h
    simp only [pngStmtNoSetB, Bool.and_eq_true] at h
    exact ⟨pngStmtNoSet_of_B k a h.1, pngStmtNoSet_of_B k b h.2⟩
  | loop a b =>
    intro h
    simp only [pngStmtNoSetB, Bool.and_eq_true] at h
    exact ⟨pngStmtNoSet_of_B k a h.1, pngStmtNoSet_of_B k b h.2⟩
  | brk => intro _; trivial
  | cont => intro _; trivial
  | ret e => intro _; trivial

set_option maxRecDepth 10000000 in
private theorem pngStmtNoSet_loop0 : pngStmtNoSet 2 Gen.ni_png_header_loop0 := by
  apply pngStmtNoSet_of_B
  decide

private theorem res_bind_ok {α β : Type} (x : Res α) (f : α → Res β) {r : β}
    (h : x.bind f = Res.ok r) : ∃ a, x = Res.ok a ∧ f a = Res.ok r := by
  cases x <;> simp_all

theorem png_execStmt_locals_preserve (p : Prog) (k : Nat) :
    ∀ n (s : State) (st : Stmt), pngStmtNoSet k st →
    ∀ o s', execStmt p n s st = Res.ok (o, s') → s'.locals k = s.locals k := by
  intro n
  induction n with
  | zero =>
      intro s st h o s' hres
      simp [execStmt] at hres
  | succ n ih =>
      intro s st h o s' hres
      cases st with
      | skip =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | set i e =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o
          subst s'
          have hi : i ≠ k := h
          by_cases h21i : k = i
          · subst i
            exact (hi rfl).elim
          · simp [Locals.upd, h21i]
      | store ty a e =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨pa, hpa, hres1⟩
          rcases res_bind_ok _ _ hres1 with ⟨v, hv, hres2⟩
          rcases res_bind_ok _ _ hres2 with ⟨u, hu, hres3⟩
          rcases res_bind_ok _ _ hres3 with ⟨m, hm, hres4⟩
          simp at hres4
          rcases hres4 with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | eval e =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | call d f args =>
          have hd : d ≠ some k := h
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨vs, hvs, hres1⟩
          cases hf : p f with
          | none => simp [hf] at hres1
          | some fn =>
              by_cases hlen : fn.params.length = vs.length
              · simp [hf, hlen] at hres1
                rcases res_bind_ok _ _ hres1 with ⟨r, hr, hres2⟩
                rcases r with ⟨ob, sb⟩
                cases ob with
                | normal =>
                    cases d with
                    | none =>
                        simp at hres2
                        rcases hres2 with ⟨ho, hs⟩
                        subst o
                        subst s'
                        rfl
                    | some dd => cases hres2
                | brk => cases hres2
                | cont => cases hres2
                | ret ov =>
                    cases ov with
                    | none =>
                        cases d with
                        | none =>
                            simp at hres2
                            rcases hres2 with ⟨ho, hs⟩
                            subst o
                            subst s'
                            rfl
                        | some dd => cases hres2
                    | some v =>
                        cases d with
                        | none =>
                            simp at hres2
                            rcases hres2 with ⟨ho, hs⟩
                            subst o
                            subst s'
                            rfl
                        | some dd =>
                            simp at hres2
                            rcases hres2 with ⟨ho, hs⟩
                            subst o
                            subst s'
                            have hdd : dd ≠ k := by
                              intro h21
                              apply hd
                              simp [h21]
                            by_cases h21dd : k = dd
                            · subst dd
                              exact (hdd rfl).elim
                            · simp [Locals.upd, h21dd]
              · simp [hf, hlen] at hres1
      | seq a b =>
          have ha : pngStmtNoSet k a := h.1
          have hb : pngStmtNoSet k b := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨r1, h1, hres1⟩
          rcases r1 with ⟨o1, s1⟩
          have hp1 := ih s a ha o1 s1 h1
          cases o1 with
          | normal =>
              rw [ih s1 b hb o s' hres1, hp1]
          | brk =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | cont =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | ret v =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
      | ite c a b =>
          have ha : pngStmtNoSet k a := h.1
          have hb : pngStmtNoSet k b := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨vc, hvc, hres1⟩
          rcases res_bind_ok _ _ hres1 with ⟨bc, hbc, hres2⟩
          cases bc
          · simp at hres2
            exact ih s b hb o s' hres2
          · simp at hres2
            exact ih s a ha o s' hres2
      | loop body step =>
          have hbody : pngStmtNoSet k body := h.1
          have hstep : pngStmtNoSet k step := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨r1, h1, hres1⟩
          rcases r1 with ⟨o1, s1⟩
          have hp1 := ih s body hbody o1 s1 h1
          cases o1 with
          | brk =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | ret v =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | normal =>
              rcases res_bind_ok _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hp2 := ih s1 step hstep o2 s2 h2
              cases o2 with
              | normal =>
                  rw [ih s2 (.loop body step) h o s' hres2, hp2, hp1]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
          | cont =>
              rcases res_bind_ok _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hp2 := ih s1 step hstep o2 s2 h2
              cases o2 with
              | normal =>
                  rw [ih s2 (.loop body step) h o s' hres2, hp2, hp1]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
      | brk =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | cont =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | ret oe =>
          simp only [execStmt] at hres
          cases oe with
          | none =>
              simp at hres
              rcases hres with ⟨ho, hs⟩
              subst o
              subst s'
              rfl
          | some e =>
              rcases res_bind_ok _ _ hres with ⟨v, hv, hres'⟩
              simp at hres'
              rcases hres' with ⟨ho, hs⟩
              subst o
              subst s'
              rfl
private theorem png_ExS_preserves_local {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State}
    (h : ExS p s st o s') (k : Nat) (hno : pngStmtNoSet k st) :
    s'.locals k = s.locals k := by
  obtain ⟨K, hK⟩ := h
  exact png_execStmt_locals_preserve p k (K + 10) s st hno o s' (hK (K + 10) (by omega))

private theorem png_locals_upd_ne_ok (l : Locals) {i j : Nat} (w : Val) (h : j ≠ i) :
    (l.upd i w) j = l j := by
  simp [Locals.upd, h]

private theorem pngLocalsMatch_congr {off : Nat} {st : PngSt} {s s' : State}
    (hm : PngLocalsMatch off st s)
    (h : ∀ k, 3 ≤ k → k ≤ 19 → s'.locals k = s.locals k) :
    PngLocalsMatch off st s' where
  loff := by rw [h 3 (by decide) (by decide)]; exact hm.loff
  sawIhdr := by rw [h 4 (by decide) (by decide)]; exact hm.sawIhdr
  sawPlte := by rw [h 5 (by decide) (by decide)]; exact hm.sawPlte
  sawTrns := by rw [h 6 (by decide) (by decide)]; exact hm.sawTrns
  sawIdat := by rw [h 7 (by decide) (by decide)]; exact hm.sawIdat
  sawIend := by rw [h 8 (by decide) (by decide)]; exact hm.sawIend
  isCgbi := by rw [h 9 (by decide) (by decide)]; exact hm.isCgbi
  width := by rw [h 10 (by decide) (by decide)]; exact hm.width
  height := by rw [h 11 (by decide) (by decide)]; exact hm.height
  bitDepth := by rw [h 12 (by decide) (by decide)]; exact hm.bitDepth
  colorType := by rw [h 13 (by decide) (by decide)]; exact hm.colorType
  interlace := by rw [h 14 (by decide) (by decide)]; exact hm.interlace
  palOff := by rw [h 15 (by decide) (by decide)]; exact hm.palOff
  palEntries := by rw [h 16 (by decide) (by decide)]; exact hm.palEntries
  trnsOff := by rw [h 17 (by decide) (by decide)]; exact hm.trnsOff
  trnsCount := by rw [h 18 (by decide) (by decide)]; exact hm.trnsCount
  idatSize := by rw [h 19 (by decide) (by decide)]; exact hm.idatSize

/-- Success branch of the PNG header refinement (M4): `.ok h` returns 0 and
    writes the canonical 64-byte `ni_png_info` block. -/
theorem ni_png_header_ok_exs (m : Mem) (bd ob size : Nat) (d infoBlk : List UInt8)
    (h : PngInfo)
    (hmemBd : m bd = some d) (hmemOb : m ob = some infoBlk)
    (hne : bd ≠ ob)
    (hinfoLen : infoBlk.length = 64) (hinfoPad : infoBlk.drop 63 = [0])
    (hsz : size ≤ d.length) (hsz64 : size < 18446744073709551616)
    (hszb : size + 4294967308 < 18446744073709551616)
    (hlen : d.length < 18446744073709551616)
    (hspec : pngHeader size d = .ok h) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0,1,2] [.ptr bd 0, .int ⟨64,false⟩ size, .ptr ob 0], m, false⟩
      Gen.ni_png_header.body (.ret (some (.int ⟨32,true⟩ 0))) s' ∧
      s'.mem ob = some (pngInfoBlock h) ∧
      s'.mem bd = some d ∧ s'.ro = false ∧
      s'.mem = m.upd ob (pngInfoBlock h) := by
  obtain ⟨hw31, hh31, _⟩ := pngHeader_dims hspec
  have hwsafe : h.width + 8 < 4294967296 := by omega
  have hhsafe : h.height + 8 < 4294967296 := by omega
  let s0 : State := ⟨frameLocals [0,1,2] [.ptr bd 0, .int ⟨64,false⟩ size, .ptr ob 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have l1 : s0.locals 1 = some (.int ⟨64,false⟩ size) := rfl
  have l2 : s0.locals 2 = some (.ptr ob 0) := rfl
  obtain ⟨sI, hInit, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11, hi12, hi13, hi14, hi15, hi16, hi17l, hi18, hi19, l0I, l1I, l2I, hmemI, hroI⟩ :=
    png_prologue_init_exs (s := s0)
  have hmemBdI : sI.mem bd = some d := by rw [hmemI]; exact hmemBd
  have hmemObI : sI.mem ob = some infoBlk := by rw [hmemI]; exact hmemOb
  have hroI' : sI.ro = false := by rw [hroI]
  have h2I : sI.locals 2 = some (.ptr ob 0) := Eq.trans l2I l2
  have hnullF := png_null_guard_false_evE (s := sI) (bd := bd) (ob := ob) l0I l2I
  have hsigBadFalse : ¬ (size < 8 ∨ pngSigOK d = false) := by
    intro hbad
    have h' := hspec
    unfold pngHeader at h'
    simp only [bind, Except.bind] at h'
    rw [if_pos hbad] at h'
    simp [throw, throwThe, MonadExceptOf.throw] at h'
  have hsize8 : 8 ≤ size := by
    by_contra hlt
    exact hsigBadFalse (Or.inl (by omega))
  have hsigOkB : pngSigOK d = true := by
    cases hh : pngSigOK d
    · exact False.elim (hsigBadFalse (Or.inr hh))
    · rfl
  simp only [pngSigOK, Bool.and_eq_true, decide_eq_true_eq] at hsigOkB
  have hsigF := png_sig_guard_false_evE (s := sI) (bd := bd) (size := size) (d := d)
    hmemBdI hlen hsz hsize8 hsz64
    hsigOkB.1 hsigOkB.2.1 hsigOkB.2.2.1 hsigOkB.2.2.2.1 hsigOkB.2.2.2.2.1
    hsigOkB.2.2.2.2.2.1 hsigOkB.2.2.2.2.2.2.1 hsigOkB.2.2.2.2.2.2.2 l0I l1I
  have hsetOff : ExS Gen.prog sI (.set 3 (.cast ⟨64,false⟩ (.const (.int ⟨32,false⟩ 8)))) .normal
      { sI with locals := sI.locals.upd 3 (.int ⟨64,false⟩ 8) } := by
    refine ExS.set (i := 3) (EvE.cast (t := ⟨64,false⟩) (v := .int ⟨64,false⟩ 8)
      (EvE.const (v := .int ⟨32,false⟩ 8)) ?_)
    simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
  let sOff := { sI with locals := sI.locals.upd 3 (.int ⟨64,false⟩ 8) }
  have hguardsOk : ExS Gen.prog sI Gen.ni_png_header_phase_guards .normal sOff :=
    png_guards_skip_exs (s := sI) (sOff := sOff) hnullF hsigF hsetOff
  have hmatchOff : PngLocalsMatch 8 pngStInit sOff :=
    pngInit_match hi4 hi5 hi6 hi7 hi8 hi9 hi10 hi11 hi12 hi13 hi14 hi15 hi16 hi17l hi18 hi19
  have hmemOff : sOff.mem bd = some d := by
    rw [show sOff.mem = sI.mem from rfl, hmemI]; exact hmemBd
  have hmemObOff : sOff.mem ob = some infoBlk := by
    rw [show sOff.mem = sI.mem from rfl, hmemI]; exact hmemOb
  have hroOff : sOff.ro = false := by
    show sI.ro = false; exact hroI'
  have l0Off : sOff.locals 0 = some (.ptr bd 0) := by
    show sI.locals 0 = some (.ptr bd 0); exact l0I
  have l1Off : sOff.locals 1 = some (.int ⟨64,false⟩ size) := by
    show sI.locals 1 = some (.int ⟨64,false⟩ size); exact l1I
  have h2Off : sOff.locals 2 = some (.ptr ob 0) := by
    change (sI.locals.upd 3 (.int ⟨64,false⟩ 8)) 2 = some (.ptr ob 0)
    exact Eq.trans (png_locals_upd_ne_ok sI.locals (i := 3) (j := 2) _ (by decide)) h2I
  have hloop := ni_png_header_loop_exs_init size bd size 8 d sOff
    hmemOff hlen hsz hszb (by omega) l0Off l1Off hmatchOff hroOff
  unfold pngHeader at hspec
  simp only [bind, Except.bind] at hspec
  rw [if_neg hsigBadFalse] at hspec
  cases hL : pngHeaderLoop size d size 8 pngStInit with
  | error eL =>
    simp only [hL, bind, Except.bind] at hspec
    simp [throw, throwThe, MonadExceptOf.throw] at hspec
  | ok st =>
    simp only [hL, bind, Except.bind] at hspec
    have hmissNot : ¬ (st.sawIhdr = false ∨ st.sawIend = false ∨ st.idatSize = 0) := by
      intro hmiss
      have h' := hspec
      rw [if_pos hmiss] at h'
      simp [throw, throwThe, MonadExceptOf.throw] at h'
    rw [if_neg hmissNot] at hspec
    cases hbc : pngBaseChannels st.colorType st.bitDepth st.palEntries with
    | error ebc =>
      simp only [hbc, bind, Except.bind] at hspec
      simp [throw, throwThe, MonadExceptOf.throw] at hspec
    | ok bc =>
      have h' := hspec
      simp only [hbc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h'
      have fits : ¬ 7 * (8 * st.width + 8) * st.height ≥ 2^64 := by
        intro bad
        rw [if_pos bad] at h'
        contradiction
      rw [if_neg fits, Except.ok.injEq] at h'
      have hh : h = pngInfoOfSt st bc := by
        simpa [pngInfoOfSt] using h'.symm
      obtain ⟨off', sL, hLrun, hmatchL, hmemL, hroL, hrangesL⟩ := hloop.1 st hL
      have hwsafe_st : st.width + 8 < 4294967296 := by
        have hw : h.width = st.width := by rw [hh]; rfl
        rw [← hw]; exact hwsafe
      have hhsafe_st : st.height + 8 < 4294967296 := by
        have hht : h.height = st.height := by rw [hh]; rfl
        rw [← hht]; exact hhsafe
      -- phase missing (normal)
      have hmissSkip : ExS Gen.prog sL Gen.ni_png_header_phase_missing .normal sL :=
        png_missing_skip_exs (s := sL) hmatchL hmissNot
      -- phase colour ok
      let sC : State := { sL with locals := sL.locals.upd 20 (.int ⟨32,false⟩ bc) }
      have hCok : ExS Gen.prog sL Gen.ni_png_header_phase_colour .normal sC := by
        have hc := png_color_matrix_ok_exs (s := sL) (st := st)
          hmatchL.colorType hmatchL.bitDepth hmatchL.palEntries
          hrangesL.bitDepth32 hrangesL.colorType32 hrangesL.palEntries32 hbc
        simpa [sC] using hc
      have h20_C : sC.locals 20 = some (.int ⟨32,false⟩ bc) := by
        change (sL.locals.upd 20 (.int ⟨32,false⟩ bc)) 20 = some (.int ⟨32,false⟩ bc)
        simp
      have hmatchC : PngLocalsMatch off' st sC := by
        refine pngLocalsMatch_congr hmatchL ?_
        intro k hk3 hk19
        change (sL.locals.upd 20 (.int ⟨32,false⟩ bc)) k = sL.locals k
        exact png_locals_upd_ne_ok sL.locals (i := 20) (j := k) _ (by omega)
      have hBounds := png_bounds_exs hmatchC.width hmatchC.height hrangesL.width32 hrangesL.height32
      rw [if_neg fits] at hBounds
      -- phase geometry
      obtain ⟨sG, hG, h21G, h22G, h23G, h24G, h25G, h26G, h27G, hpresG, hmemG, hroG⟩ :=
        png_geom_phase_exs (s := sC) (st := st) (off := off') (bc := bc)
          hmatchC hrangesL h20_C hbc hwsafe_st hhsafe_st
      have hmatchG : PngLocalsMatch off' st sG := by
        refine pngLocalsMatch_congr hmatchC ?_
        intro k hk3 hk19
        exact hpresG k (by omega)
      have h2L : sL.locals 2 = sOff.locals 2 := by
        have hno : pngStmtNoSet 2 Gen.ni_png_header_phase_loop := by
          unfold Gen.ni_png_header_phase_loop
          exact pngStmtNoSet_loop0
        exact png_ExS_preserves_local hLrun 2 hno
      have h2G : sG.locals 2 = some (.ptr ob 0) := by
        have h1 := hpresG 2 (by decide)
        have h2 : sC.locals 2 = sL.locals 2 := by
          change (sL.locals.upd 20 (.int ⟨32,false⟩ bc)) 2 = sL.locals 2
          exact png_locals_upd_ne_ok sL.locals (i := 20) (j := 2) _ (by decide)
        exact Eq.trans h1 (Eq.trans h2 (Eq.trans h2L h2Off))
      have hmemG_eq : sG.mem = m := by
        have h1 : sG.mem = sC.mem := hmemG
        have h2 : sC.mem = sL.mem := rfl
        have h3 : sL.mem = sOff.mem := hmemL
        have h4 : sOff.mem = sI.mem := rfl
        have h5 : sI.mem = s0.mem := hmemI
        exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 (Eq.trans h4 (Eq.trans h5 rfl))))
      have hmemBdG : sG.mem bd = some d := by
        rw [hmemG_eq]; exact hmemBd
      have hmemObG : sG.mem ob = some infoBlk := by
        rw [hmemG_eq]; exact hmemOb
      have hroG' : sG.ro = false := by
        have h1 : sG.ro = sC.ro := hroG
        have h2 : sC.ro = sL.ro := rfl
        exact Eq.trans h1 (Eq.trans h2 hroL)
      have hbpp64 : pngBitsPerPixel bc st.bitDepth ≤ 64 := by
        obtain ⟨hbc1, hbc4, hbd1, hbd16, _⟩ := pngBaseChannels_ok_bounds hbc
        unfold pngBitsPerPixel
        exact le_trans (Nat.mul_le_mul hbc4 hbd16) (by decide)
      -- phase stores
      obtain ⟨sS, hStores, hmemSob, hmemSbd, hroS, hmemSG⟩ :=
        png_stores_phase_exs (s := sG) (st := st) (off := off') (bc := bc)
          (ob := ob) (bd := bd) (d := d) (infoBlk := infoBlk)
          hmatchG h2G hmemBdG hmemObG hne hinfoLen hinfoPad
          h22G h23G h24G h25G h26G h27G hbpp64 hrangesL hroG'
      have hret : ExS Gen.prog sS Gen.ni_png_header_phase_ret
          (.ret (some (.int ⟨32,true⟩ 0))) sS := by
        unfold Gen.ni_png_header_phase_ret
        exact ExS.ret (EvE.const (v := .int ⟨32,true⟩ 0))
      have hbody : ExS Gen.prog s0 Gen.ni_png_header.body
          (.ret (some (.int ⟨32,true⟩ 0))) sS := by
        rw [png_body_phase_chain]
        exact ExS.seq hInit (ExS.seq hguardsOk (ExS.seq hLrun (ExS.seq hmissSkip
          (ExS.seq hCok (ExS.seq hBounds (ExS.seq hG (ExS.seq hStores hret)))))))
      have hmemSfull : sS.mem = m.upd ob (pngInfoBlock h) := by
        have h1 : sS.mem = sG.mem.upd ob (pngInfoBlock h) := by
          rw [hmemSG, hh]
        rw [h1, hmemG_eq]
      refine ⟨sS, hbody, ?_, hmemSbd, hroS, hmemSfull⟩
      rw [hh]
      exact hmemSob

end NANO.C.Proofs
