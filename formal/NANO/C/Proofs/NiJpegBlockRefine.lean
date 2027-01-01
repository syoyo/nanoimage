/-
  Concrete block-level refinement for `jpegDecodeBlock`.

  The generated block body (`jpegBlockBodyWith (dcStmtOfNat c)`) performs:
    1. base-address setup (`local 37 = (c*4 + bi)*64`),
    2. zeroing of the 64 block words,
    3. the DC step (errors 12/13/14, signed predictor update and store),
    4. the AC loop (errors 15/16/17),
    5. the offset IDCT call writing 64 output bytes into the decoded buffer.

  The DC/AC/IDCT stages are proved in the helper files and composed here, with
  no stage-execution provider hypotheses.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Mono
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeDc
import NANO.C.Proofs.NiJpegDecodeDcStep
import NANO.C.Proofs.NiJpegDecodeBlock
import NANO.C.Proofs.NiJpegDecodeBlockCompose
import NANO.C.Proofs.NiJpegDecodeAc
import NANO.C.Proofs.NiJpegDecodeAcFull
import NANO.C.Proofs.NiJpegDecodeAcStore
import NANO.C.Proofs.NiJpegDecodeRowExact
import NANO.C.Proofs.NiJpegDecodeLoop2Exact
import NANO.C.Proofs.NiJpegIdctBlock
import NANO.C.Proofs.NiJpegAcSpec
import NANO.C.Proofs.NiJpegAcRefine
import NANO.C.Proofs.NiJpegBlockWords
import NANO.C.Proofs.NiJpegBlockIdct
import NANO.C.Proofs.NiJpegBlockDc
import NANO.C.Proofs.NiJpegBlockCtx
import NANO.C.Proofs.NiJpegBlockDcRefine
import NANO.C.Proofs.NiJpegBlockDcMatch
import NANO.C.Proofs.NiJpegBlockFacts
import NANO.C.Proofs.NiJpegBlockBridge

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 200000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Concrete pre-state invariant for one block body run. -/
structure JpegBlockInv (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (c base qtbl dcTbl acTbl : Nat)
    (infoPtr blockPtr declkPtr tmpPtr brPtr : Nat)
    (s : State) (dj : DJ) : Type where
  ctx : JpegBlockCtx
  hst : ctx.st = st
  hent : ctx.ent = ent
  hes : ctx.esize = esize
  hc : ctx.c = c
  hqtbl : ctx.qtbl = qtbl
  hdc : ctx.dcTbl = dcTbl
  hac : ctx.acTbl = acTbl
  stage : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj
  hw : JpegRangeWrapped dj.blocks base
  hr : DcSignedRanges dj c

/-- Post-state correspondence after a successful `jpegDecodeBlock`. -/
structure JpegBlockPost (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (c base qtbl dcTbl acTbl : Nat)
    (infoPtr blockPtr declkPtr tmpPtr brPtr : Nat)
    (s0 s : State) (dj' : DJ) : Type where
  ctx : JpegBlockCtx
  hst : ctx.st = st
  hent : ctx.ent = ent
  hes : ctx.esize = esize
  hc : ctx.c = c
  hqtbl : ctx.qtbl = qtbl
  hdc : ctx.dcTbl = dcTbl
  hac : ctx.acTbl = acTbl
  stage : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj'
  hl37 : s.locals 37 = some (.int ⟨64, false⟩ base)
  hl36 : s.locals 36 = s0.locals 36
  hlow : ∀ j, j < 19 → j ≠ 4 → s.locals j = s0.locals j
  hmem : ∀ a, a ≠ blockPtr → a ≠ brPtr → a ≠ declkPtr → a ≠ tmpPtr →
    s.mem a = s0.mem a

/-- The component-general DC statement equals the selected concrete DC body. -/
theorem niJpegDecodeDcStmtG_pred_eq_dcStmtOfNat (c : Nat)
    (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    niJpegDecodeDcStmtG (dcPredLocal c) = dcStmtOfNat c := by
  rcases hc with h | h | h
  · subst c
    show niJpegDecodeDcStmtG 22 = niJpegDecodeDcStmtC0
    rw [niJpegDecodeDcStmtG_22]
    rfl
  · subst c
    show niJpegDecodeDcStmtG 23 = niJpegDecodeDcStmtC1
    rw [niJpegDecodeDcStmtG_23]
  · subst c
    show niJpegDecodeDcStmtG 24 = niJpegDecodeDcStmtC2
    rw [niJpegDecodeDcStmtG_24]

/-- `jpegDecodeDc` for the zeroed block is wrapped on its 64-word range. -/
theorem jpegRangeWrapped_zeroDJ (dj : DJ) (base : Nat) :
    JpegRangeWrapped (jpegZeroDJ dj base).blocks base := by
  rw [jpegZeroDJ_blocks]
  exact jpegZeroedBlocks_wrapped dj base

/-- Signed DC ranges carry over to the zeroed block (predictors unchanged). -/
theorem dcSignedRanges_zeroDJ (dj : DJ) (c base : Nat)
    (hr : DcSignedRanges dj c) :
    DcSignedRanges (jpegZeroDJ dj base) c := by
  have hpdZ : jpegPd (jpegZeroDJ dj base) c = jpegPd dj c := by
    simp [jpegPd, jpegZeroDJ]
  refine ⟨?_, ?_, ?_⟩
  · simpa [hpdZ] using hr.pdRange
  · intro e h1 h2
    simpa [hpdZ] using hr.sumRange e h1 h2
  · intro e h1 h2 q hq0 hq1
    simpa [hpdZ] using hr.prodRange e h1 h2 q hq0 hq1

/-! ### Generic local-frame preservation -/

def stmtNoSetAt (k : Nat) : Stmt → Prop
  | .skip => True
  | .set i _ => i ≠ k
  | .store _ _ _ => True
  | .eval _ => True
  | .call d _ _ => d ≠ some k
  | .seq a b => stmtNoSetAt k a ∧ stmtNoSetAt k b
  | .ite _ a b => stmtNoSetAt k a ∧ stmtNoSetAt k b
  | .loop a b => stmtNoSetAt k a ∧ stmtNoSetAt k b
  | .brk => True
  | .cont => True
  | .ret _ => True

private theorem res_bind_ok_g {α β : Type} (x : Res α) (f : α → Res β) {r : β}
    (h : x.bind f = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x <;> simp_all

theorem execStmt_locals_preserve_at (p : Prog) (k : Nat) :
    ∀ n (s : State) (st : Stmt), stmtNoSetAt k st →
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
          rcases res_bind_ok_g _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o
          subst s'
          have hi : i ≠ k := h
          by_cases hki : k = i
          · subst i
            exact (hi rfl).elim
          · simp [Locals.upd, hki]
      | store ty a e =>
          simp only [execStmt] at hres
          rcases res_bind_ok_g _ _ hres with ⟨pa, hpa, hres1⟩
          rcases res_bind_ok_g _ _ hres1 with ⟨v, hv, hres2⟩
          rcases res_bind_ok_g _ _ hres2 with ⟨u, hu, hres3⟩
          rcases res_bind_ok_g _ _ hres3 with ⟨m, hm, hres4⟩
          simp at hres4
          rcases hres4 with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | eval e =>
          simp only [execStmt] at hres
          rcases res_bind_ok_g _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | call d f args =>
          have hd : d ≠ some k := h
          simp only [execStmt] at hres
          rcases res_bind_ok_g _ _ hres with ⟨vs, hvs, hres1⟩
          cases hf : p f with
          | none => simp [hf] at hres1
          | some fn =>
              by_cases hlen : fn.params.length = vs.length
              · simp [hf, hlen] at hres1
                rcases res_bind_ok_g _ _ hres1 with ⟨r, hr, hres2⟩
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
                              intro hk
                              apply hd
                              simp [hk]
                            by_cases hkdd : k = dd
                            · subst dd
                              exact (hdd rfl).elim
                            · simp [Locals.upd, hkdd]
              · simp [hf, hlen] at hres1
      | seq a b =>
          have ha : stmtNoSetAt k a := h.1
          have hb : stmtNoSetAt k b := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok_g _ _ hres with ⟨r1, h1, hres1⟩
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
          have ha : stmtNoSetAt k a := h.1
          have hb : stmtNoSetAt k b := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok_g _ _ hres with ⟨vc, hvc, hres1⟩
          rcases res_bind_ok_g _ _ hres1 with ⟨bc, hbc, hres2⟩
          cases bc
          · simp at hres2
            exact ih s b hb o s' hres2
          · simp at hres2
            exact ih s a ha o s' hres2
      | loop body step =>
          have hbody : stmtNoSetAt k body := h.1
          have hstep : stmtNoSetAt k step := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok_g _ _ hres with ⟨r1, h1, hres1⟩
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
              rcases res_bind_ok_g _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hp2 := ih s1 step hstep o2 s2 h2
              cases o2 with
              | normal =>
                  rw [ih s2 (.loop body step) h o s' hres2, hp2, hp1]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
          | cont =>
              rcases res_bind_ok_g _ _ hres1 with ⟨r2, h2, hres2⟩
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
              rcases res_bind_ok_g _ _ hres with ⟨v, hv, hres'⟩
              simp at hres'
              rcases hres' with ⟨ho, hs⟩
              subst o
              subst s'
              rfl


theorem exs_locals_preserve_at {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State}
    (h : ExS p s st o s') (k : Nat) (hno : stmtNoSetAt k st) :
    s'.locals k = s.locals k := by
  obtain ⟨K, hK⟩ := h
  exact execStmt_locals_preserve_at p k (K + 10) s st hno o s' (hK (K + 10) (by omega))



/-! ### Spec-side length and global wrapped-block preservation -/

/-- All words of a block list are already fixed points of the signed i16 wrap. -/
def JpegBlocksWrapped (ws : List Int) : Prop :=
  ∀ i, i < ws.length → ws.getD i 0 = jpegWrapI16 (ws.getD i 0)

theorem jpegBlocksWrapped_set (ws : List Int) (hw : JpegBlocksWrapped ws)
    (i : Nat) (v : Int) (hv : v = jpegWrapI16 v) :
    JpegBlocksWrapped (ws.set i v) := by
  intro j hj
  rw [List.length_set] at hj
  by_cases hji : j = i
  · subst j
    by_cases hi : i < ws.length
    · rw [list_getD_set_eq ws i v 0 hi]
      exact hv
    · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hi)]
      exact hw i hj
  · rw [list_getD_set_ne ws i j v 0 hji]
    exact hw j hj

theorem jpegBlocksWrapped_replicate_zero (n : Nat) :
    JpegBlocksWrapped (List.replicate n (0 : Int)) := by
  intro i hi
  simp [List.getD_eq_getElem?_getD, hi, jpegWrapI16_zero]

theorem jpegRangeWrapped_of_blocksWrapped (ws : List Int) (base : Nat)
    (hlen : base + 64 ≤ ws.length) (hw : JpegBlocksWrapped ws) :
    JpegRangeWrapped ws base := by
  intro i hi
  exact hw (base + i) (by omega)

theorem jpegZeroAt_getD_outside (ws : List Int) (n base i : Nat)
    (h : i < base ∨ base + n ≤ i) :
    (jpegZeroAt ws base n).getD i 0 = ws.getD i 0 := by
  revert ws base i
  induction n with
  | zero =>
      intro ws base i h
      rfl
  | succ n ih =>
      intro ws base i h
      simp only [jpegZeroAt]
      have hne : i ≠ base := by omega
      have h' : i < base + 1 ∨ (base + 1) + n ≤ i := by omega
      rw [ih (ws.set base 0) (base + 1) i h']
      exact list_getD_set_ne ws base i 0 0 hne

theorem jpegZeroedBlocks_blocksWrapped (dj : DJ) (base : Nat)
    (hw : JpegBlocksWrapped dj.blocks) :
    JpegBlocksWrapped (jpegZeroedBlocks dj base) := by
  intro i hi
  rw [jpegZeroedBlocks_length] at hi
  have hz : jpegZeroedBlocks dj base = jpegZeroAt dj.blocks base 64 := by
    rw [jpegZeroedBlocks, jpegZeroAt_eq_foldl]
  rw [hz]
  by_cases h1 : i < base
  · rw [jpegZeroAt_getD_outside dj.blocks 64 base i (Or.inl h1)]
    exact hw i hi
  · by_cases h2 : base + 64 ≤ i
    · rw [jpegZeroAt_getD_outside dj.blocks 64 base i (Or.inr h2)]
      exact hw i hi
    · rw [jpegZeroAt_range dj.blocks base 64 i (by omega) (by omega), jpegWrapI16_zero]

private theorem dc_ok_of_guard {p : Prop} [Decidable p] {a b : DJ}
    (h : (if p then Except.error (13 : Nat) else Except.ok a) = Except.ok b) : a = b := by
  split at h
  · contradiction
  exact Except.ok.inj h

theorem jpegDecodeDc_ok_props (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (dj : DJ) (c base qtbl dcTbl : Nat) (dj' : DJ)
    (h : jpegDecodeDc st ent esize dj c base qtbl dcTbl = .ok dj') :
    dj'.blocks.length = dj.blocks.length ∧ dj'.dec = dj.dec ∧
      (JpegBlocksWrapped dj.blocks → JpegBlocksWrapped dj'.blocks) := by
  unfold jpegDecodeDc at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExcept.throw, MonadExceptOf.throw] at h
  cases hH : jpegHuffDecode ent esize st dcTbl dj.br with
  | none => simp [hH] at h
  | some p =>
    rcases p with ⟨sym, br1⟩
    simp only [hH] at h
    by_cases hgt : sym > 11
    · simp [hgt] at h
    · simp only [hgt, ite_false] at h
      by_cases h0 : sym = 0
      · simp [h0] at h
        apply dc_ok_of_guard at h
        subst dj'
        refine ⟨?_, ?_, ?_⟩
        · split_ifs <;> simp [List.length_set]
        · split_ifs <;> simp
        · intro hw
          split_ifs <;> exact jpegBlocksWrapped_set dj.blocks hw base _
            (jpegWrapI16_idem _).symm
      · simp only [h0, ite_false] at h
        cases hG : jpegGetBits ent esize sym br1 with
        | none => simp [hG] at h
        | some q =>
          rcases q with ⟨bval, br2⟩
          simp only [hG] at h
          apply dc_ok_of_guard at h
          subst dj'
          refine ⟨?_, ?_, ?_⟩
          · split_ifs <;> simp [List.length_set]
          · split_ifs <;> simp
          · intro hw
            split_ifs <;> exact jpegBlocksWrapped_set dj.blocks hw base _
              (jpegWrapI16_idem _).symm

theorem jpegDecodeDc_ok_lengths (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (dj : DJ) (c base qtbl dcTbl : Nat) (dj' : DJ)
    (h : jpegDecodeDc st ent esize dj c base qtbl dcTbl = .ok dj') :
    dj'.blocks.length = dj.blocks.length ∧ dj'.dec.length = dj.dec.length := by
  obtain ⟨hb, hd, _⟩ := jpegDecodeDc_ok_props st ent esize dj c base qtbl dcTbl dj' h
  exact ⟨hb, congrArg List.length hd⟩

theorem jpegDecodeDc_ok_blocksWrapped (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (dj : DJ) (c base qtbl dcTbl : Nat) (dj' : DJ)
    (h : jpegDecodeDc st ent esize dj c base qtbl dcTbl = .ok dj')
    (hw : JpegBlocksWrapped dj.blocks) :
    JpegBlocksWrapped dj'.blocks :=
  (jpegDecodeDc_ok_props st ent esize dj c base qtbl dcTbl dj' h).2.2 hw

theorem jpegAcLoop_ok_props (st : JpegSt) (ent : List UInt8) (esize qtbl base acTbl : Nat)
    (fuel k : Nat) (dj dj' : DJ)
    (h : jpegAcLoop st ent esize qtbl base acTbl fuel k dj = .ok dj') :
    dj'.blocks.length = dj.blocks.length ∧ dj'.dec = dj.dec ∧
      (JpegBlocksWrapped dj.blocks → JpegBlocksWrapped dj'.blocks) := by
  induction fuel generalizing k dj dj' with
  | zero =>
      rw [jpegAcLoop_zero] at h
      cases h
  | succ n ih =>
      rw [jpegAcLoop_succ] at h
      by_cases hk : k ≥ 64
      · rw [if_pos hk] at h
        simp only [Except.ok.injEq] at h
        subst dj'
        exact ⟨rfl, rfl, fun hw => hw⟩
      · rw [if_neg hk] at h
        cases hH : jpegHuffDecode ent esize st acTbl dj.br with
        | none =>
            rw [hH] at h
            simp at h
        | some p =>
            rcases p with ⟨sym, br⟩
            rw [hH] at h
            simp only at h
            by_cases hs0 : sym = 0
            · rw [if_pos hs0] at h
              simp only [Except.ok.injEq] at h
              subst dj'
              exact ⟨rfl, rfl, fun hw => hw⟩
            · rw [if_neg hs0] at h
              by_cases hz : sym = 0xF0
              · rw [if_pos hz] at h
                have hp := ih (k + 16) { dj with br := br } dj' h
                refine ⟨?_, ?_, ?_⟩
                · exact hp.1
                · exact hp.2.1
                · intro hw
                  exact hp.2.2 hw
              · rw [if_neg hz] at h
                by_cases hbad : (let run := sym / 16
                    let sz := sym % 16
                    let k := k + run
                    k ≥ 64 ∨ sz = 0 ∨ sz > 10)
                · rw [if_pos hbad] at h
                  simp at h
                · rw [if_neg hbad] at h
                  cases hG : jpegGetBits ent esize (sym % 16) br with
                  | none =>
                      rw [hG] at h
                      simp at h
                  | some q =>
                      rcases q with ⟨bval, br2⟩
                      rw [hG] at h
                      simp only at h
                      let k1 := k + sym / 16
                      let dj2 : DJ :=
                        { dj with
                          br := br2
                          blocks := dj.blocks.set (base + jpegZigzagAt k1)
                            (jpegWrapI16 (jpegExtend bval (sym % 16) *
                              ((st.quant.getD qtbl []).getD k1 0 : Int))) }
                      have hp := ih (k1 + 1) dj2 dj' h
                      refine ⟨?_, ?_, ?_⟩
                      · rw [hp.1]
                        dsimp [dj2]
                        rw [List.length_set]
                      · simpa [dj2] using hp.2.1
                      · intro hw
                        apply hp.2.2
                        dsimp [dj2]
                        exact jpegBlocksWrapped_set dj.blocks hw (base + jpegZigzagAt k1) _
                          (jpegWrapI16_idem _).symm

theorem jpegAcLoop_ok_lengths (st : JpegSt) (ent : List UInt8) (esize qtbl base acTbl : Nat)
    (fuel k : Nat) (dj dj' : DJ)
    (h : jpegAcLoop st ent esize qtbl base acTbl fuel k dj = .ok dj') :
    dj'.blocks.length = dj.blocks.length ∧ dj'.dec.length = dj.dec.length := by
  obtain ⟨hb, hd, _⟩ := jpegAcLoop_ok_props st ent esize qtbl base acTbl fuel k dj dj' h
  exact ⟨hb, congrArg List.length hd⟩

theorem jpegAcLoop_ok_blocksWrapped (st : JpegSt) (ent : List UInt8)
    (esize qtbl base acTbl : Nat) (fuel k : Nat) (dj dj' : DJ)
    (h : jpegAcLoop st ent esize qtbl base acTbl fuel k dj = .ok dj')
    (hw : JpegBlocksWrapped dj.blocks) :
    JpegBlocksWrapped dj'.blocks :=
  (jpegAcLoop_ok_props st ent esize qtbl base acTbl fuel k dj dj' h).2.2 hw

/-- A successful block decode preserves both block and decoded-buffer lengths. -/
theorem jpegDecodeBlock_ok_lengths (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (dj : DJ) (c base qtbl dcTbl acTbl : Nat) (dj' : DJ)
    (h : jpegDecodeBlock st ent esize dj c base qtbl dcTbl acTbl = .ok dj') :
    dj'.blocks.length = dj.blocks.length ∧ dj'.dec.length = dj.dec.length := by
  rw [jpegDecodeBlock_eq_stages] at h
  cases hDc : jpegDecodeDc st ent esize (jpegZeroDJ dj base) c base qtbl dcTbl with
  | error e =>
      rw [hDc] at h
      simp at h
  | ok djDc =>
      rw [hDc] at h
      dsimp only at h
      cases hAc : jpegAcLoop st ent esize qtbl base acTbl 128 1 djDc with
      | error e =>
          rw [hAc] at h
          simp at h
      | ok djAc =>
          rw [hAc] at h
          simp only [Except.ok.injEq] at h
          subst dj'
          obtain ⟨hbDc, hdDc, _⟩ :=
            jpegDecodeDc_ok_props st ent esize (jpegZeroDJ dj base) c base qtbl dcTbl djDc hDc
          obtain ⟨hbAc, hdAc, _⟩ :=
            jpegAcLoop_ok_props st ent esize qtbl base acTbl 128 1 djDc djAc hAc
          constructor
          · show djAc.blocks.length = dj.blocks.length
            calc
              djAc.blocks.length = djDc.blocks.length := hbAc
              _ = (jpegZeroDJ dj base).blocks.length := hbDc
              _ = dj.blocks.length := by rw [jpegZeroDJ_blocks, jpegZeroedBlocks_length]
          · dsimp only
            rw [foldl_range_set_length_u8]
            calc
              djAc.dec.length = djDc.dec.length := congrArg List.length hdAc
              _ = dj.dec.length := by rw [hdDc, jpegZeroDJ_dec]

/-- A successful block decode preserves the global "every word is already
    i16-wrapped" invariant. -/
theorem jpegDecodeBlock_ok_preserves_global_wrap (st : JpegSt) (ent : List UInt8)
    (esize : Nat) (dj : DJ) (c base qtbl dcTbl acTbl : Nat) (dj' : DJ)
    (h : jpegDecodeBlock st ent esize dj c base qtbl dcTbl acTbl = .ok dj')
    (hw : JpegBlocksWrapped dj.blocks) :
    JpegBlocksWrapped dj'.blocks := by
  rw [jpegDecodeBlock_eq_stages] at h
  cases hDc : jpegDecodeDc st ent esize (jpegZeroDJ dj base) c base qtbl dcTbl with
  | error e =>
      rw [hDc] at h
      simp at h
  | ok djDc =>
      rw [hDc] at h
      dsimp only at h
      cases hAc : jpegAcLoop st ent esize qtbl base acTbl 128 1 djDc with
      | error e =>
          rw [hAc] at h
          simp at h
      | ok djAc =>
          rw [hAc] at h
          simp only [Except.ok.injEq] at h
          subst dj'
          have hwZ : JpegBlocksWrapped (jpegZeroDJ dj base).blocks :=
            jpegZeroedBlocks_blocksWrapped dj base hw
          have hwDc : JpegBlocksWrapped djDc.blocks :=
            (jpegDecodeDc_ok_props st ent esize (jpegZeroDJ dj base)
              c base qtbl dcTbl djDc hDc).2.2 hwZ
          have hwAc : JpegBlocksWrapped djAc.blocks :=
            (jpegAcLoop_ok_props st ent esize qtbl base acTbl 128 1 djDc djAc hAc).2.2 hwDc
          simpa using hwAc

/-- The block body never writes caller local 36. -/
theorem jpegBlockBody_noSet36 (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    stmtNoSetAt 36 (jpegBlockBodyWith (dcStmtOfNat c)) := by
  rcases hc with h | h | h
  · subst c
    simp [dcRangeGate, stmtNoSetAt, jpegBlockBodyWith, niJpegDecodePrologueAux, dcStmtOfNat,
      niJpegDecodeDcStmtC0, dcStmtListC0, dcInnerStmtC0, jpegIdctCallStmt,
      Gen.ni_jpeg_decode_into_loop0, Gen.ni_jpeg_decode_into_loop1]
  · subst c
    simp [dcRangeGate, stmtNoSetAt, jpegBlockBodyWith, niJpegDecodePrologueAux, dcStmtOfNat,
      niJpegDecodeDcStmtC1, dcStmtListC1, dcInnerStmtC1, jpegIdctCallStmt,
      Gen.ni_jpeg_decode_into_loop0, Gen.ni_jpeg_decode_into_loop1]
  · subst c
    simp [dcRangeGate, stmtNoSetAt, jpegBlockBodyWith, niJpegDecodePrologueAux, dcStmtOfNat,
      niJpegDecodeDcStmtC2, dcStmtListC2, dcInnerStmtC2, jpegIdctCallStmt,
      Gen.ni_jpeg_decode_into_loop0, Gen.ni_jpeg_decode_into_loop1]

theorem jpegBlockBody_noSet27 (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    stmtNoSetAt 27 (jpegBlockBodyWith (dcStmtOfNat c)) := by
  rcases hc with h | h | h
  · subst c
    simp [dcRangeGate, stmtNoSetAt, jpegBlockBodyWith, niJpegDecodePrologueAux, dcStmtOfNat,
      niJpegDecodeDcStmtC0, dcStmtListC0, dcInnerStmtC0, jpegIdctCallStmt,
      Gen.ni_jpeg_decode_into_loop0, Gen.ni_jpeg_decode_into_loop1]
  · subst c
    simp [dcRangeGate, stmtNoSetAt, jpegBlockBodyWith, niJpegDecodePrologueAux, dcStmtOfNat,
      niJpegDecodeDcStmtC1, dcStmtListC1, dcInnerStmtC1, jpegIdctCallStmt,
      Gen.ni_jpeg_decode_into_loop0, Gen.ni_jpeg_decode_into_loop1]
  · subst c
    simp [dcRangeGate, stmtNoSetAt, jpegBlockBodyWith, niJpegDecodePrologueAux, dcStmtOfNat,
      niJpegDecodeDcStmtC2, dcStmtListC2, dcInnerStmtC2, jpegIdctCallStmt,
      Gen.ni_jpeg_decode_into_loop0, Gen.ni_jpeg_decode_into_loop1]

/-- The concrete block refinement theorem: normal success or an error return
    matching `jpegDecodeBlock`. -/
private theorem jpeg_block_body_spec_core
    (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (c base qtbl dcTbl acTbl : Nat)
    (infoPtr blockPtr declkPtr tmpPtr brPtr : Nat)
    (s : State) (dj : DJ)
    (hInv : JpegBlockInv st ent esize c base qtbl dcTbl acTbl
      infoPtr blockPtr declkPtr tmpPtr brPtr s dj) :
    match jpegDecodeBlock st ent esize dj c base qtbl dcTbl acTbl with
    | .ok dj' =>
        ∃ s' : State,
          ∃ post : JpegBlockPost st ent esize c base qtbl dcTbl acTbl
            infoPtr blockPtr declkPtr tmpPtr brPtr s s' dj',
            post.ctx = hInv.ctx ∧ post.stage.bi = hInv.stage.bi ∧
            ExS Gen.prog s (jpegBlockBodyWith (dcStmtOfNat c)) .normal s'
    | .error e =>
        ∃ s' : State,
          ExS Gen.prog s (jpegBlockBodyWith (dcStmtOfNat c))
            (.ret (some (.int ⟨32, true⟩ e))) s' := by
  rcases hInv with ⟨ctx, hst, hent, hes, hc, hqtbl, hdc, hac, hstage, hw, hr⟩
  subst st; subst ent; subst esize; subst c; subst qtbl; subst dcTbl; subst acTbl
  rw [jpegDecodeBlock_eq_stages]
  let blk := jpegBlockWordsBytes dj.blocks
  let s1 := jpegBlockSet37State s base
  have hSet37 : ExS Gen.prog s (.set 37 jpegBlockBaseExpr) .normal s1 :=
    jpegBlock_set37_exs ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj hstage
  have hl5_1 : s1.locals 5 = some (.ptr blockPtr 0) := by
    rw [jpegBlock_set37_state_locals_ne s base 5 (by decide)]
    exact hstage.hl5
  have hl37_1 : s1.locals 37 = some (.int ⟨64, false⟩ base) :=
    jpegBlock_set37_state_locals37 s base
  have hro_1 : s1.ro = false := hstage.hro
  have hmB_1 : s1.mem blockPtr = some blk := hstage.hblocks
  have hlenB : (base + 64) * 2 ≤ blk.length := by
    dsimp [blk]
    rw [jpegBlockWordsBytes_length]
    have := hstage.hbaseLen
    omega
  let sZ := mcuPostZero s base blockPtr blk
  have hZeroStage : ExS Gen.prog s1
      (.seq (.set 26 (.const (.int ⟨32, false⟩ 0))) Gen.ni_jpeg_decode_into_loop0)
      .normal sZ := by
    simpa [sZ, mcuPostZero, s1, jpegBlockSet37State] using
      (jpeg_zero_stage_exs s1 blockPtr base blk hl5_1 hl37_1 hro_1 hmB_1 hlenB
        hstage.hbase64)
  have hstageZ : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr
      sZ (jpegZeroDJ dj base) := by
    simpa [sZ, blk] using stage_after_zero ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj hstage
  have hl37Z : sZ.locals 37 = some (.int ⟨64, false⟩ base) :=
    mcuPostZero_locals37 s base blockPtr blk
  have hwZ : JpegRangeWrapped (jpegZeroDJ dj base).blocks base :=
    jpegRangeWrapped_zeroDJ dj base
  have hrZ : DcSignedRanges (jpegZeroDJ dj base) ctx.c :=
    dcSignedRanges_zeroDJ dj ctx.c base hr
  cases hDcSpec : jpegDecodeDc ctx.st ctx.ent ctx.esize (jpegZeroDJ dj base)
      ctx.c base ctx.qtbl ctx.dcTbl with
  | error e =>
      dsimp only
      have hDcRes := ni_jpeg_dc_stage_match ctx base infoPtr blockPtr brPtr declkPtr tmpPtr
        sZ (jpegZeroDJ dj base) hstageZ hl37Z hwZ hrZ
      simp only [hDcSpec] at hDcRes
      obtain ⟨_, sDcErr, hDcErrG⟩ := hDcRes
      have hDcErr : ExS Gen.prog sZ (dcStmtOfNat ctx.c)
          (.ret (some (.int ⟨32, true⟩ e))) sDcErr := by
        simpa [niJpegDecodeDcStmtG_pred_eq_dcStmtOfNat ctx.c hstage.hcCases] using hDcErrG
      have hRest : ExS Gen.prog sZ
          (.seq (dcStmtOfNat ctx.c)
            (.seq (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
              Gen.ni_jpeg_decode_into_loop1) jpegIdctCallStmt))
          (.ret (some (.int ⟨32, true⟩ e))) sDcErr :=
        ExS.seq_ret hDcErr
      have hZeroRest := ExS.seq hZeroStage hRest
      have hBody : ExS Gen.prog s (jpegBlockBodyWith (dcStmtOfNat ctx.c))
          (.ret (some (.int ⟨32, true⟩ e))) sDcErr := by
        simpa [jpegBlockBodyWith, niJpegDecodePrologueAux] using ExS.seq hSet37 hZeroRest
      exact ⟨sDcErr, hBody⟩
  | ok djDc =>
      dsimp only
      have hDcRes := ni_jpeg_dc_stage_match ctx base infoPtr blockPtr brPtr declkPtr tmpPtr
        sZ (jpegZeroDJ dj base) hstageZ hl37Z hwZ hrZ
      simp only [hDcSpec] at hDcRes
      obtain ⟨sDc, hDcExsG, hStageDcP, hlowDc, hmemDc, hwDc, hl37Dc⟩ := hDcRes
      obtain ⟨iDc⟩ := hStageDcP
      have hDcExs : ExS Gen.prog sZ (dcStmtOfNat ctx.c) .normal sDc := by
        simpa [niJpegDecodeDcStmtG_pred_eq_dcStmtOfNat ctx.c hstage.hcCases] using hDcExsG
      have hlowDc' : ∀ j, j < 19 → j ≠ 4 → sDc.locals j = s.locals j := by
        intro j hj hj4
        rw [hlowDc j hj]
        exact mcuPostZero_locals_ne s base blockPtr blk j
          (by omega) (by omega)
      have hmemDc' : ∀ a, a ≠ blockPtr → a ≠ brPtr → sDc.mem a = s.mem a := by
        intro a haB haR
        rw [hmemDc a haB haR]
        exact mcuPostZero_mem_ne s base blockPtr blk a haB
      let sA : State := { sDc with locals := sDc.locals.upd 26 (.int ⟨32, false⟩ 1) }
      let iA : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr sA djDc :=
        stage_set26 ctx base infoPtr blockPtr brPtr declkPtr tmpPtr sDc djDc iDc
      have hl26A : sA.locals 26 = some (.int ⟨32, false⟩ 1) :=
        upd_self_val (l := sDc.locals) 26 (.int ⟨32, false⟩ 1)
      have hl37A : sA.locals 37 = some (.int ⟨64, false⟩ base) := by
        show (sDc.locals.upd 26 (.int ⟨32, false⟩ 1)) 37 = _
        rw [upd_ne_val 26 37 (.int ⟨32, false⟩ 1) (by decide)]
        exact hl37Dc
      let hAcInv0 := acDoneInv_of_stage ctx base infoPtr blockPtr brPtr declkPtr tmpPtr
        sA djDc iA hl26A hl37A
      have hAcRes := ni_jpeg_decode_ac_loop_spec_frame ctx.st ctx.ent ctx.esize
        ctx.qtbl base ctx.acTbl ctx.c infoPtr blockPtr brPtr sA djDc hAcInv0
      cases hAcSpec : jpegAcLoop ctx.st ctx.ent ctx.esize ctx.qtbl base ctx.acTbl 128 1 djDc with
      | error e =>
          rw [hAcSpec] at hAcRes
          dsimp only
          obtain ⟨sAcErr, hAcErr⟩ := hAcRes
          have hSet26 : ExS Gen.prog sDc
              (.set 26 (.const (.int ⟨32, false⟩ 1))) .normal sA :=
            ExS.set (EvE.const _)
          have hAcSeq : ExS Gen.prog sDc
              (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
                Gen.ni_jpeg_decode_into_loop1)
              (.ret (some (.int ⟨32, true⟩ e))) sAcErr :=
            ExS.seq hSet26 hAcErr
          have hAcRest : ExS Gen.prog sDc
              (.seq (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
                Gen.ni_jpeg_decode_into_loop1) jpegIdctCallStmt)
              (.ret (some (.int ⟨32, true⟩ e))) sAcErr :=
            ExS.seq_ret hAcSeq
          have hDcRest : ExS Gen.prog sZ
              (.seq (dcStmtOfNat ctx.c)
                (.seq (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
                  Gen.ni_jpeg_decode_into_loop1) jpegIdctCallStmt))
              (.ret (some (.int ⟨32, true⟩ e))) sAcErr :=
            ExS.seq hDcExs hAcRest
          have hZeroRest := ExS.seq hZeroStage hDcRest
          have hBody : ExS Gen.prog s (jpegBlockBodyWith (dcStmtOfNat ctx.c))
              (.ret (some (.int ⟨32, true⟩ e))) sAcErr := by
            simpa [jpegBlockBodyWith, niJpegDecodePrologueAux] using ExS.seq hSet37 hZeroRest
          exact ⟨sAcErr, hBody⟩
      | ok djAc =>
          rw [hAcSpec] at hAcRes
          dsimp only
          obtain ⟨kF, sAc, dF, hAcLoop, hlowAcA, h27A, hbdA, hoffA, htailA, hmemAcA⟩ := hAcRes
          have hbdEq : dF.inv.bd = ctx.bd := by
            rw [hbdA]
            unfold hAcInv0 acDoneInv_of_stage
            rfl
          have hoffEq : dF.inv.off = ctx.off := by
            rw [hoffA]
            unfold hAcInv0 acDoneInv_of_stage
            rfl
          have htailEq : dF.inv.tail = ctx.tail := by
            rw [htailA]
            unfold hAcInv0 acDoneInv_of_stage
            rfl
          have iAc : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr sAc djAc :=
            stageAc_of_ac ctx base infoPtr blockPtr brPtr declkPtr tmpPtr
              sA sAc djDc djAc kF iA dF hlowAcA h27A hmemAcA hbdEq hoffEq htailEq
          have hWrap := jpegAcLoop_wrapped ctx.st ctx.ent ctx.esize ctx.qtbl base
            ctx.acTbl 128 1 djDc iDc.hbaseLen hwDc
          simp only [hAcSpec] at hWrap
          obtain ⟨hwAc, hblocksLenAc⟩ := hWrap
          let blkAc := jpegBlockWordsBytes djAc.blocks
          obtain ⟨inpSpec, hinpDef⟩ : ∃ x : List Int,
              (List.range 64).map (fun i => djAc.blocks.getD (base + i) 0) = x := ⟨_, rfl⟩
          obtain ⟨outSpec, houtDef⟩ : ∃ x : List UInt8, jpegIdct inpSpec = x := ⟨_, rfl⟩
          obtain ⟨decSpec, hdecDef⟩ : ∃ x : List UInt8,
              (List.range 64).foldl (fun b i => b.set (base + i) (outSpec.getD i 0)) djAc.dec = x :=
            ⟨_, rfl⟩
          let djSpec : DJ := { djAc with dec := decSpec }
          have hwordsEq : jpegWords16 blkAc (base * 2) = inpSpec :=
            (jpegWords16_eq_range_getD djAc.blocks base hblocksLenAc hwAc).trans hinpDef
          obtain ⟨tmpblk, hTmem, hTlen⟩ := iAc.htmp
          have hiblen : base * 2 + 128 ≤ blkAc.length := by
            dsimp [blkAc]
            rw [jpegBlockWordsBytes_length]
            omega
          have hoblen : base + 64 ≤ djAc.dec.length := iAc.hdeclen
          obtain ⟨sIb, hIdctBody, hmemIb, _hroIb⟩ :=
            ni_jpeg_idct_block_offset_exs sAc.mem sAc.ro blockPtr declkPtr tmpPtr
              (base * 2) base blkAc djAc.dec tmpblk hiblen hoblen hTlen
              iAc.hBlkNeDec iAc.hBlkNeTmp iAc.hDecNeTmp
              iAc.hblocks iAc.hdec hTmem iAc.hro
          have hIdctCall : ExS Gen.prog sAc jpegIdctCallStmt .normal
              (mcuBlockFinal sAc sIb) := by
            exact jpeg_idct_call_exs sAc blockPtr declkPtr tmpPtr base blkAc djAc.dec tmpblk
              iAc.hl5 iAc.hl6 iAc.hl7 dF.inv.hl37 iAc.hro
              iAc.hblocks iAc.hdec hTmem (by omega : (base + 64) * 2 ≤ blkAc.length) hoblen (by omega : 512 ≤ tmpblk.length)
              sIb hIdctBody
          let sFinal : State := mcuBlockFinal sAc sIb
          have hSet26 : ExS Gen.prog sDc
              (.set 26 (.const (.int ⟨32, false⟩ 1))) .normal sA :=
            ExS.set (EvE.const _)
          have hAcStage : ExS Gen.prog sDc
              (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
                Gen.ni_jpeg_decode_into_loop1) .normal sAc :=
            ExS.seq hSet26 hAcLoop
          have hAcIdct : ExS Gen.prog sDc
              (.seq (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
                Gen.ni_jpeg_decode_into_loop1) jpegIdctCallStmt) .normal sFinal :=
            ExS.seq hAcStage hIdctCall
          have hDcAcIdct : ExS Gen.prog sZ
              (.seq (dcStmtOfNat ctx.c)
                (.seq (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
                  Gen.ni_jpeg_decode_into_loop1) jpegIdctCallStmt)) .normal sFinal :=
            ExS.seq hDcExs hAcIdct
          have hZeroAll := ExS.seq hZeroStage hDcAcIdct
          have hBody : ExS Gen.prog s (jpegBlockBodyWith (dcStmtOfNat ctx.c))
              .normal sFinal := by
            simpa [jpegBlockBodyWith, niJpegDecodePrologueAux] using ExS.seq hSet37 hZeroAll
          obtain ⟨encTmp, hencDef⟩ : ∃ x : List UInt8,
              jpegEncodeI64 (jpegIdctTmpList (jpegWords16 blkAc (base * 2))) = x := ⟨_, rfl⟩
          obtain ⟨patch, hpatchDef⟩ : ∃ x : List UInt8,
              jpegPatch djAc.dec base (jpegIdct (jpegWords16 blkAc (base * 2))) = x := ⟨_, rfl⟩
          have hmemBlock : sFinal.mem blockPtr = sAc.mem blockPtr := by
            change sIb.mem blockPtr = sAc.mem blockPtr
            rw [hmemIb]
            rw [Mem.upd_ne _ _ iAc.hBlkNeDec, Mem.upd_ne _ _ iAc.hBlkNeTmp]
          have hPatchEq : jpegIdct (jpegWords16 blkAc (base * 2)) = outSpec := by
            rw [hwordsEq, houtDef]
          have hDecPatchEq : patch = decSpec := by
            rw [← hpatchDef]
            rw [hPatchEq]
            have hfold := dec_foldl_eq_patch djAc.dec outSpec base
              (by rw [← houtDef]; exact jpegIdct_length inpSpec) iAc.hdeclen
            exact hfold.symm.trans hdecDef
          have hmemDec : sFinal.mem declkPtr = some djSpec.dec := by
            have h1 : sFinal.mem declkPtr = some patch := by
              dsimp only [sFinal, mcuBlockFinal]
              rw [hmemIb, Mem.upd_same]
              exact congrArg some hpatchDef
            exact h1.trans (congrArg some hDecPatchEq)
          have hdeclen : base + 64 ≤ djSpec.dec.length := by
            change base + 64 ≤ decSpec.length
            rw [← hdecDef, foldl_range_set_length_u8]
            exact iAc.hdeclen
          have hmemTmp : sFinal.mem tmpPtr = some encTmp := by
            dsimp only [sFinal, mcuBlockFinal]
            rw [hmemIb]
            rw [Mem.upd_ne _ _ (Ne.symm iAc.hDecNeTmp), Mem.upd_same]
            exact congrArg some hencDef
          have htmpEncLen : encTmp.length = 512 := by
            rw [← hencDef]
            rw [jpegEncodeI64_length]
            simp [jpegIdctTmpList_length]
          have hmemInfo : sFinal.mem infoPtr = sAc.mem infoPtr := by
            change sIb.mem infoPtr = sAc.mem infoPtr
            rw [hmemIb]
            rw [Mem.upd_ne _ _ iAc.hInfoNeDec, Mem.upd_ne _ _ iAc.hInfoNeTmp]
          have hmemData : sFinal.mem ctx.bd = sAc.mem ctx.bd := by
            change sIb.mem ctx.bd = sAc.mem ctx.bd
            rw [hmemIb]
            rw [Mem.upd_ne _ _ (Ne.symm iAc.hDecNeBd), Mem.upd_ne _ _ (Ne.symm iAc.hTmpNeBd)]
          have hmemBr : sFinal.mem brPtr = sAc.mem brPtr := by
            change sIb.mem brPtr = sAc.mem brPtr
            rw [hmemIb]
            rw [Mem.upd_ne _ _ iAc.hBrNeDec, Mem.upd_ne _ _ iAc.hBrNeTmp]
          have hFinalStage : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr
              sFinal djSpec :=
            stage_of_idct ctx base infoPtr blockPtr brPtr declkPtr tmpPtr
              sAc sFinal djAc djSpec encTmp iAc
              rfl rfl rfl rfl rfl rfl rfl
              hmemBlock hmemDec hdeclen hmemTmp htmpEncLen hmemInfo hmemData hmemBr
          have hFinal37 : sFinal.locals 37 = some (.int ⟨64, false⟩ base) := by
            change sAc.locals 37 = some (.int ⟨64, false⟩ base)
            exact dF.inv.hl37
          have hlowFinal : ∀ j, j < 19 → j ≠ 4 →
              sFinal.locals j = s.locals j := by
            intro j hj hj4
            change sAc.locals j = s.locals j
            rw [hlowAcA j hj hj4]
            have hA : sA.locals j = sDc.locals j := by
              show (sDc.locals.upd 26 (.int ⟨32, false⟩ 1)) j = sDc.locals j
              exact upd_ne_val 26 j (.int ⟨32, false⟩ 1) (by omega)
            rw [hA]
            exact hlowDc' j hj hj4
          have hmemFinal : ∀ a, a ≠ blockPtr → a ≠ brPtr → a ≠ declkPtr →
              a ≠ tmpPtr → sFinal.mem a = s.mem a := by
            intro a haB haR haD haT
            have hmemSF : sFinal.mem a = sAc.mem a := by
              change sIb.mem a = sAc.mem a
              rw [hmemIb]
              rw [Mem.upd_ne _ _ haD, Mem.upd_ne _ _ haT]
            rw [hmemSF, hmemAcA a haB haR]
            have hA : sA.mem a = sDc.mem a := rfl
            rw [hA]
            exact hmemDc' a haB haR
          have hloc36 : sFinal.locals 36 = s.locals 36 := by
            rw [exs_locals_preserve_at hBody 36
              (jpegBlockBody_noSet36 ctx.c hstage.hcCases)]
          let post : JpegBlockPost ctx.st ctx.ent ctx.esize ctx.c base ctx.qtbl
              ctx.dcTbl ctx.acTbl infoPtr blockPtr declkPtr tmpPtr brPtr s sFinal djSpec := {
            ctx := ctx
            hst := rfl, hent := rfl, hes := rfl, hc := rfl, hqtbl := rfl, hdc := rfl, hac := rfl
            stage := hFinalStage
            hl37 := hFinal37
            hl36 := hloc36
            hlow := hlowFinal
            hmem := hmemFinal }
          have hOutRaw : jpegIdct
              ((List.range 64).map (fun i => djAc.blocks.getD (base + i) 0)) = outSpec := by
            rw [hinpDef, houtDef]
          have hRawEq : List.foldl
              (fun b i => b.set (base + i)
                ((jpegIdct ((List.range 64).map (fun i =>
                  djAc.blocks.getD (base + i) 0))).getD i 0))
              djAc.dec (List.range 64) = decSpec := by
            rw [hOutRaw]
            exact hdecDef
          rw [hRawEq]
          have hloc27 : sFinal.locals 27 = s.locals 27 :=
            exs_locals_preserve_at hBody 27
              (jpegBlockBody_noSet27 ctx.c hstage.hcCases)
          have hfin27 : sFinal.locals 27 = some (.int ⟨8, false⟩ hstage.bi) :=
            hloc27.trans hstage.hl27
          have hpost27 : sFinal.locals 27 = some (.int ⟨8, false⟩ post.stage.bi) :=
            post.stage.hl27
          have hopt : Option.some (Val.int ⟨8, false⟩ post.stage.bi) =
              Option.some (Val.int ⟨8, false⟩ hstage.bi) := hpost27.symm.trans hfin27
          have hval := Option.some.inj hopt
          let proj : Val → Nat := fun v => match v with | Val.int _ n => n | _ => 0
          have hnat := congrArg proj hval
          have hbiEq : post.stage.bi = hstage.bi := by simpa [proj] using hnat
          have hctxEq : post.ctx = ctx := rfl
          refine ⟨sFinal, post, ?_, ?_, hBody⟩
          · exact hctxEq
          · exact hbiEq



/-- Concrete block refinement theorem (success or error). -/
theorem jpeg_block_body_spec
    (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (c base qtbl dcTbl acTbl : Nat)
    (infoPtr blockPtr declkPtr tmpPtr brPtr : Nat)
    (s : State) (dj : DJ)
    (hInv : JpegBlockInv st ent esize c base qtbl dcTbl acTbl
      infoPtr blockPtr declkPtr tmpPtr brPtr s dj) :
    match jpegDecodeBlock st ent esize dj c base qtbl dcTbl acTbl with
    | .ok dj' =>
        ∃ s' : State,
          ExS Gen.prog s (jpegBlockBodyWith (dcStmtOfNat c)) .normal s' ∧
          Nonempty (JpegBlockPost st ent esize c base qtbl dcTbl acTbl
            infoPtr blockPtr declkPtr tmpPtr brPtr s s' dj')
    | .error e =>
        ∃ s' : State,
          ExS Gen.prog s (jpegBlockBodyWith (dcStmtOfNat c))
            (.ret (some (.int ⟨32, true⟩ e))) s' := by
  have hc := jpeg_block_body_spec_core st ent esize c base qtbl dcTbl acTbl
    infoPtr blockPtr declkPtr tmpPtr brPtr s dj hInv
  cases h : jpegDecodeBlock st ent esize dj c base qtbl dcTbl acTbl with
  | error e =>
      rw [h] at hc
      dsimp only at hc
      dsimp only
      exact hc
  | ok dj' =>
      rw [h] at hc
      dsimp only at hc
      dsimp only
      obtain ⟨s', post, _, _, hExs⟩ := hc
      exact ⟨s', hExs, ⟨post⟩⟩

/-- Strengthened block refinement exposing the concrete post-state value with
    the input context and block index preserved. -/
theorem jpeg_block_body_spec_ctx
    (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (c base qtbl dcTbl acTbl : Nat)
    (infoPtr blockPtr declkPtr tmpPtr brPtr : Nat)
    (s : State) (dj : DJ)
    (hInv : JpegBlockInv st ent esize c base qtbl dcTbl acTbl
      infoPtr blockPtr declkPtr tmpPtr brPtr s dj) :
    match jpegDecodeBlock st ent esize dj c base qtbl dcTbl acTbl with
    | .ok dj' =>
        ∃ s' : State,
          ∃ post : JpegBlockPost st ent esize c base qtbl dcTbl acTbl
            infoPtr blockPtr declkPtr tmpPtr brPtr s s' dj',
            post.ctx = hInv.ctx ∧ post.stage.bi = hInv.stage.bi ∧
            ExS Gen.prog s (jpegBlockBodyWith (dcStmtOfNat c)) .normal s'
    | .error e =>
        ∃ s' : State,
          ExS Gen.prog s (jpegBlockBodyWith (dcStmtOfNat c))
            (.ret (some (.int ⟨32, true⟩ e))) s' :=
  jpeg_block_body_spec_core st ent esize c base qtbl dcTbl acTbl
    infoPtr blockPtr declkPtr tmpPtr brPtr s dj hInv

end NANO.C.Proofs
