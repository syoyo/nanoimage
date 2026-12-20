/-
  Refinement of the outer PNG pass loop (`ni_png_decode_raw_into_loop2`)
  against `NANO.pngDecodeRaw.passLoop`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.NiPngPassSize
import NANO.C.Proofs.NiPngDecodeRawLoop1

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 16000000

namespace NANO.C.Proofs
open NANO NANO.C

def pdrSet25_28 (xs ys xst yst : Nat) : Stmt :=
  .seq (.set 25 (.const (.int u32 xs)))
    (.seq (.set 26 (.const (.int u32 ys)))
      (.seq (.set 27 (.const (.int u32 xst)))
        (.set 28 (.const (.int u32 yst)))))

def pdrLoop2Zero : Stmt := pdrSet25_28 0 0 0 0

def pdrLoop2Schedule : Stmt :=
  .ite (.bin .eq (some u32) (.var 10) (.const (.int u32 0)))
    (pdrSet25_28 0 0 1 1)
    (.ite (.bin .eq (some u32) (.var 24) (.const (.int u32 0)))
      (pdrSet25_28 0 0 8 8)
      (.ite (.bin .eq (some u32) (.var 24) (.const (.int u32 1)))
        (pdrSet25_28 4 0 8 8)
        (.ite (.bin .eq (some u32) (.var 24) (.const (.int u32 2)))
          (pdrSet25_28 0 4 4 8)
          (.ite (.bin .eq (some u32) (.var 24) (.const (.int u32 3)))
            (pdrSet25_28 2 0 4 4)
            (.ite (.bin .eq (some u32) (.var 24) (.const (.int u32 4)))
              (pdrSet25_28 0 2 2 4)
              (.ite (.bin .eq (some u32) (.var 24) (.const (.int u32 5)))
                (pdrSet25_28 1 0 2 2)
                (pdrSet25_28 0 1 1 2)))))))

def pdrLoop2Set29 : Stmt :=
  .set 29 (.cond (.bin .eq (some u32) (.var 10) (.const (.int u32 0)))
    (.var 6) (.call 30 [.var 6, .var 25, .var 27]))

def pdrLoop2Set30 : Stmt :=
  .set 30 (.cond (.bin .eq (some u32) (.var 10) (.const (.int u32 0)))
    (.var 7) (.call 30 [.var 7, .var 26, .var 28]))

def pdrLoop2Guard : Stmt :=
  .ite (.lor (.bin .eq (some u32) (.var 29) (.const (.int u32 0)))
             (.bin .eq (some u32) (.var 30) (.const (.int u32 0))))
    .cont .skip

def pdrRowBytesExpr : Expr :=
  .bin .shr (some u64)
    (.bin .add (some u64)
      (.bin .mul (some u64) (.cast u64 (.var 29)) (.cast u64 (.var 20)))
      (.cast u64 (.const (.int u32 7))))
    (.const (.int u32 3))

def pdrLoop2Set31 : Stmt :=
  .set 31 pdrRowBytesExpr

def pdrLoop2Set32 : Stmt :=
  .set 32 (.const (.int u32 0))

def pdrLoop2Branch : Stmt :=
  .seq (.set 25 (.const (.int u32 0)))
    (.seq (.set 26 (.const (.int u32 0)))
      (.seq (.set 27 (.const (.int u32 0)))
        (.seq (.set 28 (.const (.int u32 0)))
          (.seq pdrLoop2Schedule
            (.seq pdrLoop2Set29 (.seq pdrLoop2Set30
              (.seq pdrLoop2Guard (.seq pdrLoop2Set31
                (.seq pdrLoop2Set32 Gen.ni_png_decode_raw_into_loop1)))))))))

def pdrLoop2Body : Stmt :=
  .ite (.bin .lt (some u32) (.var 24) (.var 23)) pdrLoop2Branch .brk

def pdrLoop2Step : Stmt :=
  .set 24 (.cast u32 (.bin .add (some u32) (.cast u32 (.var 24))
    (.const (.int u32 1))))

theorem pdr_loop2_gen_eq :
    Gen.ni_png_decode_raw_into_loop2 = .loop pdrLoop2Body pdrLoop2Step := by
  simp only [Gen.ni_png_decode_raw_into_loop2, pdrLoop2Body, pdrLoop2Step,
    pdrLoop2Branch, pdrLoop2Zero, pdrLoop2Schedule, pdrSet25_28,
    pdrLoop2Set29, pdrLoop2Set30, pdrLoop2Guard, pdrLoop2Set31, pdrLoop2Set32,
    pdrRowBytesExpr]

/-! ### Schedule helpers -/

def pdrXStart (inter p : Nat) : Nat :=
  if inter = 0 then 0 else pngAdam7XStart.getD p 0
def pdrYStart (inter p : Nat) : Nat :=
  if inter = 0 then 0 else pngAdam7YStart.getD p 0
def pdrXStep (inter p : Nat) : Nat :=
  if inter = 0 then 1 else pngAdam7XStep.getD p 0
def pdrYStep (inter p : Nat) : Nat :=
  if inter = 0 then 1 else pngAdam7YStep.getD p 0

def pdrPassW (inter lw p : Nat) : Nat :=
  if inter = 0 then lw else pngPassSize lw (pdrXStart inter p) (pdrXStep inter p)
def pdrPassH (inter lh p : Nat) : Nat :=
  if inter = 0 then lh else pngPassSize lh (pdrYStart inter p) (pdrYStep inter p)

theorem pdr_set25_28_exs (s : State) (xs ys xst yst : Nat) :
    ∃ s', ExS Gen.prog s (pdrSet25_28 xs ys xst yst) .normal s' ∧
      s'.locals 25 = some (.int u32 xs) ∧
      s'.locals 26 = some (.int u32 ys) ∧
      s'.locals 27 = some (.int u32 xst) ∧
      s'.locals 28 = some (.int u32 yst) ∧
      (∀ k, k < 25 → s'.locals k = s.locals k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  let s1 : State := { s with locals := s.locals.upd 25 (.int u32 xs) }
  let s2 : State := { s1 with locals := s1.locals.upd 26 (.int u32 ys) }
  let s3 : State := { s2 with locals := s2.locals.upd 27 (.int u32 xst) }
  let s4 : State := { s3 with locals := s3.locals.upd 28 (.int u32 yst) }
  have h1 : ExS Gen.prog s (.set 25 (.const (.int u32 xs))) .normal s1 :=
    ExS.set (i := 25) (EvE.const _)
  have h2 : ExS Gen.prog s1 (.set 26 (.const (.int u32 ys))) .normal s2 :=
    ExS.set (i := 26) (EvE.const _)
  have h3 : ExS Gen.prog s2 (.set 27 (.const (.int u32 xst))) .normal s3 :=
    ExS.set (i := 27) (EvE.const _)
  have h4 : ExS Gen.prog s3 (.set 28 (.const (.int u32 yst))) .normal s4 :=
    ExS.set (i := 28) (EvE.const _)
  refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · unfold pdrSet25_28
    exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3 h4))
  · simp [s4, s3, s2, s1, Locals.upd]
  · simp [s4, s3, s2, s1, Locals.upd]
  · simp [s4, s3, s2, s1, Locals.upd]
  · simp [s4, s3, s2, s1, Locals.upd]
  · intro k hk
    simp [s4, s3, s2, s1, Locals.upd, show k ≠ 28 by omega, show k ≠ 27 by omega,
      show k ≠ 26 by omega, show k ≠ 25 by omega]

theorem pdr_loop2_schedule_exs (s : State) (inter p : Nat)
    (h10 : s.locals 10 = some (.int u32 inter))
    (h24 : s.locals 24 = some (.int u32 p))
    (hp : p < (if inter = 0 then 1 else 7)) :
    ∃ s', ExS Gen.prog s pdrLoop2Schedule .normal s' ∧
      s'.locals 25 = some (.int u32 (pdrXStart inter p)) ∧
      s'.locals 26 = some (.int u32 (pdrYStart inter p)) ∧
      s'.locals 27 = some (.int u32 (pdrXStep inter p)) ∧
      s'.locals 28 = some (.int u32 (pdrYStep inter p)) ∧
      (∀ k, k < 25 → s'.locals k = s.locals k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hset := fun xs ys xst yst =>
    pdr_set25_28_exs s xs ys xst yst
  by_cases hi : inter = 0
  · have hp0 : p = 0 := by simp [hi] at hp; omega
    subst p
    obtain ⟨s', hEx, h25, h26, h27, h28, hpres, hmem, hro⟩ :=
      hset 0 0 1 1
    have hcond : EvE Gen.prog s
        (.bin .eq (some u32) (.var 10) (.const (.int u32 0))) (boolVal true) :=
      pdr_ev_u32_eq_true h10 hi
    refine ⟨s', ?_, ?_, ?_, ?_, ?_, hpres, hmem, hro⟩
    · unfold pdrLoop2Schedule
      exact ExS.ite (a := pdrSet25_28 0 0 1 1) (b := _) hcond (truthy_boolVal true) hEx
    · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h25
    · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h26
    · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h27
    · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h28
  · have hp7 : p < 7 := by simpa [hi] using hp
    have hcondInter : EvE Gen.prog s
        (.bin .eq (some u32) (.var 10) (.const (.int u32 0))) (boolVal false) :=
      pdr_ev_u32_eq_false h10 hi
    have cases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- p = 0
      obtain ⟨s', hEx, h25, h26, h27, h28, hpres, hmem, hro⟩ := hset 0 0 8 8
      have hc0 : EvE Gen.prog s
          (.bin .eq (some u32) (.var 24) (.const (.int u32 0))) (boolVal true) :=
        pdr_ev_u32_eq_true h24 (by decide)
      refine ⟨s', ?_, ?_, ?_, ?_, ?_, hpres, hmem, hro⟩
      · unfold pdrLoop2Schedule
        refine ExS.ite (a := pdrSet25_28 0 0 1 1) (b := _) hcondInter (truthy_boolVal false) ?_
        exact ExS.ite (a := pdrSet25_28 0 0 8 8) (b := _) hc0 (truthy_boolVal true) hEx
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h25
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h26
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h27
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h28
    · -- p = 1
      obtain ⟨s', hEx, h25, h26, h27, h28, hpres, hmem, hro⟩ := hset 4 0 8 8
      have hc0 : EvE Gen.prog s
          (.bin .eq (some u32) (.var 24) (.const (.int u32 0))) (boolVal false) :=
        pdr_ev_u32_eq_false h24 (by decide)
      have hc1 : EvE Gen.prog s
          (.bin .eq (some u32) (.var 24) (.const (.int u32 1))) (boolVal true) :=
        pdr_ev_u32_eq_true h24 (by decide)
      refine ⟨s', ?_, ?_, ?_, ?_, ?_, hpres, hmem, hro⟩
      · unfold pdrLoop2Schedule
        refine ExS.ite (a := pdrSet25_28 0 0 1 1) (b := _) hcondInter (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 0 0 8 8) (b := _) hc0 (truthy_boolVal false) ?_
        exact ExS.ite (a := pdrSet25_28 4 0 8 8) (b := _) hc1 (truthy_boolVal true) hEx
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h25
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h26
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h27
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h28
    · -- p = 2
      obtain ⟨s', hEx, h25, h26, h27, h28, hpres, hmem, hro⟩ := hset 0 4 4 8
      have hc0 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 0))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc1 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 1))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc2 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 2))) (boolVal true) := pdr_ev_u32_eq_true h24 (by decide)
      refine ⟨s', ?_, ?_, ?_, ?_, ?_, hpres, hmem, hro⟩
      · unfold pdrLoop2Schedule
        refine ExS.ite (a := pdrSet25_28 0 0 1 1) (b := _) hcondInter (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 0 0 8 8) (b := _) hc0 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 4 0 8 8) (b := _) hc1 (truthy_boolVal false) ?_
        exact ExS.ite (a := pdrSet25_28 0 4 4 8) (b := _) hc2 (truthy_boolVal true) hEx
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h25
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h26
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h27
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h28
    · -- p = 3
      obtain ⟨s', hEx, h25, h26, h27, h28, hpres, hmem, hro⟩ := hset 2 0 4 4
      have hc0 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 0))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc1 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 1))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc2 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 2))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc3 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 3))) (boolVal true) := pdr_ev_u32_eq_true h24 (by decide)
      refine ⟨s', ?_, ?_, ?_, ?_, ?_, hpres, hmem, hro⟩
      · unfold pdrLoop2Schedule
        refine ExS.ite (a := pdrSet25_28 0 0 1 1) (b := _) hcondInter (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 0 0 8 8) (b := _) hc0 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 4 0 8 8) (b := _) hc1 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 0 4 4 8) (b := _) hc2 (truthy_boolVal false) ?_
        exact ExS.ite (a := pdrSet25_28 2 0 4 4) (b := _) hc3 (truthy_boolVal true) hEx
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h25
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h26
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h27
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h28
    · -- p = 4
      obtain ⟨s', hEx, h25, h26, h27, h28, hpres, hmem, hro⟩ := hset 0 2 2 4
      have hc0 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 0))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc1 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 1))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc2 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 2))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc3 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 3))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc4 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 4))) (boolVal true) := pdr_ev_u32_eq_true h24 (by decide)
      refine ⟨s', ?_, ?_, ?_, ?_, ?_, hpres, hmem, hro⟩
      · unfold pdrLoop2Schedule
        refine ExS.ite (a := pdrSet25_28 0 0 1 1) (b := _) hcondInter (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 0 0 8 8) (b := _) hc0 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 4 0 8 8) (b := _) hc1 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 0 4 4 8) (b := _) hc2 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 2 0 4 4) (b := _) hc3 (truthy_boolVal false) ?_
        exact ExS.ite (a := pdrSet25_28 0 2 2 4) (b := _) hc4 (truthy_boolVal true) hEx
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h25
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h26
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h27
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h28
    · -- p = 5
      obtain ⟨s', hEx, h25, h26, h27, h28, hpres, hmem, hro⟩ := hset 1 0 2 2
      have hc0 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 0))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc1 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 1))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc2 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 2))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc3 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 3))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc4 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 4))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc5 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 5))) (boolVal true) := pdr_ev_u32_eq_true h24 (by decide)
      refine ⟨s', ?_, ?_, ?_, ?_, ?_, hpres, hmem, hro⟩
      · unfold pdrLoop2Schedule
        refine ExS.ite (a := pdrSet25_28 0 0 1 1) (b := _) hcondInter (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 0 0 8 8) (b := _) hc0 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 4 0 8 8) (b := _) hc1 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 0 4 4 8) (b := _) hc2 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 2 0 4 4) (b := _) hc3 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 0 2 2 4) (b := _) hc4 (truthy_boolVal false) ?_
        exact ExS.ite (a := pdrSet25_28 1 0 2 2) (b := _) hc5 (truthy_boolVal true) hEx
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h25
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h26
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h27
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h28
    · -- p = 6
      obtain ⟨s', hEx, h25, h26, h27, h28, hpres, hmem, hro⟩ := hset 0 1 1 2
      have hc0 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 0))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc1 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 1))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc2 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 2))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc3 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 3))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc4 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 4))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      have hc5 : EvE Gen.prog s (.bin .eq (some u32) (.var 24) (.const (.int u32 5))) (boolVal false) := pdr_ev_u32_eq_false h24 (by decide)
      refine ⟨s', ?_, ?_, ?_, ?_, ?_, hpres, hmem, hro⟩
      · unfold pdrLoop2Schedule
        refine ExS.ite (a := pdrSet25_28 0 0 1 1) (b := _) hcondInter (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 0 0 8 8) (b := _) hc0 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 4 0 8 8) (b := _) hc1 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 0 4 4 8) (b := _) hc2 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 2 0 4 4) (b := _) hc3 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 0 2 2 4) (b := _) hc4 (truthy_boolVal false) ?_
        refine ExS.ite (a := pdrSet25_28 1 0 2 2) (b := _) hc5 (truthy_boolVal false) ?_
        exact hEx
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h25
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h26
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h27
      · simpa [pdrXStart, pdrYStart, pdrXStep, pdrYStep, pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep, hi] using h28

/-! ### Basic bounds and the pass configuration -/

theorem pdr_bitsPerPixel_le64 {h : PngInfo} {bc : Nat} (hv : PdrValid h bc) :
    pngBitsPerPixel bc h.bitDepth ≤ 64 := by
  unfold pngBitsPerPixel
  rcases pdr_base_cases hv.baseOk with ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ |
    ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩
  · subst hbc; rcases hbd with hb | hb | hb | hb | hb <;> rw [hb] <;> omega
  · subst hbc; rcases hbd with hb | hb <;> rw [hb] <;> omega
  · subst hbc; rcases hbd with hb | hb | hb | hb <;> rw [hb] <;> omega
  · subst hbc; rcases hbd with hb | hb <;> rw [hb] <;> omega
  · subst hbc; rcases hbd with hb | hb <;> rw [hb] <;> omega

theorem pdr_bitsPerPixel_pos {h : PngInfo} {bc : Nat} (hv : PdrValid h bc) :
    1 ≤ pngBitsPerPixel bc h.bitDepth := by
  unfold pngBitsPerPixel
  rcases pdr_base_cases hv.baseOk with ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ |
    ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩
  · subst hbc; rcases hbd with hb | hb | hb | hb | hb <;> rw [hb] <;> omega
  · subst hbc; rcases hbd with hb | hb <;> rw [hb] <;> omega
  · subst hbc; rcases hbd with hb | hb | hb | hb <;> rw [hb] <;> omega
  · subst hbc; rcases hbd with hb | hb <;> rw [hb] <;> omega
  · subst hbc; rcases hbd with hb | hb <;> rw [hb] <;> omega

theorem pdr_bytesPerFilter_pos (bpp : Nat) : 1 ≤ pngBytesPerFilter bpp := by
  by_cases hb : (bpp + 7) / 8 = 0
  · simp [pngBytesPerFilter, hb]
  · have hpos : 0 < (bpp + 7) / 8 := by omega
    simp [pngBytesPerFilter, hb, hpos]
    omega

theorem pdr_bytesPerFilter_le_rowBytes (pw bpp : Nat) (hpw : 0 < pw) (hbpp : 1 ≤ bpp) :
    pngBytesPerFilter bpp ≤ pngRowBytes pw bpp := by
  unfold pngBytesPerFilter pngRowBytes
  have hbpos : (bpp + 7) / 8 ≠ 0 := by
    have : 1 ≤ (bpp + 7) / 8 := by omega
    omega
  simp only [hbpos, if_false]
  have hle : bpp ≤ pw * bpp := by
    calc bpp = 1 * bpp := (Nat.one_mul _).symm
      _ ≤ pw * bpp := Nat.mul_le_mul_right _ (by omega)
  exact Nat.div_le_div_right (by omega)

theorem pdr_spec_bitsPerPixel_eq {h : PngInfo} {bc : Nat} (hv : PdrValid h bc) :
    (if h.colorType = 3 then 1 else h.outChannels) * h.bitDepth =
      pngBitsPerPixel bc h.bitDepth := by
  have hout := hv.outChannelsEq
  unfold pngBitsPerPixel
  rcases pdr_base_cases hv.baseOk with ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ |
    ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩
  · subst hbc; rw [hct] at hout ⊢; rw [hout]; simp [pngOutChannels]
  · subst hbc; rw [hct] at hout ⊢; rw [hout]; simp [pngOutChannels]
  · subst hbc; rw [hct] at hout ⊢; rw [hout]; simp [pngOutChannels]
  · subst hbc; rw [hct] at hout ⊢; rw [hout]; simp [pngOutChannels]
  · subst hbc; rw [hct] at hout ⊢; rw [hout]; simp [pngOutChannels]

theorem pdr_sched_bounds (inter p : Nat)
    (hp : p < (if inter = 0 then 1 else 7)) :
    pdrXStart inter p ≤ 4 ∧ pdrYStart inter p ≤ 4 ∧
    1 ≤ pdrXStep inter p ∧ pdrXStep inter p ≤ 8 ∧
    1 ≤ pdrYStep inter p ∧ pdrYStep inter p ≤ 8 := by
  by_cases hi : inter = 0
  · have hp0 : p = 0 := by simpa [hi] using hp
    subst p
    simp [pdrXStart, pdrYStart, pdrXStep, pdrYStep, hi]
  · have hp7 : p < 7 := by simpa [hi] using hp
    have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [pdrXStart, pdrYStart, pdrXStep, pdrYStep, hi,
        pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] <;> decide

structure PdrPassCfg
    (s : State) (h : PngInfo) (bc : Nat) (d : List UInt8)
    (bytesBd rawBd outBd : Nat) : Prop where
  hv : PdrValid h bc
  h0 : s.locals 0 = some (.ptr bytesBd 0)
  h1 : s.locals 1 = some (.ptr rawBd 0)
  h4 : s.locals 4 = some (.ptr outBd 0)
  h6 : s.locals 6 = some (.int u32 h.width)
  h7 : s.locals 7 = some (.int u32 h.height)
  h8 : s.locals 8 = some (.int u32 h.colorType)
  h9 : s.locals 9 = some (.int u32 h.bitDepth)
  h10 : s.locals 10 = some (.int u32 h.interlace)
  h11 : s.locals 11 = some (.int u32 h.cgbi)
  h12 : s.locals 12 = some (.int u32 h.outChannels)
  h14 : s.locals 14 = some (.int u64 (pngBytesPerFilter (pngBitsPerPixel bc h.bitDepth)))
  h15 : s.locals 15 = some (.int u64 h.paletteOffset)
  h16 : s.locals 16 = some (.int u32 h.paletteEntries)
  h17 : s.locals 17 = some (.int u64 h.trnsOffset)
  h18 : s.locals 18 = some (.int u32 h.trnsEntries)
  h20 : s.locals 20 = some (.int u32 (pngBitsPerPixel bc h.bitDepth))
  h21 : s.locals 21 = some (.int u64 (h.outChannels * h.outSampleBytes))
  h23 : s.locals 23 = some (.int u32 (if h.interlace = 0 then 1 else 7))
  hmemD : s.mem bytesBd = some d
  hneOR : outBd ≠ rawBd
  hneOB : outBd ≠ bytesBd
  hneBR : bytesBd ≠ rawBd
  hro : s.ro = false
  hd64 : d.length < 18446744073709551616
  hpal32 : h.paletteEntries < 4294967296
  htrns32 : h.trnsEntries < 4294967296
  hpalBound : h.paletteOffset + h.paletteEntries * 3 ≤ d.length
  htrnsBound : h.trnsOffset + h.trnsEntries ≤ d.length
  hwidthSafe : h.width + 8 < 4294967296
  hheightSafe : h.height + 8 < 4294967296
  hposw : 0 < h.width
  hposh : 0 < h.height

theorem PdrPassCfg.transport
    {s s' : State} {h : PngInfo} {bc : Nat} {d : List UInt8}
    {bytesBd rawBd outBd : Nat}
    (cfg : PdrPassCfg s h bc d bytesBd rawBd outBd)
    (hL : ∀ k, k < 24 → k ≠ 22 → s'.locals k = s.locals k)
    (hPres : ∀ b, b ≠ outBd → b ≠ rawBd → s'.mem b = s.mem b)
    (hro' : s'.ro = s.ro) :
    PdrPassCfg s' h bc d bytesBd rawBd outBd := by
  refine {
    hv := cfg.hv,
    h0 := ?_, h1 := ?_, h4 := ?_, h6 := ?_, h7 := ?_, h8 := ?_, h9 := ?_,
    h10 := ?_, h11 := ?_, h12 := ?_, h14 := ?_, h15 := ?_, h16 := ?_, h17 := ?_, h18 := ?_,
    h20 := ?_, h21 := ?_, h23 := ?_,
    hmemD := ?_, hneOR := cfg.hneOR, hneOB := cfg.hneOB, hneBR := cfg.hneBR,
    hro := ?_, hd64 := cfg.hd64, hpal32 := cfg.hpal32, htrns32 := cfg.htrns32,
    hpalBound := cfg.hpalBound, htrnsBound := cfg.htrnsBound,
    hwidthSafe := cfg.hwidthSafe, hheightSafe := cfg.hheightSafe,
    hposw := cfg.hposw, hposh := cfg.hposh }
  · rw [hL 0 (by decide) (by decide)]; exact cfg.h0
  · rw [hL 1 (by decide) (by decide)]; exact cfg.h1
  · rw [hL 4 (by decide) (by decide)]; exact cfg.h4
  · rw [hL 6 (by decide) (by decide)]; exact cfg.h6
  · rw [hL 7 (by decide) (by decide)]; exact cfg.h7
  · rw [hL 8 (by decide) (by decide)]; exact cfg.h8
  · rw [hL 9 (by decide) (by decide)]; exact cfg.h9
  · rw [hL 10 (by decide) (by decide)]; exact cfg.h10
  · rw [hL 11 (by decide) (by decide)]; exact cfg.h11
  · rw [hL 12 (by decide) (by decide)]; exact cfg.h12
  · rw [hL 14 (by decide) (by decide)]; exact cfg.h14
  · rw [hL 15 (by decide) (by decide)]; exact cfg.h15
  · rw [hL 16 (by decide) (by decide)]; exact cfg.h16
  · rw [hL 17 (by decide) (by decide)]; exact cfg.h17
  · rw [hL 18 (by decide) (by decide)]; exact cfg.h18
  · rw [hL 20 (by decide) (by decide)]; exact cfg.h20
  · rw [hL 21 (by decide) (by decide)]; exact cfg.h21
  · rw [hL 23 (by decide) (by decide)]; exact cfg.h23
  · rw [hPres bytesBd cfg.hneOB.symm cfg.hneBR]; exact cfg.hmemD
  · rw [hro']; exact cfg.hro

theorem pdr_loop2_step_exs (s : State) (h : PngInfo) {bc : Nat} (d : List UInt8)
    (bytesBd rawBd outBd p : Nat)
    (cfg : PdrPassCfg s h bc d bytesBd rawBd outBd)
    (h24 : s.locals 24 = some (.int u32 p))
    (hp : p < (if h.interlace = 0 then 1 else 7)) :
    ∃ sNext, ExS Gen.prog s pdrLoop2Step .normal sNext ∧
      sNext.locals 24 = some (.int u32 (p + 1)) ∧
      (∀ k, k ≠ 24 → sNext.locals k = s.locals k) ∧
      sNext.mem = s.mem ∧ sNext.ro = s.ro := by
  have hp7 : p < 7 := by
    by_cases hi : h.interlace = 0 <;> simp [hi] at hp <;> omega
  have hp32 : p + 1 < 4294967296 := by omega
  have hc1 : EvE Gen.prog s (.cast u32 (.var 24)) (.int u32 p) :=
    EvE.cast (EvE.var h24) (pdr_cast_u32_self p (by omega))
  have hadd : EvE Gen.prog s
      (.bin .add (some u32) (.cast u32 (.var 24)) (.const (.int u32 1)))
      (.int u32 (p + 1)) :=
    pdr_ev_u32_add_exact hc1 (EvE.const _) hp32
  have hcast : EvE Gen.prog s
      (.cast u32 (.bin .add (some u32) (.cast u32 (.var 24)) (.const (.int u32 1))))
      (.int u32 (p + 1)) :=
    EvE.cast hadd (pdr_cast_u32_self (p + 1) hp32)
  let v : Val := .int u32 (p + 1)
  let sNext : State := { s with locals := s.locals.upd 24 v }
  refine ⟨sNext, ?_, ?_, ?_, rfl, rfl⟩
  · unfold pdrLoop2Step
    exact ExS.set (i := 24) hcast
  · simp [sNext, Locals.upd, v]
  · intro k hk; simp [sNext, Locals.upd, hk]

theorem pdr_peval_pass_size (s : State) (h : PngInfo)
    (dimVar xsVar xstVar : Nat) (dim xs xst : Nat)
    (h10 : s.locals 10 = some (.int u32 h.interlace))
    (hdim : s.locals dimVar = some (.int u32 dim))
    (hxs : s.locals xsVar = some (.int u32 xs))
    (hxst : s.locals xstVar = some (.int u32 xst))
    (hdim32 : dim < 4294967296) (hxs32 : xs < 4294967296)
    (hxst32 : xst < 4294967296) (hxstpos : 0 < xst)
    (hsafe : dim - xs + xst < 4294967296) :
    EvE Gen.prog s
      (.cond (.bin .eq (some u32) (.var 10) (.const (.int u32 0)))
        (.var dimVar) (.call 30 [.var dimVar, .var xsVar, .var xstVar]))
      (.int u32 (if h.interlace = 0 then dim else pngPassSize dim xs xst)) := by
  by_cases hi : h.interlace = 0
  · have hcond : EvE Gen.prog s
        (.bin .eq (some u32) (.var 10) (.const (.int u32 0))) (boolVal true) :=
      pdr_ev_u32_eq_true h10 hi
    have hbranch : EvE Gen.prog s (.var dimVar) (.int u32 dim) := EvE.var hdim
    have hres : EvE Gen.prog s
        (.cond (.bin .eq (some u32) (.var 10) (.const (.int u32 0)))
          (.var dimVar) (.call 30 [.var dimVar, .var xsVar, .var xstVar]))
        (.int u32 dim) :=
      EvE.cond (b := .call 30 [.var dimVar, .var xsVar, .var xstVar])
        hcond (truthy_boolVal true) hbranch
    simpa [hi] using hres
  · have hcond : EvE Gen.prog s
        (.bin .eq (some u32) (.var 10) (.const (.int u32 0))) (boolVal false) :=
      pdr_ev_u32_eq_false h10 hi
    have hargs : EvArgs Gen.prog s [.var dimVar, .var xsVar, .var xstVar]
        [.int u32 dim, .int u32 xs, .int u32 xst] :=
      EvArgs.cons (EvE.var hdim) (EvArgs.cons (EvE.var hxs) (EvArgs.cons (EvE.var hxst) EvArgs.nil))
    have hbody := ni_png_pass_size_exs (m := s.mem) (ro := true) dim xs xst
      hdim32 hxs32 hxst32 hxstpos hsafe
    have hcall : EvE Gen.prog s
        (.call 30 [.var dimVar, .var xsVar, .var xstVar])
        (.int u32 (pngPassSize dim xs xst)) :=
      EvE.call (f := 30) hargs (show Gen.prog 30 = some Gen.ni_png_pass_size from rfl)
        (show Gen.ni_png_pass_size.params.length = 3 from rfl)
        (by simpa [Gen.ni_png_pass_size] using hbody)
    have hres : EvE Gen.prog s
        (.cond (.bin .eq (some u32) (.var 10) (.const (.int u32 0)))
          (.var dimVar) (.call 30 [.var dimVar, .var xsVar, .var xstVar]))
        (.int u32 (pngPassSize dim xs xst)) :=
      EvE.cond (a := .var dimVar) hcond (truthy_boolVal false) hcall
    simpa [hi] using hres

theorem pdr_loop2_set29_exs (s : State) (h : PngInfo) (p : Nat)
    (h10 : s.locals 10 = some (.int u32 h.interlace))
    (h6 : s.locals 6 = some (.int u32 h.width))
    (h25 : s.locals 25 = some (.int u32 (pdrXStart h.interlace p)))
    (h27 : s.locals 27 = some (.int u32 (pdrXStep h.interlace p)))
    (hp : p < (if h.interlace = 0 then 1 else 7))
    (hwidthSafe : h.width + 8 < 4294967296) :
    ∃ s29, ExS Gen.prog s pdrLoop2Set29 .normal s29 ∧
      s29.locals 29 = some (.int u32 (pdrPassW h.interlace h.width p)) ∧
      (∀ k, k ≠ 29 → s29.locals k = s.locals k) ∧
      s29.mem = s.mem ∧ s29.ro = s.ro := by
  obtain ⟨hxsle, _, hxst1, hxst8, _, _⟩ := pdr_sched_bounds h.interlace p hp
  have hxs32 : pdrXStart h.interlace p < 4294967296 := by omega
  have hxst32 : pdrXStep h.interlace p < 4294967296 := by omega
  have hwidth32 : h.width < 4294967296 := by omega
  have hsafe : h.width - pdrXStart h.interlace p + pdrXStep h.interlace p < 4294967296 := by
    have hle : h.width - pdrXStart h.interlace p ≤ h.width := Nat.sub_le _ _
    omega
  have hev := pdr_peval_pass_size s h 6 25 27 h.width
    (pdrXStart h.interlace p) (pdrXStep h.interlace p)
    h10 h6 h25 h27 hwidth32 hxs32 hxst32 hxst1 hsafe
  have hev' : EvE Gen.prog s
      (.cond (.bin .eq (some u32) (.var 10) (.const (.int u32 0)))
        (.var 6) (.call 30 [.var 6, .var 25, .var 27]))
      (.int u32 (pdrPassW h.interlace h.width p)) := by
    simpa [pdrPassW] using hev
  let v : Val := .int u32 (pdrPassW h.interlace h.width p)
  let s29 : State := { s with locals := s.locals.upd 29 v }
  refine ⟨s29, ?_, ?_, ?_, rfl, rfl⟩
  · unfold pdrLoop2Set29
    exact ExS.set (i := 29) hev'
  · simp [s29, Locals.upd, v]
  · intro k hk; simp [s29, Locals.upd, hk]

theorem pdr_loop2_set30_exs (s : State) (h : PngInfo) (p : Nat)
    (h10 : s.locals 10 = some (.int u32 h.interlace))
    (h7 : s.locals 7 = some (.int u32 h.height))
    (h26 : s.locals 26 = some (.int u32 (pdrYStart h.interlace p)))
    (h28 : s.locals 28 = some (.int u32 (pdrYStep h.interlace p)))
    (hp : p < (if h.interlace = 0 then 1 else 7))
    (hheightSafe : h.height + 8 < 4294967296) :
    ∃ s30, ExS Gen.prog s pdrLoop2Set30 .normal s30 ∧
      s30.locals 30 = some (.int u32 (pdrPassH h.interlace h.height p)) ∧
      (∀ k, k ≠ 30 → s30.locals k = s.locals k) ∧
      s30.mem = s.mem ∧ s30.ro = s.ro := by
  obtain ⟨_, hysle, _, _, hyst1, hyst8⟩ := pdr_sched_bounds h.interlace p hp
  have hys32 : pdrYStart h.interlace p < 4294967296 := by omega
  have hyst32 : pdrYStep h.interlace p < 4294967296 := by omega
  have hheight32 : h.height < 4294967296 := by omega
  have hsafe : h.height - pdrYStart h.interlace p + pdrYStep h.interlace p < 4294967296 := by
    have hle : h.height - pdrYStart h.interlace p ≤ h.height := Nat.sub_le _ _
    omega
  have hev := pdr_peval_pass_size s h 7 26 28 h.height
    (pdrYStart h.interlace p) (pdrYStep h.interlace p)
    h10 h7 h26 h28 hheight32 hys32 hyst32 hyst1 hsafe
  have hev' : EvE Gen.prog s
      (.cond (.bin .eq (some u32) (.var 10) (.const (.int u32 0)))
        (.var 7) (.call 30 [.var 7, .var 26, .var 28]))
      (.int u32 (pdrPassH h.interlace h.height p)) := by
    simpa [pdrPassH] using hev
  let v : Val := .int u32 (pdrPassH h.interlace h.height p)
  let s30 : State := { s with locals := s.locals.upd 30 v }
  refine ⟨s30, ?_, ?_, ?_, rfl, rfl⟩
  · unfold pdrLoop2Set30
    exact ExS.set (i := 30) hev'
  · simp [s30, Locals.upd, v]
  · intro k hk; simp [s30, Locals.upd, hk]

theorem pdr_loop2_guard_cont_exs (s : State) (pw ph : Nat)
    (h29 : s.locals 29 = some (.int u32 pw))
    (h30 : s.locals 30 = some (.int u32 ph))
    (hz : pw = 0 ∨ ph = 0) :
    ExS Gen.prog s pdrLoop2Guard .cont s := by
  have heq1 : EvE Gen.prog s
      (.bin .eq (some u32) (.var 29) (.const (.int u32 0)))
      (boolVal (decide (pw = 0))) :=
    EvE.bin (v := boolVal (decide (pw = 0))) (EvE.var h29)
      (EvE.const (v := .int u32 0)) (by rw [pdr_bin_u32_eq])
  have heq2 : EvE Gen.prog s
      (.bin .eq (some u32) (.var 30) (.const (.int u32 0)))
      (boolVal (decide (ph = 0))) :=
    EvE.bin (v := boolVal (decide (ph = 0))) (EvE.var h30)
      (EvE.const (v := .int u32 0)) (by rw [pdr_bin_u32_eq])
  have hcond : EvE Gen.prog s
      (.lor (.bin .eq (some u32) (.var 29) (.const (.int u32 0)))
            (.bin .eq (some u32) (.var 30) (.const (.int u32 0))))
      (boolVal true) := by
    by_cases hpw : pw = 0
    · have hpwEv : EvE Gen.prog s
          (.bin .eq (some u32) (.var 29) (.const (.int u32 0))) (boolVal true) := by
        simpa [hpw] using heq1
      exact EvE.lor_true hpwEv (truthy_boolVal true)
    · have hf : EvE Gen.prog s (.bin .eq (some u32) (.var 29) (.const (.int u32 0)))
          (boolVal false) := by
        simpa [show decide (pw = 0) = false by simp [hpw]] using heq1
      have hph : ph = 0 := by
        rcases hz with h | h
        · exact absurd h hpw
        · exact h
      have ht : EvE Gen.prog s (.bin .eq (some u32) (.var 30) (.const (.int u32 0)))
          (boolVal true) := by simpa [hph] using heq2
      exact EvE.lor_false hf (truthy_boolVal false) ht (truthy_boolVal true)
  unfold pdrLoop2Guard
  exact ExS.ite hcond (truthy_boolVal true) (pdr_ExS_cont (p := Gen.prog) (s := s))

theorem pdr_loop2_guard_skip_exs (s : State) (pw ph : Nat)
    (h29 : s.locals 29 = some (.int u32 pw))
    (h30 : s.locals 30 = some (.int u32 ph))
    (hz : ¬ (pw = 0 ∨ ph = 0)) :
    ExS Gen.prog s pdrLoop2Guard .normal s := by
  have hpw : pw ≠ 0 := by intro h; exact hz (Or.inl h)
  have hph : ph ≠ 0 := by intro h; exact hz (Or.inr h)
  have hf1 : EvE Gen.prog s
      (.bin .eq (some u32) (.var 29) (.const (.int u32 0))) (boolVal false) := by
    refine EvE.bin (EvE.var h29) (EvE.const _) ?_
    rw [pdr_bin_u32_eq, decide_eq_false hpw]
  have hf2 : EvE Gen.prog s
      (.bin .eq (some u32) (.var 30) (.const (.int u32 0))) (boolVal false) := by
    refine EvE.bin (EvE.var h30) (EvE.const _) ?_
    rw [pdr_bin_u32_eq, decide_eq_false hph]
  have hcond : EvE Gen.prog s
      (.lor (.bin .eq (some u32) (.var 29) (.const (.int u32 0)))
            (.bin .eq (some u32) (.var 30) (.const (.int u32 0))))
      (boolVal false) :=
    EvE.lor_false hf1 (truthy_boolVal false) hf2 (truthy_boolVal false)
  unfold pdrLoop2Guard
  exact ExS.ite hcond (truthy_boolVal false) ExS.skip

theorem pdr_loop2_set31_exs (s : State) (pw bpp : Nat)
    (h29 : s.locals 29 = some (.int u32 pw))
    (h20 : s.locals 20 = some (.int u32 bpp))
    (hpw : pw < 4294967296) (hbpp64 : bpp ≤ 64) :
    ∃ s31, ExS Gen.prog s pdrLoop2Set31 .normal s31 ∧
      s31.locals 31 = some (.int u64 (pngRowBytes pw bpp)) ∧
      (∀ k, k ≠ 31 → s31.locals k = s.locals k) ∧
      s31.mem = s.mem ∧ s31.ro = s.ro := by
  have hpw64 : pw < 18446744073709551616 := by omega
  have hbpp32 : bpp < 4294967296 := by omega
  have hbpp64' : bpp < 18446744073709551616 := by omega
  have hc29 : EvE Gen.prog s (.cast u64 (.var 29)) (.int u64 pw) :=
    pdr_ev_u64_cast_u32 (EvE.var h29) (by omega)
  have hc20 : EvE Gen.prog s (.cast u64 (.var 20)) (.int u64 bpp) :=
    pdr_ev_u64_cast_u32 (EvE.var h20) hbpp32
  have hprod_le : pw * bpp ≤ 4294967295 * 64 :=
    Nat.mul_le_mul (by omega) hbpp64
  have hmul : EvE Gen.prog s
      (.bin .mul (some u64) (.cast u64 (.var 29)) (.cast u64 (.var 20)))
      (.int u64 (pw * bpp)) :=
    pdr_ev_u64_mul_exact hc29 hc20 (by omega)
  have hc7 : EvE Gen.prog s (.cast u64 (.const (.int u32 7))) (.int u64 7) :=
    EvE.cast (EvE.const _) (u32_u64_cast 7 (by decide))
  have hadd : EvE Gen.prog s
      (.bin .add (some u64)
        (.bin .mul (some u64) (.cast u64 (.var 29)) (.cast u64 (.var 20)))
        (.cast u64 (.const (.int u32 7))))
      (.int u64 (pw * bpp + 7)) :=
    pdr_ev_u64_add_exact hmul hc7 (by omega)
  have hshr : EvE Gen.prog s pdrRowBytesExpr
      (.int u64 (pngRowBytes pw bpp)) := by
    have h := pdr_ev_u64_shr3 hadd
    simpa [pdrRowBytesExpr, pngRowBytes] using h
  let v : Val := .int u64 (pngRowBytes pw bpp)
  let s31 : State := { s with locals := s.locals.upd 31 v }
  refine ⟨s31, ?_, ?_, ?_, rfl, rfl⟩
  · unfold pdrLoop2Set31
    exact ExS.set (i := 31) hshr
  · simp [s31, Locals.upd, v]
  · intro k hk; simp [s31, Locals.upd, hk]

/-! ### Remaining raw bytes over passes -/

def pdrPassTerm (width height bpp inter p : Nat) : Nat :=
  let pw := pdrPassW inter width p
  let ph := pdrPassH inter height p
  if pw = 0 ∨ ph = 0 then 0 else (pngRowBytes pw bpp + 1) * ph

def pdrRawRem (width height bpp inter p : Nat) : Nat :=
  if h : p < (if inter = 0 then 1 else 7) then
    pdrPassTerm width height bpp inter p + pdrRawRem width height bpp inter (p + 1)
  else 0
termination_by 7 - p
decreasing_by
  have hp7 : p < 7 := by
    by_cases hi : inter = 0 <;> simp [hi] at h <;> omega
  omega

theorem pdrRawRem_step (width height bpp inter p : Nat)
    (hp : p < (if inter = 0 then 1 else 7)) :
    pdrRawRem width height bpp inter p =
      pdrPassTerm width height bpp inter p +
        pdrRawRem width height bpp inter (p + 1) := by
  rw [pdrRawRem]
  simp [hp]

theorem pdrRawRem_ge (width height bpp inter p : Nat)
    (hp : ¬ p < (if inter = 0 then 1 else 7)) :
    pdrRawRem width height bpp inter p = 0 := by
  rw [pdrRawRem]
  simp [hp]

theorem pdrPassTerm_nonempty (width height bpp inter p : Nat)
    (hne : ¬ (pdrPassW inter width p = 0 ∨ pdrPassH inter height p = 0)) :
    pdrPassTerm width height bpp inter p =
      (pngRowBytes (pdrPassW inter width p) bpp + 1) * pdrPassH inter height p := by
  unfold pdrPassTerm
  simp [hne]

private theorem pdr_passTerm_eq_rawTerm (width height bpp inter p : Nat) (hint : inter ≠ 0) :
    pdrPassTerm width height bpp inter p =
      (let pw := pngPassSize width (pngAdam7XStart.getD p 0) (pngAdam7XStep.getD p 0)
       let ph := pngPassSize height (pngAdam7YStart.getD p 0) (pngAdam7YStep.getD p 0)
       if pw = 0 ∨ ph = 0 then 0 else (pngRowBytes pw bpp + 1) * ph) := by
  simp [pdrPassTerm, pdrPassW, pdrPassH, pdrXStart, pdrXStep, pdrYStart, pdrYStep, hint]

private theorem pdrRawRem_zero_adam7 (width height bpp inter : Nat) (hint : inter ≠ 0) :
    pdrRawRem width height bpp inter 0 = pngRawSize width height bpp inter := by
  rw [pngRawSize, if_neg hint]
  have hfun : (fun acc p => acc + pdrPassTerm width height bpp inter p) =
      (fun acc p =>
        let pw := pngPassSize width (pngAdam7XStart.getD p 0) (pngAdam7XStep.getD p 0)
        let ph := pngPassSize height (pngAdam7YStart.getD p 0) (pngAdam7YStep.getD p 0)
        if pw = 0 ∨ ph = 0 then acc else acc + (pngRowBytes pw bpp + 1) * ph) := by
    funext acc p
    rw [pdr_passTerm_eq_rawTerm width height bpp inter p hint]
    by_cases h : pngPassSize width (pngAdam7XStart.getD p 0) (pngAdam7XStep.getD p 0) = 0 ∨
        pngPassSize height (pngAdam7YStart.getD p 0) (pngAdam7YStep.getD p 0) = 0
    · simp only [h, if_true, Nat.add_zero]
    · simp only [h, if_false]
  have hrange : List.range 7 = ([0, 1, 2, 3, 4, 5, 6] : List Nat) := by decide
  have hraw : pdrRawRem width height bpp inter 0 =
      ([0, 1, 2, 3, 4, 5, 6] : List Nat).foldl
        (fun acc p => acc + pdrPassTerm width height bpp inter p) 0 := by
    simp [pdrRawRem, List.foldl, hint]
    ac_rfl
  rw [hrange, hraw, hfun]

theorem pdrRawRem_zero_eq_rawSize {h : PngInfo} {bc : Nat} (hv : PdrValid h bc)
    (hposw : 0 < h.width) (hposh : 0 < h.height) :
    pdrRawRem h.width h.height (pngBitsPerPixel bc h.bitDepth) h.interlace 0 = h.rawSize := by
  rw [hv.rawSizeEq]
  by_cases hi : h.interlace = 0
  · rw [pngRawSize, if_pos hi]
    rw [pdrRawRem_step _ _ _ _ _ (by simp [hi])]
    have hnext : ¬ (0 + 1) < (if h.interlace = 0 then 1 else 7) := by simp [hi]
    rw [pdrRawRem_ge _ _ _ _ _ hnext]
    have hpw : pdrPassW h.interlace h.width 0 = h.width := by simp [pdrPassW, hi]
    have hph : pdrPassH h.interlace h.height 0 = h.height := by simp [pdrPassH, hi]
    have hne : ¬ (pdrPassW h.interlace h.width 0 = 0 ∨ pdrPassH h.interlace h.height 0 = 0) := by
      rw [hpw, hph]
      intro hbad
      rcases hbad with h0 | h0 <;> omega
    rw [pdrPassTerm_nonempty _ _ _ _ _ hne, hpw, hph]
    omega
  · exact pdrRawRem_zero_adam7 h.width h.height (pngBitsPerPixel bc h.bitDepth) h.interlace hi

abbrev pdrPassSpec (d : List UInt8) (h : PngInfo) (bc : Nat)
    (fuel p rawOff : Nat) (rb ob : List UInt8) : Except Nat (List UInt8) :=
  pngDecodeRaw.passLoop d h h.interlace (if h.interlace = 0 then 1 else 7)
    (pngBitsPerPixel bc h.bitDepth) h.bytesPerPixel
    (h.outChannels * h.outSampleBytes) h.width h.height fuel p rawOff rb ob

theorem pdr_passLoop_succ (d : List UInt8) (h : PngInfo) (bc : Nat)
    (fuel p rawOff : Nat) (rb ob : List UInt8) :
    pdrPassSpec d h bc (fuel + 1) p rawOff rb ob =
      if p ≥ (if h.interlace = 0 then 1 else 7) then .ok ob
      else
        let pw := pdrPassW h.interlace h.width p
        let ph := pdrPassH h.interlace h.height p
        if pw = 0 ∨ ph = 0 then
          pdrPassSpec d h bc fuel (p + 1) rawOff rb ob
        else
          let rowbytes := pngRowBytes pw (pngBitsPerPixel bc h.bitDepth)
          match pngDecodeRaw.rowLoop d h h.bytesPerPixel
              (h.outChannels * h.outSampleBytes) h.width h.height (ph + 1) ph 0 rawOff
              rowbytes pw (pdrXStart h.interlace p) (pdrYStart h.interlace p)
              (pdrXStep h.interlace p) (pdrYStep h.interlace p) rb ob with
          | .error e => .error e
          | .ok (ob', rawOff', rb') =>
            pdrPassSpec d h bc fuel (p + 1) rawOff' rb' ob' := by
  unfold pdrPassSpec
  rw [pngDecodeRaw.passLoop.eq_1]
  simp only [Nat.succ_ne_zero, if_false]
  dsimp only [pdrXStart, pdrYStart, pdrXStep, pdrYStep]
  rfl

private theorem pdr_pass_coord_lt (dim start step pw k : Nat)
    (hstep : 0 < step) (hpw : pw = pngPassSize dim start step) (hk : k < pw) :
    start + k * step < dim := by
  unfold pngPassSize at hpw
  by_cases hs : start < dim
  · rw [if_pos hs] at hpw
    have hkdiv : k < (dim - start + step - 1) / step := by omega
    have hk2 := (Nat.lt_div_iff_mul_lt hstep).1 hkdiv
    have hrhs : (dim - start + step - 1) - (step - 1) = dim - start := by omega
    rw [hrhs] at hk2
    omega
  · rw [if_neg hs] at hpw
    omega

theorem pdrPassW_lt (h : PngInfo) (p : Nat)
    (hp : p < (if h.interlace = 0 then 1 else 7))
    (hwidthSafe : h.width + 8 < 4294967296) :
    pdrPassW h.interlace h.width p < 4294967296 := by
  unfold pdrPassW
  by_cases hi : h.interlace = 0
  · simp [hi]; omega
  · simp only [hi, if_false]
    have hw32 : h.width < 4294967296 := by omega
    obtain ⟨hxsle, _, hxst1, hxst8, _, _⟩ := pdr_sched_bounds h.interlace p hp
    have hsafe : h.width - pdrXStart h.interlace p + pdrXStep h.interlace p < 4294967296 := by
      have hle : h.width - pdrXStart h.interlace p ≤ h.width := Nat.sub_le _ _
      omega
    exact pngPassSize_lt hw32 hsafe

theorem pdrPassH_lt (h : PngInfo) (p : Nat)
    (hp : p < (if h.interlace = 0 then 1 else 7))
    (hheightSafe : h.height + 8 < 4294967296) :
    pdrPassH h.interlace h.height p < 4294967296 := by
  unfold pdrPassH
  by_cases hi : h.interlace = 0
  · simp [hi]; omega
  · simp only [hi, if_false]
    have hh32 : h.height < 4294967296 := by omega
    obtain ⟨_, hysle, _, _, hyst1, hyst8⟩ := pdr_sched_bounds h.interlace p hp
    have hsafe : h.height - pdrYStart h.interlace p + pdrYStep h.interlace p < 4294967296 := by
      have hle : h.height - pdrYStart h.interlace p ≤ h.height := Nat.sub_le _ _
      omega
    exact pngPassSize_lt hh32 hsafe

theorem pdr_dstX_lt (h : PngInfo) (p k : Nat)
    (hp : p < (if h.interlace = 0 then 1 else 7))
    (hwidthSafe : h.width + 8 < 4294967296)
    (hk : k < pdrPassW h.interlace h.width p) :
    pdrXStart h.interlace p + k * pdrXStep h.interlace p < 4294967296 := by
  by_cases hi : h.interlace = 0
  · simp [pdrXStart, pdrXStep, pdrPassW, hi] at hk ⊢
    have hw32 : h.width < 4294967296 := by omega
    omega
  · obtain ⟨hxsle, _, hxst1, hxst8, _, _⟩ := pdr_sched_bounds h.interlace p hp
    have hpw : pdrPassW h.interlace h.width p =
        pngPassSize h.width (pdrXStart h.interlace p) (pdrXStep h.interlace p) := by
      simp [pdrPassW, hi]
    have hlt := pdr_pass_coord_lt h.width (pdrXStart h.interlace p)
      (pdrXStep h.interlace p) (pdrPassW h.interlace h.width p) k hxst1 hpw hk
    have hw32 : h.width < 4294967296 := by omega
    omega

theorem pdr_dstY_lt (h : PngInfo) (p k : Nat)
    (hp : p < (if h.interlace = 0 then 1 else 7))
    (hheightSafe : h.height + 8 < 4294967296)
    (hk : k < pdrPassH h.interlace h.height p) :
    pdrYStart h.interlace p + k * pdrYStep h.interlace p < 4294967296 := by
  by_cases hi : h.interlace = 0
  · simp [pdrYStart, pdrYStep, pdrPassH, hi] at hk ⊢
    have hh32 : h.height < 4294967296 := by omega
    omega
  · obtain ⟨_, hysle, _, _, hyst1, hyst8⟩ := pdr_sched_bounds h.interlace p hp
    have hph : pdrPassH h.interlace h.height p =
        pngPassSize h.height (pdrYStart h.interlace p) (pdrYStep h.interlace p) := by
      simp [pdrPassH, hi]
    have hlt := pdr_pass_coord_lt h.height (pdrYStart h.interlace p)
      (pdrYStep h.interlace p) (pdrPassH h.interlace h.height p) k hyst1 hph hk
    have hh32 : h.height < 4294967296 := by omega
    omega

theorem pdr_passLoop_skip_eq (d : List UInt8) (h : PngInfo) (bc : Nat)
    (fuel p rawOff : Nat) (rb ob : List UInt8)
    (hp : ¬ p ≥ (if h.interlace = 0 then 1 else 7))
    (hzero : pdrPassW h.interlace h.width p = 0 ∨ pdrPassH h.interlace h.height p = 0) :
    pdrPassSpec d h bc (fuel + 1) p rawOff rb ob =
      pdrPassSpec d h bc fuel (p + 1) rawOff rb ob := by
  rw [pdr_passLoop_succ]
  rw [if_neg hp]
  dsimp only
  rw [if_pos hzero]

theorem pdr_passLoop_error_eq (d : List UInt8) (h : PngInfo) (bc : Nat)
    (fuel p rawOff e : Nat) (rb ob : List UInt8)
    (hp : ¬ p ≥ (if h.interlace = 0 then 1 else 7))
    (hzero : ¬ (pdrPassW h.interlace h.width p = 0 ∨ pdrPassH h.interlace h.height p = 0))
    (hrow : pngDecodeRaw.rowLoop d h h.bytesPerPixel (h.outChannels * h.outSampleBytes)
      h.width h.height (pdrPassH h.interlace h.height p + 1)
      (pdrPassH h.interlace h.height p) 0 rawOff
      (pngRowBytes (pdrPassW h.interlace h.width p) (pngBitsPerPixel bc h.bitDepth))
      (pdrPassW h.interlace h.width p)
      (pdrXStart h.interlace p) (pdrYStart h.interlace p)
      (pdrXStep h.interlace p) (pdrYStep h.interlace p) rb ob = .error e) :
    pdrPassSpec d h bc (fuel + 1) p rawOff rb ob = .error e := by
  rw [pdr_passLoop_succ]
  rw [if_neg hp]
  dsimp only
  rw [if_neg hzero]
  simp [hrow]

theorem pdr_passLoop_run_eq (d : List UInt8) (h : PngInfo) (bc : Nat)
    (fuel p rawOff : Nat) (rb ob : List UInt8) (ob' : List UInt8)
    (rawOff' : Nat) (rb' : List UInt8)
    (hp : ¬ p ≥ (if h.interlace = 0 then 1 else 7))
    (hzero : ¬ (pdrPassW h.interlace h.width p = 0 ∨ pdrPassH h.interlace h.height p = 0))
    (hrow : pngDecodeRaw.rowLoop d h h.bytesPerPixel (h.outChannels * h.outSampleBytes)
      h.width h.height (pdrPassH h.interlace h.height p + 1)
      (pdrPassH h.interlace h.height p) 0 rawOff
      (pngRowBytes (pdrPassW h.interlace h.width p) (pngBitsPerPixel bc h.bitDepth))
      (pdrPassW h.interlace h.width p)
      (pdrXStart h.interlace p) (pdrYStart h.interlace p)
      (pdrXStep h.interlace p) (pdrYStep h.interlace p) rb ob =
        .ok (ob', rawOff', rb')) :
    pdrPassSpec d h bc (fuel + 1) p rawOff rb ob =
      pdrPassSpec d h bc fuel (p + 1) rawOff' rb' ob' := by
  rw [pdr_passLoop_succ]
  rw [if_neg hp]
  dsimp only
  rw [if_neg hzero]
  simp [hrow]

def pdrLoop2Rest : Stmt :=
  .seq pdrLoop2Guard (.seq pdrLoop2Set31
    (.seq pdrLoop2Set32 Gen.ni_png_decode_raw_into_loop1))

theorem pdr_loop2_branch_exs
    (s z25 z26 z27 z28 sSched s29 s30 sf : State)
    (o : Outcome)
    (h25 : ExS Gen.prog s (.set 25 (.const (.int u32 0))) .normal z25)
    (h26 : ExS Gen.prog z25 (.set 26 (.const (.int u32 0))) .normal z26)
    (h27 : ExS Gen.prog z26 (.set 27 (.const (.int u32 0))) .normal z27)
    (h28 : ExS Gen.prog z27 (.set 28 (.const (.int u32 0))) .normal z28)
    (hSched : ExS Gen.prog z28 pdrLoop2Schedule .normal sSched)
    (hE29 : ExS Gen.prog sSched pdrLoop2Set29 .normal s29)
    (hE30 : ExS Gen.prog s29 pdrLoop2Set30 .normal s30)
    (hRest : ExS Gen.prog s30 pdrLoop2Rest o sf) :
    ExS Gen.prog s pdrLoop2Branch o sf := by
  unfold pdrLoop2Branch
  exact ExS.seq h25 (ExS.seq h26 (ExS.seq h27 (ExS.seq h28 (ExS.seq hSched
    (ExS.seq hE29 (ExS.seq hE30 hRest))))))

theorem pdr_loop2_body_true_exs
    (s : State)
    (hcond : EvE Gen.prog s (.bin .lt (some u32) (.var 24) (.var 23)) (boolVal true))
    (sf : State) (o : Outcome) (hBranch : ExS Gen.prog s pdrLoop2Branch o sf) :
    ExS Gen.prog s pdrLoop2Body o sf := by
  have hite : ExS Gen.prog s
      (.ite (.bin .lt (some u32) (.var 24) (.var 23)) pdrLoop2Branch .brk) o sf :=
    ExS.ite (a := pdrLoop2Branch) (b := .brk) hcond (truthy_boolVal true) hBranch
  simpa [pdrLoop2Body] using hite

theorem pdr_loop2_body_false_exs
    (s : State)
    (hcond : EvE Gen.prog s (.bin .lt (some u32) (.var 24) (.var 23)) (boolVal false)) :
    ExS Gen.prog s pdrLoop2Body .brk s := by
  have hite : ExS Gen.prog s
      (.ite (.bin .lt (some u32) (.var 24) (.var 23)) pdrLoop2Branch .brk) .brk s :=
    ExS.ite (a := pdrLoop2Branch) (b := .brk) hcond (truthy_boolVal false) ExS.brk
  simpa [pdrLoop2Body] using hite

theorem pdr_rowLoop_ok_length (d : List UInt8) (h : PngInfo)
    (bpp rs lw lh : Nat) :
    ∀ (fuel ph y rawOff rowbytes pw xs ys xst yst : Nat)
      (rb ob : List UInt8) (ob' : List UInt8) (rawOff' : Nat) (rb' : List UInt8),
      pngDecodeRaw.rowLoop d h bpp rs lw lh fuel ph y rawOff rowbytes pw
          xs ys xst yst rb ob = .ok (ob', rawOff', rb') →
      rb'.length = rb.length ∧ ob'.length = ob.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro ph y rawOff rowbytes pw xs ys xst yst rb ob ob' rawOff' rb' hrow
    rw [pdr_rowLoop_zero] at hrow
    cases hrow
    exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    intro ph y rawOff rowbytes pw xs ys xst yst rb ob ob' rawOff' rb' hrow
    rw [pdr_rowLoop_succ] at hrow
    by_cases hyp : y ≥ ph
    · rw [if_pos hyp] at hrow
      cases hrow
      exact ⟨rfl, rfl⟩
    · rw [if_neg hyp] at hrow
      dsimp only at hrow
      cases hunf : pngUnfilterRow ((rb.drop (rawOff + 1)).take rowbytes)
          (if y = 0 then [] else (rb.drop (rawOff - rowbytes)).take rowbytes)
          rowbytes bpp ((rb.getD rawOff 0).toNat) with
      | none =>
        rw [hunf] at hrow
        simp at hrow
      | some recon =>
        rw [hunf] at hrow
        cases hcol : pngDecodeRaw.colLoop d h rs lw lh (pw + 1) pw 0 xs xst
            (ys + y * yst) recon ob with
        | error e => simp [hcol] at hrow
        | ok ob1 =>
          simp only [hcol] at hrow
          obtain ⟨hrb1, hob1⟩ := ih ph (y + 1) (rawOff + 1 + rowbytes) rowbytes pw
            xs ys xst yst (pngSetBytes rb (rawOff + 1) recon) ob1 ob' rawOff' rb' hrow
          refine ⟨?_, ?_⟩
          · rw [hrb1, pdr_pngSetBytes_length]
          · rw [hob1]
            exact pdr_colLoop_ok_length d h rs lw lh (pw + 1) pw 0 xs xst (ys + y * yst)
              recon ob ob1 hcol

theorem pdr_pass_loop_exs
    (h : PngInfo) {bc : Nat} (d : List UInt8)
    (bytesBd rawBd outBd : Nat) :
    ∀ (n p rawOff : Nat) (s : State) (rb ob : List UInt8),
      p + n = (if h.interlace = 0 then 1 else 7) →
      PdrPassCfg s h bc d bytesBd rawBd outBd →
      s.locals 22 = some (.int u64 rawOff) →
      s.locals 24 = some (.int u32 p) →
      s.mem rawBd = some rb →
      s.mem outBd = some ob →
      rb.length = h.rawSize →
      ob.length = h.outputSize →
      rawOff + pdrRawRem h.width h.height (pngBitsPerPixel bc h.bitDepth) h.interlace p ≤ rb.length →
      (∃ ob', pdrPassSpec d h bc (n + 1) p rawOff rb ob = .ok ob' ∧
        ∃ s', ExS Gen.prog s Gen.ni_png_decode_raw_into_loop2 .normal s' ∧
          s'.mem outBd = some ob') ∨
      (pdrPassSpec d h bc (n + 1) p rawOff rb ob = .error 28 ∧
        ∃ s', ExS Gen.prog s Gen.ni_png_decode_raw_into_loop2
          (.ret (some (.int i32 28))) s') ∨
      (pdrPassSpec d h bc (n + 1) p rawOff rb ob = .error 29 ∧
        ∃ s', ExS Gen.prog s Gen.ni_png_decode_raw_into_loop2
          (.ret (some (.int i32 29))) s') := by
  intro n
  induction n with
  | zero =>
    intro p rawOff s rb ob hsum cfg h22 h24 hmemRaw hmemOut hrbLen hobLen hbound
    have hpge : p ≥ (if h.interlace = 0 then 1 else 7) := by omega
    have hspec : pdrPassSpec d h bc (0 + 1) p rawOff rb ob = .ok ob := by
      rw [pdr_passLoop_succ d h bc 0 p rawOff rb ob]
      rw [if_pos hpge]
    have hcondF : EvE Gen.prog s
        (.bin .lt (some u32) (.var 24) (.var 23)) (boolVal false) :=
      pdr_ev_u32_lt_var_false h24 cfg.h23 (by omega)
    have hbodyBrk : ExS Gen.prog s pdrLoop2Body .brk s :=
      pdr_loop2_body_false_exs s hcondF
    have hloop : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop2 .normal s := by
      rw [pdr_loop2_gen_eq]
      exact ExS.loop_brk hbodyBrk
    left
    exact ⟨ob, hspec, s, hloop, hmemOut⟩
  | succ n ih =>
    intro p rawOff s rb ob hsum cfg h22 h24 hmemRaw hmemOut hrbLen hobLen hbound
    have hp_lt : p < (if h.interlace = 0 then 1 else 7) := by omega
    have hp_ge_false : ¬ p ≥ (if h.interlace = 0 then 1 else 7) := by omega
    -- prefix: zero sets, schedule, pass sizes
    let z25 : State := { s with locals := s.locals.upd 25 (.int u32 0) }
    let z26 : State := { z25 with locals := z25.locals.upd 26 (.int u32 0) }
    let z27 : State := { z26 with locals := z26.locals.upd 27 (.int u32 0) }
    let z28 : State := { z27 with locals := z27.locals.upd 28 (.int u32 0) }
    have hZ25 : ExS Gen.prog s (.set 25 (.const (.int u32 0))) .normal z25 :=
      ExS.set (i := 25) (EvE.const _)
    have hZ26 : ExS Gen.prog z25 (.set 26 (.const (.int u32 0))) .normal z26 :=
      ExS.set (i := 26) (EvE.const _)
    have hZ27 : ExS Gen.prog z26 (.set 27 (.const (.int u32 0))) .normal z27 :=
      ExS.set (i := 27) (EvE.const _)
    have hZ28 : ExS Gen.prog z27 (.set 28 (.const (.int u32 0))) .normal z28 :=
      ExS.set (i := 28) (EvE.const _)
    have pres_z28 : ∀ k, k < 25 → z28.locals k = s.locals k := by
      intro k hk
      simp [z28, z27, z26, z25, Locals.upd,
        show k ≠ 25 by omega, show k ≠ 26 by omega,
        show k ≠ 27 by omega, show k ≠ 28 by omega]
    have h10_z28 : z28.locals 10 = some (.int u32 h.interlace) := by
      rw [pres_z28 10 (by decide)]; exact cfg.h10
    have h24_z28 : z28.locals 24 = some (.int u32 p) := by
      rw [pres_z28 24 (by decide)]; exact h24
    obtain ⟨sSched, hSched, h25Sched, h26Sched, h27Sched, h28Sched,
      hpresSched, hmemSched, hroSched⟩ :=
      pdr_loop2_schedule_exs z28 h.interlace p h10_z28 h24_z28 hp_lt
    have pres_sSched : ∀ k, k < 25 → sSched.locals k = s.locals k := fun k hk => by
      rw [hpresSched k hk]; exact pres_z28 k hk
    have h10_sched : sSched.locals 10 = some (.int u32 h.interlace) := by
      rw [pres_sSched 10 (by decide)]; exact cfg.h10
    have h6_sched : sSched.locals 6 = some (.int u32 h.width) := by
      rw [pres_sSched 6 (by decide)]; exact cfg.h6
    have h7_sched : sSched.locals 7 = some (.int u32 h.height) := by
      rw [pres_sSched 7 (by decide)]; exact cfg.h7
    obtain ⟨s29, hE29, h29loc, h29pres, hmem29, hro29⟩ :=
      pdr_loop2_set29_exs sSched h p h10_sched h6_sched h25Sched h27Sched hp_lt cfg.hwidthSafe
    have h10_29 : s29.locals 10 = some (.int u32 h.interlace) := by
      rw [h29pres 10 (by decide)]; exact h10_sched
    have h7_29 : s29.locals 7 = some (.int u32 h.height) := by
      rw [h29pres 7 (by decide)]; exact h7_sched
    have h26_29 : s29.locals 26 = some (.int u32 (pdrYStart h.interlace p)) := by
      rw [h29pres 26 (by decide)]; exact h26Sched
    have h28_29 : s29.locals 28 = some (.int u32 (pdrYStep h.interlace p)) := by
      rw [h29pres 28 (by decide)]; exact h28Sched
    obtain ⟨s30, hE30, h30loc, h30pres, hmem30, hro30⟩ :=
      pdr_loop2_set30_exs s29 h p h10_29 h7_29 h26_29 h28_29 hp_lt cfg.hheightSafe
    have pres_s30 : ∀ k, k < 25 → s30.locals k = s.locals k := fun k hk => by
      rw [h30pres k (by omega), h29pres k (by omega)]; exact pres_sSched k hk
    have mem_s30 : s30.mem = s.mem := by rw [hmem30, hmem29, hmemSched]
    have ro_s30 : s30.ro = s.ro := by rw [hro30, hro29, hroSched]
    have h24_s30 : s30.locals 24 = some (.int u32 p) := by
      rw [h30pres 24 (by decide), h29pres 24 (by decide), pres_sSched 24 (by decide)]
      exact h24
    have h29_s30 : s30.locals 29 = some (.int u32 (pdrPassW h.interlace h.width p)) := by
      rw [h30pres 29 (by decide)]; exact h29loc
    have h30_s30 : s30.locals 30 = some (.int u32 (pdrPassH h.interlace h.height p)) := h30loc
    let pw := pdrPassW h.interlace h.width p
    let ph := pdrPassH h.interlace h.height p
    let rowbytes := pngRowBytes pw (pngBitsPerPixel bc h.bitDepth)
    have hcondLt : EvE Gen.prog s
        (.bin .lt (some u32) (.var 24) (.var 23)) (boolVal true) :=
      pdr_ev_u32_lt_var_true h24 cfg.h23 hp_lt
    have h24_s30' : s30.locals 24 = some (.int u32 p) := h24_s30
    have h29_s30' : s30.locals 29 = some (.int u32 pw) := h29_s30
    have h30_s30' : s30.locals 30 = some (.int u32 ph) := h30_s30
    by_cases hzero : pw = 0 ∨ ph = 0
    · -- empty pass: continue
      have hGuard : ExS Gen.prog s30 pdrLoop2Guard .cont s30 :=
        pdr_loop2_guard_cont_exs s30 pw ph h29_s30' h30_s30' hzero
      have hRest0 : ExS Gen.prog s30 pdrLoop2Rest .cont s30 := by
        have h := pdr_ExS_seq_cont (p := Gen.prog) (s := s30)
          (a := pdrLoop2Guard)
          (b := .seq pdrLoop2Set31 (.seq pdrLoop2Set32 Gen.ni_png_decode_raw_into_loop1))
          hGuard
        simpa [pdrLoop2Rest] using h
      have hBranch : ExS Gen.prog s pdrLoop2Branch .cont s30 :=
        pdr_loop2_branch_exs s z25 z26 z27 z28 sSched s29 s30 s30 .cont
          hZ25 hZ26 hZ27 hZ28 hSched hE29 hE30 hRest0
      have hBody : ExS Gen.prog s pdrLoop2Body .cont s30 :=
        pdr_loop2_body_true_exs s hcondLt s30 .cont hBranch
      have cfg30 : PdrPassCfg s30 h bc d bytesBd rawBd outBd :=
        cfg.transport (fun k hk hk22 => pres_s30 k (by omega))
          (fun b hbo hbr => by rw [mem_s30]) (by rw [ro_s30])
      obtain ⟨sStep, hEStep, h24Step, hpresStep, hmemStep, hroStep⟩ :=
        pdr_loop2_step_exs s30 h d bytesBd rawBd outBd p cfg30 h24_s30 hp_lt
      have cfgStep : PdrPassCfg sStep h bc d bytesBd rawBd outBd :=
        cfg.transport
          (fun k hk hk22 => by
            rw [hpresStep k (by omega)]
            exact pres_s30 k (by omega))
          (fun b hbo hbr => by rw [hmemStep, mem_s30])
          (by rw [hroStep, ro_s30])
      have h22Step : sStep.locals 22 = some (.int u64 rawOff) := by
        rw [hpresStep 22 (by decide), pres_s30 22 (by decide)]
        exact h22
      have hmemRawStep : sStep.mem rawBd = some rb := by
        rw [hmemStep, mem_s30]; exact hmemRaw
      have hmemOutStep : sStep.mem outBd = some ob := by
        rw [hmemStep, mem_s30]; exact hmemOut
      have hrem := pdrRawRem_step h.width h.height (pngBitsPerPixel bc h.bitDepth)
        h.interlace p hp_lt
      have hterm0 : pdrPassTerm h.width h.height (pngBitsPerPixel bc h.bitDepth)
          h.interlace p = 0 := by
        unfold pdrPassTerm
        dsimp only
        rw [if_pos (by simpa [pw, ph] using hzero)]
      rw [hterm0] at hrem
      have hboundNext : rawOff + pdrRawRem h.width h.height
          (pngBitsPerPixel bc h.bitDepth) h.interlace (p + 1) ≤ rb.length := by
        omega
      have hIH := ih (p + 1) rawOff sStep rb ob (by omega) cfgStep h22Step h24Step
        hmemRawStep hmemOutStep hrbLen hobLen hboundNext
      have hspecSkip : pdrPassSpec d h bc ((n + 1) + 1) p rawOff rb ob =
          pdrPassSpec d h bc (n + 1) (p + 1) rawOff rb ob :=
        pdr_passLoop_skip_eq d h bc (n + 1) p rawOff rb ob hp_ge_false (by simpa [pw, ph] using hzero)
      rcases hIH with hok | herr28 | herr29
      · rcases hok with ⟨ob', hspecNext, sFinal, hloopNext, hmemOutF⟩
        have hloopLoop : ExS Gen.prog sStep (.loop pdrLoop2Body pdrLoop2Step) .normal sFinal := by
          simpa [pdr_loop2_gen_eq] using hloopNext
        have hloopAll : ExS Gen.prog s (.loop pdrLoop2Body pdrLoop2Step) .normal sFinal :=
          ExS.loop_next hBody (Or.inr rfl) hEStep hloopLoop
        have hloopFinal : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop2 .normal sFinal := by
          simpa [pdr_loop2_gen_eq] using hloopAll
        left
        refine ⟨ob', ?_, sFinal, hloopFinal, hmemOutF⟩
        rw [hspecSkip]; exact hspecNext
      · rcases herr28 with ⟨hspecNext, sFinal, hloopNext⟩
        have hloopLoop : ExS Gen.prog sStep (.loop pdrLoop2Body pdrLoop2Step)
            (.ret (some (.int i32 28))) sFinal := by
          simpa [pdr_loop2_gen_eq] using hloopNext
        have hloopAll : ExS Gen.prog s (.loop pdrLoop2Body pdrLoop2Step)
            (.ret (some (.int i32 28))) sFinal :=
          ExS.loop_next hBody (Or.inr rfl) hEStep hloopLoop
        have hloopFinal : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop2
            (.ret (some (.int i32 28))) sFinal := by
          simpa [pdr_loop2_gen_eq] using hloopAll
        right; left
        refine ⟨?_, sFinal, hloopFinal⟩
        rw [hspecSkip]; exact hspecNext
      · rcases herr29 with ⟨hspecNext, sFinal, hloopNext⟩
        have hloopLoop : ExS Gen.prog sStep (.loop pdrLoop2Body pdrLoop2Step)
            (.ret (some (.int i32 29))) sFinal := by
          simpa [pdr_loop2_gen_eq] using hloopNext
        have hloopAll : ExS Gen.prog s (.loop pdrLoop2Body pdrLoop2Step)
            (.ret (some (.int i32 29))) sFinal :=
          ExS.loop_next hBody (Or.inr rfl) hEStep hloopLoop
        have hloopFinal : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop2
            (.ret (some (.int i32 29))) sFinal := by
          simpa [pdr_loop2_gen_eq] using hloopAll
        right; right
        refine ⟨?_, sFinal, hloopFinal⟩
        rw [hspecSkip]; exact hspecNext
    · -- nonempty pass: run row loop
      have hzero' : ¬ (pdrPassW h.interlace h.width p = 0 ∨
          pdrPassH h.interlace h.height p = 0) := by simpa [pw, ph] using hzero
      have hGuard : ExS Gen.prog s30 pdrLoop2Guard .normal s30 :=
        pdr_loop2_guard_skip_exs s30 pw ph h29_s30' h30_s30' hzero
      have h20_s30 : s30.locals 20 = some (.int u32 (pngBitsPerPixel bc h.bitDepth)) := by
        rw [pres_s30 20 (by decide)]; exact cfg.h20
      have hpw32 : pw < 4294967296 := pdrPassW_lt h p hp_lt cfg.hwidthSafe
      have hpw32' : pdrPassW h.interlace h.width p < 4294967296 := by simpa [pw] using hpw32
      have hbpp64 := pdr_bitsPerPixel_le64 cfg.hv
      obtain ⟨s31, hE31, h31loc, h31pres, hmem31, hro31⟩ :=
        pdr_loop2_set31_exs s30 pw (pngBitsPerPixel bc h.bitDepth) h29_s30' h20_s30 hpw32 hbpp64
      let s32 : State := { s31 with locals := s31.locals.upd 32 (.int u32 0) }
      have hE32 : ExS Gen.prog s31 (.set 32 (.const (.int u32 0))) .normal s32 :=
        ExS.set (i := 32) (EvE.const _)
      have h32_s32 : s32.locals 32 = some (.int u32 0) := by
        simp [s32, Locals.upd]
      have pres_s32 : ∀ k, k < 25 → s32.locals k = s.locals k := by
        intro k hk
        have h1 : s32.locals k = s31.locals k := by
          simp [s32, Locals.upd, show k ≠ 32 by omega]
        rw [h1, h31pres k (by omega)]
        exact pres_s30 k hk
      have mem_s32 : s32.mem = s.mem := by
        show s31.mem = s.mem
        rw [hmem31, mem_s30]
      have ro_s32 : s32.ro = s.ro := by
        show s31.ro = s.ro
        rw [hro31, ro_s30]
      have h24_s32 : s32.locals 24 = some (.int u32 p) := by
        have h1 : s32.locals 24 = s31.locals 24 := by
          simp [s32, Locals.upd, show (24 : Nat) ≠ 32 by decide]
        rw [h1, h31pres 24 (by decide)]
        exact h24_s30
      have h22_s32 : s32.locals 22 = some (.int u64 rawOff) := by
        rw [pres_s32 22 (by decide)]; exact h22
      have h25_32 : s32.locals 25 = some (.int u32 (pdrXStart h.interlace p)) := by
        have h1 : s32.locals 25 = s31.locals 25 := by
          simp [s32, Locals.upd, show (25 : Nat) ≠ 32 by decide]
        rw [h1, h31pres 25 (by decide), h30pres 25 (by decide), h29pres 25 (by decide)]
        exact h25Sched
      have h26_32 : s32.locals 26 = some (.int u32 (pdrYStart h.interlace p)) := by
        have h1 : s32.locals 26 = s31.locals 26 := by
          simp [s32, Locals.upd, show (26 : Nat) ≠ 32 by decide]
        rw [h1, h31pres 26 (by decide), h30pres 26 (by decide), h29pres 26 (by decide)]
        exact h26Sched
      have h27_32 : s32.locals 27 = some (.int u32 (pdrXStep h.interlace p)) := by
        have h1 : s32.locals 27 = s31.locals 27 := by
          simp [s32, Locals.upd, show (27 : Nat) ≠ 32 by decide]
        rw [h1, h31pres 27 (by decide), h30pres 27 (by decide), h29pres 27 (by decide)]
        exact h27Sched
      have h28_32 : s32.locals 28 = some (.int u32 (pdrYStep h.interlace p)) := by
        have h1 : s32.locals 28 = s31.locals 28 := by
          simp [s32, Locals.upd, show (28 : Nat) ≠ 32 by decide]
        rw [h1, h31pres 28 (by decide), h30pres 28 (by decide), h29pres 28 (by decide)]
        exact h28Sched
      have h29_32 : s32.locals 29 = some (.int u32 pw) := by
        have h1 : s32.locals 29 = s31.locals 29 := by
          simp [s32, Locals.upd, show (29 : Nat) ≠ 32 by decide]
        rw [h1, h31pres 29 (by decide)]
        exact h29_s30
      have h30_32 : s32.locals 30 = some (.int u32 ph) := by
        have h1 : s32.locals 30 = s31.locals 30 := by
          simp [s32, Locals.upd, show (30 : Nat) ≠ 32 by decide]
        rw [h1, h31pres 30 (by decide)]
        exact h30_s30
      have h31_32 : s32.locals 31 = some (.int u64 rowbytes) := by
        have h1 : s32.locals 31 = s31.locals 31 := by
          simp [s32, Locals.upd, show (31 : Nat) ≠ 32 by decide]
        rw [h1]
        exact h31loc
      have hmemRaw32 : s32.mem rawBd = some rb := by rw [mem_s32]; exact hmemRaw
      have hmemOut32 : s32.mem outBd = some ob := by rw [mem_s32]; exact hmemOut
      have hbpp_pos : 1 ≤ pngBitsPerPixel bc h.bitDepth := pdr_bitsPerPixel_pos cfg.hv
      have hpw_pos : 0 < pw := by
        have hpwne : pw ≠ 0 := fun h0 => hzero (Or.inl h0)
        omega
      have hbrb_pos : 0 < pw := hpw_pos
      have schedB := pdr_sched_bounds h.interlace p hp_lt
      obtain ⟨hxsle, hysle, hxst1, hxst8, hyst1, hyst8⟩ := schedB
      have hrowbytesEq : rowbytes = pngRowBytes pw (pngBitsPerPixel bc h.bitDepth) := rfl
      have hph32 : ph < 4294967296 := by
        have := pdrPassH_lt h p hp_lt cfg.hheightSafe
        simpa [ph] using this
      have hrem := pdrRawRem_step h.width h.height (pngBitsPerPixel bc h.bitDepth)
        h.interlace p hp_lt
      have hterm : pdrPassTerm h.width h.height (pngBitsPerPixel bc h.bitDepth)
          h.interlace p = (pngRowBytes pw (pngBitsPerPixel bc h.bitDepth) + 1) * ph := by
        have h := pdrPassTerm_nonempty h.width h.height (pngBitsPerPixel bc h.bitDepth)
          h.interlace p (by simpa [pw, ph] using hzero')
        simpa [pw, ph] using h
      have hmul : (pngRowBytes pw (pngBitsPerPixel bc h.bitDepth) + 1) * ph =
          ph * (1 + rowbytes) := by
        dsimp [rowbytes]
        rw [Nat.mul_comm (pngRowBytes pw (pngBitsPerPixel bc h.bitDepth) + 1) ph]
        rw [Nat.add_comm 1 (pngRowBytes pw (pngBitsPerPixel bc h.bitDepth))]
      rw [hterm, hmul] at hrem
      have hrowbound : rawOff + ph * (1 + rowbytes) ≤ rb.length := by
        have hb := hbound
        rw [hrem] at hb
        omega
      have cfgRow : PdrRowCfg s32 h bc d bytesBd rawBd outBd
          (pdrXStart h.interlace p) (pdrYStart h.interlace p)
          (pdrXStep h.interlace p) (pdrYStep h.interlace p) pw ph rowbytes := {
        hv := cfg.hv,
        h0 := by rw [pres_s32 0 (by decide)]; exact cfg.h0,
        h1 := by rw [pres_s32 1 (by decide)]; exact cfg.h1,
        h4 := by rw [pres_s32 4 (by decide)]; exact cfg.h4,
        h6 := by rw [pres_s32 6 (by decide)]; exact cfg.h6,
        h7 := by rw [pres_s32 7 (by decide)]; exact cfg.h7,
        h8 := by rw [pres_s32 8 (by decide)]; exact cfg.h8,
        h9 := by rw [pres_s32 9 (by decide)]; exact cfg.h9,
        h11 := by rw [pres_s32 11 (by decide)]; exact cfg.h11,
        h12 := by rw [pres_s32 12 (by decide)]; exact cfg.h12,
        h14 := by rw [pres_s32 14 (by decide)]; exact cfg.h14,
        h15 := by rw [pres_s32 15 (by decide)]; exact cfg.h15,
        h16 := by rw [pres_s32 16 (by decide)]; exact cfg.h16,
        h17 := by rw [pres_s32 17 (by decide)]; exact cfg.h17,
        h18 := by rw [pres_s32 18 (by decide)]; exact cfg.h18,
        h21 := by rw [pres_s32 21 (by decide)]; exact cfg.h21,
        h23 := by rw [pres_s32 23 (by decide)]; exact cfg.h23,
        h25 := h25_32, h26 := h26_32, h27 := h27_32, h28 := h28_32,
        h29 := h29_32, h30 := h30_32, h31 := h31_32,
        hmemD := by rw [mem_s32]; exact cfg.hmemD,
        hneOR := cfg.hneOR, hneOB := cfg.hneOB, hneBR := cfg.hneBR,
        hro := by rw [ro_s32]; exact cfg.hro,
        hraw64 := cfg.hv.raw64, hd64 := cfg.hd64,
        hpal32 := cfg.hpal32, htrns32 := cfg.htrns32,
        hpalBound := cfg.hpalBound, htrnsBound := cfg.htrnsBound,
        hrowbytesEq := hrowbytesEq,
        hbpp1 := pdr_bytesPerFilter_pos (pngBitsPerPixel bc h.bitDepth),
        hbppRB := pdr_bytesPerFilter_le_rowBytes pw (pngBitsPerPixel bc h.bitDepth)
          hpw_pos hbpp_pos,
        hxs32 := by omega, hxst32 := by omega, hys32 := by omega, hyst32 := by omega,
        hpw32 := by simpa [pw] using hpw32, hph32 := hph32,
        hdstxall := fun k hk => pdr_dstX_lt h p k hp_lt cfg.hwidthSafe (by simpa [pw] using hk),
        hdstYall := fun k hk => pdr_dstY_lt h p k hp_lt cfg.hheightSafe (by simpa [ph] using hk) }
      have hrb64 : rb.length < 18446744073709551616 := by
        rw [hrbLen]; exact cfg.hv.raw64
      have hrowres := pdr_row_loop_exs h (bc := bc) d bytesBd rawBd outBd
        (pdrXStart h.interlace p) (pdrYStart h.interlace p)
        (pdrXStep h.interlace p) (pdrYStep h.interlace p) pw ph rowbytes
        ph 0 rawOff s32 rb ob (by omega) cfgRow h22_s32 h32_s32
        hmemRaw32 hmemOut32 hrb64 hrbLen hobLen hrowbound (Or.inl rfl)
      rcases hrowres with hrowOk | hrow28 | hrow29
      · -- row loop succeeds
        rcases hrowOk with ⟨obRow, rbRow, hrowSpec, sCol, hEloop1, hmemOutCol,
          hmemRawCol, hpresMemCol, h22Col, hpresLocCol, hroCol⟩
        let rawOffRow := rawOff + ph * (1 + rowbytes)
        have hrowLoopOk : pngDecodeRaw.rowLoop d h h.bytesPerPixel
            (h.outChannels * h.outSampleBytes) h.width h.height (ph + 1) ph 0 rawOff
            rowbytes pw (pdrXStart h.interlace p) (pdrYStart h.interlace p)
            (pdrXStep h.interlace p) (pdrYStep h.interlace p) rb ob =
            .ok (obRow, rawOffRow, rbRow) := by
          simpa [pdrRowSpec, rawOffRow, pw, ph, rowbytes] using hrowSpec
        obtain ⟨hrbLenRow, hobLenRow⟩ :=
          pdr_rowLoop_ok_length d h h.bytesPerPixel
            (h.outChannels * h.outSampleBytes) h.width h.height (ph + 1) ph 0 rawOff
            rowbytes pw (pdrXStart h.interlace p) (pdrYStart h.interlace p)
            (pdrXStep h.interlace p) (pdrYStep h.interlace p) rb ob obRow rawOffRow rbRow hrowLoopOk
        have hrbRowLen : rbRow.length = h.rawSize := by rw [hrbLenRow, hrbLen]
        have hobRowLen : obRow.length = h.outputSize := by rw [hobLenRow, hobLen]
        have hRestRun : ExS Gen.prog s30 pdrLoop2Rest .normal sCol :=
          ExS.seq hGuard (ExS.seq hE31 (ExS.seq hE32 hEloop1))
        have hBranchRun : ExS Gen.prog s pdrLoop2Branch .normal sCol :=
          pdr_loop2_branch_exs s z25 z26 z27 z28 sSched s29 s30 sCol .normal
            hZ25 hZ26 hZ27 hZ28 hSched hE29 hE30 hRestRun
        have hBodyRun : ExS Gen.prog s pdrLoop2Body .normal sCol :=
          pdr_loop2_body_true_exs s hcondLt sCol .normal hBranchRun
        have cfgCol : PdrPassCfg sCol h bc d bytesBd rawBd outBd :=
          cfg.transport
            (fun k hk hk22 => by
              rw [hpresLocCol k (by omega) hk22 (by omega)]
              exact pres_s32 k (by omega))
            (fun b hbo hbr => by rw [hpresMemCol b hbo hbr, mem_s32])
            (by rw [hroCol, ro_s32])
        have h24Col : sCol.locals 24 = some (.int u32 p) := by
          rw [hpresLocCol 24 (by decide) (by decide) (by decide)]
          exact h24_s32
        obtain ⟨sStep, hEStep, h24Step, hpresStep, hmemStep, hroStep⟩ :=
          pdr_loop2_step_exs sCol h d bytesBd rawBd outBd p cfgCol h24Col hp_lt
        have cfgStep : PdrPassCfg sStep h bc d bytesBd rawBd outBd :=
          cfg.transport
            (fun k hk hk22 => by
              rw [hpresStep k (by omega), hpresLocCol k (by omega) hk22 (by omega)]
              exact pres_s32 k (by omega))
            (fun b hbo hbr => by
              rw [hmemStep, hpresMemCol b hbo hbr, mem_s32])
            (by rw [hroStep, hroCol, ro_s32])
        have h22Step : sStep.locals 22 = some (.int u64 rawOffRow) := by
          rw [hpresStep 22 (by decide)]
          exact h22Col
        have hmemRawStep : sStep.mem rawBd = some rbRow := by
          rw [hmemStep]; exact hmemRawCol
        have hmemOutStep : sStep.mem outBd = some obRow := by
          rw [hmemStep]; exact hmemOutCol
        have hboundNext : rawOffRow + pdrRawRem h.width h.height
            (pngBitsPerPixel bc h.bitDepth) h.interlace (p + 1) ≤ rbRow.length := by
          rw [hrbRowLen]
          have hb := hbound
          rw [hrem] at hb
          dsimp [rawOffRow]
          omega
        have hIH := ih (p + 1) rawOffRow sStep rbRow obRow (by omega) cfgStep
          h22Step h24Step hmemRawStep hmemOutStep hrbRowLen hobRowLen hboundNext
        have hspecRun : pdrPassSpec d h bc ((n + 1) + 1) p rawOff rb ob =
            pdrPassSpec d h bc (n + 1) (p + 1) rawOffRow rbRow obRow :=
          pdr_passLoop_run_eq d h bc (n + 1) p rawOff rb ob obRow rawOffRow rbRow
            hp_ge_false hzero' hrowLoopOk
        rcases hIH with hok | herr28 | herr29
        · rcases hok with ⟨ob', hspecNext, sFinal, hloopNext, hmemOutF⟩
          have hloopLoop : ExS Gen.prog sStep (.loop pdrLoop2Body pdrLoop2Step) .normal sFinal := by
            simpa [pdr_loop2_gen_eq] using hloopNext
          have hloopAll : ExS Gen.prog s (.loop pdrLoop2Body pdrLoop2Step) .normal sFinal :=
            ExS.loop_next hBodyRun (Or.inl rfl) hEStep hloopLoop
          have hloopFinal : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop2 .normal sFinal := by
            simpa [pdr_loop2_gen_eq] using hloopAll
          left
          refine ⟨ob', ?_, sFinal, hloopFinal, hmemOutF⟩
          rw [hspecRun]; exact hspecNext
        · rcases herr28 with ⟨hspecNext, sFinal, hloopNext⟩
          have hloopLoop : ExS Gen.prog sStep (.loop pdrLoop2Body pdrLoop2Step)
              (.ret (some (.int i32 28))) sFinal := by
            simpa [pdr_loop2_gen_eq] using hloopNext
          have hloopAll : ExS Gen.prog s (.loop pdrLoop2Body pdrLoop2Step)
              (.ret (some (.int i32 28))) sFinal :=
            ExS.loop_next hBodyRun (Or.inl rfl) hEStep hloopLoop
          have hloopFinal : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop2
              (.ret (some (.int i32 28))) sFinal := by
            simpa [pdr_loop2_gen_eq] using hloopAll
          right; left
          refine ⟨?_, sFinal, hloopFinal⟩
          rw [hspecRun]; exact hspecNext
        · rcases herr29 with ⟨hspecNext, sFinal, hloopNext⟩
          have hloopLoop : ExS Gen.prog sStep (.loop pdrLoop2Body pdrLoop2Step)
              (.ret (some (.int i32 29))) sFinal := by
            simpa [pdr_loop2_gen_eq] using hloopNext
          have hloopAll : ExS Gen.prog s (.loop pdrLoop2Body pdrLoop2Step)
              (.ret (some (.int i32 29))) sFinal :=
            ExS.loop_next hBodyRun (Or.inl rfl) hEStep hloopLoop
          have hloopFinal : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop2
              (.ret (some (.int i32 29))) sFinal := by
            simpa [pdr_loop2_gen_eq] using hloopAll
          right; right
          refine ⟨?_, sFinal, hloopFinal⟩
          rw [hspecRun]; exact hspecNext
      · -- row loop error 28
        rcases hrow28 with ⟨hrowErr, sRet, hEloop1Ret⟩
        have hrowLoopErr : pngDecodeRaw.rowLoop d h h.bytesPerPixel
            (h.outChannels * h.outSampleBytes) h.width h.height (ph + 1) ph 0 rawOff
            rowbytes pw (pdrXStart h.interlace p) (pdrYStart h.interlace p)
            (pdrXStep h.interlace p) (pdrYStep h.interlace p) rb ob = .error 28 := by
          simpa [pdrRowSpec, pw, ph, rowbytes] using hrowErr
        have hspecErr : pdrPassSpec d h bc ((n + 1) + 1) p rawOff rb ob = .error 28 :=
          pdr_passLoop_error_eq d h bc (n + 1) p rawOff 28 rb ob hp_ge_false hzero' hrowLoopErr
        have hRestRet : ExS Gen.prog s30 pdrLoop2Rest
            (.ret (some (.int i32 28))) sRet :=
          ExS.seq hGuard (ExS.seq hE31 (ExS.seq hE32 hEloop1Ret))
        have hBranchRet : ExS Gen.prog s pdrLoop2Branch
            (.ret (some (.int i32 28))) sRet :=
          pdr_loop2_branch_exs s z25 z26 z27 z28 sSched s29 s30 sRet
            (.ret (some (.int i32 28))) hZ25 hZ26 hZ27 hZ28 hSched hE29 hE30 hRestRet
        have hBodyRet : ExS Gen.prog s pdrLoop2Body
            (.ret (some (.int i32 28))) sRet :=
          pdr_loop2_body_true_exs s hcondLt sRet (.ret (some (.int i32 28))) hBranchRet
        have hloopFinal : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop2
            (.ret (some (.int i32 28))) sRet := by
          rw [pdr_loop2_gen_eq]
          exact ExS.loop_ret hBodyRet
        right; left
        exact ⟨hspecErr, sRet, hloopFinal⟩
      · -- row loop error 29
        rcases hrow29 with ⟨hrowErr, sRet, hEloop1Ret⟩
        have hrowLoopErr : pngDecodeRaw.rowLoop d h h.bytesPerPixel
            (h.outChannels * h.outSampleBytes) h.width h.height (ph + 1) ph 0 rawOff
            rowbytes pw (pdrXStart h.interlace p) (pdrYStart h.interlace p)
            (pdrXStep h.interlace p) (pdrYStep h.interlace p) rb ob = .error 29 := by
          simpa [pdrRowSpec, pw, ph, rowbytes] using hrowErr
        have hspecErr : pdrPassSpec d h bc ((n + 1) + 1) p rawOff rb ob = .error 29 :=
          pdr_passLoop_error_eq d h bc (n + 1) p rawOff 29 rb ob hp_ge_false hzero' hrowLoopErr
        have hRestRet : ExS Gen.prog s30 pdrLoop2Rest
            (.ret (some (.int i32 29))) sRet :=
          ExS.seq hGuard (ExS.seq hE31 (ExS.seq hE32 hEloop1Ret))
        have hBranchRet : ExS Gen.prog s pdrLoop2Branch
            (.ret (some (.int i32 29))) sRet :=
          pdr_loop2_branch_exs s z25 z26 z27 z28 sSched s29 s30 sRet
            (.ret (some (.int i32 29))) hZ25 hZ26 hZ27 hZ28 hSched hE29 hE30 hRestRet
        have hBodyRet : ExS Gen.prog s pdrLoop2Body
            (.ret (some (.int i32 29))) sRet :=
          pdr_loop2_body_true_exs s hcondLt sRet (.ret (some (.int i32 29))) hBranchRet
        have hloopFinal : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop2
            (.ret (some (.int i32 29))) sRet := by
          rw [pdr_loop2_gen_eq]
          exact ExS.loop_ret hBodyRet
        right; right
        exact ⟨hspecErr, sRet, hloopFinal⟩

end NANO.C.Proofs
