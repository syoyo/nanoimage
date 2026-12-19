/-
  Adam7 raw-size loop (`ni_png_header_loop1`) and the geometry phase of
  `ni_png_header` (PNG M4 epilogue).
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiPngHeaderInv
import NANO.C.Proofs.NiPngPassSize
import NANO.C.Proofs.NiPngHeaderTop
import NANO.C.Proofs.NiPngHeaderArith

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 16000000

namespace NANO.C.Proofs
open NANO NANO.C

private theorem locals_upd_of_ne_eq {l : Locals} {i j : Nat} {w : Val}
    (hij : j ≠ i) : (l.upd i w) j = l j := by
  simp [Locals.upd, hij]



/-- `(set 31 xs; set 32 ys; set 33 xst; set 34 yst)` from the Adam7 loop. -/
private def pngSet4 (xs ys xst yst : Nat) : Stmt :=
  (.seq (.set 31 (.const (.int ⟨32, false⟩ xs)))
    (.seq (.set 32 (.const (.int ⟨32, false⟩ ys)))
      (.seq (.set 33 (.const (.int ⟨32, false⟩ xst)))
        (.set 34 (.const (.int ⟨32, false⟩ yst))))))

private theorem png_set4_exs (s : State) (xs ys xst yst : Nat) :
    ExS Gen.prog s (pngSet4 xs ys xst yst) .normal
      ({ s with locals := ((((s.locals.upd 31 (.int ⟨32, false⟩ xs)).upd 32 (.int ⟨32, false⟩ ys)).upd 33 (.int ⟨32, false⟩ xst)).upd 34 (.int ⟨32, false⟩ yst)) } : State) := by
  unfold pngSet4
  refine ExS.seq (ExS.set (i := 31) (EvE.const (v := .int ⟨32, false⟩ xs))) ?_
  refine ExS.seq (ExS.set (i := 32) (EvE.const (v := .int ⟨32, false⟩ ys))) ?_
  refine ExS.seq (ExS.set (i := 33) (EvE.const (v := .int ⟨32, false⟩ xst))) ?_
  exact ExS.set (i := 34) (EvE.const (v := .int ⟨32, false⟩ yst))

private theorem png_set4_full_exs (s : State) (xs ys xst yst : Nat) :
    ∃ s', ExS Gen.prog s (pngSet4 xs ys xst yst) .normal s' ∧
      s'.locals 31 = some (.int ⟨32, false⟩ xs) ∧
      s'.locals 32 = some (.int ⟨32, false⟩ ys) ∧
      s'.locals 33 = some (.int ⟨32, false⟩ xst) ∧
      s'.locals 34 = some (.int ⟨32, false⟩ yst) ∧
      s'.locals 10 = s.locals 10 ∧
      s'.locals 11 = s.locals 11 ∧
      s'.locals 21 = s.locals 21 ∧
      s'.locals 27 = s.locals 27 ∧
      s'.locals 30 = s.locals 30 ∧
      (∀ k, k ≠ 31 → k ≠ 32 → k ≠ 33 → k ≠ 34 → s'.locals k = s.locals k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  let s' : State := { s with locals := ((((s.locals.upd 31 (.int ⟨32, false⟩ xs)).upd 32 (.int ⟨32, false⟩ ys)).upd 33 (.int ⟨32, false⟩ xst)).upd 34 (.int ⟨32, false⟩ yst)) }
  refine ⟨s', png_set4_exs s xs ys xst yst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  all_goals simp [s', Locals.upd]
  intro k h1 h2 h3 h4
  simp [s', Locals.upd, h1, h2, h3, h4]

/-- The schedule if-chain of the Adam7 loop. -/
private def pngLoop1Sched : Stmt := (.ite (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 0))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 8))) (.set 34 (.const (.int ⟨32, false⟩ 8)))))) (.ite (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 1))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 4))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 8))) (.set 34 (.const (.int ⟨32, false⟩ 8)))))) (.ite (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 2))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 4))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 4))) (.set 34 (.const (.int ⟨32, false⟩ 8)))))) (.ite (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 3))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 2))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 4))) (.set 34 (.const (.int ⟨32, false⟩ 4)))))) (.ite (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 4))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 2))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 2))) (.set 34 (.const (.int ⟨32, false⟩ 4)))))) (.ite (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 5))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 1))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 2))) (.set 34 (.const (.int ⟨32, false⟩ 2)))))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 1))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 1))) (.set 34 (.const (.int ⟨32, false⟩ 2))))))))))))

/-- The calls and accumulation tail of the Adam7 loop body. -/
private def pngLoop1Tail : Stmt := (.seq (.call (some 35) 30 [ (.var 10) , (.var 31) , (.var 33) ]) (.seq (.call (some 36) 30 [ (.var 11) , (.var 32) , (.var 34) ]) (.ite (.land (.bin .ne (some ⟨32, false⟩) (.var 35) (.const (.int ⟨32, false⟩ 0))) (.bin .ne (some ⟨32, false⟩) (.var 36) (.const (.int ⟨32, false⟩ 0)))) (.seq (.set 37 (.bin .shr (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 35)) (.cast ⟨64, false⟩ (.var 21))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) (.const (.int ⟨32, false⟩ 3)))) (.set 27 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 27)) (.cast ⟨64, false⟩ (.bin .mul (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 37) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.cast ⟨64, false⟩ (.var 36)))))))) .skip)))

/-- The body of one loop iteration (selected when `pass < 7`). -/
private def pngLoop1Body : Stmt := (.ite (.bin .lt (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 7))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 34 (.const (.int ⟨32, false⟩ 0))) (.seq (.ite (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 0))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 8))) (.set 34 (.const (.int ⟨32, false⟩ 8)))))) (.ite (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 1))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 4))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 8))) (.set 34 (.const (.int ⟨32, false⟩ 8)))))) (.ite (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 2))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 4))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 4))) (.set 34 (.const (.int ⟨32, false⟩ 8)))))) (.ite (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 3))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 2))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 4))) (.set 34 (.const (.int ⟨32, false⟩ 4)))))) (.ite (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 4))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 2))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 2))) (.set 34 (.const (.int ⟨32, false⟩ 4)))))) (.ite (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 5))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 1))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 2))) (.set 34 (.const (.int ⟨32, false⟩ 2)))))) (.seq (.set 31 (.const (.int ⟨32, false⟩ 0))) (.seq (.set 32 (.const (.int ⟨32, false⟩ 1))) (.seq (.set 33 (.const (.int ⟨32, false⟩ 1))) (.set 34 (.const (.int ⟨32, false⟩ 2)))))))))))) (.seq (.call (some 35) 30 [ (.var 10) , (.var 31) , (.var 33) ]) (.seq (.call (some 36) 30 [ (.var 11) , (.var 32) , (.var 34) ]) (.ite (.land (.bin .ne (some ⟨32, false⟩) (.var 35) (.const (.int ⟨32, false⟩ 0))) (.bin .ne (some ⟨32, false⟩) (.var 36) (.const (.int ⟨32, false⟩ 0)))) (.seq (.set 37 (.bin .shr (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 35)) (.cast ⟨64, false⟩ (.var 21))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) (.const (.int ⟨32, false⟩ 3)))) (.set 27 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 27)) (.cast ⟨64, false⟩ (.bin .mul (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 37) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.cast ⟨64, false⟩ (.var 36)))))))) .skip)))))))) .brk)

/-- The loop step (increment `pass`). -/
private def pngLoop1Step : Stmt := (.set 30 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 30)) (.const (.int ⟨32, false⟩ 1)))))

private theorem png_loop1_schedule_exs (p : Nat) (hp : p < 7) (s : State)
    (h30 : s.locals 30 = some (.int ⟨32, false⟩ p)) :
    ∃ s', ExS Gen.prog s pngLoop1Sched .normal s' ∧
      s'.locals 31 = some (.int ⟨32, false⟩ (pngAdam7XStart.getD p 0)) ∧
      s'.locals 32 = some (.int ⟨32, false⟩ (pngAdam7YStart.getD p 0)) ∧
      s'.locals 33 = some (.int ⟨32, false⟩ (pngAdam7XStep.getD p 0)) ∧
      s'.locals 34 = some (.int ⟨32, false⟩ (pngAdam7YStep.getD p 0)) ∧
      s'.locals 10 = s.locals 10 ∧
      s'.locals 11 = s.locals 11 ∧
      s'.locals 21 = s.locals 21 ∧
      s'.locals 27 = s.locals 27 ∧
      s'.locals 30 = s.locals 30 ∧
      (∀ k, k < 30 → s'.locals k = s.locals k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hpc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨s1, hs1, h31, h32, h33, h34, h10, h11, h21, h27, h30s, hpres, hmem, hro⟩ := png_set4_full_exs s 0 0 8 8
    unfold pngLoop1Sched
    refine ⟨s1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      have hc0 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 0))) (boolVal true) :=
        ev_u32_eq_true h30 rfl
      refine ExS.ite hc0 (truthy_boolVal true) ?_
      exact hs1
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h31
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h32
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h33
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h34
    · exact h10
    · exact h11
    · exact h21
    · exact h27
    · exact h30s
    · intro k hk; exact hpres k (by omega) (by omega) (by omega) (by omega)
    · exact hmem
    · exact hro
  · obtain ⟨s1, hs1, h31, h32, h33, h34, h10, h11, h21, h27, h30s, hpres, hmem, hro⟩ := png_set4_full_exs s 4 0 8 8
    unfold pngLoop1Sched
    refine ⟨s1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      have hc0 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 0))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc0 (truthy_boolVal false) ?_
      have hc1 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 1))) (boolVal true) :=
        ev_u32_eq_true h30 rfl
      refine ExS.ite hc1 (truthy_boolVal true) ?_
      exact hs1
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h31
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h32
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h33
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h34
    · exact h10
    · exact h11
    · exact h21
    · exact h27
    · exact h30s
    · intro k hk; exact hpres k (by omega) (by omega) (by omega) (by omega)
    · exact hmem
    · exact hro
  · obtain ⟨s1, hs1, h31, h32, h33, h34, h10, h11, h21, h27, h30s, hpres, hmem, hro⟩ := png_set4_full_exs s 0 4 4 8
    unfold pngLoop1Sched
    refine ⟨s1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      have hc0 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 0))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc0 (truthy_boolVal false) ?_
      have hc1 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc1 (truthy_boolVal false) ?_
      have hc2 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 2))) (boolVal true) :=
        ev_u32_eq_true h30 rfl
      refine ExS.ite hc2 (truthy_boolVal true) ?_
      exact hs1
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h31
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h32
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h33
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h34
    · exact h10
    · exact h11
    · exact h21
    · exact h27
    · exact h30s
    · intro k hk; exact hpres k (by omega) (by omega) (by omega) (by omega)
    · exact hmem
    · exact hro
  · obtain ⟨s1, hs1, h31, h32, h33, h34, h10, h11, h21, h27, h30s, hpres, hmem, hro⟩ := png_set4_full_exs s 2 0 4 4
    unfold pngLoop1Sched
    refine ⟨s1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      have hc0 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 0))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc0 (truthy_boolVal false) ?_
      have hc1 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc1 (truthy_boolVal false) ?_
      have hc2 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc2 (truthy_boolVal false) ?_
      have hc3 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 3))) (boolVal true) :=
        ev_u32_eq_true h30 rfl
      refine ExS.ite hc3 (truthy_boolVal true) ?_
      exact hs1
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h31
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h32
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h33
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h34
    · exact h10
    · exact h11
    · exact h21
    · exact h27
    · exact h30s
    · intro k hk; exact hpres k (by omega) (by omega) (by omega) (by omega)
    · exact hmem
    · exact hro
  · obtain ⟨s1, hs1, h31, h32, h33, h34, h10, h11, h21, h27, h30s, hpres, hmem, hro⟩ := png_set4_full_exs s 0 2 2 4
    unfold pngLoop1Sched
    refine ⟨s1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      have hc0 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 0))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc0 (truthy_boolVal false) ?_
      have hc1 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc1 (truthy_boolVal false) ?_
      have hc2 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc2 (truthy_boolVal false) ?_
      have hc3 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 3))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc3 (truthy_boolVal false) ?_
      have hc4 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 4))) (boolVal true) :=
        ev_u32_eq_true h30 rfl
      refine ExS.ite hc4 (truthy_boolVal true) ?_
      exact hs1
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h31
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h32
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h33
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h34
    · exact h10
    · exact h11
    · exact h21
    · exact h27
    · exact h30s
    · intro k hk; exact hpres k (by omega) (by omega) (by omega) (by omega)
    · exact hmem
    · exact hro
  · obtain ⟨s1, hs1, h31, h32, h33, h34, h10, h11, h21, h27, h30s, hpres, hmem, hro⟩ := png_set4_full_exs s 1 0 2 2
    unfold pngLoop1Sched
    refine ⟨s1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      have hc0 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 0))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc0 (truthy_boolVal false) ?_
      have hc1 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc1 (truthy_boolVal false) ?_
      have hc2 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc2 (truthy_boolVal false) ?_
      have hc3 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 3))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc3 (truthy_boolVal false) ?_
      have hc4 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc4 (truthy_boolVal false) ?_
      have hc5 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 5))) (boolVal true) :=
        ev_u32_eq_true h30 rfl
      refine ExS.ite hc5 (truthy_boolVal true) ?_
      exact hs1
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h31
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h32
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h33
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h34
    · exact h10
    · exact h11
    · exact h21
    · exact h27
    · exact h30s
    · intro k hk; exact hpres k (by omega) (by omega) (by omega) (by omega)
    · exact hmem
    · exact hro
  · obtain ⟨s1, hs1, h31, h32, h33, h34, h10, h11, h21, h27, h30s, hpres, hmem, hro⟩ := png_set4_full_exs s 0 1 1 2
    unfold pngLoop1Sched
    refine ⟨s1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      have hc0 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 0))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc0 (truthy_boolVal false) ?_
      have hc1 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc1 (truthy_boolVal false) ?_
      have hc2 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc2 (truthy_boolVal false) ?_
      have hc3 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 3))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc3 (truthy_boolVal false) ?_
      have hc4 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc4 (truthy_boolVal false) ?_
      have hc5 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 5))) (boolVal false) :=
        ev_u32_eq_false h30 (by decide)
      refine ExS.ite hc5 (truthy_boolVal false) ?_
      exact hs1
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h31
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h32
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h33
    · simpa [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] using h34
    · exact h10
    · exact h11
    · exact h21
    · exact h27
    · exact h30s
    · intro k hk; exact hpres k (by omega) (by omega) (by omega) (by omega)
    · exact hmem
    · exact hro

private theorem png_loop1_tail_exs {s : State} {width height bpp acc xs ys xst yst : Nat}
    (h10 : s.locals 10 = some (.int ⟨32, false⟩ width))
    (h11 : s.locals 11 = some (.int ⟨32, false⟩ height))
    (h21 : s.locals 21 = some (.int ⟨32, false⟩ bpp))
    (h27 : s.locals 27 = some (.int ⟨64, false⟩ acc))
    (h31 : s.locals 31 = some (.int ⟨32, false⟩ xs))
    (h32 : s.locals 32 = some (.int ⟨32, false⟩ ys))
    (h33 : s.locals 33 = some (.int ⟨32, false⟩ xst))
    (h34 : s.locals 34 = some (.int ⟨32, false⟩ yst))
    (hw32 : width < 4294967296) (hh32 : height < 4294967296)
    (hbpp64 : bpp ≤ 64)
    (hxs32 : xs < 4294967296) (hys32 : ys < 4294967296)
    (hxst32 : xst < 4294967296) (hyst32 : yst < 4294967296)
    (hxst0 : 0 < xst) (hyst0 : 0 < yst)
    (hsafeW : width - xs + xst < 4294967296)
    (hsafeH : height - ys + yst < 4294967296)
    (hacc64 : acc < 18446744073709551616) :
    ∃ s', ExS Gen.prog s pngLoop1Tail .normal s' ∧
      s'.locals 10 = some (.int ⟨32, false⟩ width) ∧
      s'.locals 11 = some (.int ⟨32, false⟩ height) ∧
      s'.locals 21 = some (.int ⟨32, false⟩ bpp) ∧
      s'.locals 30 = s.locals 30 ∧
      (∀ k, k < 30 → k ≠ 27 → s'.locals k = s.locals k) ∧
      s'.locals 27 = some (.int ⟨64, false⟩
        ((acc + (if pngPassSize width xs xst ≠ 0 ∧ pngPassSize height ys yst ≠ 0
                 then (pngRowBytes (pngPassSize width xs xst) bpp + 1) * pngPassSize height ys yst
                 else 0)) % 18446744073709551616)) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  let pw := pngPassSize width xs xst
  let ph := pngPassSize height ys yst
  let rb := pngRowBytes pw bpp
  have hpw32 : pw < 4294967296 := pngPassSize_lt hw32 hsafeW
  have hph32 : ph < 4294967296 := pngPassSize_lt hh32 hsafeH
  have hbpp32 : bpp < 4294967296 := by omega
  have hprod_small : pw * bpp + 7 ≤ 4294967295 * 64 + 7 := by
    have hm : pw * bpp ≤ (4294967295 : Nat) * 64 :=
      Nat.mul_le_mul (by omega) hbpp64
    omega
  have hprod_bound : pw * bpp + 7 < 18446744073709551616 := by omega
  have hrb_lt : rb < 18446744073709551616 := by
    unfold rb pngRowBytes
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hprod_bound
  have hrb_small : rb ≤ 4294967295 * 64 + 7 := by
    unfold rb pngRowBytes
    exact le_trans (Nat.div_le_self _ _) hprod_small
  have hrb1_lt : rb + 1 < 18446744073709551616 := by omega
  -- first call: local 35 = pass width
  have hargs1 : EvArgs Gen.prog s [.var 10, .var 31, .var 33]
      [.int ⟨32, false⟩ width, .int ⟨32, false⟩ xs, .int ⟨32, false⟩ xst] :=
    EvArgs.cons (EvE.var h10) (EvArgs.cons (EvE.var h31) (EvArgs.cons (EvE.var h33) EvArgs.nil))
  have hbody1 : ExS Gen.prog
      ⟨frameLocals Gen.ni_png_pass_size.params
          [.int ⟨32, false⟩ width, .int ⟨32, false⟩ xs, .int ⟨32, false⟩ xst], s.mem, s.ro⟩
      Gen.ni_png_pass_size.body
      (.ret (some (.int ⟨32, false⟩ pw)))
      ⟨frameLocals Gen.ni_png_pass_size.params
          [.int ⟨32, false⟩ width, .int ⟨32, false⟩ xs, .int ⟨32, false⟩ xst], s.mem, s.ro⟩ :=
    ni_png_pass_size_exs s.mem s.ro width xs xst hw32 hxs32 hxst32 hxst0 hsafeW
  let v35 : Val := .int ⟨32, false⟩ pw
  let s35 : State := { s with locals := s.locals.upd 35 v35 }
  have hcall1 : ExS Gen.prog s (.call (some 35) 30 [.var 10, .var 31, .var 33]) .normal s35 := by
    refine ExS.call_dst (d := 35) (f := 30)
      (args := [.var 10, .var 31, .var 33])
      (vs := [.int ⟨32, false⟩ width, .int ⟨32, false⟩ xs, .int ⟨32, false⟩ xst])
      (fn := Gen.ni_png_pass_size) (v := v35)
      (s' := ⟨frameLocals Gen.ni_png_pass_size.params
          [.int ⟨32, false⟩ width, .int ⟨32, false⟩ xs, .int ⟨32, false⟩ xst], s.mem, s.ro⟩)
      hargs1 ?_ ?_ ?_
    · rfl
    · rfl
    · exact hbody1
  have h35_35 : s35.locals 35 = some v35 := by simp [s35]
  have h10_35 : s35.locals 10 = some (.int ⟨32, false⟩ width) :=
    locals_upd_of_ne (i := 35) (j := 10) (w := v35) (by decide) h10
  have h11_35 : s35.locals 11 = some (.int ⟨32, false⟩ height) :=
    locals_upd_of_ne (i := 35) (j := 11) (w := v35) (by decide) h11
  have h21_35 : s35.locals 21 = some (.int ⟨32, false⟩ bpp) :=
    locals_upd_of_ne (i := 35) (j := 21) (w := v35) (by decide) h21
  have h27_35 : s35.locals 27 = some (.int ⟨64, false⟩ acc) :=
    locals_upd_of_ne (i := 35) (j := 27) (w := v35) (by decide) h27
  have h32_35 : s35.locals 32 = some (.int ⟨32, false⟩ ys) :=
    locals_upd_of_ne (i := 35) (j := 32) (w := v35) (by decide) h32
  have h34_35 : s35.locals 34 = some (.int ⟨32, false⟩ yst) :=
    locals_upd_of_ne (i := 35) (j := 34) (w := v35) (by decide) h34
  have h30_35 : s35.locals 30 = s.locals 30 := by simp [s35, Locals.upd]
  -- second call: local 36 = pass height
  have hargs2 : EvArgs Gen.prog s35 [.var 11, .var 32, .var 34]
      [.int ⟨32, false⟩ height, .int ⟨32, false⟩ ys, .int ⟨32, false⟩ yst] :=
    EvArgs.cons (EvE.var h11_35) (EvArgs.cons (EvE.var h32_35) (EvArgs.cons (EvE.var h34_35) EvArgs.nil))
  have hbody2 : ExS Gen.prog
      ⟨frameLocals Gen.ni_png_pass_size.params
          [.int ⟨32, false⟩ height, .int ⟨32, false⟩ ys, .int ⟨32, false⟩ yst], s35.mem, s35.ro⟩
      Gen.ni_png_pass_size.body
      (.ret (some (.int ⟨32, false⟩ ph)))
      ⟨frameLocals Gen.ni_png_pass_size.params
          [.int ⟨32, false⟩ height, .int ⟨32, false⟩ ys, .int ⟨32, false⟩ yst], s35.mem, s35.ro⟩ :=
    ni_png_pass_size_exs s35.mem s35.ro height ys yst hh32 hys32 hyst32 hyst0 hsafeH
  let v36 : Val := .int ⟨32, false⟩ ph
  let s36 : State := { s35 with locals := s35.locals.upd 36 v36 }
  have hcall2 : ExS Gen.prog s35 (.call (some 36) 30 [.var 11, .var 32, .var 34]) .normal s36 := by
    refine ExS.call_dst (d := 36) (f := 30)
      (args := [.var 11, .var 32, .var 34])
      (vs := [.int ⟨32, false⟩ height, .int ⟨32, false⟩ ys, .int ⟨32, false⟩ yst])
      (fn := Gen.ni_png_pass_size) (v := v36)
      (s' := ⟨frameLocals Gen.ni_png_pass_size.params
          [.int ⟨32, false⟩ height, .int ⟨32, false⟩ ys, .int ⟨32, false⟩ yst], s35.mem, s35.ro⟩)
      hargs2 ?_ ?_ ?_
    · rfl
    · rfl
    · exact hbody2
  have h35_36 : s36.locals 35 = some (.int ⟨32, false⟩ pw) :=
    locals_upd_of_ne (i := 36) (j := 35) (w := v36) (by decide) h35_35
  have h36_36 : s36.locals 36 = some v36 := by simp [s36]
  have h10_36 : s36.locals 10 = some (.int ⟨32, false⟩ width) :=
    locals_upd_of_ne (i := 36) (j := 10) (w := v36) (by decide) h10_35
  have h11_36 : s36.locals 11 = some (.int ⟨32, false⟩ height) :=
    locals_upd_of_ne (i := 36) (j := 11) (w := v36) (by decide) h11_35
  have h21_36 : s36.locals 21 = some (.int ⟨32, false⟩ bpp) :=
    locals_upd_of_ne (i := 36) (j := 21) (w := v36) (by decide) h21_35
  have h27_36 : s36.locals 27 = some (.int ⟨64, false⟩ acc) :=
    locals_upd_of_ne (i := 36) (j := 27) (w := v36) (by decide) h27_35
  have h30_36 : s36.locals 30 = s.locals 30 := by simp [s36, Locals.upd, h30_35]
  have hmem36 : s36.mem = s.mem := rfl
  have hro36 : s36.ro = s.ro := rfl
  by_cases hpos : pw ≠ 0 ∧ ph ≠ 0
  · have hpwne : pw ≠ 0 := hpos.1
    have hphne : ph ≠ 0 := hpos.2
    have hneL : EvE Gen.prog s36
        (.bin .ne (some ⟨32, false⟩) (.var 35) (.const (.int ⟨32, false⟩ 0))) (boolVal true) :=
      png_ev_u32_ne_true h35_36 hpwne
    have hneR : EvE Gen.prog s36
        (.bin .ne (some ⟨32, false⟩) (.var 36) (.const (.int ⟨32, false⟩ 0))) (boolVal true) :=
      png_ev_u32_ne_true h36_36 hphne
    have hcondT : EvE Gen.prog s36
        (.land (.bin .ne (some ⟨32, false⟩) (.var 35) (.const (.int ⟨32, false⟩ 0)))
               (.bin .ne (some ⟨32, false⟩) (.var 36) (.const (.int ⟨32, false⟩ 0)))) (boolVal true) :=
      EvE.land_true hneL (truthy_boolVal true) hneR (truthy_boolVal true)
    -- set 37: row bytes (rb)
    have hcast35 : EvE Gen.prog s36 (.cast ⟨64, false⟩ (.var 35)) (.int ⟨64, false⟩ pw) :=
      png_ev_cast_u32_u64 (EvE.var h35_36) hpw32
    have hcast21 : EvE Gen.prog s36 (.cast ⟨64, false⟩ (.var 21)) (.int ⟨64, false⟩ bpp) :=
      png_ev_cast_u32_u64 (EvE.var h21_36) hbpp32
    have hprod_lt : pw * bpp < 18446744073709551616 := by omega
    have hmul : EvE Gen.prog s36
        (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 35)) (.cast ⟨64, false⟩ (.var 21)))
        (.int ⟨64, false⟩ (pw * bpp)) :=
      png_ev_u64_mul_exact hcast35 hcast21 hprod_lt
    have hconst7 : EvE Gen.prog s36 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))
        (.int ⟨64, false⟩ 7) :=
      png_ev_cast_u32_u64 (EvE.const (v := .int ⟨32, false⟩ 7)) (by decide)
    have hadd7_lt : pw * bpp + 7 < 18446744073709551616 := hprod_bound
    have hadd7 : EvE Gen.prog s36
        (.bin .add (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 35)) (.cast ⟨64, false⟩ (.var 21)))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))
        (.int ⟨64, false⟩ (pw * bpp + 7)) :=
      png_ev_u64_add_exact hmul hconst7 hadd7_lt
    have hshr37 : EvE Gen.prog s36
        (.bin .shr (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 35)) (.cast ⟨64, false⟩ (.var 21)))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))
          (.const (.int ⟨32, false⟩ 3)))
        (.int ⟨64, false⟩ rb) := by
      have h := png_ev_u64_shr3 hadd7
      simpa [rb, pngRowBytes] using h
    let v37 : Val := .int ⟨64, false⟩ rb
    let s37 : State := { s36 with locals := s36.locals.upd 37 v37 }
    have hset37 : ExS Gen.prog s36
        (.set 37 (.bin .shr (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 35)) (.cast ⟨64, false⟩ (.var 21)))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))
          (.const (.int ⟨32, false⟩ 3)))) .normal s37 :=
      ExS.set (i := 37) hshr37
    have h37_37 : s37.locals 37 = some v37 := by simp [s37]
    have h27_37 : s37.locals 27 = some (.int ⟨64, false⟩ acc) :=
      locals_upd_of_ne (i := 37) (j := 27) (w := v37) (by decide) h27_36
    have h36_37 : s37.locals 36 = some (.int ⟨32, false⟩ ph) :=
      locals_upd_of_ne (i := 37) (j := 36) (w := v37) (by decide) h36_36
    have h10_37 : s37.locals 10 = some (.int ⟨32, false⟩ width) :=
      locals_upd_of_ne (i := 37) (j := 10) (w := v37) (by decide) h10_36
    have h11_37 : s37.locals 11 = some (.int ⟨32, false⟩ height) :=
      locals_upd_of_ne (i := 37) (j := 11) (w := v37) (by decide) h11_36
    have h21_37 : s37.locals 21 = some (.int ⟨32, false⟩ bpp) :=
      locals_upd_of_ne (i := 37) (j := 21) (w := v37) (by decide) h21_36
    have h30_37 : s37.locals 30 = s.locals 30 := by simp [s37, Locals.upd, h30_36]
    -- set 27: accumulate the pass
    have hcast27 : EvE Gen.prog s37 (.cast ⟨64, false⟩ (.var 27)) (.int ⟨64, false⟩ acc) :=
      png_ev_cast_u64_self (EvE.var h27_37) hacc64
    have hcast37 : EvE Gen.prog s37 (.var 37) (.int ⟨64, false⟩ rb) :=
      EvE.var h37_37
    have hcast1 : EvE Gen.prog s37 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
        (.int ⟨64, false⟩ 1) :=
      png_ev_cast_u32_u64 (EvE.const (v := .int ⟨32, false⟩ 1)) (by decide)
    have hadd1 : EvE Gen.prog s37
        (.bin .add (some ⟨64, false⟩)
          (.var 37) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
        (.int ⟨64, false⟩ (rb + 1)) :=
      png_ev_u64_add_exact (EvE.var h37_37) hcast1 hrb1_lt
    have hcast36 : EvE Gen.prog s37 (.cast ⟨64, false⟩ (.var 36)) (.int ⟨64, false⟩ ph) :=
      png_ev_cast_u32_u64 (EvE.var h36_37) hph32
    have hmul2 : EvE Gen.prog s37
        (.bin .mul (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩)
            (.var 37) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
          (.cast ⟨64, false⟩ (.var 36)))
        (.int ⟨64, false⟩ ((rb + 1) * ph % 18446744073709551616)) :=
      png_ev_u64_mul_wrap hadd1 hcast36
    have hcmul2 : EvE Gen.prog s37
        (.cast ⟨64, false⟩
          (.bin .mul (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩)
              (.var 37) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
            (.cast ⟨64, false⟩ (.var 36))))
        (.int ⟨64, false⟩ ((rb + 1) * ph % 18446744073709551616)) :=
      png_ev_cast_u64_self hmul2 (Nat.mod_lt _ (by decide))
    have hadd2 : EvE Gen.prog s37
        (.bin .add (some ⟨64, false⟩)
          (.cast ⟨64, false⟩ (.var 27))
          (.cast ⟨64, false⟩
            (.bin .mul (some ⟨64, false⟩)
              (.bin .add (some ⟨64, false⟩)
                (.var 37) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
              (.cast ⟨64, false⟩ (.var 36)))))
        (.int ⟨64, false⟩ ((acc + ((rb + 1) * ph % 18446744073709551616)) % 18446744073709551616)) :=
      png_ev_u64_add_wrap hcast27 hcmul2
    let v27 : Val := .int ⟨64, false⟩ ((acc + ((rb + 1) * ph % 18446744073709551616)) % 18446744073709551616)
    let s27 : State := { s37 with locals := s37.locals.upd 27 v27 }
    have hset27 : ExS Gen.prog s37
        (.set 27 (.cast ⟨64, false⟩
          (.bin .add (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 27))
            (.cast ⟨64, false⟩
              (.bin .mul (some ⟨64, false⟩)
                (.bin .add (some ⟨64, false⟩)
                  (.var 37) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
                (.cast ⟨64, false⟩ (.var 36))))))) .normal s27 :=
      ExS.set (i := 27) (png_ev_cast_u64_self hadd2 (Nat.mod_lt _ (by decide)))
    have h10_27 : s27.locals 10 = some (.int ⟨32, false⟩ width) :=
      locals_upd_of_ne (i := 27) (j := 10) (w := v27) (by decide) h10_37
    have h11_27 : s27.locals 11 = some (.int ⟨32, false⟩ height) :=
      locals_upd_of_ne (i := 27) (j := 11) (w := v27) (by decide) h11_37
    have h21_27 : s27.locals 21 = some (.int ⟨32, false⟩ bpp) :=
      locals_upd_of_ne (i := 27) (j := 21) (w := v27) (by decide) h21_37
    have h30_27 : s27.locals 30 = s.locals 30 := by simp [s27, Locals.upd, h30_37]
    have h27_27 : s27.locals 27 = some v27 := by simp [s27]
    refine ⟨s27, ExS.seq hcall1 (ExS.seq hcall2
      (ExS.ite hcondT (truthy_boolVal true) (ExS.seq hset37 hset27))), h10_27, h11_27, h21_27, h30_27, ?_,
      ?_, rfl, rfl⟩
    · intro k hk h27k
      have hk37 : k ≠ 37 := by omega
      have hk27 : k ≠ 27 := h27k
      have hk36 : k ≠ 36 := by omega
      have hk35 : k ≠ 35 := by omega
      have h10_36k := h10_36
      -- We need s27.locals k = s.locals k.  The only locals written by
      -- calls 35/36 and sets 37/27 are 35,36,37,27.
      rw [show s27.locals k = s37.locals k from locals_upd_of_ne_eq (i := 27) (j := k) (w := v27) hk27]
      rw [show s37.locals k = s36.locals k from locals_upd_of_ne_eq (i := 37) (j := k) (w := v37) hk37]
      rw [show s36.locals k = s35.locals k from locals_upd_of_ne_eq (i := 36) (j := k) (w := v36) hk36]
      rw [show s35.locals k = s.locals k from locals_upd_of_ne_eq (i := 35) (j := k) (w := v35) hk35]
    have hv : v27 = .int ⟨64, false⟩
        ((acc + (if pngPassSize width xs xst ≠ 0 ∧ pngPassSize height ys yst ≠ 0
                 then (pngRowBytes (pngPassSize width xs xst) bpp + 1) * pngPassSize height ys yst
                 else 0)) % 18446744073709551616) := by
      unfold v27
      have h1 : (acc + ((rb + 1) * ph % 18446744073709551616)) % 18446744073709551616
          = (acc + (rb + 1) * ph) % 18446744073709551616 := png_add_mod_mod acc ((rb + 1) * ph) 18446744073709551616
      rw [h1]
      simp [hpos, rb, pw, ph]
    rw [h27_27, hv]
  · -- zero pass size: skip the update
    have hpw_or : pw = 0 ∨ ph = 0 := by
      by_contra h
      push_neg at h
      exact hpos h
    have hcondF : EvE Gen.prog s36
        (.land (.bin .ne (some ⟨32, false⟩) (.var 35) (.const (.int ⟨32, false⟩ 0)))
               (.bin .ne (some ⟨32, false⟩) (.var 36) (.const (.int ⟨32, false⟩ 0)))) (boolVal false) := by
      by_cases hpw0 : pw = 0
      · have hneF : EvE Gen.prog s36
            (.bin .ne (some ⟨32, false⟩) (.var 35) (.const (.int ⟨32, false⟩ 0))) (boolVal false) :=
          png_ev_u32_ne_false h35_36 hpw0
        exact EvE.land_false hneF (truthy_boolVal false)
      · have hph0 : ph = 0 := by
          rcases hpw_or with h | h
          · exact absurd h hpw0
          · exact h
        have hneL : EvE Gen.prog s36
            (.bin .ne (some ⟨32, false⟩) (.var 35) (.const (.int ⟨32, false⟩ 0))) (boolVal true) :=
          png_ev_u32_ne_true h35_36 hpw0
        have hneR : EvE Gen.prog s36
            (.bin .ne (some ⟨32, false⟩) (.var 36) (.const (.int ⟨32, false⟩ 0))) (boolVal false) :=
          png_ev_u32_ne_false h36_36 hph0
        exact EvE.land_true hneL (truthy_boolVal true) hneR (truthy_boolVal false)
    have hiter : ExS Gen.prog s36
        (.ite (.land (.bin .ne (some ⟨32, false⟩) (.var 35) (.const (.int ⟨32, false⟩ 0)))
                     (.bin .ne (some ⟨32, false⟩) (.var 36) (.const (.int ⟨32, false⟩ 0))))
          (.seq (.set 37 (.bin .shr (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩)
              (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 35)) (.cast ⟨64, false⟩ (.var 21)))
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))
            (.const (.int ⟨32, false⟩ 3))))
            (.set 27 (.cast ⟨64, false⟩
              (.bin .add (some ⟨64, false⟩)
                (.cast ⟨64, false⟩ (.var 27))
                (.cast ⟨64, false⟩
                  (.bin .mul (some ⟨64, false⟩)
                    (.bin .add (some ⟨64, false⟩)
                      (.var 37) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
                    (.cast ⟨64, false⟩ (.var 36))))))))
          .skip) .normal s36 :=
      ExS.ite hcondF (truthy_boolVal false) ExS.skip
    refine ⟨s36, ExS.seq hcall1 (ExS.seq hcall2 hiter), h10_36, h11_36, h21_36, h30_36, ?_, ?_, hmem36, hro36⟩
    · intro k hk h27k
      have hk36 : k ≠ 36 := by omega
      have hk35 : k ≠ 35 := by omega
      rw [show s36.locals k = s35.locals k from locals_upd_of_ne_eq (i := 36) (j := k) (w := v36) hk36]
      rw [show s35.locals k = s.locals k from locals_upd_of_ne_eq (i := 35) (j := k) (w := v35) hk35]
    have h27eq : s36.locals 27 = some (.int ⟨64, false⟩
        ((acc + (if pngPassSize width xs xst ≠ 0 ∧ pngPassSize height ys yst ≠ 0
                 then (pngRowBytes (pngPassSize width xs xst) bpp + 1) * pngPassSize height ys yst
                 else 0)) % 18446744073709551616)) := by
      rw [h27_36]
      congr 2
      unfold pw ph rb at *
      rw [if_neg hpos, Nat.add_zero, Nat.mod_eq_of_lt hacc64]
    exact h27eq

/-- One Adam7 pass contribution to the raw size. -/
private def pngAdam7PassTerm (width height bpp p : Nat) : Nat :=
  if pngPassSize width (pngAdam7XStart.getD p 0) (pngAdam7XStep.getD p 0) ≠ 0 ∧
      pngPassSize height (pngAdam7YStart.getD p 0) (pngAdam7YStep.getD p 0) ≠ 0
    then (pngRowBytes (pngPassSize width (pngAdam7XStart.getD p 0) (pngAdam7XStep.getD p 0)) bpp + 1) *
         pngPassSize height (pngAdam7YStart.getD p 0) (pngAdam7YStep.getD p 0)
    else 0

private def pngAdam7RawSum (width height bpp p : Nat) : Nat :=
  if p < 7 then pngAdam7PassTerm width height bpp p + pngAdam7RawSum width height bpp (p + 1)
  else 0
termination_by 7 - p
decreasing_by omega

private theorem png_adam7_params_bounds (p : Nat) (hp : p < 7) :
    pngAdam7XStart.getD p 0 < 4294967296 ∧
    pngAdam7YStart.getD p 0 < 4294967296 ∧
    pngAdam7XStep.getD p 0 < 4294967296 ∧
    pngAdam7YStep.getD p 0 < 4294967296 ∧
    0 < pngAdam7XStep.getD p 0 ∧ 0 < pngAdam7YStep.getD p 0 ∧
    pngAdam7XStep.getD p 0 ≤ 8 ∧ pngAdam7YStep.getD p 0 ≤ 8 := by
  have hpc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [pngAdam7XStart, pngAdam7YStart, pngAdam7XStep, pngAdam7YStep] <;> decide

private theorem png_loop1_iter_exs {s : State} {p width height bpp acc : Nat}
    (hp : p < 7)
    (h30 : s.locals 30 = some (.int ⟨32, false⟩ p))
    (h10 : s.locals 10 = some (.int ⟨32, false⟩ width))
    (h11 : s.locals 11 = some (.int ⟨32, false⟩ height))
    (h21 : s.locals 21 = some (.int ⟨32, false⟩ bpp))
    (h27 : s.locals 27 = some (.int ⟨64, false⟩ acc))
    (hw32 : width < 4294967296) (hh32 : height < 4294967296)
    (hwidth8 : width + 8 < 4294967296) (hheight8 : height + 8 < 4294967296)
    (hbpp64 : bpp ≤ 64) (hacc64 : acc < 18446744073709551616) :
    ∃ s' acc', ExS Gen.prog s pngLoop1Body .normal s' ∧
      s'.locals 30 = some (.int ⟨32, false⟩ p) ∧
      s'.locals 10 = some (.int ⟨32, false⟩ width) ∧
      s'.locals 11 = some (.int ⟨32, false⟩ height) ∧
      s'.locals 21 = some (.int ⟨32, false⟩ bpp) ∧
      (∀ k, k < 30 → k ≠ 27 → s'.locals k = s.locals k) ∧
      s'.locals 27 = some (.int ⟨64, false⟩ acc') ∧
      acc' = (acc + pngAdam7PassTerm width height bpp p) % 18446744073709551616 ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hltCond : EvE Gen.prog s
      (.bin .lt (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 7))) (boolVal true) := by
    refine EvE.bin (v := boolVal true) (EvE.var h30)
      (EvE.const (v := .int ⟨32, false⟩ 7)) ?_
    rw [bin_u32_ltu, decide_eq_true hp]
  -- four zero sets
  let z1 : State := { s with locals := s.locals.upd 31 (.int ⟨32, false⟩ 0) }
  let z2 : State := { z1 with locals := z1.locals.upd 32 (.int ⟨32, false⟩ 0) }
  let z3 : State := { z2 with locals := z2.locals.upd 33 (.int ⟨32, false⟩ 0) }
  let z4 : State := { z3 with locals := z3.locals.upd 34 (.int ⟨32, false⟩ 0) }
  have hset31 : ExS Gen.prog s (.set 31 (.const (.int ⟨32, false⟩ 0))) .normal z1 :=
    ExS.set (i := 31) (EvE.const (v := .int ⟨32, false⟩ 0))
  have hset32 : ExS Gen.prog z1 (.set 32 (.const (.int ⟨32, false⟩ 0))) .normal z2 :=
    ExS.set (i := 32) (EvE.const (v := .int ⟨32, false⟩ 0))
  have hset33 : ExS Gen.prog z2 (.set 33 (.const (.int ⟨32, false⟩ 0))) .normal z3 :=
    ExS.set (i := 33) (EvE.const (v := .int ⟨32, false⟩ 0))
  have hset34 : ExS Gen.prog z3 (.set 34 (.const (.int ⟨32, false⟩ 0))) .normal z4 :=
    ExS.set (i := 34) (EvE.const (v := .int ⟨32, false⟩ 0))
  have h10_z4 : z4.locals 10 = some (.int ⟨32, false⟩ width) := by
    simp [z4, z3, z2, z1, Locals.upd, h10]
  have h11_z4 : z4.locals 11 = some (.int ⟨32, false⟩ height) := by
    simp [z4, z3, z2, z1, Locals.upd, h11]
  have h21_z4 : z4.locals 21 = some (.int ⟨32, false⟩ bpp) := by
    simp [z4, z3, z2, z1, Locals.upd, h21]
  have h27_z4 : z4.locals 27 = some (.int ⟨64, false⟩ acc) := by
    simp [z4, z3, z2, z1, Locals.upd, h27]
  have h30_z4 : z4.locals 30 = some (.int ⟨32, false⟩ p) := by
    simp [z4, z3, z2, z1, Locals.upd, h30]
  have hmem_z4 : z4.mem = s.mem := rfl
  have hro_z4 : z4.ro = s.ro := rfl
  have hpres_z4 : ∀ k, k < 30 → z4.locals k = s.locals k := by
    intro k hk
    have hk31 : k ≠ 31 := by omega
    have hk32 : k ≠ 32 := by omega
    have hk33 : k ≠ 33 := by omega
    have hk34 : k ≠ 34 := by omega
    simp [z4, z3, z2, z1, Locals.upd, hk31, hk32, hk33, hk34]
  obtain ⟨s1, hsched, h31_s1, h32_s1, h33_s1, h34_s1,
    h10eq, h11eq, h21eq, h27eq, h30eq, hpres_s1, hmem1, hro1⟩ :=
    png_loop1_schedule_exs p hp z4 h30_z4
  have hmem_s1 : s1.mem = s.mem := by rw [hmem1, hmem_z4]
  have hro_s1 : s1.ro = s.ro := by rw [hro1, hro_z4]
  have h10_s1 : s1.locals 10 = some (.int ⟨32, false⟩ width) := by rw [h10eq]; exact h10_z4
  have h11_s1 : s1.locals 11 = some (.int ⟨32, false⟩ height) := by rw [h11eq]; exact h11_z4
  have h21_s1 : s1.locals 21 = some (.int ⟨32, false⟩ bpp) := by rw [h21eq]; exact h21_z4
  have h27_s1 : s1.locals 27 = some (.int ⟨64, false⟩ acc) := by rw [h27eq]; exact h27_z4
  have h30_s1 : s1.locals 30 = some (.int ⟨32, false⟩ p) := by rw [h30eq]; exact h30_z4
  have hbounds := png_adam7_params_bounds p hp
  obtain ⟨hxs32, hys32, hxst32, hyst32, hxst0, hyst0, hxst_le, hyst_le⟩ := hbounds
  have hsafeW : width - pngAdam7XStart.getD p 0 + pngAdam7XStep.getD p 0 < 4294967296 := by
    have h1 : width - pngAdam7XStart.getD p 0 ≤ width := Nat.sub_le _ _
    omega
  have hsafeH : height - pngAdam7YStart.getD p 0 + pngAdam7YStep.getD p 0 < 4294967296 := by
    have h1 : height - pngAdam7YStart.getD p 0 ≤ height := Nat.sub_le _ _
    omega
  obtain ⟨s2, htail, h10_2, h11_2, h21_2, h30_2, hpres_2, h27_2, hmem2, hro2⟩ :=
    png_loop1_tail_exs (s := s1) (width := width) (height := height) (bpp := bpp) (acc := acc)
      (xs := pngAdam7XStart.getD p 0) (ys := pngAdam7YStart.getD p 0)
      (xst := pngAdam7XStep.getD p 0) (yst := pngAdam7YStep.getD p 0)
      h10_s1 h11_s1 h21_s1 h27_s1 h31_s1 h32_s1 h33_s1 h34_s1
      hw32 hh32 hbpp64 hxs32 hys32 hxst32 hyst32 hxst0 hyst0 hsafeW hsafeH hacc64
  have hmem_s2 : s2.mem = s.mem := by rw [hmem2, hmem_s1]
  have hro_s2 : s2.ro = s.ro := by rw [hro2, hro_s1]
  have h30_res : s2.locals 30 = some (.int ⟨32, false⟩ p) := by rw [h30_2]; exact h30_s1
  have h10_res : s2.locals 10 = some (.int ⟨32, false⟩ width) := h10_2
  have h11_res : s2.locals 11 = some (.int ⟨32, false⟩ height) := h11_2
  have h21_res : s2.locals 21 = some (.int ⟨32, false⟩ bpp) := h21_2
  have hbody : ExS Gen.prog s pngLoop1Body .normal s2 := by
    unfold pngLoop1Body
    refine ExS.ite hltCond (truthy_boolVal true) ?_
    exact ExS.seq hset31 (ExS.seq hset32 (ExS.seq hset33 (ExS.seq hset34 (ExS.seq hsched htail))))
  refine ⟨s2, (acc + pngAdam7PassTerm width height bpp p) % 18446744073709551616,
    hbody, h30_res, h10_res, h11_res, h21_res, ?_, ?_, rfl, hmem_s2, hro_s2⟩
  · intro k hk h27k
    rw [hpres_2 k hk h27k, hpres_s1 k hk, hpres_z4 k hk]
  · rw [h27_2]
    unfold pngAdam7PassTerm
    rfl

private theorem png_add_mod_assoc (a b c M : Nat) :
    ((a + b) % M + c) % M = (a + (b + c)) % M := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem png_loop1_aux :
    ∀ (k p : Nat), p + k = 7 → ∀ (s : State) (width height bpp acc : Nat),
      s.locals 30 = some (.int ⟨32, false⟩ p) →
      s.locals 10 = some (.int ⟨32, false⟩ width) →
      s.locals 11 = some (.int ⟨32, false⟩ height) →
      s.locals 21 = some (.int ⟨32, false⟩ bpp) →
      s.locals 27 = some (.int ⟨64, false⟩ acc) →
      width < 4294967296 → height < 4294967296 →
      width + 8 < 4294967296 → height + 8 < 4294967296 →
      bpp ≤ 64 → acc < 18446744073709551616 →
      ∃ s', ExS Gen.prog s Gen.ni_png_header_loop1 .normal s' ∧
        s'.locals 30 = some (.int ⟨32, false⟩ 7) ∧
        s'.locals 10 = some (.int ⟨32, false⟩ width) ∧
        s'.locals 11 = some (.int ⟨32, false⟩ height) ∧
        s'.locals 21 = some (.int ⟨32, false⟩ bpp) ∧
        (∀ k, k < 30 → k ≠ 27 → s'.locals k = s.locals k) ∧
        s'.locals 27 = some (.int ⟨64, false⟩
          ((acc + pngAdam7RawSum width height bpp p) % 18446744073709551616)) ∧
        s'.mem = s.mem ∧ s'.ro = s.ro := by
  intro k
  induction k with
  | zero =>
    intro p hpk s width height bpp acc h30 h10 h11 h21 h27 hw32 hh32 hwidth8 hheight8 hbpp64 hacc64
    have hp7 : p = 7 := by omega
    subst p
    have hcondF : EvE Gen.prog s
        (.bin .lt (some ⟨32, false⟩) (.var 30) (.const (.int ⟨32, false⟩ 7))) (boolVal false) := by
      refine EvE.bin (v := boolVal false) (EvE.var h30)
        (EvE.const (v := .int ⟨32, false⟩ 7)) ?_
      rw [bin_u32_ltu, decide_eq_false (by omega)]
    have hbodyBrk : ExS Gen.prog s pngLoop1Body .brk s := by
      unfold pngLoop1Body
      exact ExS.ite hcondF (truthy_boolVal false) ExS.brk
    have hloop : ExS Gen.prog s Gen.ni_png_header_loop1 .normal s := by
      have h := ExS.loop_brk (p := Gen.prog) (body := pngLoop1Body) (step := pngLoop1Step) hbodyBrk
      simpa [Gen.ni_png_header_loop1, pngLoop1Body, pngLoop1Step] using h
    refine ⟨s, hloop, h30, h10, h11, h21, ?_, ?_, rfl, rfl⟩
    · intro k hk h27k; rfl
    have hsum7 : pngAdam7RawSum width height bpp 7 = 0 := by
      rw [pngAdam7RawSum]
      simp
    have hacc : (acc + pngAdam7RawSum width height bpp 7) % 18446744073709551616 = acc := by
      rw [hsum7, Nat.add_zero, Nat.mod_eq_of_lt hacc64]
    rw [hacc]
    exact h27
  | succ k ih =>
    intro p hpk s width height bpp acc h30 h10 h11 h21 h27 hw32 hh32 hwidth8 hheight8 hbpp64 hacc64
    have hp_lt : p < 7 := by omega
    have hp_next : p + 1 + k = 7 := by omega
    obtain ⟨sBody, accBody, hbody, h30b, h10b, h11b, h21b, hpresBody, h27b, haccEq, hmemB, hroB⟩ :=
      png_loop1_iter_exs (s := s) (p := p) hp_lt h30 h10 h11 h21 h27
        hw32 hh32 hwidth8 hheight8 hbpp64 hacc64
    have hp32 : p < 4294967296 := by omega
    have hp1_32 : p + 1 < 4294967296 := by omega
    have hcast30 : EvE Gen.prog sBody (.cast ⟨32, false⟩ (.var 30)) (.int ⟨32, false⟩ p) :=
      png_ev_cast_u32_self (EvE.var h30b) hp32
    have hconst1 : EvE Gen.prog sBody (.const (.int ⟨32, false⟩ 1)) (.int ⟨32, false⟩ 1) :=
      EvE.const (v := .int ⟨32, false⟩ 1)
    have hadd30 : EvE Gen.prog sBody
        (.bin .add (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.var 30)) (.const (.int ⟨32, false⟩ 1)))
        (.int ⟨32, false⟩ (p + 1)) :=
      png_ev_u32_add_exact hcast30 hconst1 (by omega)
    have hcastOut : EvE Gen.prog sBody
        (.cast ⟨32, false⟩
          (.bin .add (some ⟨32, false⟩)
            (.cast ⟨32, false⟩ (.var 30)) (.const (.int ⟨32, false⟩ 1))))
        (.int ⟨32, false⟩ (p + 1)) :=
      png_ev_cast_u32_self hadd30 hp1_32
    let v30 : Val := .int ⟨32, false⟩ (p + 1)
    let sNext : State := { sBody with locals := sBody.locals.upd 30 v30 }
    have hstep : ExS Gen.prog sBody pngLoop1Step .normal sNext := by
      unfold pngLoop1Step
      exact ExS.set (i := 30) hcastOut
    have h30N : sNext.locals 30 = some (.int ⟨32, false⟩ (p + 1)) := by
      change sNext.locals 30 = some v30
      simp [sNext]
    have h10N : sNext.locals 10 = some (.int ⟨32, false⟩ width) :=
      locals_upd_of_ne (i := 30) (j := 10) (w := v30) (by decide) h10b
    have h11N : sNext.locals 11 = some (.int ⟨32, false⟩ height) :=
      locals_upd_of_ne (i := 30) (j := 11) (w := v30) (by decide) h11b
    have h21N : sNext.locals 21 = some (.int ⟨32, false⟩ bpp) :=
      locals_upd_of_ne (i := 30) (j := 21) (w := v30) (by decide) h21b
    have h27N : sNext.locals 27 = some (.int ⟨64, false⟩ accBody) :=
      locals_upd_of_ne (i := 30) (j := 27) (w := v30) (by decide) h27b
    have hmemN : sNext.mem = s.mem := by
      show sBody.mem = s.mem
      exact hmemB
    have hroN : sNext.ro = s.ro := by
      show sBody.ro = s.ro
      exact hroB
    have haccBody64 : accBody < 18446744073709551616 := by
      rw [haccEq]
      exact Nat.mod_lt _ (by decide)
    obtain ⟨sFin, hloopRest, h30Fin, h10Fin, h11Fin, h21Fin, hpresFin, h27Fin, hmemFin, hroFin⟩ :=
      ih (p + 1) hp_next sNext width height bpp accBody h30N h10N h11N h21N h27N
        hw32 hh32 hwidth8 hheight8 hbpp64 haccBody64
    have hloop : ExS Gen.prog s Gen.ni_png_header_loop1 .normal sFin := by
      have hrest' : ExS Gen.prog sNext (.loop pngLoop1Body pngLoop1Step) .normal sFin := hloopRest
      have h := ExS.loop_next (p := Gen.prog) (body := pngLoop1Body) (step := pngLoop1Step)
        (s1 := sBody) (s2 := sNext) (r := .normal) (s3 := sFin) hbody (Or.inl rfl) hstep hrest'
      simpa [Gen.ni_png_header_loop1, pngLoop1Body, pngLoop1Step] using h
    have hsum : pngAdam7RawSum width height bpp p =
        pngAdam7PassTerm width height bpp p + pngAdam7RawSum width height bpp (p + 1) := by
      rw [pngAdam7RawSum]
      simp [hp_lt]
    have heq : (accBody + pngAdam7RawSum width height bpp (p + 1)) % 18446744073709551616 =
        (acc + pngAdam7RawSum width height bpp p) % 18446744073709551616 := by
      rw [hsum, haccEq]
      exact png_add_mod_assoc acc (pngAdam7PassTerm width height bpp p)
        (pngAdam7RawSum width height bpp (p + 1)) 18446744073709551616
    refine ⟨sFin, hloop, h30Fin, h10Fin, h11Fin, h21Fin, ?_, ?_, ?_, ?_⟩
    · intro k hk h27k
      rw [hpresFin k hk h27k]
      change (sBody.locals.upd 30 v30) k = s.locals k
      rw [locals_upd_of_ne_eq (i := 30) (j := k) (w := v30) (by omega)]
      exact hpresBody k hk h27k
    · rw [h27Fin, heq]
    · rw [hmemFin, hmemN]
    · rw [hroFin, hroN]

private theorem png_adam7_passTerm_or (width height bpp p : Nat) :
    pngAdam7PassTerm width height bpp p =
      (if pngPassSize width (pngAdam7XStart.getD p 0) (pngAdam7XStep.getD p 0) = 0 ∨
          pngPassSize height (pngAdam7YStart.getD p 0) (pngAdam7YStep.getD p 0) = 0
        then 0
        else (pngRowBytes (pngPassSize width (pngAdam7XStart.getD p 0) (pngAdam7XStep.getD p 0)) bpp + 1) *
             pngPassSize height (pngAdam7YStart.getD p 0) (pngAdam7YStep.getD p 0)) := by
  unfold pngAdam7PassTerm
  by_cases hw : pngPassSize width (pngAdam7XStart.getD p 0) (pngAdam7XStep.getD p 0) = 0
  · have hnot : ¬ (pngPassSize width (pngAdam7XStart.getD p 0) (pngAdam7XStep.getD p 0) ≠ 0 ∧
        pngPassSize height (pngAdam7YStart.getD p 0) (pngAdam7YStep.getD p 0) ≠ 0) := by
      intro h; exact h.1 hw
    rw [if_neg hnot, if_pos (Or.inl hw)]
  · by_cases hh : pngPassSize height (pngAdam7YStart.getD p 0) (pngAdam7YStep.getD p 0) = 0
    · have hnot : ¬ (pngPassSize width (pngAdam7XStart.getD p 0) (pngAdam7XStep.getD p 0) ≠ 0 ∧
          pngPassSize height (pngAdam7YStart.getD p 0) (pngAdam7YStep.getD p 0) ≠ 0) := by
        intro h; exact h.2 hh
      rw [if_neg hnot, if_pos (Or.inr hh)]
    · have hpos : pngPassSize width (pngAdam7XStart.getD p 0) (pngAdam7XStep.getD p 0) ≠ 0 ∧
          pngPassSize height (pngAdam7YStart.getD p 0) (pngAdam7YStep.getD p 0) ≠ 0 := ⟨hw, hh⟩
      have hnotor : ¬ (pngPassSize width (pngAdam7XStart.getD p 0) (pngAdam7XStep.getD p 0) = 0 ∨
          pngPassSize height (pngAdam7YStart.getD p 0) (pngAdam7YStep.getD p 0) = 0) := by
        intro h; rcases h with h | h; exact hw h; exact hh h
      rw [if_pos hpos, if_neg hnotor]

private theorem png_adam7_rawSum_eq (width height bpp interlace : Nat) (hint : interlace ≠ 0) :
    pngAdam7RawSum width height bpp 0 = pngRawSize width height bpp interlace := by
  rw [pngRawSize, if_neg hint]
  have hfun : (fun acc p => acc + pngAdam7PassTerm width height bpp p) =
      (fun acc p =>
        let pw := pngPassSize width (pngAdam7XStart.getD p 0) (pngAdam7XStep.getD p 0)
        let ph := pngPassSize height (pngAdam7YStart.getD p 0) (pngAdam7YStep.getD p 0)
        if pw = 0 ∨ ph = 0 then acc else acc + (pngRowBytes pw bpp + 1) * ph) := by
    funext acc p
    rw [png_adam7_passTerm_or]
    by_cases h : pngPassSize width (pngAdam7XStart.getD p 0) (pngAdam7XStep.getD p 0) = 0 ∨
        pngPassSize height (pngAdam7YStart.getD p 0) (pngAdam7YStep.getD p 0) = 0
    · simp only [h, if_true, Nat.add_zero]
    · simp only [h, if_false]
  have hrange : List.range 7 = ([0, 1, 2, 3, 4, 5, 6] : List Nat) := by decide
  have hraw : pngAdam7RawSum width height bpp 0 =
      ([0, 1, 2, 3, 4, 5, 6] : List Nat).foldl
        (fun acc p => acc + pngAdam7PassTerm width height bpp p) 0 := by
    simp [pngAdam7RawSum, List.foldl]
    ac_rfl
  rw [hrange, hraw, hfun]

theorem png_header_loop1_exs {s : State} {width height bpp acc interlace : Nat}
    (hint : interlace ≠ 0)
    (h30 : s.locals 30 = some (.int ⟨32, false⟩ 0))
    (h10 : s.locals 10 = some (.int ⟨32, false⟩ width))
    (h11 : s.locals 11 = some (.int ⟨32, false⟩ height))
    (h21 : s.locals 21 = some (.int ⟨32, false⟩ bpp))
    (h27 : s.locals 27 = some (.int ⟨64, false⟩ acc))
    (hw32 : width < 4294967296) (hh32 : height < 4294967296)
    (hwidth8 : width + 8 < 4294967296) (hheight8 : height + 8 < 4294967296)
    (hbpp64 : bpp ≤ 64) (hacc64 : acc < 18446744073709551616) :
    ∃ s', ExS Gen.prog s Gen.ni_png_header_loop1 .normal s' ∧
      s'.locals 30 = some (.int ⟨32, false⟩ 7) ∧
      s'.locals 10 = some (.int ⟨32, false⟩ width) ∧
      s'.locals 11 = some (.int ⟨32, false⟩ height) ∧
      s'.locals 21 = some (.int ⟨32, false⟩ bpp) ∧
      (∀ k, k < 30 → k ≠ 27 → s'.locals k = s.locals k) ∧
      s'.locals 27 = some (.int ⟨64, false⟩
        ((acc + pngRawSize width height bpp interlace) % 18446744073709551616)) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨sFin, hloop, h30Fin, h10Fin, h11Fin, h21Fin, hpresFin, h27Fin, hmemFin, hroFin⟩ :=
    png_loop1_aux 7 0 (by decide) s width height bpp acc h30 h10 h11 h21 h27
      hw32 hh32 hwidth8 hheight8 hbpp64 hacc64
  refine ⟨sFin, hloop, h30Fin, h10Fin, h11Fin, h21Fin, hpresFin, ?_, hmemFin, hroFin⟩
  rw [h27Fin, png_adam7_rawSum_eq width height bpp interlace hint]

end NANO.C.Proofs
