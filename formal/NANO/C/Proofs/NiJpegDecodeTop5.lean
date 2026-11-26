/-
  Partial progress toward eliminating the `hcond8`/`hstep8` hypotheses of
  `NiJpegDecodeTop4.ni_jpeg_decode_into_exs`.

  Proved here:
    * `loop8_cond_of_invariant`: the loop-8 condition is evaluated concretely
      from locals 20 (= kk) and 18 (= mcuY) of the exact `DecodeLoopPost`
      state, so `hcond8` needs no abstract hypothesis.
    * `loop8_step_of_loop7_exact`: one loop-8 iteration is assembled from a
      concrete exact `ExS` run of loop 7, `loop8_step_exs`, and the proved
      `loop8_inc_exs` counter increment.

  Remaining blocker: fully discharging `hstep8` requires an exact loop-7 run
  for every MCU column, which in turn needs concrete exact bodies for loops
  4 and 3 (DC step + AC loop + IDCT block composition).  No such exact body
  theorem exists among the verified files, so the top-level `ExS` composition
  cannot be completed without building that layer.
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
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeOutputLoops
import NANO.C.Proofs.NiJpegDecodeExactLoops
import NANO.C.Proofs.NiJpegDecodeTop4

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- The condition of loop 8 (`local 20 < local 18`) evaluated against the exact
    post-state invariant: local 20 holds `kk` and local 18 holds `mcuY`. -/
theorem loop8_cond_of_invariant
    (localsAt : Nat → Locals) (memAt : Nat → Mem) (ro : Bool)
    (mcuY kk : Nat) (s' : State)
    (hl18 : localsAt kk 18 = some (.int ⟨64, false⟩ mcuY))
    (hl20 : localsAt kk 20 = some (.int ⟨64, false⟩ kk))
    (hInv : DecodeLoopPost (localsAt kk) (memAt kk) ro s')
    (hkle : kk ≤ mcuY) :
    EvE Gen.prog s' (loopCondOf loop8Body)
      (boolVal (decide (kk < mcuY))) := by
  have hl20s : s'.locals 20 = some (.int ⟨64, false⟩ kk) := by
    rw [hInv.localsEq]
    exact hl20
  have hl18s : s'.locals 18 = some (.int ⟨64, false⟩ mcuY) := by
    rw [hInv.localsEq]
    exact hl18
  dsimp [loopCondOf, loop8Body]
  refine EvE.bin (EvE.var hl20s) (EvE.var hl18s) ?_
  rw [bin_u64_lt]

/-- Assemble one loop-8 iteration from an exact loop-7 run.  The loop-7 body
    sets local 19 to zero and runs loop 7; neither touches local 20, so the
    counter increment is `loop8_inc_exs`. -/
theorem loop8_step_of_loop7_exact
    (localsAt : Nat → Locals) (memAt : Nat → Mem) (ro : Bool)
    (kk mcuY : Nat) (s' s1 s2 s3 : State)
    (hl19 : s'.locals 19 = some (.int ⟨64, false⟩ 0))
    (hSet19 : ExS Gen.prog s'
       (.set 19 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s1)
    (hLoop7 : ExS Gen.prog s1 Gen.ni_jpeg_decode_into_loop7 .normal s2)
    (hl20s2 : s2.locals 20 = some (.int ⟨64, false⟩ kk))
    (hLocAt : ∀ jj, localsAt jj 20 = some (.int ⟨64, false⟩ jj))
    (hlocals2 : s2.locals = (localsAt (kk + 1)).upd 20 (.int ⟨64, false⟩ kk))
    (hmem2 : s2.mem = memAt (kk + 1))
    (hro2 : s2.ro = ro)
    (hsmall : kk + 1 < 18446744073709551616) :
    ∃ sNext : State,
      ExS Gen.prog s' loop8Then .normal s2 ∧
      ExS Gen.prog s2 loop8Step .normal sNext ∧
      DecodeLoopPost (localsAt (kk + 1)) (memAt (kk + 1)) ro sNext := by
  have hThen : ExS Gen.prog s' loop8Then .normal s2 :=
    loop8_step_exs s' s1 s2 hl19 hSet19 hLoop7
  have hInc : ExS Gen.prog s2 loop8Step .normal
      { s2 with locals := s2.locals.upd 20 (.int ⟨64, false⟩ (kk + 1)) } :=
    loop8_inc_exs s2 kk hl20s2 hsmall
  refine ⟨{ s2 with locals := s2.locals.upd 20 (.int ⟨64, false⟩ (kk + 1)) },
    hThen, hInc, ?_⟩
  refine ⟨?_, hmem2, hro2⟩
  · have hl20next : localsAt (kk + 1) 20 = some (.int ⟨64, false⟩ (kk + 1)) := hLocAt (kk + 1)
    rw [hlocals2]
    funext j
    by_cases hj : j = 20
    · subst j
      simp [hl20next]
    · simp [hj]

end NANO.C.Proofs
