/-
  Top-level `ni_png_header` refinement (PNG M4, in progress).

  This file wires the prologue (null/signature checks, initial local setup)
  to the chunk-loop induction and the post-loop missing check.  The full
  epilogue (colour matrix, geometry, Adam7 raw size, 16 info stores) and the
  final `ni_png_header_exs` theorem are the next step.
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
import NANO.C.Proofs.NiPngHeaderLoop
import NANO.C.Proofs.NiPngPassSize
import NANO.C.Proofs.NiPngInfoBlock

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- The C null-pointer guard: `bytes == NULL || info == NULL` -> return 1. -/
theorem png_header_null_ret1 {s : State}
    (h : EvE Gen.prog s
      (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
      (boolVal true)) :
    ExS Gen.prog s
      (.ite (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 1))) s :=
  ExS.ite h (truthy_boolVal true) (ExS.ret (EvE.const _))

/-- The post-loop missing-chunks guard returns 17. -/
theorem png_header_missing_ret17 {s : State}
    (h : EvE Gen.prog s
      (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0)))
                  (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))))
        (.bin .eq (some ⟨64, false⟩) (.var 19) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
      (boolVal true)) :
    ExS Gen.prog s
      (.ite (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0)))
                        (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))))
              (.bin .eq (some ⟨64, false⟩) (.var 19) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
        (.ret (some (.const (.int ⟨32, true⟩ 17)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 17))) s :=
  ExS.ite h (truthy_boolVal true) (ExS.ret (EvE.const _))


/-- Evaluate the post-loop missing-chunks guard from `PngLocalsMatch`. -/
theorem png_missing_guard_evE {off : Nat} {st : PngSt} {s : State}
    (hm : PngLocalsMatch off st s)
    (hmiss : st.sawIhdr = false ∨ st.sawIend = false ∨ st.idatSize = 0) :
    EvE Gen.prog s
      (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0)))
                  (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))))
        (.bin .eq (some ⟨64, false⟩) (.var 19) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
      (boolVal true) := by
  have h4 : EvE Gen.prog s (.var 4) (.int ⟨32, true⟩ (if st.sawIhdr then 1 else 0)) := EvE.var hm.sawIhdr
  have h8 : EvE Gen.prog s (.var 8) (.int ⟨32, true⟩ (if st.sawIend then 1 else 0)) := EvE.var hm.sawIend
  have h19 : EvE Gen.prog s (.var 19) (.int ⟨64, false⟩ st.idatSize) := EvE.var hm.idatSize
  have h0i : EvE Gen.prog s (.const (.int ⟨32, true⟩ 0)) (.int ⟨32, true⟩ 0) := EvE.const _
  have h0u : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))) (.int ⟨64, false⟩ 0) := by
    refine EvE.cast (EvE.const _) ?_
    simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
  rcases hmiss with hI | hE | hD
  · have heq4 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
      have := EvE.bin h4 h0i ?_
      · simpa [hI] using this
      · simp [evalBin, evalBinInt, IntTy.toInt]
    exact EvE.lor_true (EvE.lor_true heq4 (truthy_boolVal true)) (truthy_boolVal true)
  · have heq8 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
      have := EvE.bin h8 h0i ?_
      · simpa [hE] using this
      · simp [evalBin, evalBinInt, IntTy.toInt]
    have hlor : EvE Gen.prog s (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0)))
                  (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0)))) (boolVal true) := by
      by_cases hs : st.sawIhdr = false
      · have heq4 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
          have := EvE.bin h4 h0i ?_
          · simpa [hs] using this
          · simp [evalBin, evalBinInt, IntTy.toInt]
        exact EvE.lor_true heq4 (truthy_boolVal true)
      · have hsT : st.sawIhdr = true := by cases h : st.sawIhdr <;> simp_all
        have heq4 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
          have := EvE.bin h4 h0i ?_
          · simpa [hsT] using this
          · simp [evalBin, evalBinInt, IntTy.toInt]
        exact EvE.lor_false heq4 (truthy_boolVal false) heq8 (truthy_boolVal true)
    exact EvE.lor_true hlor (truthy_boolVal true)
  · have heq19 : EvE Gen.prog s (.bin .eq (some ⟨64, false⟩) (.var 19) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (boolVal true) := by
      have := EvE.bin h19 h0u ?_
      · simpa [hD] using this
      · simp [evalBin, evalBinInt, IntTy.toInt]
    by_cases hsI : st.sawIhdr = false
    · have heq4 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
        have := EvE.bin h4 h0i ?_
        · simpa [hsI] using this
        · simp [evalBin, evalBinInt, IntTy.toInt]
      exact EvE.lor_true (EvE.lor_true heq4 (truthy_boolVal true)) (truthy_boolVal true)
    · have hsIT : st.sawIhdr = true := by cases h : st.sawIhdr <;> simp_all
      have heq4 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
        have := EvE.bin h4 h0i ?_
        · simpa [hsIT] using this
        · simp [evalBin, evalBinInt, IntTy.toInt]
      by_cases hsE : st.sawIend = false
      · have heq8 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
          have := EvE.bin h8 h0i ?_
          · simpa [hsE] using this
          · simp [evalBin, evalBinInt, IntTy.toInt]
        exact EvE.lor_true (EvE.lor_false heq4 (truthy_boolVal false) heq8 (truthy_boolVal true)) (truthy_boolVal true)
      · have hsET : st.sawIend = true := by cases h : st.sawIend <;> simp_all
        have heq8 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
          have := EvE.bin h8 h0i ?_
          · simpa [hsET] using this
          · simp [evalBin, evalBinInt, IntTy.toInt]
        exact EvE.lor_false (EvE.lor_false heq4 (truthy_boolVal false) heq8 (truthy_boolVal false)) (truthy_boolVal false) heq19 (truthy_boolVal true)


/-- After the prologue init (locals 4..19 zeroed, local 3 = 8), the state
    matches the initial PNG header state at offset 8. -/
theorem pngInit_match {s : State}
    (h4 : s.locals 4 = some (.int ⟨32, true⟩ 0))
    (h5 : s.locals 5 = some (.int ⟨32, true⟩ 0))
    (h6 : s.locals 6 = some (.int ⟨32, true⟩ 0))
    (h7 : s.locals 7 = some (.int ⟨32, true⟩ 0))
    (h8 : s.locals 8 = some (.int ⟨32, true⟩ 0))
    (h9 : s.locals 9 = some (.int ⟨32, true⟩ 0))
    (h10 : s.locals 10 = some (.int ⟨32, false⟩ 0))
    (h11 : s.locals 11 = some (.int ⟨32, false⟩ 0))
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ 0))
    (h13 : s.locals 13 = some (.int ⟨32, false⟩ 0))
    (h14 : s.locals 14 = some (.int ⟨32, false⟩ 0))
    (h15 : s.locals 15 = some (.int ⟨64, false⟩ 0))
    (h16 : s.locals 16 = some (.int ⟨32, false⟩ 0))
    (h17 : s.locals 17 = some (.int ⟨64, false⟩ 0))
    (h18 : s.locals 18 = some (.int ⟨32, false⟩ 0))
    (h19 : s.locals 19 = some (.int ⟨64, false⟩ 0)) :
    PngLocalsMatch 8 pngStInit { s with locals := s.locals.upd 3 (.int ⟨64, false⟩ 8) } := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | simp [Locals.upd, pngStInit]
    | (simp [Locals.upd, Locals.upd_ne, pngStInit, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])

/-- Post-loop guard is false when header is complete (IHDR+IEND present, idat>0). -/
theorem png_missing_guard_false_evE {off : Nat} {st : PngSt} {s : State}
    (hm : PngLocalsMatch off st s)
    (hI : st.sawIhdr = true) (hE : st.sawIend = true) (hD : st.idatSize ≠ 0) :
    EvE Gen.prog s
      (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0)))
                  (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))))
        (.bin .eq (some ⟨64, false⟩) (.var 19) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
      (boolVal false) := by
  have h4 : EvE Gen.prog s (.var 4) (.int ⟨32, true⟩ (if st.sawIhdr then 1 else 0)) := EvE.var hm.sawIhdr
  have h8 : EvE Gen.prog s (.var 8) (.int ⟨32, true⟩ (if st.sawIend then 1 else 0)) := EvE.var hm.sawIend
  have h19 : EvE Gen.prog s (.var 19) (.int ⟨64, false⟩ st.idatSize) := EvE.var hm.idatSize
  have h0i : EvE Gen.prog s (.const (.int ⟨32, true⟩ 0)) (.int ⟨32, true⟩ 0) := EvE.const _
  have h0u : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))) (.int ⟨64, false⟩ 0) := by
    refine EvE.cast (EvE.const _) ?_
    simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
  have heq4 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    have := EvE.bin h4 h0i ?_
    · simpa [hI] using this
    · simp [evalBin, evalBinInt, IntTy.toInt]
  have heq8 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    have := EvE.bin h8 h0i ?_
    · simpa [hE] using this
    · simp [evalBin, evalBinInt, IntTy.toInt]
  have heq19 : EvE Gen.prog s (.bin .eq (some ⟨64, false⟩) (.var 19) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (boolVal false) := by
    have := EvE.bin h19 h0u ?_
    · have hne : (st.idatSize == 0) = false := by simp [hD]
      simpa [hne] using this
    · simp [evalBin, evalBinInt, IntTy.toInt]
  exact EvE.lor_false (EvE.lor_false heq4 (truthy_boolVal false) heq8 (truthy_boolVal false)) (truthy_boolVal false) heq19 (truthy_boolVal false)


/-- Execute the 16 prologue init stores (locals 4..19) of `ni_png_header`. -/
theorem png_prologue_init_exs {s : State} :
    ∃ s', ExS Gen.prog s
      (.seq (.set 4 (.const (.int ⟨32, true⟩ 0)))
      (.seq (.set 5 (.const (.int ⟨32, true⟩ 0)))
      (.seq (.set 6 (.const (.int ⟨32, true⟩ 0)))
      (.seq (.set 7 (.const (.int ⟨32, true⟩ 0)))
      (.seq (.set 8 (.const (.int ⟨32, true⟩ 0)))
      (.seq (.set 9 (.const (.int ⟨32, true⟩ 0)))
      (.seq (.set 10 (.const (.int ⟨32, false⟩ 0)))
      (.seq (.set 11 (.const (.int ⟨32, false⟩ 0)))
      (.seq (.set 12 (.const (.int ⟨32, false⟩ 0)))
      (.seq (.set 13 (.const (.int ⟨32, false⟩ 0)))
      (.seq (.set 14 (.const (.int ⟨32, false⟩ 0)))
      (.seq (.set 15 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
      (.seq (.set 16 (.const (.int ⟨32, false⟩ 0)))
      (.seq (.set 17 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
      (.seq (.set 18 (.const (.int ⟨32, false⟩ 0)))
            (.set 19 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))))))))))))))))
      .normal s'
      ∧ s'.locals 4 = some (.int ⟨32, true⟩ 0)
      ∧ s'.locals 5 = some (.int ⟨32, true⟩ 0)
      ∧ s'.locals 6 = some (.int ⟨32, true⟩ 0)
      ∧ s'.locals 7 = some (.int ⟨32, true⟩ 0)
      ∧ s'.locals 8 = some (.int ⟨32, true⟩ 0)
      ∧ s'.locals 9 = some (.int ⟨32, true⟩ 0)
      ∧ s'.locals 10 = some (.int ⟨32, false⟩ 0)
      ∧ s'.locals 11 = some (.int ⟨32, false⟩ 0)
      ∧ s'.locals 12 = some (.int ⟨32, false⟩ 0)
      ∧ s'.locals 13 = some (.int ⟨32, false⟩ 0)
      ∧ s'.locals 14 = some (.int ⟨32, false⟩ 0)
      ∧ s'.locals 15 = some (.int ⟨64, false⟩ 0)
      ∧ s'.locals 16 = some (.int ⟨32, false⟩ 0)
      ∧ s'.locals 17 = some (.int ⟨64, false⟩ 0)
      ∧ s'.locals 18 = some (.int ⟨32, false⟩ 0)
      ∧ s'.locals 19 = some (.int ⟨64, false⟩ 0)
      ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  -- locals 4..14,16,18 are direct const stores; 15,17,19 are cast stores
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  ·
    -- step through 16 sets
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    refine ExS.seq (ExS.set (EvE.cast (EvE.const _) ?_)) ?_
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    refine ExS.seq (ExS.set (EvE.cast (EvE.const _) ?_)) ?_
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    exact ExS.set (EvE.cast (EvE.const _) ?_)
    all_goals (simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt])
  all_goals (simp [Locals.upd, Locals.upd_ne])


theorem png_null_guard_false_evE {s : State} {bd ob : Nat}
    (l0 : s.locals 0 = some (.ptr bd 0)) (l2 : s.locals 2 = some (.ptr ob 0)) :
    EvE Gen.prog s
      (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
      (boolVal false) := by
  have h0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var l0) (EvE.const _) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  have h2 : EvE Gen.prog s (.bin .eq none (.var 2) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var l2) (EvE.const _) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  exact EvE.lor_false h0 (truthy_boolVal false) h2 (truthy_boolVal false)

end NANO.C.Proofs




