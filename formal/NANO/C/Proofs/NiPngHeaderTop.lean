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

end NANO.C.Proofs

