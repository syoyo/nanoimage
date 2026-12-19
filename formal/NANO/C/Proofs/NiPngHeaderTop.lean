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


/-- Error-only composed top theorem for `ni_png_header` (M4), codes 1..17. -/
theorem ni_png_header_exs (m : Mem) (bd ob size : Nat) (d infoBlk : List UInt8)
    (hmemBd : m bd = some d) (hmemOb : m ob = some infoBlk)
    (hne : bd ≠ ob) (hsz : size ≤ d.length) (hsz64 : size < 18446744073709551616)
    (hlen : d.length < 18446744073709551616) :
    ∀ e, pngHeader size d = .error e → e ≠ 99 → e ≤ 25 →
      ∃ s', ExS Gen.prog
        ⟨frameLocals [0,1,2] [.ptr bd 0, .int ⟨64,false⟩ size, .ptr ob 0], m, false⟩
        Gen.ni_png_header.body (.ret (some (.int ⟨32,true⟩ e))) s' ∧
        s'.mem bd = some d ∧ s'.ro = false := by
  intro e herr h99 hle25
  let s0 : State := ⟨frameLocals [0,1,2] [.ptr bd 0, .int ⟨64,false⟩ size, .ptr ob 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have l1 : s0.locals 1 = some (.int ⟨64,false⟩ size) := rfl
  have l2 : s0.locals 2 = some (.ptr ob 0) := rfl
  obtain ⟨sI, hInit, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11, hi12, hi13, hi14, hi15, hi16, hi17l, hi18, hi19, l0I, l1I, l2I, hmemI, hroI⟩ :=
    png_prologue_init_exs (s := s0)
  have hmemBdI : sI.mem bd = some d := by rw [hmemI]; exact hmemBd
  have hnullF := png_null_guard_false_evE (s := sI) (bd := bd) (ob := ob) l0I l2I
  by_cases hsigBad : size < 8 ∨ pngSigOK d = false
  · have he1 : e = 1 := by
      unfold pngHeader at herr; simp only [bind, Except.bind] at herr
      rw [if_pos hsigBad] at herr
      simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at herr
      exact herr.symm
    subst he1
    have hsigT : EvE Gen.prog sI
      (.lor (.lor (.lor (.lor (.lor (.lor (.lor (.lor
        (.bin .lt (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 137))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 80))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 78))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 71))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 13))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 5)) 1))) (.const (.int ⟨32, false⟩ 10))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 6)) 1))) (.const (.int ⟨32, false⟩ 26))))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 7)) 1))) (.const (.int ⟨32, false⟩ 10))))
      (boolVal true) := by
      rcases hsigBad with hlt8 | hsig
      · have hc : EvE Gen.prog sI (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))) (.int ⟨64, false⟩ 8) := by
          refine EvE.cast (EvE.const _) ?_; simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
        have hlt : EvE Gen.prog sI (.bin .lt (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := by
          have := EvE.bin (EvE.var l1I) hc ?_
          · simpa [show (decide (size < 8)) = true by decide_eq_true hlt8] using this
          · simp [evalBin, evalBinInt, IntTy.toInt, show (decide (size < 8)) = true by decide_eq_true hlt8]
        apply EvE.lor_true; apply EvE.lor_true; apply EvE.lor_true; apply EvE.lor_true
        apply EvE.lor_true; apply EvE.lor_true; apply EvE.lor_true; apply EvE.lor_true
        · exact hlt
        all_goals exact (truthy_boolVal true)
      · by_cases hlt8 : size < 8
        · have hc : EvE Gen.prog sI (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))) (.int ⟨64, false⟩ 8) := by
            refine EvE.cast (EvE.const _) ?_; simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
          have hlt : EvE Gen.prog sI (.bin .lt (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := by
            have := EvE.bin (EvE.var l1I) hc ?_
            · simpa [show (decide (size < 8)) = true by decide_eq_true hlt8] using this
            · simp [evalBin, evalBinInt, IntTy.toInt, show (decide (size < 8)) = true by decide_eq_true hlt8]
          apply EvE.lor_true; apply EvE.lor_true; apply EvE.lor_true; apply EvE.lor_true
          apply EvE.lor_true; apply EvE.lor_true; apply EvE.lor_true; apply EvE.lor_true
          · exact hlt
          all_goals exact (truthy_boolVal true)
        · push_neg at hlt8
          have hsize8 : 8 ≤ size := hlt8
          simp only [pngSigOK, Bool.and_eq_true, decide_eq_true_eq] at hsig
          have hszF : EvE Gen.prog sI (.bin .lt (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (boolVal false) := by
            have hc : EvE Gen.prog sI (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))) (.int ⟨64, false⟩ 8) := by
              refine EvE.cast (EvE.const _) ?_; simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
            have := EvE.bin (EvE.var l1I) hc ?_
            · simpa [show (decide (size < 8)) = false by decide_eq_false (by omega)] using this
            · simp [evalBin, evalBinInt, IntTy.toInt, show (decide (size < 8)) = false by decide_eq_false (by omega)]
          by_cases hb0 : byteAt d 0 = 0x89
          · by_cases hb1 : byteAt d 1 = 0x50
            · by_cases hb2 : byteAt d 2 = 0x4e
              · by_cases hb3 : byteAt d 3 = 0x47
                · by_cases hb4b : byteAt d 4 = 0x0d
                  · by_cases hb5b : byteAt d 5 = 0x0a
                    · by_cases hb6b : byteAt d 6 = 0x1a
                      · by_cases hb7b : byteAt d 7 = 0x0a
                        · exfalso; exact hsig ⟨hb0, hb1, hb2, hb3, hb4b, hb5b, hb6b, hb7b⟩
                        · have hl := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) rfl (by have := byteAt_lt d 7; omega) l0I (by omega)
                          have hne7 : EvE Gen.prog sI (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 7)) 1))) (.const (.int ⟨32, false⟩ 10))) (boolVal true) := by
                            have := EvE.bin hl (EvE.const (v := .int ⟨32, false⟩ 10)) ?_
                            · have hneq : (byteAt d 7 != 10) = true := by simp [bne, hb7b]
                              simpa [hneq] using this
                            · simp [evalBin, evalBinInt, IntTy.toInt, bne, hb7b]
                          have hb0f := by have hl0 := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb0 (by omega) l0I (by omega); have := EvE.bin hl0 (EvE.const (v := .int ⟨32, false⟩ 137)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                          have hb1f := by have hl1 := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb1 (by omega) l0I (by omega); have := EvE.bin hl1 (EvE.const (v := .int ⟨32, false⟩ 80)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                          have hb2f := by have hl2 := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb2 (by omega) l0I (by omega); have := EvE.bin hl2 (EvE.const (v := .int ⟨32, false⟩ 78)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                          have hb3f := by have hl3 := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb3 (by omega) l0I (by omega); have := EvE.bin hl3 (EvE.const (v := .int ⟨32, false⟩ 71)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                          have hb4f := by have hl4 := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb4b (by omega) l0I (by omega); have := EvE.bin hl4 (EvE.const (v := .int ⟨32, false⟩ 13)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                          have hb5f := by have hl5 := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb5b (by omega) l0I (by omega); have := EvE.bin hl5 (EvE.const (v := .int ⟨32, false⟩ 10)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                          have hb6f := by have hl6 := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb6b (by omega) l0I (by omega); have := EvE.bin hl6 (EvE.const (v := .int ⟨32, false⟩ 26)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                          exact EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false hszF (truthy_boolVal false) hb0f (truthy_boolVal false)) (truthy_boolVal false) hb1f (truthy_boolVal false)) (truthy_boolVal false) hb2f (truthy_boolVal false)) (truthy_boolVal false) hb3f (truthy_boolVal false)) (truthy_boolVal false) hb4f (truthy_boolVal false)) (truthy_boolVal false) hb5f (truthy_boolVal false)) (truthy_boolVal false) hb6f (truthy_boolVal false)) (truthy_boolVal false) hne7 (truthy_boolVal true)
                        have hb0f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb0 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 137)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb1f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb1 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 80)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb2f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb2 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 78)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb3f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb3 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 71)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb4f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb4b (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 13)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb5f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb5b (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 10)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hl := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) rfl (by have := byteAt_lt d 6; omega) l0I (by omega)
                        have hne6 : EvE Gen.prog sI (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 6)) 1))) (.const (.int ⟨32, false⟩ 26))) (boolVal true) := by
                          have := EvE.bin hl (EvE.const (v := .int ⟨32, false⟩ 26)) ?_
                          · have hneq : (byteAt d 6 != 26) = true := by simp [bne, hb6b]
                            simpa [hneq] using this
                          · simp [evalBin, evalBinInt, IntTy.toInt, bne, hb6b]
                        exact (EvE.lor_true EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (hszF) (truthy_boolVal false) hb0f (truthy_boolVal false)) (truthy_boolVal false) hb1f (truthy_boolVal false)) (truthy_boolVal false) hb2f (truthy_boolVal false)) (truthy_boolVal false) hb3f (truthy_boolVal false)) (truthy_boolVal false) hb4f (truthy_boolVal false)) (truthy_boolVal false) hb5f (truthy_boolVal false)) (truthy_boolVal false) hne6 (truthy_boolVal true) (truthy_boolVal true))
                        have hb0f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb0 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 137)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb1f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb1 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 80)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb2f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb2 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 78)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb3f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb3 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 71)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb4f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb4b (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 13)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hl := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) rfl (by have := byteAt_lt d 5; omega) l0I (by omega)
                        have hne5 : EvE Gen.prog sI (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 5)) 1))) (.const (.int ⟨32, false⟩ 10))) (boolVal true) := by
                          have := EvE.bin hl (EvE.const (v := .int ⟨32, false⟩ 10)) ?_
                          · have hneq : (byteAt d 5 != 10) = true := by simp [bne, hb5b]
                            simpa [hneq] using this
                          · simp [evalBin, evalBinInt, IntTy.toInt, bne, hb5b]
                        exact (EvE.lor_true (EvE.lor_true EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (hszF) (truthy_boolVal false) hb0f (truthy_boolVal false)) (truthy_boolVal false) hb1f (truthy_boolVal false)) (truthy_boolVal false) hb2f (truthy_boolVal false)) (truthy_boolVal false) hb3f (truthy_boolVal false)) (truthy_boolVal false) hb4f (truthy_boolVal false)) (truthy_boolVal false) hne5 (truthy_boolVal true) (truthy_boolVal true)) (truthy_boolVal true))
                        have hb0f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb0 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 137)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb1f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb1 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 80)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb2f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb2 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 78)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb3f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb3 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 71)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hl := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) rfl (by have := byteAt_lt d 4; omega) l0I (by omega)
                        have hne4 : EvE Gen.prog sI (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 13))) (boolVal true) := by
                          have := EvE.bin hl (EvE.const (v := .int ⟨32, false⟩ 13)) ?_
                          · have hneq : (byteAt d 4 != 13) = true := by simp [bne, hb4b]
                            simpa [hneq] using this
                          · simp [evalBin, evalBinInt, IntTy.toInt, bne, hb4b]
                        exact (EvE.lor_true (EvE.lor_true (EvE.lor_true EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (hszF) (truthy_boolVal false) hb0f (truthy_boolVal false)) (truthy_boolVal false) hb1f (truthy_boolVal false)) (truthy_boolVal false) hb2f (truthy_boolVal false)) (truthy_boolVal false) hb3f (truthy_boolVal false)) (truthy_boolVal false) hne4 (truthy_boolVal true) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
                        have hb0f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb0 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 137)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb1f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb1 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 80)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb2f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb2 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 78)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hl := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) rfl (by have := byteAt_lt d 3; omega) l0I (by omega)
                        have hne3 : EvE Gen.prog sI (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 71))) (boolVal true) := by
                          have := EvE.bin hl (EvE.const (v := .int ⟨32, false⟩ 71)) ?_
                          · have hneq : (byteAt d 3 != 71) = true := by simp [bne, hb3]
                            simpa [hneq] using this
                          · simp [evalBin, evalBinInt, IntTy.toInt, bne, hb3]
                        exact (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (hszF) (truthy_boolVal false) hb0f (truthy_boolVal false)) (truthy_boolVal false) hb1f (truthy_boolVal false)) (truthy_boolVal false) hb2f (truthy_boolVal false)) (truthy_boolVal false) hne3 (truthy_boolVal true) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
                        have hb0f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb0 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 137)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hb1f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb1 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 80)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hl := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) rfl (by have := byteAt_lt d 2; omega) l0I (by omega)
                        have hne2 : EvE Gen.prog sI (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 78))) (boolVal true) := by
                          have := EvE.bin hl (EvE.const (v := .int ⟨32, false⟩ 78)) ?_
                          · have hneq : (byteAt d 2 != 78) = true := by simp [bne, hb2]
                            simpa [hneq] using this
                          · simp [evalBin, evalBinInt, IntTy.toInt, bne, hb2]
                        exact (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true EvE.lor_false (EvE.lor_false (EvE.lor_false (hszF) (truthy_boolVal false) hb0f (truthy_boolVal false)) (truthy_boolVal false) hb1f (truthy_boolVal false)) (truthy_boolVal false) hne2 (truthy_boolVal true) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
                        have hb0f := by
                          have hlb := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) hb0 (by omega) l0I (by omega)
                          have := EvE.bin hlb (EvE.const (v := .int ⟨32, false⟩ 137)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                        have hl := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) rfl (by have := byteAt_lt d 1; omega) l0I (by omega)
                        have hne1 : EvE Gen.prog sI (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 80))) (boolVal true) := by
                          have := EvE.bin hl (EvE.const (v := .int ⟨32, false⟩ 80)) ?_
                          · have hneq : (byteAt d 1 != 80) = true := by simp [bne, hb1]
                            simpa [hneq] using this
                          · simp [evalBin, evalBinInt, IntTy.toInt, bne, hb1]
                        exact (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true EvE.lor_false (EvE.lor_false (hszF) (truthy_boolVal false) hb0f (truthy_boolVal false)) (truthy_boolVal false) hne1 (truthy_boolVal true) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
                        have hl := png_load_byte_const (s:=sI) hmemBdI hlen (by omega) rfl (by have := byteAt_lt d 0; omega) l0I (by omega)
                        have hne0 : EvE Gen.prog sI (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 137))) (boolVal true) := by
                          have := EvE.bin hl (EvE.const (v := .int ⟨32, false⟩ 137)) ?_
                          · have hneq : (byteAt d 0 != 137) = true := by simp [bne, hb0]
                            simpa [hneq] using this
                          · simp [evalBin, evalBinInt, IntTy.toInt, bne, hb0]
                        exact (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true EvE.lor_false (hszF) (truthy_boolVal false) hne0 (truthy_boolVal true) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
    -- body composition: init ; null false ; sig true -> ret 1
    refine ⟨sI, ?_, by rw [hmemI]; exact hmemBd, by rw [hroI]⟩
    -- Gen.ni_png_header.body is the seq chain starting with init
    -- expose structure
    change ExS Gen.prog s0 Gen.ni_png_header.body (.ret (some (.int ⟨32, true⟩ 1))) sI
    dsimp only [Gen.ni_png_header]
    exact ExS.seq hInit (ExS.seq (ExS.ite hnullF (truthy_boolVal false) ExS.skip) (ExS.seq_ret (ExS.ite hsigT (truthy_boolVal true) (ExS.ret (EvE.const _)))))
  · -- sig ok path
    push_neg at hsigBad
    have hsize8 : 8 ≤ size := hsigBad.1
    have hsigOkB : pngSigOK d = true := by cases h : pngSigOK d <;> simp_all
    simp only [pngSigOK, Bool.and_eq_true, decide_eq_true_eq] at hsigOkB
    have hsigF := png_sig_guard_false_evE (s := sI) (bd := bd) (size := size) (d := d)
      (by rw [hmemI]; exact hmemBd) hlen hsize8 hsz64 hsigOkB.1 hsigOkB.2.1 hsigOkB.2.2.1 hsigOkB.2.2.2.1 hsigOkB.2.2.2.2.1 hsigOkB.2.2.2.2.2.1 hsigOkB.2.2.2.2.2.2.1 hsigOkB.2.2.2.2.2.2.2 l0I l1I
    have hsetOff : ExS Gen.prog sI (.set 3 (.cast ⟨64,false⟩ (.const (.int ⟨32,false⟩ 8)))) .normal
        { sI with locals := sI.locals.upd 3 (.int ⟨64,false⟩ 8) } := by
      refine ExS.set (EvE.cast (EvE.const _) ?_); simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
    let sOff := { sI with locals := sI.locals.upd 3 (.int ⟨64,false⟩ 8) }
    have hmatchOff : PngLocalsMatch 8 pngStInit sOff := pngInit_match hi4 hi5 hi6 hi7 hi8 hi9 hi10 hi11 hi12 hi13 hi14 hi15 hi16 hi17l hi18 hi19
    have hmemOff : sOff.mem bd = some d := by rw [show sOff.mem = sI.mem from rfl, hmemI]; exact hmemBd
    have hroOff : sOff.ro = false := by simp [sOff, hroI]
    have l0Off : sOff.locals 0 = some (.ptr bd 0) := by simp [sOff, Locals.upd_ne, l0I]
    have l1Off : sOff.locals 1 = some (.int ⟨64,false⟩ size) := by simp [sOff, Locals.upd_ne, l1I]
    have hloop := ni_png_header_loop_exs_init size bd size 8 d sOff hmemOff hlen hsz (by omega) (by omega) l0Off l1Off hmatchOff hroOff
    unfold pngHeader at herr
    simp only [bind, Except.bind] at herr
    rw [if_neg hsigBad] at herr
    cases hL : pngHeaderLoop size d size 8 pngStInit with
    | error eL =>
      simp only [hL, Except.bind] at herr
      have herr' : e = eL := by simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at herr; exact herr.symm
      subst herr'
      obtain ⟨sL, hLrun, hmemL, hroL⟩ := hloop.2 eL hL h99
      refine ⟨sL, ?_, hmemL, hroL⟩
      change ExS Gen.prog s0 Gen.ni_png_header.body (.ret (some (.int ⟨32, true⟩ eL))) sL
      dsimp only [Gen.ni_png_header]
      exact ExS.seq hInit (ExS.seq (ExS.ite hnullF (truthy_boolVal false) ExS.skip)
        (ExS.seq (ExS.ite hsigF (truthy_boolVal false) ExS.skip)
        (ExS.seq hsetOff (ExS.seq_ret hLrun))))
    | ok st =>
      simp only [hL, Except.bind] at herr
      by_cases hmiss : st.sawIhdr = false ∨ st.sawIend = false ∨ st.idatSize = 0
      · simp only [hmiss, ite_true, throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at herr
        subst herr
        obtain ⟨off', sL, hLrun, hmatchL, hmemL, hroL⟩ := hloop.1 st hL
        have hmissG := png_missing_guard_evE hmatchL hmiss
        have hmissExS := png_header_missing_ret17 hmissG
        refine ⟨sL, ?_, hmemL, hroL⟩
        change ExS Gen.prog s0 Gen.ni_png_header.body (.ret (some (.int ⟨32, true⟩ 17))) sL
        dsimp only [Gen.ni_png_header]
        exact ExS.seq hInit (ExS.seq (ExS.ite hnullF (truthy_boolVal false) ExS.skip)
          (ExS.seq (ExS.ite hsigF (truthy_boolVal false) ExS.skip)
          (ExS.seq hsetOff (ExS.seq hLrun (ExS.seq_ret hmissExS)))))
      · simp only [hmiss, ite_false] at herr
        -- color matrix / epilogue errors (18-25)
        cases hbc : pngBaseChannels st.colorType st.bitDepth st.palEntries with
        | ok bc =>
          exfalso
          simp only [hbc, Except.bind] at herr
          revert herr
          simp [pngOutChannels, pngOutSampleBytes, pngOutputSize, pngBytesPerFilter, pngRowBytes, pngBitsPerPixel, pngRawSize, pure, Except.pure]
        | error ebc =>
          simp only [hbc, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at herr
          subst herr
          obtain ⟨off', sL, hLrun, hmatchL, hmemL, hroL⟩ := hloop.1 st hL
          obtain ⟨sC, hCrun, hCmem, hCro⟩ := png_color_matrix_err_exs hmatchL.colorType hmatchL.bitDepth hmatchL.palEntries hmatchL.ranges.bitDepth32 hmatchL.ranges.colorType32 hmatchL.ranges.palEntries32 ebc hbc
          refine ⟨sC, ?_, by rw [hCmem]; exact hmemL, by rw [hCro]; exact hroL⟩
          change ExS Gen.prog s0 Gen.ni_png_header.body (.ret (some (.int ⟨32, true⟩ ebc))) sC
          dsimp only [Gen.ni_png_header]
          exact ExS.seq hInit (ExS.seq (ExS.ite hnullF (truthy_boolVal false) ExS.skip)
            (ExS.seq (ExS.ite hsigF (truthy_boolVal false) ExS.skip)
            (ExS.seq hsetOff (ExS.seq hLrun (ExS.seq (ExS.ite (png_missing_guard_false_evE hmatchL (by cases hh:st.sawIhdr <;> simp_all) (by cases hh:st.sawIend <;> simp_all) (by intro hz; apply hmiss; exact Or.inr (Or.inr hz))) (truthy_boolVal false) ExS.skip) (ExS.seq_ret hCrun))))))


/-- When pngBaseChannels fails, the color-matrix stmt returns the same code. -/
theorem png_color_matrix_err_exs {s : State} {st : PngSt}
    (h13 : s.locals 13 = some (.int ⟨32,false⟩ st.colorType))
    (h12 : s.locals 12 = some (.int ⟨32,false⟩ st.bitDepth))
    (h16 : s.locals 16 = some (.int ⟨32,false⟩ st.palEntries))
    (hbd : st.bitDepth < 4294967296) (hct : st.colorType < 4294967296) (hpe : st.palEntries < 4294967296) :
    ∀ e, pngBaseChannels st.colorType st.bitDepth st.palEntries = .error e →
      ∃ s', ExS Gen.prog s pngColorMatrixStmt (.ret (some (.int ⟨32,true⟩ e))) s' ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  intro e herr
  unfold pngBaseChannels at herr
  by_cases hc0 : st.colorType = 0
  · subst hc0; simp only [↓reduceIte] at herr
    have he18 : e = 18 := by split at herr <;> simp_all
    subst he18
    refine ⟨s, ?_, rfl, rfl⟩
    unfold pngColorMatrixStmt
    have hct0 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 0))) (boolVal true) := by
      refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
    refine ExS.ite hct0 (truthy_boolVal true) ?_
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    have h12' : ({s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 1)} : State).locals 12 = some (.int ⟨32,false⟩ st.bitDepth) := by simp [Locals.upd_ne]; exact h12
    have hb1 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
    have hb2 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
    have hb4 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 4)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
    have hb8 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
    have hb16 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 16)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
    have hne1 : st.bitDepth ≠ 1 := by intro h; subst h; simp at herr
    have hne2 : st.bitDepth ≠ 2 := by intro h; subst h; simp at herr
    have hne4 : st.bitDepth ≠ 4 := by intro h; subst h; simp at herr
    have hne8 : st.bitDepth ≠ 8 := by intro h; subst h; simp at herr
    have hne16 : st.bitDepth ≠ 16 := by intro h; subst h; simp at herr
    simp only [beq_eq_false_iff_ne.mpr hne1, beq_eq_false_iff_ne.mpr hne2, beq_eq_false_iff_ne.mpr hne4, beq_eq_false_iff_ne.mpr hne8, beq_eq_false_iff_ne.mpr hne16] at hb1 hb2 hb4 hb8 hb16
    have hor := EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false hb1 (truthy_boolVal false) hb2 (truthy_boolVal false)) (truthy_boolVal false) hb4 (truthy_boolVal false)) (truthy_boolVal false) hb8 (truthy_boolVal false)) (truthy_boolVal false) hb16 (truthy_boolVal false)
    have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.lor
        (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1)))
        (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))))
        (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))))
        (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))
        (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal true) := by
      refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
    exact ExS.ite hnot (truthy_boolVal true) (ExS.ret (EvE.const _))
  · by_cases hc2 : st.colorType = 2
    · subst hc2; simp only [↓reduceIte] at herr
      have he19 : e = 19 := by split at herr <;> simp_all
      subst he19
      refine ⟨s, ?_, rfl, rfl⟩
      unfold pngColorMatrixStmt
      have hct0f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by
        refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
      have hct2 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2))) (boolVal true) := by
        refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
      refine ExS.ite hct0f (truthy_boolVal false) ?_
      refine ExS.ite hct2 (truthy_boolVal true) ?_
      refine ExS.seq (ExS.set (EvE.const _)) ?_
      have h12' : ({s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 3)} : State).locals 12 = some (.int ⟨32,false⟩ st.bitDepth) := by simp [Locals.upd_ne]; exact h12
      have hb8 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
      have hb16 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 16)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
      have hne8 : st.bitDepth ≠ 8 := by intro h; subst h; simp at herr
      have hne16 : st.bitDepth ≠ 16 := by intro h; subst h; simp at herr
      simp only [beq_eq_false_iff_ne.mpr hne8, beq_eq_false_iff_ne.mpr hne16] at hb8 hb16
      have hor := EvE.lor_false hb8 (truthy_boolVal false) hb16 (truthy_boolVal false)
      have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal true) := by
        refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
      exact ExS.ite hnot (truthy_boolVal true) (ExS.ret (EvE.const _))
    · by_cases hc3 : st.colorType = 3
      · subst hc3; simp only [↓reduceIte] at herr
        -- 20,21,22
        have hct0f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by
          refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
        have hct2f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2))) (boolVal false) := by
          refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
        have hct3t : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3))) (boolVal true) := by
          refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
        refine ExS.ite hct0f (truthy_boolVal false) ?_
        refine ExS.ite hct2f (truthy_boolVal false) ?_
        refine ExS.ite hct3t (truthy_boolVal true) ?_
        refine ExS.seq (ExS.set (EvE.const _)) ?_
        have h12' : ({s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 1)} : State).locals 12 = some (.int ⟨32,false⟩ st.bitDepth) := by simp [Locals.upd_ne]; exact h12
        have h16' : ({s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 1)} : State).locals 16 = some (.int ⟨32,false⟩ st.palEntries) := by simp [Locals.upd_ne]; exact h16
        by_cases hbdok : st.bitDepth = 1 ∨ st.bitDepth = 2 ∨ st.bitDepth = 4 ∨ st.bitDepth = 8
        · have hb1 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb2 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb4 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 4)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb8 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hbdF : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1)))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))) (boolVal false) := by
            rcases hbdok with h1|h2|h4|h8
            · subst h1; simp only [beq_self_eq_true] at hb1
              have hor := EvE.lor_true (EvE.lor_true (EvE.lor_true hb1 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)
              refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
            · subst h2; simp only [beq_self_eq_true] at hb2
              have hb1f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) := by
                have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hor := EvE.lor_true (EvE.lor_true (EvE.lor_false hb1f (truthy_boolVal false) hb2 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)
              refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
            · subst h4; simp only [beq_self_eq_true] at hb4
              have hb1f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) := by
                have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hb2f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) := by
                have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hor := EvE.lor_true (EvE.lor_false (EvE.lor_false hb1f (truthy_boolVal false) hb2f (truthy_boolVal false)) (truthy_boolVal false) hb4 (truthy_boolVal true)) (truthy_boolVal true)
              refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
            · subst h8; simp only [beq_self_eq_true] at hb8
              have hb1f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) := by
                have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hb2f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) := by
                have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hb4f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) := by
                have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 4)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hor := EvE.lor_false (EvE.lor_false (EvE.lor_false hb1f (truthy_boolVal false) hb2f (truthy_boolVal false)) (truthy_boolVal false) hb4f (truthy_boolVal false)) (truthy_boolVal false) hb8 (truthy_boolVal true)
              refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
          refine ExS.ite hbdF (truthy_boolVal false) ?_
          by_cases hpe0 : st.palEntries = 0
          · subst hpe0
            have he21 : e = 21 := by
              have herr' := herr; simp only [hbdok] at herr'; simp at herr'; exact herr'.symm
            subst he21
            have hpeEq : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (boolVal true) := by
              refine EvE.bin (EvE.var h16') (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
            refine ⟨_, ExS.seq (ExS.ite hpeEq (truthy_boolVal true) (ExS.ret (EvE.const _))) ExS.skip, rfl, rfl⟩
          · have hpeNe : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by
              refine EvE.bin (EvE.var h16') (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt, beq_eq_false_iff_ne, hpe0]
            have he22 : e = 22 := by
              have herr' := herr; simp only [hbdok] at herr'; have : ¬ st.palEntries = 0 := hpe0; simp [this] at herr'
              split at herr' <;> simp_all
            subst he22
            have hgt : EvE Gen.prog _ (.bin .gt (some ⟨32, false⟩) (.var 16) (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12))) (boolVal true) := by
              have hshift : EvE Gen.prog _ (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12)) (.int ⟨32,false⟩ (1 <<< st.bitDepth % 4294967296)) := by
                refine EvE.bin (EvE.const _) (EvE.var h12') ?_; simp [evalBin, evalBinInt, IntTy.toInt, hbd]
              have hcmp := EvE.bin (EvE.var h16') hshift ?_
              · have herr' := herr; simp only [hbdok] at herr'; have : ¬ st.palEntries = 0 := hpe0; simp [this] at herr'
                rcases hbdok with h1|h2|h4|h8 <;> subst_vars <;> simp_all [evalBin, evalBinInt, IntTy.toInt]
              · rcases hbdok with h1|h2|h4|h8 <;> subst_vars <;> simp [evalBin, evalBinInt, IntTy.toInt]
            refine ⟨_, ExS.seq (ExS.ite hpeNe (truthy_boolVal false) ExS.skip) (ExS.ite hgt (truthy_boolVal true) (ExS.ret (EvE.const _))), rfl, rfl⟩
        · have he20 : e = 20 := by
            have : ¬ (st.bitDepth = 1 ∨ st.bitDepth = 2 ∨ st.bitDepth = 4 ∨ st.bitDepth = 8) := hbdok
            simp [this] at herr; exact herr.symm
          subst he20
          have hb1 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb2 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb4 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 4)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb8 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hne1 : st.bitDepth ≠ 1 := by intro h; apply hbdok; exact Or.inl h
          have hne2 : st.bitDepth ≠ 2 := by intro h; apply hbdok; exact Or.inr (Or.inl h)
          have hne4 : st.bitDepth ≠ 4 := by intro h; apply hbdok; exact Or.inr (Or.inr (Or.inl h))
          have hne8bd : st.bitDepth ≠ 8 := by intro h; apply hbdok; exact Or.inr (Or.inr (Or.inr h))
          simp only [beq_eq_false_iff_ne.mpr hne1, beq_eq_false_iff_ne.mpr hne2, beq_eq_false_iff_ne.mpr hne4, beq_eq_false_iff_ne.mpr hne8bd] at hb1 hb2 hb4 hb8
          have hor := EvE.lor_false (EvE.lor_false (EvE.lor_false hb1 (truthy_boolVal false) hb2 (truthy_boolVal false)) (truthy_boolVal false) hb4 (truthy_boolVal false)) (truthy_boolVal false) hb8 (truthy_boolVal false)
          have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1)))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))) (boolVal true) := by
            refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
          refine ⟨_, ExS.ite hnot (truthy_boolVal true) (ExS.ret (EvE.const _)), rfl, rfl⟩


/-- When pngBaseChannels fails, the color-matrix stmt returns the same code. -/
theorem png_color_matrix_err_exs {s : State} {st : PngSt}
    (h13 : s.locals 13 = some (.int ⟨32,false⟩ st.colorType))
    (h12 : s.locals 12 = some (.int ⟨32,false⟩ st.bitDepth))
    (h16 : s.locals 16 = some (.int ⟨32,false⟩ st.palEntries))
    (hbd : st.bitDepth < 4294967296) (hct : st.colorType < 4294967296) (hpe : st.palEntries < 4294967296) :
    ∀ e, pngBaseChannels st.colorType st.bitDepth st.palEntries = .error e →
      ∃ s', ExS Gen.prog s pngColorMatrixStmt (.ret (some (.int ⟨32,true⟩ e))) s' ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  intro e herr
  unfold pngBaseChannels at herr
  by_cases hc0 : st.colorType = 0
  · subst hc0; simp only [↓reduceIte] at herr
    have he18 : e = 18 := by split at herr <;> simp_all
    subst he18
    refine ⟨s, ?_, rfl, rfl⟩
    unfold pngColorMatrixStmt
    have hct0 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 0))) (boolVal true) := by
      refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
    refine ExS.ite hct0 (truthy_boolVal true) ?_
    refine ExS.seq (ExS.set (EvE.const _)) ?_
    have h12' : ({s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 1)} : State).locals 12 = some (.int ⟨32,false⟩ st.bitDepth) := by simp [Locals.upd_ne]; exact h12
    have hb1 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
    have hb2 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
    have hb4 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 4)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
    have hb8 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
    have hb16 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 16)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
    have hne1 : st.bitDepth ≠ 1 := by intro h; subst h; simp at herr
    have hne2 : st.bitDepth ≠ 2 := by intro h; subst h; simp at herr
    have hne4 : st.bitDepth ≠ 4 := by intro h; subst h; simp at herr
    have hne8 : st.bitDepth ≠ 8 := by intro h; subst h; simp at herr
    have hne16 : st.bitDepth ≠ 16 := by intro h; subst h; simp at herr
    simp only [beq_eq_false_iff_ne.mpr hne1, beq_eq_false_iff_ne.mpr hne2, beq_eq_false_iff_ne.mpr hne4, beq_eq_false_iff_ne.mpr hne8, beq_eq_false_iff_ne.mpr hne16] at hb1 hb2 hb4 hb8 hb16
    have hor := EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false hb1 (truthy_boolVal false) hb2 (truthy_boolVal false)) (truthy_boolVal false) hb4 (truthy_boolVal false)) (truthy_boolVal false) hb8 (truthy_boolVal false)) (truthy_boolVal false) hb16 (truthy_boolVal false)
    have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.lor
        (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1)))
        (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))))
        (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))))
        (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))
        (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal true) := by
      refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
    exact ExS.ite hnot (truthy_boolVal true) (ExS.ret (EvE.const _))
  · by_cases hc2 : st.colorType = 2
    · subst hc2; simp only [↓reduceIte] at herr
      have he19 : e = 19 := by split at herr <;> simp_all
      subst he19
      refine ⟨s, ?_, rfl, rfl⟩
      unfold pngColorMatrixStmt
      have hct0f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by
        refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
      have hct2 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2))) (boolVal true) := by
        refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
      refine ExS.ite hct0f (truthy_boolVal false) ?_
      refine ExS.ite hct2 (truthy_boolVal true) ?_
      refine ExS.seq (ExS.set (EvE.const _)) ?_
      have h12' : ({s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 3)} : State).locals 12 = some (.int ⟨32,false⟩ st.bitDepth) := by simp [Locals.upd_ne]; exact h12
      have hb8 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
      have hb16 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 16)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
      have hne8 : st.bitDepth ≠ 8 := by intro h; subst h; simp at herr
      have hne16 : st.bitDepth ≠ 16 := by intro h; subst h; simp at herr
      simp only [beq_eq_false_iff_ne.mpr hne8, beq_eq_false_iff_ne.mpr hne16] at hb8 hb16
      have hor := EvE.lor_false hb8 (truthy_boolVal false) hb16 (truthy_boolVal false)
      have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal true) := by
        refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
      exact ExS.ite hnot (truthy_boolVal true) (ExS.ret (EvE.const _))
    · by_cases hc3 : st.colorType = 3
      · subst hc3; simp only [↓reduceIte] at herr
        -- 20,21,22
        have hct0f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by
          refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
        have hct2f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2))) (boolVal false) := by
          refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
        have hct3t : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3))) (boolVal true) := by
          refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
        refine ExS.ite hct0f (truthy_boolVal false) ?_
        refine ExS.ite hct2f (truthy_boolVal false) ?_
        refine ExS.ite hct3t (truthy_boolVal true) ?_
        refine ExS.seq (ExS.set (EvE.const _)) ?_
        have h12' : ({s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 1)} : State).locals 12 = some (.int ⟨32,false⟩ st.bitDepth) := by simp [Locals.upd_ne]; exact h12
        have h16' : ({s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 1)} : State).locals 16 = some (.int ⟨32,false⟩ st.palEntries) := by simp [Locals.upd_ne]; exact h16
        by_cases hbdok : st.bitDepth = 1 ∨ st.bitDepth = 2 ∨ st.bitDepth = 4 ∨ st.bitDepth = 8
        · have hb1 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb2 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb4 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 4)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb8 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hbdF : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1)))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))) (boolVal false) := by
            rcases hbdok with h1|h2|h4|h8
            · subst h1; simp only [beq_self_eq_true] at hb1
              have hor := EvE.lor_true (EvE.lor_true (EvE.lor_true hb1 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)
              refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
            · subst h2; simp only [beq_self_eq_true] at hb2
              have hb1f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) := by
                have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hor := EvE.lor_true (EvE.lor_true (EvE.lor_false hb1f (truthy_boolVal false) hb2 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)
              refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
            · subst h4; simp only [beq_self_eq_true] at hb4
              have hb1f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) := by
                have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hb2f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) := by
                have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hor := EvE.lor_true (EvE.lor_false (EvE.lor_false hb1f (truthy_boolVal false) hb2f (truthy_boolVal false)) (truthy_boolVal false) hb4 (truthy_boolVal true)) (truthy_boolVal true)
              refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
            · subst h8; simp only [beq_self_eq_true] at hb8
              have hb1f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) := by
                have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hb2f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) := by
                have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hb4f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) := by
                have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 4)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hor := EvE.lor_false (EvE.lor_false (EvE.lor_false hb1f (truthy_boolVal false) hb2f (truthy_boolVal false)) (truthy_boolVal false) hb4f (truthy_boolVal false)) (truthy_boolVal false) hb8 (truthy_boolVal true)
              refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
          refine ExS.ite hbdF (truthy_boolVal false) ?_
          by_cases hpe0 : st.palEntries = 0
          · subst hpe0
            have he21 : e = 21 := by
              have herr' := herr; simp only [hbdok] at herr'; simp at herr'; exact herr'.symm
            subst he21
            have hpeEq : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (boolVal true) := by
              refine EvE.bin (EvE.var h16') (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
            refine ⟨_, ExS.seq (ExS.ite hpeEq (truthy_boolVal true) (ExS.ret (EvE.const _))) ExS.skip, rfl, rfl⟩
          · have hpeNe : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by
              refine EvE.bin (EvE.var h16') (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt, beq_eq_false_iff_ne, hpe0]
            have he22 : e = 22 := by
              have herr' := herr; simp only [hbdok] at herr'; have : ¬ st.palEntries = 0 := hpe0; simp [this] at herr'
              split at herr' <;> simp_all
            subst he22
            have hgt : EvE Gen.prog _ (.bin .gt (some ⟨32, false⟩) (.var 16) (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12))) (boolVal true) := by
              have hshift : EvE Gen.prog _ (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12)) (.int ⟨32,false⟩ (1 <<< st.bitDepth % 4294967296)) := by
                refine EvE.bin (EvE.const _) (EvE.var h12') ?_; simp [evalBin, evalBinInt, IntTy.toInt, hbd]
              have hcmp := EvE.bin (EvE.var h16') hshift ?_
              · have herr' := herr; simp only [hbdok] at herr'; have : ¬ st.palEntries = 0 := hpe0; simp [this] at herr'
                rcases hbdok with h1|h2|h4|h8 <;> subst_vars <;> simp_all [evalBin, evalBinInt, IntTy.toInt]
              · rcases hbdok with h1|h2|h4|h8 <;> subst_vars <;> simp [evalBin, evalBinInt, IntTy.toInt]
            refine ⟨_, ExS.seq (ExS.ite hpeNe (truthy_boolVal false) ExS.skip) (ExS.ite hgt (truthy_boolVal true) (ExS.ret (EvE.const _))), rfl, rfl⟩
        · have he20 : e = 20 := by
            have : ¬ (st.bitDepth = 1 ∨ st.bitDepth = 2 ∨ st.bitDepth = 4 ∨ st.bitDepth = 8) := hbdok
            simp [this] at herr; exact herr.symm
          subst he20
          have hb1 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb2 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb4 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 4)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb8 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hne1 : st.bitDepth ≠ 1 := by intro h; apply hbdok; exact Or.inl h
          have hne2 : st.bitDepth ≠ 2 := by intro h; apply hbdok; exact Or.inr (Or.inl h)
          have hne4 : st.bitDepth ≠ 4 := by intro h; apply hbdok; exact Or.inr (Or.inr (Or.inl h))
          have hne8bd : st.bitDepth ≠ 8 := by intro h; apply hbdok; exact Or.inr (Or.inr (Or.inr h))
          simp only [beq_eq_false_iff_ne.mpr hne1, beq_eq_false_iff_ne.mpr hne2, beq_eq_false_iff_ne.mpr hne4, beq_eq_false_iff_ne.mpr hne8bd] at hb1 hb2 hb4 hb8
          have hor := EvE.lor_false (EvE.lor_false (EvE.lor_false hb1 (truthy_boolVal false) hb2 (truthy_boolVal false)) (truthy_boolVal false) hb4 (truthy_boolVal false)) (truthy_boolVal false) hb8 (truthy_boolVal false)
          have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1)))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))) (boolVal true) := by
            refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
          refine ⟨_, ExS.ite hnot (truthy_boolVal true) (ExS.ret (EvE.const _)), rfl, rfl⟩


/-- On color-matrix success, the stmt sets local 20 to baseChannels and continues normally. -/
theorem png_color_matrix_ok_exs {s : State} {st : PngSt} {bc : Nat}
    (h13 : s.locals 13 = some (.int ⟨32,false⟩ st.colorType))
    (h12 : s.locals 12 = some (.int ⟨32,false⟩ st.bitDepth))
    (h16 : s.locals 16 = some (.int ⟨32,false⟩ st.palEntries))
    (hbd : st.bitDepth < 4294967296) (hct : st.colorType < 4294967296) (hpe : st.palEntries < 4294967296)
    (hok : pngBaseChannels st.colorType st.bitDepth st.palEntries = .ok bc) :
    ∃ s', ExS Gen.prog s pngColorMatrixStmt .normal s' ∧
      s'.locals 20 = some (.int ⟨32,false⟩ bc) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  unfold pngBaseChannels at hok
  by_cases hc0 : st.colorType = 0
  · subst hc0; simp only [↓reduceIte] at hok
    split at hok
    · rename_i hvalid
      simp only [Except.ok.injEq] at hok; subst hok
      refine ⟨{s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 1)}, ?_, by simp [Locals.upd], rfl, rfl⟩
      unfold pngColorMatrixStmt
      have hct0 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 0))) (boolVal true) := by
        refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
      refine ExS.ite hct0 (truthy_boolVal true) ?_
      refine ExS.seq (ExS.set (EvE.const _)) ?_
      have h12' : ({s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 1)} : State).locals 12 = some (.int ⟨32,false⟩ st.bitDepth) := by simp [Locals.upd_ne]; exact h12
      have hb1 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
      have hb2 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
      have hb4 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 4)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
      have hb8 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
      have hb16 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 16)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
      rcases hvalid with h1|h2|h4|h8|h16
      · subst h1; simp only [beq_self_eq_true] at hb1
        have hor := EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true hb1 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)
        have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
        exact ExS.ite hnot (truthy_boolVal false) ExS.skip
      · subst h2; simp only [beq_self_eq_true] at hb2
        have hb1f := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
        have hor := EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_false hb1f (truthy_boolVal false) hb2 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)
        have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
        exact ExS.ite hnot (truthy_boolVal false) ExS.skip
      · subst h4; simp only [beq_self_eq_true] at hb4
        have hb1f := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
        have hb2f := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
        have hor := EvE.lor_true (EvE.lor_true (EvE.lor_false (EvE.lor_false hb1f (truthy_boolVal false) hb2f (truthy_boolVal false)) (truthy_boolVal false) hb4 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)
        have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
        exact ExS.ite hnot (truthy_boolVal false) ExS.skip
      · subst h8; simp only [beq_self_eq_true] at hb8
        have hb1f := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
        have hb2f := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
        have hb4f := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 4)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
        have hor := EvE.lor_true (EvE.lor_false (EvE.lor_false (EvE.lor_false hb1f (truthy_boolVal false) hb2f (truthy_boolVal false)) (truthy_boolVal false) hb4f (truthy_boolVal false)) (truthy_boolVal false) hb8 (truthy_boolVal true)) (truthy_boolVal true)
        have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
        exact ExS.ite hnot (truthy_boolVal false) ExS.skip
      · subst h16; simp only [beq_self_eq_true] at hb16
        have hb1f := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
        have hb2f := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
        have hb4f := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 4)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
        have hb8f := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
        have hor := EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false hb1f (truthy_boolVal false) hb2f (truthy_boolVal false)) (truthy_boolVal false) hb4f (truthy_boolVal false)) (truthy_boolVal false) hb8f (truthy_boolVal false)) (truthy_boolVal false) hb16 (truthy_boolVal true)
        have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
        exact ExS.ite hnot (truthy_boolVal false) ExS.skip
    · simp at hok
  · by_cases hc2 : st.colorType = 2
    · subst hc2; simp only [↓reduceIte] at hok
      split at hok
      · rename_i hvalid
        simp only [Except.ok.injEq] at hok; subst hok
        refine ⟨{s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 3)}, ?_, by simp [Locals.upd], rfl, rfl⟩
        unfold pngColorMatrixStmt
        have hct0f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
        have hct2 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2))) (boolVal true) := by refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
        refine ExS.ite hct0f (truthy_boolVal false) ?_
        refine ExS.ite hct2 (truthy_boolVal true) ?_
        refine ExS.seq (ExS.set (EvE.const _)) ?_
        have h12' : ({s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 3)} : State).locals 12 = some (.int ⟨32,false⟩ st.bitDepth) := by simp [Locals.upd_ne]; exact h12
        have hb8 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
        have hb16 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 16)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
        rcases hvalid with h8|h16
        · subst h8; simp only [beq_self_eq_true] at hb8
          have hor := EvE.lor_true hb8 (truthy_boolVal true)
          have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
          exact ExS.ite hnot (truthy_boolVal false) ExS.skip
        · subst h16; simp only [beq_self_eq_true] at hb16
          have hb8f := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
          have hor := EvE.lor_false hb8f (truthy_boolVal false) hb16 (truthy_boolVal true)
          have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
          exact ExS.ite hnot (truthy_boolVal false) ExS.skip
      · simp at hok
    · by_cases hc3 : st.colorType = 3
      · subst hc3; simp only [↓reduceIte] at hok
        split at hok
        · rename_i hvalid
          simp only [Except.ok.injEq] at hok; subst hok
          refine ⟨{s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 1)}, ?_, by simp [Locals.upd], rfl, rfl⟩
          unfold pngColorMatrixStmt
          have hct0f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hct2f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2))) (boolVal false) := by refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hct3t : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3))) (boolVal true) := by refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          refine ExS.ite hct0f (truthy_boolVal false) ?_
          refine ExS.ite hct2f (truthy_boolVal false) ?_
          refine ExS.ite hct3t (truthy_boolVal true) ?_
          refine ExS.seq (ExS.set (EvE.const _)) ?_
          have h12' : ({s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 1)} : State).locals 12 = some (.int ⟨32,false⟩ st.bitDepth) := by simp [Locals.upd_ne]; exact h12
          have h16' : ({s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 1)} : State).locals 16 = some (.int ⟨32,false⟩ st.palEntries) := by simp [Locals.upd_ne]; exact h16
          have hb1 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb2 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb4 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 4)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hb8 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
          have hbdok : st.bitDepth = 1 ∨ st.bitDepth = 2 ∨ st.bitDepth = 4 ∨ st.bitDepth = 8 := by rcases hvalid with ⟨hbdok, _⟩; exact hbdok
          have hbdF : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1)))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))))
              (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))) (boolVal false) := by
            rcases hbdok with h1|h2|h4|h8
            · subst h1; simp only [beq_self_eq_true] at hb1
              have hor := EvE.lor_true (EvE.lor_true (EvE.lor_true hb1 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)
              refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
            · subst h2; simp only [beq_self_eq_true] at hb2
              have hb1f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hor := EvE.lor_true (EvE.lor_true (EvE.lor_false hb1f (truthy_boolVal false) hb2 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)
              refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
            · subst h4; simp only [beq_self_eq_true] at hb4
              have hb1f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hb2f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hor := EvE.lor_true (EvE.lor_false (EvE.lor_false hb1f (truthy_boolVal false) hb2f (truthy_boolVal false)) (truthy_boolVal false) hb4 (truthy_boolVal true)) (truthy_boolVal true)
              refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
            · subst h8; simp only [beq_self_eq_true] at hb8
              have hb1f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 1)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hb2f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 2)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hb4f : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 4)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hor := EvE.lor_false (EvE.lor_false (EvE.lor_false hb1f (truthy_boolVal false) hb2f (truthy_boolVal false)) (truthy_boolVal false) hb4f (truthy_boolVal false)) (truthy_boolVal false) hb8 (truthy_boolVal true)
              refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
          refine ExS.ite hbdF (truthy_boolVal false) ?_
          have hpeNe : st.palEntries ≠ 0 := by rcases hvalid with ⟨_, hpe0, _⟩; exact hpe0
          have hpeNeE : EvE Gen.prog _ (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by
            refine EvE.bin (EvE.var h16') (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt, beq_eq_false_iff_ne, hpeNe]
          refine ExS.seq (ExS.ite hpeNeE (truthy_boolVal false) ExS.skip) ?_
          have hle : st.palEntries ≤ 2 ^ st.bitDepth := by rcases hvalid with ⟨_, _, hle⟩; exact hle
          have hgtF : EvE Gen.prog _ (.bin .gt (some ⟨32, false⟩) (.var 16) (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12))) (boolVal false) := by
            have hshift : EvE Gen.prog _ (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12)) (.int ⟨32,false⟩ (1 <<< st.bitDepth % 4294967296)) := by
              refine EvE.bin (EvE.const _) (EvE.var h12') ?_; simp [evalBin, evalBinInt, IntTy.toInt, hbd]
            have hcmp := EvE.bin (EvE.var h16') hshift ?_
            · rcases hbdok with h1|h2|h4|h8 <;> subst_vars <;> simp_all [evalBin, evalBinInt, IntTy.toInt]
            · rcases hbdok with h1|h2|h4|h8 <;> subst_vars <;> simp [evalBin, evalBinInt, IntTy.toInt]
          exact ExS.ite hgtF (truthy_boolVal false) ExS.skip
        · simp at hok
      · by_cases hc4 : st.colorType = 4
        · subst hc4; simp only [↓reduceIte] at hok
          split at hok
          · rename_i hvalid
            simp only [Except.ok.injEq] at hok; subst hok
            refine ⟨{s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 2)}, ?_, by simp [Locals.upd], rfl, rfl⟩
            unfold pngColorMatrixStmt
            have hct0f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
            have hct2f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2))) (boolVal false) := by refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
            have hct3f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3))) (boolVal false) := by refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
            have hct4t : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 4))) (boolVal true) := by refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
            refine ExS.ite hct0f (truthy_boolVal false) ?_
            refine ExS.ite hct2f (truthy_boolVal false) ?_
            refine ExS.ite hct3f (truthy_boolVal false) ?_
            refine ExS.ite hct4t (truthy_boolVal true) ?_
            refine ExS.seq (ExS.set (EvE.const _)) ?_
            have h12' : ({s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 2)} : State).locals 12 = some (.int ⟨32,false⟩ st.bitDepth) := by simp [Locals.upd_ne]; exact h12
            have hb8 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
            have hb16 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 16)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
            rcases hvalid with h8|h16
            · subst h8; simp only [beq_self_eq_true] at hb8
              have hor := EvE.lor_true hb8 (truthy_boolVal true)
              have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
              exact ExS.ite hnot (truthy_boolVal false) ExS.skip
            · subst h16; simp only [beq_self_eq_true] at hb16
              have hb8f := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
              have hor := EvE.lor_false hb8f (truthy_boolVal false) hb16 (truthy_boolVal true)
              have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
              exact ExS.ite hnot (truthy_boolVal false) ExS.skip
          · simp at hok
        · by_cases hc6 : st.colorType = 6
          · subst hc6; simp only [↓reduceIte] at hok
            split at hok
            · rename_i hvalid
              simp only [Except.ok.injEq] at hok; subst hok
              refine ⟨{s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 4)}, ?_, by simp [Locals.upd], rfl, rfl⟩
              unfold pngColorMatrixStmt
              have hct0f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
              have hct2f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2))) (boolVal false) := by refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
              have hct3f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3))) (boolVal false) := by refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
              have hct4f : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 4))) (boolVal false) := by refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
              have hct6t : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 6))) (boolVal true) := by refine EvE.bin (EvE.var h13) (EvE.const _) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
              refine ExS.ite hct0f (truthy_boolVal false) ?_
              refine ExS.ite hct2f (truthy_boolVal false) ?_
              refine ExS.ite hct3f (truthy_boolVal false) ?_
              refine ExS.ite hct4f (truthy_boolVal false) ?_
              refine ExS.ite hct6t (truthy_boolVal true) ?_
              refine ExS.seq (ExS.set (EvE.const _)) ?_
              have h12' : ({s with locals := s.locals.upd 20 (.int ⟨32,false⟩ 4)} : State).locals 12 = some (.int ⟨32,false⟩ st.bitDepth) := by simp [Locals.upd_ne]; exact h12
              have hb8 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
              have hb16 := by refine EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 16)) ?_; simp [evalBin, evalBinInt, IntTy.toInt]
              rcases hvalid with h8|h16
              · subst h8; simp only [beq_self_eq_true] at hb8
                have hor := EvE.lor_true hb8 (truthy_boolVal true)
                have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
                exact ExS.ite hnot (truthy_boolVal false) ExS.skip
              · subst h16; simp only [beq_self_eq_true] at hb16
                have hb8f := by have := EvE.bin (EvE.var h12') (EvE.const (v := .int ⟨32,false⟩ 8)) ?_; simpa using this; simp [evalBin, evalBinInt, IntTy.toInt]
                have hor := EvE.lor_false hb8f (truthy_boolVal false) hb16 (truthy_boolVal true)
                have hnot : EvE Gen.prog _ (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by refine EvE.un hor ?_; simp [evalUn, evalUnInt, IntTy.toInt, IntTy.bits]
                exact ExS.ite hnot (truthy_boolVal false) ExS.skip
            · simp at hok
          · simp [hc0,hc2,hc3,hc4,hc6] at hok

end NANO.C.Proofs
