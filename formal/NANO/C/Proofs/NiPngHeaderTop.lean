/-
  Top-level `ni_png_header` refinement (PNG M4, in progress).

  This file wires the prologue (null/signature checks, initial local setup)
  to the chunk-loop induction and the post-loop missing check.  The full
  epilogue (colour matrix, geometry, Adam7 raw size, 16 info stores) and the
  final `ni_png_header_exs` theorem are the next step.
-/
import Mathlib
import NANO.C.Proofs.NiPngHeaderBounds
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



/-- Post-loop guard is true when any required header field is missing. -/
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
    refine EvE.cast (t := ⟨64, false⟩) (v := .int ⟨64, false⟩ 0) (EvE.const (.int ⟨32, false⟩ 0)) ?_
    simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
  rcases hmiss with hI | hE | hD
  · have heq4 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
      have hb := EvE.bin h4 h0i (bin_i32_eq0 (if st.sawIhdr then 1 else 0))
      simpa [hI, IntTy.toInt] using hb
    exact EvE.lor_true (EvE.lor_true heq4 (truthy_boolVal true)) (truthy_boolVal true)
  · have heq8 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
      have hb := EvE.bin h8 h0i (bin_i32_eq0 (if st.sawIend then 1 else 0))
      simpa [hE, IntTy.toInt] using hb
    have hlor : EvE Gen.prog s (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0)))
                  (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0)))) (boolVal true) := by
      by_cases hs : st.sawIhdr = false
      · have heq4 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
          have hb := EvE.bin h4 h0i (bin_i32_eq0 (if st.sawIhdr then 1 else 0))
          simpa [hs, IntTy.toInt] using hb
        exact EvE.lor_true heq4 (truthy_boolVal true)
      · have hsT : st.sawIhdr = true := by cases h : st.sawIhdr <;> simp_all
        have heq4 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
          have hb := EvE.bin h4 h0i (bin_i32_eq0 (if st.sawIhdr then 1 else 0))
          simpa [hsT, IntTy.toInt] using hb
        exact EvE.lor_false heq4 (truthy_boolVal false) heq8 (truthy_boolVal true)
    exact EvE.lor_true hlor (truthy_boolVal true)
  · have heq19 : EvE Gen.prog s (.bin .eq (some ⟨64, false⟩) (.var 19) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (boolVal true) := by
      have hb := EvE.bin h19 h0u (bin_u64_eq st.idatSize 0)
      simpa [hD] using hb
    by_cases hsI : st.sawIhdr = false
    · have heq4 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
        have hb := EvE.bin h4 h0i (bin_i32_eq0 (if st.sawIhdr then 1 else 0))
        simpa [hsI, IntTy.toInt] using hb
      exact EvE.lor_true (EvE.lor_true heq4 (truthy_boolVal true)) (truthy_boolVal true)
    · have hsIT : st.sawIhdr = true := by cases h : st.sawIhdr <;> simp_all
      have heq4 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
        have hb := EvE.bin h4 h0i (bin_i32_eq0 (if st.sawIhdr then 1 else 0))
        simpa [hsIT, IntTy.toInt] using hb
      by_cases hsE : st.sawIend = false
      · have heq8 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
          have hb := EvE.bin h8 h0i (bin_i32_eq0 (if st.sawIend then 1 else 0))
          simpa [hsE, IntTy.toInt] using hb
        exact EvE.lor_true (EvE.lor_false heq4 (truthy_boolVal false) heq8 (truthy_boolVal true)) (truthy_boolVal true)
      · have hsET : st.sawIend = true := by cases h : st.sawIend <;> simp_all
        have heq8 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
          have hb := EvE.bin h8 h0i (bin_i32_eq0 (if st.sawIend then 1 else 0))
          simpa [hsET, IntTy.toInt] using hb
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
  all_goals simp [Locals.upd, Locals.upd_ne, pngStInit, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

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
    have hb := EvE.bin h4 h0i (bin_i32_eq0 (if st.sawIhdr then 1 else 0))
    simpa [hI, IntTy.toInt] using hb
  have heq8 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    have hb := EvE.bin h8 h0i (bin_i32_eq0 (if st.sawIend then 1 else 0))
    simpa [hE, IntTy.toInt] using hb
  have heq19 : EvE Gen.prog s (.bin .eq (some ⟨64, false⟩) (.var 19) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (boolVal false) := by
    have hb := EvE.bin h19 h0u (bin_u64_eq st.idatSize 0)
    have hne : (decide (st.idatSize = 0)) = false := by simp [hD]
    simpa [hne] using hb
  exact EvE.lor_false (EvE.lor_false heq4 (truthy_boolVal false) heq8 (truthy_boolVal false)) (truthy_boolVal false) heq19 (truthy_boolVal false)


/-- Execute the 16 prologue init stores (locals 4..19) of `ni_png_header`. -/
theorem png_prologue_init_exs {s : State} :
    ∃ s', ExS Gen.prog s Gen.ni_png_header_phase_init .normal s'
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
      ∧ s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧ s'.locals 2 = s.locals 2
      ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  unfold Gen.ni_png_header_phase_init
  refine ⟨{ s with locals := ((((((((((((((((s.locals.upd 4 (.int ⟨32, true⟩ 0)).upd 5 (.int ⟨32, true⟩ 0)).upd 6 (.int ⟨32, true⟩ 0)).upd 7 (.int ⟨32, true⟩ 0)).upd 8 (.int ⟨32, true⟩ 0)).upd 9 (.int ⟨32, true⟩ 0)).upd 10 (.int ⟨32, false⟩ 0)).upd 11 (.int ⟨32, false⟩ 0)).upd 12 (.int ⟨32, false⟩ 0)).upd 13 (.int ⟨32, false⟩ 0)).upd 14 (.int ⟨32, false⟩ 0)).upd 15 (.int ⟨64, false⟩ 0)).upd 16 (.int ⟨32, false⟩ 0)).upd 17 (.int ⟨64, false⟩ 0)).upd 18 (.int ⟨32, false⟩ 0)).upd 19 (.int ⟨64, false⟩ 0)) }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  ·
    refine ExS.seq (ExS.set (i := 4) (EvE.const (.int ⟨32, true⟩ 0))) ?_
    refine ExS.seq (ExS.set (i := 5) (EvE.const (.int ⟨32, true⟩ 0))) ?_
    refine ExS.seq (ExS.set (i := 6) (EvE.const (.int ⟨32, true⟩ 0))) ?_
    refine ExS.seq (ExS.set (i := 7) (EvE.const (.int ⟨32, true⟩ 0))) ?_
    refine ExS.seq (ExS.set (i := 8) (EvE.const (.int ⟨32, true⟩ 0))) ?_
    refine ExS.seq (ExS.set (i := 9) (EvE.const (.int ⟨32, true⟩ 0))) ?_
    refine ExS.seq (ExS.set (i := 10) (EvE.const (.int ⟨32, false⟩ 0))) ?_
    refine ExS.seq (ExS.set (i := 11) (EvE.const (.int ⟨32, false⟩ 0))) ?_
    refine ExS.seq (ExS.set (i := 12) (EvE.const (.int ⟨32, false⟩ 0))) ?_
    refine ExS.seq (ExS.set (i := 13) (EvE.const (.int ⟨32, false⟩ 0))) ?_
    refine ExS.seq (ExS.set (i := 14) (EvE.const (.int ⟨32, false⟩ 0))) ?_
    refine ExS.seq (ExS.set (i := 15) (EvE.cast (t := ⟨64, false⟩) (v := .int ⟨64, false⟩ 0) (EvE.const (.int ⟨32, false⟩ 0)) (by simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]))) ?_
    refine ExS.seq (ExS.set (i := 16) (EvE.const (.int ⟨32, false⟩ 0))) ?_
    refine ExS.seq (ExS.set (i := 17) (EvE.cast (t := ⟨64, false⟩) (v := .int ⟨64, false⟩ 0) (EvE.const (.int ⟨32, false⟩ 0)) (by simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]))) ?_
    refine ExS.seq (ExS.set (i := 18) (EvE.const (.int ⟨32, false⟩ 0))) ?_
    exact (ExS.set (i := 19) (EvE.cast (t := ⟨64, false⟩) (v := .int ⟨64, false⟩ 0) (EvE.const (.int ⟨32, false⟩ 0)) (by simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt])))
  all_goals (simp [Locals.upd_same, Locals.upd_ne, Locals.upd]; try decide)
theorem png_null_guard_false_evE {s : State} {bd ob : Nat}
    (l0 : s.locals 0 = some (.ptr bd 0)) (l2 : s.locals 2 = some (.ptr ob 0)) :
    EvE Gen.prog s
      (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
      (boolVal false) := by
  have h0 : EvE Gen.prog s (.bin .eq none (.var 0) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var l0) (EvE.const .null) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  have h2 : EvE Gen.prog s (.bin .eq none (.var 2) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var l2) (EvE.const .null) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  exact EvE.lor_false h0 (truthy_boolVal false) h2 (truthy_boolVal false)



/-- Read a byte at constant index, cast to u32. -/
theorem png_load_byte_const {s : State} {bd i v : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hi : i < d.length) (hv : byteAt d i = v) (hvlt : v < 256)
    (l0 : s.locals 0 = some (.ptr bd 0)) (hi32 : i < 2147483648) :
    EvE Gen.prog s
      (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1)))
      (.int ⟨32, false⟩ v) := by
  have hptr : EvE Gen.prog s (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1) (.ptr bd i) := by
    refine EvE.index (EvE.var l0) (EvE.const (v := .int ⟨32, true⟩ i)) ?_
    simp [ptrAdd, IntTy.toInt, show ¬ (2147483648 ≤ i) from by omega, hm, Nat.le_of_lt hi]
  have hload : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ i)) 1))
      (.int ⟨8, false⟩ v) := by
    have hmem : load s.mem (.int ⟨8, false⟩) (.ptr bd i) = .ok (.int ⟨8, false⟩ (byteAt d i)) :=
      load_u8_at s.mem bd i d hm hi
    have hmem' : load s.mem (.int ⟨8, false⟩) (.ptr bd i) = .ok (.int ⟨8, false⟩ v) := by simpa [hv] using hmem
    exact EvE.load hptr hmem'
  refine EvE.cast (t := ⟨32, false⟩) (v := .int ⟨32, false⟩ v) hload ?_
  simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt, show v < 4294967296 from by omega]

/-- When the PNG signature bytes match and size≥8, the sig guard evaluates false. -/
theorem png_sig_guard_false_evE {s : State} {bd size : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsl : size ≤ d.length)
    (hsize : 8 ≤ size) (hsz64 : size < 18446744073709551616)
    (h0 : byteAt d 0 = 0x89) (h1 : byteAt d 1 = 0x50) (h2 : byteAt d 2 = 0x4e) (h3 : byteAt d 3 = 0x47)
    (h4b : byteAt d 4 = 0x0d) (h5b : byteAt d 5 = 0x0a) (h6b : byteAt d 6 = 0x1a) (h7b : byteAt d 7 = 0x0a)
    (l0 : s.locals 0 = some (.ptr bd 0)) (l1 : s.locals 1 = some (.int ⟨64, false⟩ size)) :
    EvE Gen.prog s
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
      (boolVal false) := by
  have hsz : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (boolVal false) := by
    have hc : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))) (.int ⟨64, false⟩ 8) := by
      refine EvE.cast (t := ⟨64, false⟩) (v := .int ⟨64, false⟩ 8) (EvE.const (.int ⟨32, false⟩ 8)) ?_
      simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
    refine EvE.bin (EvE.var l1) hc ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, show (decide (size < 8)) = false from decide_eq_false (by omega)]
  have hb0 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 137))) (boolVal false) := by
    have hl := png_load_byte_const hm hlen (by omega) h0 (by omega) l0 (by omega)
    refine EvE.bin (v := boolVal false) hl (EvE.const (.int ⟨32, false⟩ 137)) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt]
  have hb1 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 80))) (boolVal false) := by
    have hl := png_load_byte_const hm hlen (by omega) h1 (by omega) l0 (by omega)
    refine EvE.bin (v := boolVal false) hl (EvE.const (.int ⟨32, false⟩ 80)) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt]
  have hb2 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 78))) (boolVal false) := by
    have hl := png_load_byte_const hm hlen (by omega) h2 (by omega) l0 (by omega)
    refine EvE.bin (v := boolVal false) hl (EvE.const (.int ⟨32, false⟩ 78)) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt]
  have hb3 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 71))) (boolVal false) := by
    have hl := png_load_byte_const hm hlen (by omega) h3 (by omega) l0 (by omega)
    refine EvE.bin (v := boolVal false) hl (EvE.const (.int ⟨32, false⟩ 71)) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt]
  have hb4 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 13))) (boolVal false) := by
    have hl := png_load_byte_const hm hlen (by omega) h4b (by omega) l0 (by omega)
    refine EvE.bin (v := boolVal false) hl (EvE.const (.int ⟨32, false⟩ 13)) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt]
  have hb5 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 5)) 1))) (.const (.int ⟨32, false⟩ 10))) (boolVal false) := by
    have hl := png_load_byte_const hm hlen (by omega) h5b (by omega) l0 (by omega)
    refine EvE.bin (v := boolVal false) hl (EvE.const (.int ⟨32, false⟩ 10)) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt]
  have hb6 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 6)) 1))) (.const (.int ⟨32, false⟩ 26))) (boolVal false) := by
    have hl := png_load_byte_const hm hlen (by omega) h6b (by omega) l0 (by omega)
    refine EvE.bin (v := boolVal false) hl (EvE.const (.int ⟨32, false⟩ 26)) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt]
  have hb7 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 7)) 1))) (.const (.int ⟨32, false⟩ 10))) (boolVal false) := by
    have hl := png_load_byte_const hm hlen (by omega) h7b (by omega) l0 (by omega)
    refine EvE.bin (v := boolVal false) hl (EvE.const (.int ⟨32, false⟩ 10)) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt]
  exact EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false hsz (truthy_boolVal false) hb0 (truthy_boolVal false)) (truthy_boolVal false) hb1 (truthy_boolVal false)) (truthy_boolVal false) hb2 (truthy_boolVal false)) (truthy_boolVal false) hb3 (truthy_boolVal false)) (truthy_boolVal false) hb4 (truthy_boolVal false)) (truthy_boolVal false) hb5 (truthy_boolVal false)) (truthy_boolVal false) hb6 (truthy_boolVal false)) (truthy_boolVal false) hb7 (truthy_boolVal false)


/-- `ni_png_header.body` is exactly the phase chain emitted by the generator. -/
theorem png_body_phase_chain :
    Gen.ni_png_header.body =
      (.seq Gen.ni_png_header_phase_init
        (.seq Gen.ni_png_header_phase_guards
          (.seq Gen.ni_png_header_phase_loop
            (.seq Gen.ni_png_header_phase_missing
              (.seq Gen.ni_png_header_phase_colour
                (.seq Gen.ni_png_header_phase_bounds
                  (.seq Gen.ni_png_header_phase_geom
                    (.seq Gen.ni_png_header_phase_stores
                      Gen.ni_png_header_phase_ret)))))))) := by
  rfl

/-- `phase_guards` returns 1 when the null guard is false and the signature
    guard is true. -/
theorem png_guards_ret1_exs {s : State}
    (hnullF : EvE Gen.prog s
      (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
      (boolVal false))
    (hsigT : EvE Gen.prog s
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
      (boolVal true)) :
    ExS Gen.prog s Gen.ni_png_header_phase_guards
      (.ret (some (.int ⟨32, true⟩ 1))) s := by
  unfold Gen.ni_png_header_phase_guards
  refine ExS.seq (ExS.ite hnullF (truthy_boolVal false) ExS.skip) ?_
  exact ExS.seq_ret (ExS.ite hsigT (truthy_boolVal true) (ExS.ret (EvE.const (.int ⟨32, true⟩ 1))))

/-- `phase_guards` runs normally when both guards are false. -/
theorem png_guards_skip_exs {s sOff : State}
    (hnullF : EvE Gen.prog s
      (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
      (boolVal false))
    (hsigF : EvE Gen.prog s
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
      (boolVal false))
    (hset : ExS Gen.prog s (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) .normal sOff) :
    ExS Gen.prog s Gen.ni_png_header_phase_guards .normal sOff := by
  unfold Gen.ni_png_header_phase_guards
  refine ExS.seq (ExS.ite hnullF (truthy_boolVal false) ExS.skip) ?_
  refine ExS.seq (ExS.ite hsigF (truthy_boolVal false) ExS.skip) ?_
  exact hset

/-- `phase_missing` runs normally when the header is not missing anything. -/
theorem png_missing_skip_exs {off : Nat} {st : PngSt} {s : State}
    (hm : PngLocalsMatch off st s)
    (hnot : ¬ (st.sawIhdr = false ∨ st.sawIend = false ∨ st.idatSize = 0)) :
    ExS Gen.prog s Gen.ni_png_header_phase_missing .normal s := by
  unfold Gen.ni_png_header_phase_missing
  have hI : st.sawIhdr = true := by
    by_contra h; apply hnot; left
    cases hb : st.sawIhdr <;> simp_all
  have hE : st.sawIend = true := by
    by_contra h; apply hnot; right; left
    cases hb : st.sawIend <;> simp_all
  have hD : st.idatSize ≠ 0 := by
    intro h0; apply hnot; right; right; exact h0
  exact ExS.ite (png_missing_guard_false_evE hm hI hE hD) (truthy_boolVal false) ExS.skip

/-- When size<8 or pngSigOK is false, the signature guard evaluates true. -/
theorem png_sig_guard_true_evE {s : State} {bd size : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsl : size ≤ d.length) (hsz64 : size < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0)) (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hbad : size < 8 ∨ pngSigOK d = false) :
    EvE Gen.prog s
      (.lor (.lor (.lor (.lor (.lor (.lor (.lor (.lor (.bin .lt (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 137)))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 80)))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 78)))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 71)))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 13)))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 5)) 1))) (.const (.int ⟨32, false⟩ 10)))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 6)) 1))) (.const (.int ⟨32, false⟩ 26)))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 7)) 1))) (.const (.int ⟨32, false⟩ 10))))
      (boolVal true) := by
  have hc : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))) (.int ⟨64, false⟩ 8) := by
    refine EvE.cast (t := ⟨64, false⟩) (v := .int ⟨64, false⟩ 8) (EvE.const (.int ⟨32, false⟩ 8)) ?_
    simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
  by_cases hlt8 : size < 8
  · have h0 : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := by
      refine EvE.bin (EvE.var l1) hc ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, show (decide (size < 8)) = true from decide_eq_true hlt8]
    exact (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true h0 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
  · have hszF : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (boolVal false) := by
      refine EvE.bin (EvE.var l1) hc ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, show (decide (size < 8)) = false from decide_eq_false (by omega)]
    have hsigF : pngSigOK d = false := by rcases hbad with h | h; omega; exact h
    have hnotall : ¬ (byteAt d 0 = 0x89 ∧ byteAt d 1 = 0x50 ∧ byteAt d 2 = 0x4e ∧ byteAt d 3 = 0x47 ∧ byteAt d 4 = 0x0d ∧ byteAt d 5 = 0x0a ∧ byteAt d 6 = 0x1a ∧ byteAt d 7 = 0x0a) := by
      intro h; apply Bool.false_ne_true; rw [← hsigF]; simp [pngSigOK, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]
    by_cases hb0 : byteAt d 0 = 0x89
    · by_cases hb1 : byteAt d 1 = 0x50
      · by_cases hb2 : byteAt d 2 = 0x4e
        · by_cases hb3 : byteAt d 3 = 0x47
          · by_cases hb4b : byteAt d 4 = 0x0d
            · by_cases hb5b : byteAt d 5 = 0x0a
              · by_cases hb6b : byteAt d 6 = 0x1a
                · by_cases hb7b : byteAt d 7 = 0x0a
                  · exfalso; exact hnotall ⟨hb0, hb1, hb2, hb3, hb4b, hb5b, hb6b, hb7b⟩
                  · have hl := png_load_byte_const (s:=s) (v := byteAt d 7) hm hlen (by omega) rfl (by have := byteAt_lt d 7; omega) l0 (by omega)
                    have hne : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 7)) 1))) (.const (.int ⟨32, false⟩ 10))) (boolVal true) := by
                      refine EvE.bin hl (EvE.const (.int ⟨32, false⟩ 10)) ?_
                      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne, hb7b]
                    have hbf0 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 137))) (boolVal false) := by
                      have hlb := png_load_byte_const (s:=s) (v := 137) hm hlen (by omega) hb0 (by omega) l0 (by omega)
                      refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 137)) ?_
                      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                    have hbf1 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 80))) (boolVal false) := by
                      have hlb := png_load_byte_const (s:=s) (v := 80) hm hlen (by omega) hb1 (by omega) l0 (by omega)
                      refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 80)) ?_
                      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                    have hbf2 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 78))) (boolVal false) := by
                      have hlb := png_load_byte_const (s:=s) (v := 78) hm hlen (by omega) hb2 (by omega) l0 (by omega)
                      refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 78)) ?_
                      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                    have hbf3 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 71))) (boolVal false) := by
                      have hlb := png_load_byte_const (s:=s) (v := 71) hm hlen (by omega) hb3 (by omega) l0 (by omega)
                      refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 71)) ?_
                      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                    have hbf4 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 13))) (boolVal false) := by
                      have hlb := png_load_byte_const (s:=s) (v := 13) hm hlen (by omega) hb4b (by omega) l0 (by omega)
                      refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 13)) ?_
                      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                    have hbf5 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 5)) 1))) (.const (.int ⟨32, false⟩ 10))) (boolVal false) := by
                      have hlb := png_load_byte_const (s:=s) (v := 10) hm hlen (by omega) hb5b (by omega) l0 (by omega)
                      refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 10)) ?_
                      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                    have hbf6 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 6)) 1))) (.const (.int ⟨32, false⟩ 26))) (boolVal false) := by
                      have hlb := png_load_byte_const (s:=s) (v := 26) hm hlen (by omega) hb6b (by omega) l0 (by omega)
                      refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 26)) ?_
                      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                    exact (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false hszF (truthy_boolVal false) hbf0 (truthy_boolVal false)) (truthy_boolVal false) hbf1 (truthy_boolVal false)) (truthy_boolVal false) hbf2 (truthy_boolVal false)) (truthy_boolVal false) hbf3 (truthy_boolVal false)) (truthy_boolVal false) hbf4 (truthy_boolVal false)) (truthy_boolVal false) hbf5 (truthy_boolVal false)) (truthy_boolVal false) hbf6 (truthy_boolVal false)) (truthy_boolVal false) hne (truthy_boolVal true))
                · have hl := png_load_byte_const (s:=s) (v := byteAt d 6) hm hlen (by omega) rfl (by have := byteAt_lt d 6; omega) l0 (by omega)
                  have hne : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 6)) 1))) (.const (.int ⟨32, false⟩ 26))) (boolVal true) := by
                    refine EvE.bin hl (EvE.const (.int ⟨32, false⟩ 26)) ?_
                    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne, hb6b]
                  have hbf0 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 137))) (boolVal false) := by
                    have hlb := png_load_byte_const (s:=s) (v := 137) hm hlen (by omega) hb0 (by omega) l0 (by omega)
                    refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 137)) ?_
                    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                  have hbf1 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 80))) (boolVal false) := by
                    have hlb := png_load_byte_const (s:=s) (v := 80) hm hlen (by omega) hb1 (by omega) l0 (by omega)
                    refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 80)) ?_
                    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                  have hbf2 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 78))) (boolVal false) := by
                    have hlb := png_load_byte_const (s:=s) (v := 78) hm hlen (by omega) hb2 (by omega) l0 (by omega)
                    refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 78)) ?_
                    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                  have hbf3 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 71))) (boolVal false) := by
                    have hlb := png_load_byte_const (s:=s) (v := 71) hm hlen (by omega) hb3 (by omega) l0 (by omega)
                    refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 71)) ?_
                    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                  have hbf4 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 13))) (boolVal false) := by
                    have hlb := png_load_byte_const (s:=s) (v := 13) hm hlen (by omega) hb4b (by omega) l0 (by omega)
                    refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 13)) ?_
                    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                  have hbf5 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 5)) 1))) (.const (.int ⟨32, false⟩ 10))) (boolVal false) := by
                    have hlb := png_load_byte_const (s:=s) (v := 10) hm hlen (by omega) hb5b (by omega) l0 (by omega)
                    refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 10)) ?_
                    simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                  exact (EvE.lor_true (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false hszF (truthy_boolVal false) hbf0 (truthy_boolVal false)) (truthy_boolVal false) hbf1 (truthy_boolVal false)) (truthy_boolVal false) hbf2 (truthy_boolVal false)) (truthy_boolVal false) hbf3 (truthy_boolVal false)) (truthy_boolVal false) hbf4 (truthy_boolVal false)) (truthy_boolVal false) hbf5 (truthy_boolVal false)) (truthy_boolVal false) hne (truthy_boolVal true)) (truthy_boolVal true))
              · have hl := png_load_byte_const (s:=s) (v := byteAt d 5) hm hlen (by omega) rfl (by have := byteAt_lt d 5; omega) l0 (by omega)
                have hne : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 5)) 1))) (.const (.int ⟨32, false⟩ 10))) (boolVal true) := by
                  refine EvE.bin hl (EvE.const (.int ⟨32, false⟩ 10)) ?_
                  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne, hb5b]
                have hbf0 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 137))) (boolVal false) := by
                  have hlb := png_load_byte_const (s:=s) (v := 137) hm hlen (by omega) hb0 (by omega) l0 (by omega)
                  refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 137)) ?_
                  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                have hbf1 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 80))) (boolVal false) := by
                  have hlb := png_load_byte_const (s:=s) (v := 80) hm hlen (by omega) hb1 (by omega) l0 (by omega)
                  refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 80)) ?_
                  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                have hbf2 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 78))) (boolVal false) := by
                  have hlb := png_load_byte_const (s:=s) (v := 78) hm hlen (by omega) hb2 (by omega) l0 (by omega)
                  refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 78)) ?_
                  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                have hbf3 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 71))) (boolVal false) := by
                  have hlb := png_load_byte_const (s:=s) (v := 71) hm hlen (by omega) hb3 (by omega) l0 (by omega)
                  refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 71)) ?_
                  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                have hbf4 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 13))) (boolVal false) := by
                  have hlb := png_load_byte_const (s:=s) (v := 13) hm hlen (by omega) hb4b (by omega) l0 (by omega)
                  refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 13)) ?_
                  simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
                exact (EvE.lor_true (EvE.lor_true (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false hszF (truthy_boolVal false) hbf0 (truthy_boolVal false)) (truthy_boolVal false) hbf1 (truthy_boolVal false)) (truthy_boolVal false) hbf2 (truthy_boolVal false)) (truthy_boolVal false) hbf3 (truthy_boolVal false)) (truthy_boolVal false) hbf4 (truthy_boolVal false)) (truthy_boolVal false) hne (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
            · have hl := png_load_byte_const (s:=s) (v := byteAt d 4) hm hlen (by omega) rfl (by have := byteAt_lt d 4; omega) l0 (by omega)
              have hne : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 4)) 1))) (.const (.int ⟨32, false⟩ 13))) (boolVal true) := by
                refine EvE.bin hl (EvE.const (.int ⟨32, false⟩ 13)) ?_
                simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne, hb4b]
              have hbf0 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 137))) (boolVal false) := by
                have hlb := png_load_byte_const (s:=s) (v := 137) hm hlen (by omega) hb0 (by omega) l0 (by omega)
                refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 137)) ?_
                simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
              have hbf1 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 80))) (boolVal false) := by
                have hlb := png_load_byte_const (s:=s) (v := 80) hm hlen (by omega) hb1 (by omega) l0 (by omega)
                refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 80)) ?_
                simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
              have hbf2 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 78))) (boolVal false) := by
                have hlb := png_load_byte_const (s:=s) (v := 78) hm hlen (by omega) hb2 (by omega) l0 (by omega)
                refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 78)) ?_
                simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
              have hbf3 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 71))) (boolVal false) := by
                have hlb := png_load_byte_const (s:=s) (v := 71) hm hlen (by omega) hb3 (by omega) l0 (by omega)
                refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 71)) ?_
                simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
              exact (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false hszF (truthy_boolVal false) hbf0 (truthy_boolVal false)) (truthy_boolVal false) hbf1 (truthy_boolVal false)) (truthy_boolVal false) hbf2 (truthy_boolVal false)) (truthy_boolVal false) hbf3 (truthy_boolVal false)) (truthy_boolVal false) hne (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
          · have hl := png_load_byte_const (s:=s) (v := byteAt d 3) hm hlen (by omega) rfl (by have := byteAt_lt d 3; omega) l0 (by omega)
            have hne : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 3)) 1))) (.const (.int ⟨32, false⟩ 71))) (boolVal true) := by
              refine EvE.bin hl (EvE.const (.int ⟨32, false⟩ 71)) ?_
              simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne, hb3]
            have hbf0 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 137))) (boolVal false) := by
              have hlb := png_load_byte_const (s:=s) (v := 137) hm hlen (by omega) hb0 (by omega) l0 (by omega)
              refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 137)) ?_
              simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
            have hbf1 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 80))) (boolVal false) := by
              have hlb := png_load_byte_const (s:=s) (v := 80) hm hlen (by omega) hb1 (by omega) l0 (by omega)
              refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 80)) ?_
              simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
            have hbf2 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 78))) (boolVal false) := by
              have hlb := png_load_byte_const (s:=s) (v := 78) hm hlen (by omega) hb2 (by omega) l0 (by omega)
              refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 78)) ?_
              simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
            exact (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false hszF (truthy_boolVal false) hbf0 (truthy_boolVal false)) (truthy_boolVal false) hbf1 (truthy_boolVal false)) (truthy_boolVal false) hbf2 (truthy_boolVal false)) (truthy_boolVal false) hne (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
        · have hl := png_load_byte_const (s:=s) (v := byteAt d 2) hm hlen (by omega) rfl (by have := byteAt_lt d 2; omega) l0 (by omega)
          have hne : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 1))) (.const (.int ⟨32, false⟩ 78))) (boolVal true) := by
            refine EvE.bin hl (EvE.const (.int ⟨32, false⟩ 78)) ?_
            simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne, hb2]
          have hbf0 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 137))) (boolVal false) := by
            have hlb := png_load_byte_const (s:=s) (v := 137) hm hlen (by omega) hb0 (by omega) l0 (by omega)
            refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 137)) ?_
            simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
          have hbf1 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 80))) (boolVal false) := by
            have hlb := png_load_byte_const (s:=s) (v := 80) hm hlen (by omega) hb1 (by omega) l0 (by omega)
            refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 80)) ?_
            simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
          exact (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_false (EvE.lor_false (EvE.lor_false hszF (truthy_boolVal false) hbf0 (truthy_boolVal false)) (truthy_boolVal false) hbf1 (truthy_boolVal false)) (truthy_boolVal false) hne (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
      · have hl := png_load_byte_const (s:=s) (v := byteAt d 1) hm hlen (by omega) rfl (by have := byteAt_lt d 1; omega) l0 (by omega)
        have hne : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 1))) (.const (.int ⟨32, false⟩ 80))) (boolVal true) := by
          refine EvE.bin hl (EvE.const (.int ⟨32, false⟩ 80)) ?_
          simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne, hb1]
        have hbf0 : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 137))) (boolVal false) := by
          have hlb := png_load_byte_const (s:=s) (v := 137) hm hlen (by omega) hb0 (by omega) l0 (by omega)
          refine EvE.bin hlb (EvE.const (.int ⟨32, false⟩ 137)) ?_
          simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne]
        exact (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_false (EvE.lor_false hszF (truthy_boolVal false) hbf0 (truthy_boolVal false)) (truthy_boolVal false) hne (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
    · have hl := png_load_byte_const (s:=s) (v := byteAt d 0) hm hlen (by omega) rfl (by have := byteAt_lt d 0; omega) l0 (by omega)
      have hne : EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 137))) (boolVal true) := by
        refine EvE.bin hl (EvE.const (.int ⟨32, false⟩ 137)) ?_
        simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, IntTy.toInt, bne, hb0]
      exact (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_false hszF (truthy_boolVal false) hne (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))

/-! ### Helpers for u32/u64 symbolic evaluation -/

theorem locals_upd_of_ne {l : Locals} {i j : Nat} {v w : Val}
    (hij : j ≠ i) (h : l j = some v) : (l.upd i w) j = some v := by
  simp [Locals.upd, hij, h]

theorem ev_u32_eq_c {s : State} {k : Nat} {n c : Nat}
    (h : s.locals k = some (.int ⟨32, false⟩ n)) :
    EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var k) (.const (.int ⟨32, false⟩ c)))
      (boolVal (decide (n = c))) := by
  refine EvE.bin (v := boolVal (decide (n = c)))
    (EvE.var (p := Gen.prog) (s := s) h)
    (EvE.const (p := Gen.prog) (s := s) (v := .int ⟨32, false⟩ c)) ?_
  exact bin_u32_eq n c

theorem ev_u32_eq_true {s : State} {k n c : Nat}
    (h : s.locals k = some (.int ⟨32, false⟩ n)) (hc : n = c) :
    EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var k) (.const (.int ⟨32, false⟩ c)))
      (boolVal true) := by
  have := ev_u32_eq_c (s := s) (k := k) (n := n) (c := c) h
  simpa [hc] using this

theorem ev_u32_eq_false {s : State} {k n c : Nat}
    (h : s.locals k = some (.int ⟨32, false⟩ n)) (hc : n ≠ c) :
    EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var k) (.const (.int ⟨32, false⟩ c)))
      (boolVal false) := by
  have := ev_u32_eq_c (s := s) (k := k) (n := n) (c := c) h
  simpa [hc] using this

theorem ev_u32_gt_true {s : State} {k n c : Nat}
    (h : s.locals k = some (.int ⟨32, false⟩ n)) (hc : n > c) :
    EvE Gen.prog s (.bin .gt (some ⟨32, false⟩) (.var k) (.const (.int ⟨32, false⟩ c)))
      (boolVal true) := by
  have hb : EvE Gen.prog s (.bin .gt (some ⟨32, false⟩) (.var k) (.const (.int ⟨32, false⟩ c)))
      (boolVal (decide (n > c))) := by
    refine EvE.bin (v := boolVal (decide (n > c)))
      (EvE.var (p := Gen.prog) (s := s) h)
      (EvE.const (p := Gen.prog) (s := s) (v := .int ⟨32, false⟩ c)) ?_
    exact bin_u32_gt n c
  simpa [hc] using hb

theorem ev_u32_gt_false {s : State} {k n c : Nat}
    (h : s.locals k = some (.int ⟨32, false⟩ n)) (hc : ¬ n > c) :
    EvE Gen.prog s (.bin .gt (some ⟨32, false⟩) (.var k) (.const (.int ⟨32, false⟩ c)))
      (boolVal false) := by
  have hb : EvE Gen.prog s (.bin .gt (some ⟨32, false⟩) (.var k) (.const (.int ⟨32, false⟩ c)))
      (boolVal (decide (n > c))) := by
    refine EvE.bin (v := boolVal (decide (n > c)))
      (EvE.var (p := Gen.prog) (s := s) h)
      (EvE.const (p := Gen.prog) (s := s) (v := .int ⟨32, false⟩ c)) ?_
    exact bin_u32_gt n c
  simpa [hc] using hb

theorem ev_lnot_bool {s : State} {e : Expr} {b : Bool}
    (h : EvE Gen.prog s e (boolVal b)) :
    EvE Gen.prog s (.un .lnot ⟨32, true⟩ e) (boolVal (!b)) := by
  refine EvE.un (v := boolVal (!b)) h ?_
  cases b <;> simp [evalUn, truthy, boolVal]

theorem ev_u32_shl_one {s : State} {k bd : Nat}
    (h : s.locals k = some (.int ⟨32, false⟩ bd)) (hlt : bd < 32)
    (hM : 2 ^ bd < 4294967296) :
    EvE Gen.prog s (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var k))
      (.int ⟨32, false⟩ (2 ^ bd)) := by
  refine EvE.bin (v := .int ⟨32, false⟩ (2 ^ bd))
    (EvE.const (p := Gen.prog) (s := s) (v := .int ⟨32, false⟩ 1))
    (EvE.var (p := Gen.prog) (s := s) h) ?_
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, IntTy.toInt,
    IntTy.signed, C.guard, hlt, Nat.mod_eq_of_lt hM]

/-- The colour-matrix statement is the generated colour phase. -/
def pngColorMatrixStmt : Stmt := Gen.ni_png_header_phase_colour
private def pngColourBranch0 : Stmt := (.seq (.set 20 (.const (.int ⟨32, false⟩ 1))) (.ite (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip))
private def pngColourBranch2 : Stmt := (.seq (.set 20 (.const (.int ⟨32, false⟩ 3))) (.ite (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (.ret (some (.const (.int ⟨32, true⟩ 19)))) .skip))
private def pngColourBranch3 : Stmt := (.seq (.set 20 (.const (.int ⟨32, false⟩ 1))) (.seq (.ite (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))) (.ret (some (.const (.int ⟨32, true⟩ 20)))) .skip) (.seq (.ite (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 21)))) .skip) (.ite (.bin .gt (some ⟨32, false⟩) (.var 16) (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12))) (.ret (some (.const (.int ⟨32, true⟩ 22)))) .skip))))
private def pngColourBranch4 : Stmt := (.seq (.set 20 (.const (.int ⟨32, false⟩ 2))) (.ite (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (.ret (some (.const (.int ⟨32, true⟩ 23)))) .skip))
private def pngColourBranch6 : Stmt := (.seq (.set 20 (.const (.int ⟨32, false⟩ 4))) (.ite (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (.ret (some (.const (.int ⟨32, true⟩ 24)))) .skip))
private theorem png_colour_branch0_err {s : State} {bd : Nat}
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ bd))
    (hbad : ¬ (bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8 ∨ bd = 16)) :
    ExS Gen.prog s pngColourBranch0 (.ret (some (.int ⟨32, true⟩ 18)))
      { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 1)) } := by
  let s1 : State := { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 1)) }
  have hset : ExS Gen.prog s (.set 20 ((.const (.int ⟨32, false⟩ 1)))) .normal s1 :=
    ExS.set (i := 20) (EvE.const (v := (.int ⟨32, false⟩ 1)))
  have h12' : s1.locals 12 = some (.int ⟨32, false⟩ bd) := locals_upd_of_ne (i := 20) (j := 12) (w := .int ⟨32, false⟩ 1) (by decide) h12
  unfold pngColourBranch0
  refine ExS.seq hset ?_
  have hne1 : bd ≠ 1 := by intro h; apply hbad; simp [h]
  have hne2 : bd ≠ 2 := by intro h; apply hbad; simp [h]
  have hne4 : bd ≠ 4 := by intro h; apply hbad; simp [h]
  have hne8 : bd ≠ 8 := by intro h; apply hbad; simp [h]
  have hne16 : bd ≠ 16 := by intro h; apply hbad; simp [h]
  have hf1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
    ev_u32_eq_false h12' hne1
  have hf2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
    ev_u32_eq_false h12' hne2
  have hf4 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
    ev_u32_eq_false h12' hne4
  have hf8 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
    ev_u32_eq_false h12' hne8
  have hf16 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal false) :=
    ev_u32_eq_false h12' hne16
  have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal false) := (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false hf1 (truthy_boolVal false) hf2 (truthy_boolVal false)) (truthy_boolVal false) hf4 (truthy_boolVal false)) (truthy_boolVal false) hf8 (truthy_boolVal false)) (truthy_boolVal false) hf16 (truthy_boolVal false))
  have hnotT : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal true) := by
    have := ev_lnot_bool (b := false) hor
    simpa using this
  exact ExS.ite hnotT (truthy_boolVal true) (ExS.ret (EvE.const (v := .int ⟨32, true⟩ 18)))

private theorem png_colour_branch0_ok {s : State} {bd : Nat}
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ bd))
    (hvalid : bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8 ∨ bd = 16) :
    ExS Gen.prog s pngColourBranch0 .normal
      { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 1)) } := by
  let s1 : State := { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 1)) }
  have hset : ExS Gen.prog s (.set 20 ((.const (.int ⟨32, false⟩ 1)))) .normal s1 :=
    ExS.set (i := 20) (EvE.const (v := (.int ⟨32, false⟩ 1)))
  have h12' : s1.locals 12 = some (.int ⟨32, false⟩ bd) := locals_upd_of_ne (i := 20) (j := 12) (w := .int ⟨32, false⟩ 1) (by decide) h12
  unfold pngColourBranch0
  refine ExS.seq hset ?_
  rcases hvalid with hc0 | hc1 | hc2 | hc3 | hc4
  ·
    have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal true) :=
      ev_u32_eq_true h12' hc0
    have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp4 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal true) := (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_true hp0 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
    have hnot : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by
      have := ev_lnot_bool (b := true) hor
      simpa using this
    exact ExS.ite hnot (truthy_boolVal false) ExS.skip
  ·
    have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal true) :=
      ev_u32_eq_true h12' hc1
    have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp4 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal true) := (EvE.lor_true (EvE.lor_true (EvE.lor_true (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
    have hnot : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by
      have := ev_lnot_bool (b := true) hor
      simpa using this
    exact ExS.ite hnot (truthy_boolVal false) ExS.skip
  ·
    have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal true) :=
      ev_u32_eq_true h12' hc2
    have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp4 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal true) := (EvE.lor_true (EvE.lor_true (EvE.lor_false (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal false)) (truthy_boolVal false) hp2 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
    have hnot : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by
      have := ev_lnot_bool (b := true) hor
      simpa using this
    exact ExS.ite hnot (truthy_boolVal false) ExS.skip
  ·
    have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal true) :=
      ev_u32_eq_true h12' hc3
    have hp4 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal true) := (EvE.lor_true (EvE.lor_false (EvE.lor_false (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal false)) (truthy_boolVal false) hp2 (truthy_boolVal false)) (truthy_boolVal false) hp3 (truthy_boolVal true)) (truthy_boolVal true))
    have hnot : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by
      have := ev_lnot_bool (b := true) hor
      simpa using this
    exact ExS.ite hnot (truthy_boolVal false) ExS.skip
  ·
    have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp4 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal true) :=
      ev_u32_eq_true h12' hc4
    have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal true) := (EvE.lor_false (EvE.lor_false (EvE.lor_false (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal false)) (truthy_boolVal false) hp2 (truthy_boolVal false)) (truthy_boolVal false) hp3 (truthy_boolVal false)) (truthy_boolVal false) hp4 (truthy_boolVal true))
    have hnot : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by
      have := ev_lnot_bool (b := true) hor
      simpa using this
    exact ExS.ite hnot (truthy_boolVal false) ExS.skip

private theorem png_colour_branch2_err {s : State} {bd : Nat}
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ bd))
    (hbad : ¬ (bd = 8 ∨ bd = 16)) :
    ExS Gen.prog s pngColourBranch2 (.ret (some (.int ⟨32, true⟩ 19)))
      { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 3)) } := by
  let s1 : State := { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 3)) }
  have hset : ExS Gen.prog s (.set 20 ((.const (.int ⟨32, false⟩ 3)))) .normal s1 :=
    ExS.set (i := 20) (EvE.const (v := (.int ⟨32, false⟩ 3)))
  have h12' : s1.locals 12 = some (.int ⟨32, false⟩ bd) := locals_upd_of_ne (i := 20) (j := 12) (w := .int ⟨32, false⟩ 3) (by decide) h12
  unfold pngColourBranch2
  refine ExS.seq hset ?_
  have hne8 : bd ≠ 8 := by intro h; apply hbad; simp [h]
  have hne16 : bd ≠ 16 := by intro h; apply hbad; simp [h]
  have hf8 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
    ev_u32_eq_false h12' hne8
  have hf16 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal false) :=
    ev_u32_eq_false h12' hne16
  have hor : EvE Gen.prog s1 (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal false) := (EvE.lor_false hf8 (truthy_boolVal false) hf16 (truthy_boolVal false))
  have hnotT : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal true) := by
    have := ev_lnot_bool (b := false) hor
    simpa using this
  exact ExS.ite hnotT (truthy_boolVal true) (ExS.ret (EvE.const (v := .int ⟨32, true⟩ 19)))

private theorem png_colour_branch2_ok {s : State} {bd : Nat}
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ bd))
    (hvalid : bd = 8 ∨ bd = 16) :
    ExS Gen.prog s pngColourBranch2 .normal
      { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 3)) } := by
  let s1 : State := { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 3)) }
  have hset : ExS Gen.prog s (.set 20 ((.const (.int ⟨32, false⟩ 3)))) .normal s1 :=
    ExS.set (i := 20) (EvE.const (v := (.int ⟨32, false⟩ 3)))
  have h12' : s1.locals 12 = some (.int ⟨32, false⟩ bd) := locals_upd_of_ne (i := 20) (j := 12) (w := .int ⟨32, false⟩ 3) (by decide) h12
  unfold pngColourBranch2
  refine ExS.seq hset ?_
  rcases hvalid with hc0 | hc1
  ·
    have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal true) :=
      ev_u32_eq_true h12' hc0
    have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hor : EvE Gen.prog s1 (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal true) := (EvE.lor_true hp0 (truthy_boolVal true))
    have hnot : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by
      have := ev_lnot_bool (b := true) hor
      simpa using this
    exact ExS.ite hnot (truthy_boolVal false) ExS.skip
  ·
    have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal true) :=
      ev_u32_eq_true h12' hc1
    have hor : EvE Gen.prog s1 (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal true) := (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal true))
    have hnot : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by
      have := ev_lnot_bool (b := true) hor
      simpa using this
    exact ExS.ite hnot (truthy_boolVal false) ExS.skip

private theorem png_colour_branch4_err {s : State} {bd : Nat}
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ bd))
    (hbad : ¬ (bd = 8 ∨ bd = 16)) :
    ExS Gen.prog s pngColourBranch4 (.ret (some (.int ⟨32, true⟩ 23)))
      { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 2)) } := by
  let s1 : State := { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 2)) }
  have hset : ExS Gen.prog s (.set 20 ((.const (.int ⟨32, false⟩ 2)))) .normal s1 :=
    ExS.set (i := 20) (EvE.const (v := (.int ⟨32, false⟩ 2)))
  have h12' : s1.locals 12 = some (.int ⟨32, false⟩ bd) := locals_upd_of_ne (i := 20) (j := 12) (w := .int ⟨32, false⟩ 2) (by decide) h12
  unfold pngColourBranch4
  refine ExS.seq hset ?_
  have hne8 : bd ≠ 8 := by intro h; apply hbad; simp [h]
  have hne16 : bd ≠ 16 := by intro h; apply hbad; simp [h]
  have hf8 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
    ev_u32_eq_false h12' hne8
  have hf16 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal false) :=
    ev_u32_eq_false h12' hne16
  have hor : EvE Gen.prog s1 (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal false) := (EvE.lor_false hf8 (truthy_boolVal false) hf16 (truthy_boolVal false))
  have hnotT : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal true) := by
    have := ev_lnot_bool (b := false) hor
    simpa using this
  exact ExS.ite hnotT (truthy_boolVal true) (ExS.ret (EvE.const (v := .int ⟨32, true⟩ 23)))

private theorem png_colour_branch4_ok {s : State} {bd : Nat}
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ bd))
    (hvalid : bd = 8 ∨ bd = 16) :
    ExS Gen.prog s pngColourBranch4 .normal
      { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 2)) } := by
  let s1 : State := { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 2)) }
  have hset : ExS Gen.prog s (.set 20 ((.const (.int ⟨32, false⟩ 2)))) .normal s1 :=
    ExS.set (i := 20) (EvE.const (v := (.int ⟨32, false⟩ 2)))
  have h12' : s1.locals 12 = some (.int ⟨32, false⟩ bd) := locals_upd_of_ne (i := 20) (j := 12) (w := .int ⟨32, false⟩ 2) (by decide) h12
  unfold pngColourBranch4
  refine ExS.seq hset ?_
  rcases hvalid with hc0 | hc1
  ·
    have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal true) :=
      ev_u32_eq_true h12' hc0
    have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hor : EvE Gen.prog s1 (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal true) := (EvE.lor_true hp0 (truthy_boolVal true))
    have hnot : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by
      have := ev_lnot_bool (b := true) hor
      simpa using this
    exact ExS.ite hnot (truthy_boolVal false) ExS.skip
  ·
    have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal true) :=
      ev_u32_eq_true h12' hc1
    have hor : EvE Gen.prog s1 (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal true) := (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal true))
    have hnot : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by
      have := ev_lnot_bool (b := true) hor
      simpa using this
    exact ExS.ite hnot (truthy_boolVal false) ExS.skip

private theorem png_colour_branch6_err {s : State} {bd : Nat}
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ bd))
    (hbad : ¬ (bd = 8 ∨ bd = 16)) :
    ExS Gen.prog s pngColourBranch6 (.ret (some (.int ⟨32, true⟩ 24)))
      { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 4)) } := by
  let s1 : State := { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 4)) }
  have hset : ExS Gen.prog s (.set 20 ((.const (.int ⟨32, false⟩ 4)))) .normal s1 :=
    ExS.set (i := 20) (EvE.const (v := (.int ⟨32, false⟩ 4)))
  have h12' : s1.locals 12 = some (.int ⟨32, false⟩ bd) := locals_upd_of_ne (i := 20) (j := 12) (w := .int ⟨32, false⟩ 4) (by decide) h12
  unfold pngColourBranch6
  refine ExS.seq hset ?_
  have hne8 : bd ≠ 8 := by intro h; apply hbad; simp [h]
  have hne16 : bd ≠ 16 := by intro h; apply hbad; simp [h]
  have hf8 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
    ev_u32_eq_false h12' hne8
  have hf16 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal false) :=
    ev_u32_eq_false h12' hne16
  have hor : EvE Gen.prog s1 (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal false) := (EvE.lor_false hf8 (truthy_boolVal false) hf16 (truthy_boolVal false))
  have hnotT : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal true) := by
    have := ev_lnot_bool (b := false) hor
    simpa using this
  exact ExS.ite hnotT (truthy_boolVal true) (ExS.ret (EvE.const (v := .int ⟨32, true⟩ 24)))

private theorem png_colour_branch6_ok {s : State} {bd : Nat}
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ bd))
    (hvalid : bd = 8 ∨ bd = 16) :
    ExS Gen.prog s pngColourBranch6 .normal
      { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 4)) } := by
  let s1 : State := { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 4)) }
  have hset : ExS Gen.prog s (.set 20 ((.const (.int ⟨32, false⟩ 4)))) .normal s1 :=
    ExS.set (i := 20) (EvE.const (v := (.int ⟨32, false⟩ 4)))
  have h12' : s1.locals 12 = some (.int ⟨32, false⟩ bd) := locals_upd_of_ne (i := 20) (j := 12) (w := .int ⟨32, false⟩ 4) (by decide) h12
  unfold pngColourBranch6
  refine ExS.seq hset ?_
  rcases hvalid with hc0 | hc1
  ·
    have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal true) :=
      ev_u32_eq_true h12' hc0
    have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hor : EvE Gen.prog s1 (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal true) := (EvE.lor_true hp0 (truthy_boolVal true))
    have hnot : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by
      have := ev_lnot_bool (b := true) hor
      simpa using this
    exact ExS.ite hnot (truthy_boolVal false) ExS.skip
  ·
    have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
      ev_u32_eq_false h12' (by omega)
    have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))) (boolVal true) :=
      ev_u32_eq_true h12' hc1
    have hor : EvE Gen.prog s1 (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))) (boolVal true) := (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal true))
    have hnot : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16))))) (boolVal false) := by
      have := ev_lnot_bool (b := true) hor
      simpa using this
    exact ExS.ite hnot (truthy_boolVal false) ExS.skip

private theorem png_colour_branch3_err20 {s : State} {bd pe : Nat}
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ bd))
    (h16 : s.locals 16 = some (.int ⟨32, false⟩ pe))
    (hbad : ¬ (bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8)) :
    ExS Gen.prog s pngColourBranch3 (.ret (some (.int ⟨32, true⟩ 20)))
      { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 1)) } := by
  let s1 : State := { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 1)) }
  have hset : ExS Gen.prog s (.set 20 ((.const (.int ⟨32, false⟩ 1)))) .normal s1 :=
    ExS.set (i := 20) (EvE.const (v := (.int ⟨32, false⟩ 1)))
  have h12' : s1.locals 12 = some (.int ⟨32, false⟩ bd) := locals_upd_of_ne (i := 20) (j := 12) (w := .int ⟨32, false⟩ 1) (by decide) h12
  unfold pngColourBranch3
  refine ExS.seq hset ?_
  have hne1 : bd ≠ 1 := by intro h; apply hbad; simp [h]
  have hne2 : bd ≠ 2 := by intro h; apply hbad; simp [h]
  have hne4 : bd ≠ 4 := by intro h; apply hbad; simp [h]
  have hne8 : bd ≠ 8 := by intro h; apply hbad; simp [h]
  have hf1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
    ev_u32_eq_false h12' hne1
  have hf2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
    ev_u32_eq_false h12' hne2
  have hf4 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
    ev_u32_eq_false h12' hne4
  have hf8 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
    ev_u32_eq_false h12' hne8
  have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (boolVal false) := (EvE.lor_false (EvE.lor_false (EvE.lor_false hf1 (truthy_boolVal false) hf2 (truthy_boolVal false)) (truthy_boolVal false) hf4 (truthy_boolVal false)) (truthy_boolVal false) hf8 (truthy_boolVal false))
  have hnotT : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))) (boolVal true) := by
    have := ev_lnot_bool (b := false) hor
    simpa using this
  have hret : ExS Gen.prog s1 (.ite (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))) (.ret (some (.const (.int ⟨32, true⟩ 20)))) .skip) (.ret (some (.int ⟨32, true⟩ 20))) s1 :=
    ExS.ite hnotT (truthy_boolVal true) (ExS.ret (EvE.const (v := .int ⟨32, true⟩ 20)))
  exact ExS.seq_ret hret

private theorem png_colour_branch3_err21 {s : State} {bd pe : Nat}
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ bd))
    (h16 : s.locals 16 = some (.int ⟨32, false⟩ pe))
    (hbdok : bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8) (hpe0 : pe = 0) :
    ExS Gen.prog s pngColourBranch3 (.ret (some (.int ⟨32, true⟩ 21)))
      { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 1)) } := by
  let s1 : State := { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 1)) }
  have hset : ExS Gen.prog s (.set 20 ((.const (.int ⟨32, false⟩ 1)))) .normal s1 :=
    ExS.set (i := 20) (EvE.const (v := (.int ⟨32, false⟩ 1)))
  have h12' : s1.locals 12 = some (.int ⟨32, false⟩ bd) := locals_upd_of_ne (i := 20) (j := 12) (w := .int ⟨32, false⟩ 1) (by decide) h12
  have h16' : s1.locals 16 = some (.int ⟨32, false⟩ pe) := locals_upd_of_ne (i := 20) (j := 16) (w := .int ⟨32, false⟩ 1) (by decide) h16
  unfold pngColourBranch3
  refine ExS.seq hset ?_
  have hnot20 : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))) (boolVal false) := by
    rcases hbdok with hc0 | hc1 | hc2 | hc3
    ·
      have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal true) :=
        ev_u32_eq_true h12' hc0
      have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := (EvE.lor_true (EvE.lor_true (EvE.lor_true hp0 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
      have hnot := ev_lnot_bool (b := true) hor
      simpa using hnot
    ·
      have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal true) :=
        ev_u32_eq_true h12' hc1
      have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := (EvE.lor_true (EvE.lor_true (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
      have hnot := ev_lnot_bool (b := true) hor
      simpa using hnot
    ·
      have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal true) :=
        ev_u32_eq_true h12' hc2
      have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := (EvE.lor_true (EvE.lor_false (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal false)) (truthy_boolVal false) hp2 (truthy_boolVal true)) (truthy_boolVal true))
      have hnot := ev_lnot_bool (b := true) hor
      simpa using hnot
    ·
      have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal true) :=
        ev_u32_eq_true h12' hc3
      have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := (EvE.lor_false (EvE.lor_false (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal false)) (truthy_boolVal false) hp2 (truthy_boolVal false)) (truthy_boolVal false) hp3 (truthy_boolVal true))
      have hnot := ev_lnot_bool (b := true) hor
      simpa using hnot
  have heq21T : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (boolVal true) :=
    ev_u32_eq_true h16' hpe0
  have hret21 : ExS Gen.prog s1 (.ite (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 21)))) .skip) (.ret (some (.int ⟨32, true⟩ 21))) s1 :=
    ExS.ite heq21T (truthy_boolVal true) (ExS.ret (EvE.const (v := .int ⟨32, true⟩ 21)))
  have hskip20 : ExS Gen.prog s1 (.ite (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))) (.ret (some (.const (.int ⟨32, true⟩ 20)))) .skip) .normal s1 :=
    ExS.ite hnot20 (truthy_boolVal false) ExS.skip
  exact ExS.seq hskip20 (ExS.seq_ret hret21)

private theorem png_colour_branch3_err22 {s : State} {bd pe : Nat}
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ bd))
    (h16 : s.locals 16 = some (.int ⟨32, false⟩ pe))
    (hbdok : bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8) (hpeNe : pe ≠ 0) (hgt : pe > 2 ^ bd) :
    ExS Gen.prog s pngColourBranch3 (.ret (some (.int ⟨32, true⟩ 22)))
      { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 1)) } := by
  let s1 : State := { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 1)) }
  have hset : ExS Gen.prog s (.set 20 ((.const (.int ⟨32, false⟩ 1)))) .normal s1 :=
    ExS.set (i := 20) (EvE.const (v := (.int ⟨32, false⟩ 1)))
  have h12' : s1.locals 12 = some (.int ⟨32, false⟩ bd) := locals_upd_of_ne (i := 20) (j := 12) (w := .int ⟨32, false⟩ 1) (by decide) h12
  have h16' : s1.locals 16 = some (.int ⟨32, false⟩ pe) := locals_upd_of_ne (i := 20) (j := 16) (w := .int ⟨32, false⟩ 1) (by decide) h16
  unfold pngColourBranch3
  refine ExS.seq hset ?_
  have hnot20 : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))) (boolVal false) := by
    rcases hbdok with hc0 | hc1 | hc2 | hc3
    ·
      have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal true) :=
        ev_u32_eq_true h12' hc0
      have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := (EvE.lor_true (EvE.lor_true (EvE.lor_true hp0 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
      have hnot := ev_lnot_bool (b := true) hor
      simpa using hnot
    ·
      have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal true) :=
        ev_u32_eq_true h12' hc1
      have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := (EvE.lor_true (EvE.lor_true (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
      have hnot := ev_lnot_bool (b := true) hor
      simpa using hnot
    ·
      have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal true) :=
        ev_u32_eq_true h12' hc2
      have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := (EvE.lor_true (EvE.lor_false (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal false)) (truthy_boolVal false) hp2 (truthy_boolVal true)) (truthy_boolVal true))
      have hnot := ev_lnot_bool (b := true) hor
      simpa using hnot
    ·
      have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal true) :=
        ev_u32_eq_true h12' hc3
      have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := (EvE.lor_false (EvE.lor_false (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal false)) (truthy_boolVal false) hp2 (truthy_boolVal false)) (truthy_boolVal false) hp3 (truthy_boolVal true))
      have hnot := ev_lnot_bool (b := true) hor
      simpa using hnot
  have hskip20 : ExS Gen.prog s1 (.ite (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))) (.ret (some (.const (.int ⟨32, true⟩ 20)))) .skip) .normal s1 :=
    ExS.ite hnot20 (truthy_boolVal false) ExS.skip
  have heq21F : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (boolVal false) :=
    ev_u32_eq_false h16' hpeNe
  have hskip21 : ExS Gen.prog s1 (.ite (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 21)))) .skip) .normal s1 :=
    ExS.ite heq21F (truthy_boolVal false) ExS.skip
  have hbdlt : bd < 32 := by rcases hbdok with h | h | h | h <;> omega
  have hpow : 2 ^ bd < 4294967296 := by rcases hbdok with h | h | h | h <;> subst h <;> decide
  have hsh : EvE Gen.prog s1 (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12))
      (.int ⟨32, false⟩ (2 ^ bd)) := ev_u32_shl_one h12' hbdlt hpow
  have hcmp : EvE Gen.prog s1 (.bin .gt (some ⟨32, false⟩) (.var 16) (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12))) (boolVal (decide (pe > 2 ^ bd))) := by
    refine EvE.bin (v := boolVal (decide (pe > 2 ^ bd)))
      (EvE.var (p := Gen.prog) (s := s1) h16') hsh ?_
    exact bin_u32_gt pe (2 ^ bd)
  have hgtT : EvE Gen.prog s1 (.bin .gt (some ⟨32, false⟩) (.var 16) (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12))) (boolVal true) := by
    simpa [hgt] using hcmp
  have hret22 : ExS Gen.prog s1 (.ite (.bin .gt (some ⟨32, false⟩) (.var 16) (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12))) (.ret (some (.const (.int ⟨32, true⟩ 22)))) .skip) (.ret (some (.int ⟨32, true⟩ 22))) s1 :=
    ExS.ite hgtT (truthy_boolVal true) (ExS.ret (EvE.const (v := .int ⟨32, true⟩ 22)))
  exact ExS.seq hskip20 (ExS.seq hskip21 hret22)

private theorem png_colour_branch3_ok {s : State} {bd pe : Nat}
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ bd))
    (h16 : s.locals 16 = some (.int ⟨32, false⟩ pe))
    (hbdok : bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8) (hpeNe : pe ≠ 0) (hgt : ¬ pe > 2 ^ bd) :
    ExS Gen.prog s pngColourBranch3 .normal
      { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 1)) } := by
  let s1 : State := { s with locals := s.locals.upd 20 ((.int ⟨32, false⟩ 1)) }
  have hset : ExS Gen.prog s (.set 20 ((.const (.int ⟨32, false⟩ 1)))) .normal s1 :=
    ExS.set (i := 20) (EvE.const (v := (.int ⟨32, false⟩ 1)))
  have h12' : s1.locals 12 = some (.int ⟨32, false⟩ bd) := locals_upd_of_ne (i := 20) (j := 12) (w := .int ⟨32, false⟩ 1) (by decide) h12
  have h16' : s1.locals 16 = some (.int ⟨32, false⟩ pe) := locals_upd_of_ne (i := 20) (j := 16) (w := .int ⟨32, false⟩ 1) (by decide) h16
  unfold pngColourBranch3
  refine ExS.seq hset ?_
  have hnot20 : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))) (boolVal false) := by
    rcases hbdok with hc0 | hc1 | hc2 | hc3
    ·
      have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal true) :=
        ev_u32_eq_true h12' hc0
      have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := (EvE.lor_true (EvE.lor_true (EvE.lor_true hp0 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
      have hnot := ev_lnot_bool (b := true) hor
      simpa using hnot
    ·
      have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal true) :=
        ev_u32_eq_true h12' hc1
      have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := (EvE.lor_true (EvE.lor_true (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal true)) (truthy_boolVal true)) (truthy_boolVal true))
      have hnot := ev_lnot_bool (b := true) hor
      simpa using hnot
    ·
      have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal true) :=
        ev_u32_eq_true h12' hc2
      have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := (EvE.lor_true (EvE.lor_false (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal false)) (truthy_boolVal false) hp2 (truthy_boolVal true)) (truthy_boolVal true))
      have hnot := ev_lnot_bool (b := true) hor
      simpa using hnot
    ·
      have hp0 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp1 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp2 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
        ev_u32_eq_false h12' (by omega)
      have hp3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))) (boolVal true) :=
        ev_u32_eq_true h12' hc3
      have hor : EvE Gen.prog s1 (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8)))) (boolVal true) := (EvE.lor_false (EvE.lor_false (EvE.lor_false hp0 (truthy_boolVal false) hp1 (truthy_boolVal false)) (truthy_boolVal false) hp2 (truthy_boolVal false)) (truthy_boolVal false) hp3 (truthy_boolVal true))
      have hnot := ev_lnot_bool (b := true) hor
      simpa using hnot
  have hskip20 : ExS Gen.prog s1 (.ite (.un .lnot ⟨32, true⟩ (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 1))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 2)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 4)))) (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 8))))) (.ret (some (.const (.int ⟨32, true⟩ 20)))) .skip) .normal s1 :=
    ExS.ite hnot20 (truthy_boolVal false) ExS.skip
  have heq21F : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (boolVal false) :=
    ev_u32_eq_false h16' hpeNe
  have hskip21 : ExS Gen.prog s1 (.ite (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 21)))) .skip) .normal s1 :=
    ExS.ite heq21F (truthy_boolVal false) ExS.skip
  have hbdlt : bd < 32 := by rcases hbdok with h | h | h | h <;> omega
  have hpow : 2 ^ bd < 4294967296 := by rcases hbdok with h | h | h | h <;> subst h <;> decide
  have hsh : EvE Gen.prog s1 (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12))
      (.int ⟨32, false⟩ (2 ^ bd)) := ev_u32_shl_one h12' hbdlt hpow
  have hcmp : EvE Gen.prog s1 (.bin .gt (some ⟨32, false⟩) (.var 16) (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12))) (boolVal (decide (pe > 2 ^ bd))) := by
    refine EvE.bin (v := boolVal (decide (pe > 2 ^ bd)))
      (EvE.var (p := Gen.prog) (s := s1) h16') hsh ?_
    exact bin_u32_gt pe (2 ^ bd)
  have hgtF : EvE Gen.prog s1 (.bin .gt (some ⟨32, false⟩) (.var 16) (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12))) (boolVal false) := by
    simpa [hgt] using hcmp
  have hskip22 : ExS Gen.prog s1 (.ite (.bin .gt (some ⟨32, false⟩) (.var 16) (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 12))) (.ret (some (.const (.int ⟨32, true⟩ 22)))) .skip) .normal s1 :=
    ExS.ite hgtF (truthy_boolVal false) ExS.skip
  exact ExS.seq hskip20 (ExS.seq hskip21 hskip22)

private theorem png_colour_default_err25 {s : State} :
    ExS Gen.prog s (.ret (some (.const (.int ⟨32, true⟩ 25)))) (.ret (some (.int ⟨32, true⟩ 25))) s :=
  ExS.ret (EvE.const (v := .int ⟨32, true⟩ 25))


/-- When `pngBaseChannels` fails, the colour-matrix phase returns that code. -/
theorem png_color_matrix_err_exs {s : State} {st : PngSt}
    (h13 : s.locals 13 = some (.int ⟨32, false⟩ st.colorType))
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ st.bitDepth))
    (h16 : s.locals 16 = some (.int ⟨32, false⟩ st.palEntries))
    (hbd : st.bitDepth < 4294967296) (hct : st.colorType < 4294967296)
    (hpe : st.palEntries < 4294967296) :
    ∀ e, pngBaseChannels st.colorType st.bitDepth st.palEntries = .error e →
      ∃ s', ExS Gen.prog s Gen.ni_png_header_phase_colour
          (.ret (some (.int ⟨32, true⟩ e))) s' ∧
        s'.mem = s.mem ∧ s'.ro = s.ro := by
  intro e herr
  unfold pngBaseChannels at herr
  by_cases h0 : st.colorType = 0
  · have h := herr
    rw [if_pos h0] at h
    by_cases hv : st.bitDepth = 1 ∨ st.bitDepth = 2 ∨ st.bitDepth = 4 ∨ st.bitDepth = 8 ∨ st.bitDepth = 16
    · rw [if_pos hv] at h; simp at h
    · rw [if_neg hv] at h
      have he : e = 18 := by have h' := h; simp at h'; exact h'.symm
      subst e
      have hb := png_colour_branch0_err (s := s) (bd := st.bitDepth) h12 hv
      refine ⟨{ s with locals := s.locals.upd 20 (.int ⟨32, false⟩ 1) }, ?_, rfl, rfl⟩
      unfold Gen.ni_png_header_phase_colour
      exact ExS.ite (ev_u32_eq_true h13 h0) (truthy_boolVal true) hb
  · by_cases h2 : st.colorType = 2
    · have h := herr
      rw [if_neg h0, if_pos h2] at h
      by_cases hv : st.bitDepth = 8 ∨ st.bitDepth = 16
      · rw [if_pos hv] at h; simp at h
      · rw [if_neg hv] at h
        have he : e = 19 := by have h' := h; simp at h'; exact h'.symm
        subst e
        have hb := png_colour_branch2_err (s := s) (bd := st.bitDepth) h12 hv
        refine ⟨{ s with locals := s.locals.upd 20 (.int ⟨32, false⟩ 3) }, ?_, rfl, rfl⟩
        unfold Gen.ni_png_header_phase_colour
        refine ExS.ite (ev_u32_eq_false h13 h0) (truthy_boolVal false) ?_
        exact ExS.ite (ev_u32_eq_true h13 h2) (truthy_boolVal true) hb
    · by_cases h3 : st.colorType = 3
      · have h := herr
        rw [if_neg h0, if_neg h2, if_pos h3] at h
        by_cases hv : st.bitDepth = 1 ∨ st.bitDepth = 2 ∨ st.bitDepth = 4 ∨ st.bitDepth = 8
        · rw [if_pos hv] at h
          by_cases hpe0 : st.palEntries = 0
          · rw [if_pos hpe0] at h
            have he : e = 21 := by have h' := h; simp at h'; exact h'.symm
            subst e
            have hb := png_colour_branch3_err21 (s := s) (bd := st.bitDepth) (pe := st.palEntries)
              h12 h16 hv hpe0
            refine ⟨{ s with locals := s.locals.upd 20 (.int ⟨32, false⟩ 1) }, ?_, rfl, rfl⟩
            unfold Gen.ni_png_header_phase_colour
            refine ExS.ite (ev_u32_eq_false h13 h0) (truthy_boolVal false) ?_
            refine ExS.ite (ev_u32_eq_false h13 h2) (truthy_boolVal false) ?_
            exact ExS.ite (ev_u32_eq_true h13 h3) (truthy_boolVal true) hb
          · rw [if_neg hpe0] at h
            by_cases hgt : st.palEntries > 2 ^ st.bitDepth
            · rw [if_pos hgt] at h
              have he : e = 22 := by have h' := h; simp at h'; exact h'.symm
              subst e
              have hb := png_colour_branch3_err22 (s := s) (bd := st.bitDepth) (pe := st.palEntries)
                h12 h16 hv hpe0 hgt
              refine ⟨{ s with locals := s.locals.upd 20 (.int ⟨32, false⟩ 1) }, ?_, rfl, rfl⟩
              unfold Gen.ni_png_header_phase_colour
              refine ExS.ite (ev_u32_eq_false h13 h0) (truthy_boolVal false) ?_
              refine ExS.ite (ev_u32_eq_false h13 h2) (truthy_boolVal false) ?_
              exact ExS.ite (ev_u32_eq_true h13 h3) (truthy_boolVal true) hb
            · rw [if_neg hgt] at h; simp at h
        · rw [if_neg hv] at h
          have he : e = 20 := by have h' := h; simp at h'; exact h'.symm
          subst e
          have hb := png_colour_branch3_err20 (s := s) (bd := st.bitDepth) (pe := st.palEntries)
            h12 h16 hv
          refine ⟨{ s with locals := s.locals.upd 20 (.int ⟨32, false⟩ 1) }, ?_, rfl, rfl⟩
          unfold Gen.ni_png_header_phase_colour
          refine ExS.ite (ev_u32_eq_false h13 h0) (truthy_boolVal false) ?_
          refine ExS.ite (ev_u32_eq_false h13 h2) (truthy_boolVal false) ?_
          exact ExS.ite (ev_u32_eq_true h13 h3) (truthy_boolVal true) hb
      · by_cases h4 : st.colorType = 4
        · have h := herr
          rw [if_neg h0, if_neg h2, if_neg h3, if_pos h4] at h
          by_cases hv : st.bitDepth = 8 ∨ st.bitDepth = 16
          · rw [if_pos hv] at h; simp at h
          · rw [if_neg hv] at h
            have he : e = 23 := by have h' := h; simp at h'; exact h'.symm
            subst e
            have hb := png_colour_branch4_err (s := s) (bd := st.bitDepth) h12 hv
            refine ⟨{ s with locals := s.locals.upd 20 (.int ⟨32, false⟩ 2) }, ?_, rfl, rfl⟩
            unfold Gen.ni_png_header_phase_colour
            refine ExS.ite (ev_u32_eq_false h13 h0) (truthy_boolVal false) ?_
            refine ExS.ite (ev_u32_eq_false h13 h2) (truthy_boolVal false) ?_
            refine ExS.ite (ev_u32_eq_false h13 h3) (truthy_boolVal false) ?_
            exact ExS.ite (ev_u32_eq_true h13 h4) (truthy_boolVal true) hb
        · by_cases h6 : st.colorType = 6
          · have h := herr
            rw [if_neg h0, if_neg h2, if_neg h3, if_neg h4, if_pos h6] at h
            by_cases hv : st.bitDepth = 8 ∨ st.bitDepth = 16
            · rw [if_pos hv] at h; simp at h
            · rw [if_neg hv] at h
              have he : e = 24 := by have h' := h; simp at h'; exact h'.symm
              subst e
              have hb := png_colour_branch6_err (s := s) (bd := st.bitDepth) h12 hv
              refine ⟨{ s with locals := s.locals.upd 20 (.int ⟨32, false⟩ 4) }, ?_, rfl, rfl⟩
              unfold Gen.ni_png_header_phase_colour
              refine ExS.ite (ev_u32_eq_false h13 h0) (truthy_boolVal false) ?_
              refine ExS.ite (ev_u32_eq_false h13 h2) (truthy_boolVal false) ?_
              refine ExS.ite (ev_u32_eq_false h13 h3) (truthy_boolVal false) ?_
              refine ExS.ite (ev_u32_eq_false h13 h4) (truthy_boolVal false) ?_
              exact ExS.ite (ev_u32_eq_true h13 h6) (truthy_boolVal true) hb
          · have h := herr
            rw [if_neg h0, if_neg h2, if_neg h3, if_neg h4, if_neg h6] at h
            have he : e = 25 := by have h' := h; simp at h'; exact h'.symm
            subst e
            refine ⟨s, ?_, rfl, rfl⟩
            unfold Gen.ni_png_header_phase_colour
            refine ExS.ite (ev_u32_eq_false h13 h0) (truthy_boolVal false) ?_
            refine ExS.ite (ev_u32_eq_false h13 h2) (truthy_boolVal false) ?_
            refine ExS.ite (ev_u32_eq_false h13 h3) (truthy_boolVal false) ?_
            refine ExS.ite (ev_u32_eq_false h13 h4) (truthy_boolVal false) ?_
            refine ExS.ite (ev_u32_eq_false h13 h6) (truthy_boolVal false) ?_
            exact png_colour_default_err25 (s := s)

/-- On colour-matrix success, the generated colour phase sets local 20 to the
    base channel count and continues. -/
theorem png_color_matrix_ok_exs {s : State} {st : PngSt} {bc : Nat}
    (h13 : s.locals 13 = some (.int ⟨32, false⟩ st.colorType))
    (h12 : s.locals 12 = some (.int ⟨32, false⟩ st.bitDepth))
    (h16 : s.locals 16 = some (.int ⟨32, false⟩ st.palEntries))
    (hbd : st.bitDepth < 4294967296) (hct : st.colorType < 4294967296)
    (hpe : st.palEntries < 4294967296)
    (hok : pngBaseChannels st.colorType st.bitDepth st.palEntries = .ok bc) :
    ExS Gen.prog s Gen.ni_png_header_phase_colour .normal
      { s with locals := s.locals.upd 20 (.int ⟨32, false⟩ bc) } := by
  unfold pngBaseChannels at hok
  by_cases h0 : st.colorType = 0
  · have h := hok
    rw [if_pos h0] at h
    by_cases hv : st.bitDepth = 1 ∨ st.bitDepth = 2 ∨ st.bitDepth = 4 ∨ st.bitDepth = 8 ∨ st.bitDepth = 16
    · rw [if_pos hv] at h
      have hbc : bc = 1 := by have h' := h; simp at h'; exact h'.symm
      subst bc
      unfold Gen.ni_png_header_phase_colour
      exact ExS.ite (ev_u32_eq_true h13 h0) (truthy_boolVal true)
        (png_colour_branch0_ok (s := s) (bd := st.bitDepth) h12 hv)
    · rw [if_neg hv] at h; simp at h
  · by_cases h2 : st.colorType = 2
    · have h := hok
      rw [if_neg h0, if_pos h2] at h
      by_cases hv : st.bitDepth = 8 ∨ st.bitDepth = 16
      · rw [if_pos hv] at h
        have hbc : bc = 3 := by have h' := h; simp at h'; exact h'.symm
        subst bc
        unfold Gen.ni_png_header_phase_colour
        refine ExS.ite (ev_u32_eq_false h13 h0) (truthy_boolVal false) ?_
        exact ExS.ite (ev_u32_eq_true h13 h2) (truthy_boolVal true)
          (png_colour_branch2_ok (s := s) (bd := st.bitDepth) h12 hv)
      · rw [if_neg hv] at h; simp at h
    · by_cases h3 : st.colorType = 3
      · have h := hok
        rw [if_neg h0, if_neg h2, if_pos h3] at h
        by_cases hv : st.bitDepth = 1 ∨ st.bitDepth = 2 ∨ st.bitDepth = 4 ∨ st.bitDepth = 8
        · rw [if_pos hv] at h
          by_cases hpe0 : st.palEntries = 0
          · rw [if_pos hpe0] at h; simp at h
          · rw [if_neg hpe0] at h
            by_cases hgt : st.palEntries > 2 ^ st.bitDepth
            · rw [if_pos hgt] at h; simp at h
            · rw [if_neg hgt] at h
              have hbc : bc = 1 := by have h' := h; simp at h'; exact h'.symm
              subst bc
              unfold Gen.ni_png_header_phase_colour
              refine ExS.ite (ev_u32_eq_false h13 h0) (truthy_boolVal false) ?_
              refine ExS.ite (ev_u32_eq_false h13 h2) (truthy_boolVal false) ?_
              exact ExS.ite (ev_u32_eq_true h13 h3) (truthy_boolVal true)
                (png_colour_branch3_ok (s := s) (bd := st.bitDepth) (pe := st.palEntries)
                  h12 h16 hv hpe0 hgt)
        · rw [if_neg hv] at h; simp at h
      · by_cases h4 : st.colorType = 4
        · have h := hok
          rw [if_neg h0, if_neg h2, if_neg h3, if_pos h4] at h
          by_cases hv : st.bitDepth = 8 ∨ st.bitDepth = 16
          · rw [if_pos hv] at h
            have hbc : bc = 2 := by have h' := h; simp at h'; exact h'.symm
            subst bc
            unfold Gen.ni_png_header_phase_colour
            refine ExS.ite (ev_u32_eq_false h13 h0) (truthy_boolVal false) ?_
            refine ExS.ite (ev_u32_eq_false h13 h2) (truthy_boolVal false) ?_
            refine ExS.ite (ev_u32_eq_false h13 h3) (truthy_boolVal false) ?_
            exact ExS.ite (ev_u32_eq_true h13 h4) (truthy_boolVal true)
              (png_colour_branch4_ok (s := s) (bd := st.bitDepth) h12 hv)
          · rw [if_neg hv] at h; simp at h
        · by_cases h6 : st.colorType = 6
          · have h := hok
            rw [if_neg h0, if_neg h2, if_neg h3, if_neg h4, if_pos h6] at h
            by_cases hv : st.bitDepth = 8 ∨ st.bitDepth = 16
            · rw [if_pos hv] at h
              have hbc : bc = 4 := by have h' := h; simp at h'; exact h'.symm
              subst bc
              unfold Gen.ni_png_header_phase_colour
              refine ExS.ite (ev_u32_eq_false h13 h0) (truthy_boolVal false) ?_
              refine ExS.ite (ev_u32_eq_false h13 h2) (truthy_boolVal false) ?_
              refine ExS.ite (ev_u32_eq_false h13 h3) (truthy_boolVal false) ?_
              refine ExS.ite (ev_u32_eq_false h13 h4) (truthy_boolVal false) ?_
              exact ExS.ite (ev_u32_eq_true h13 h6) (truthy_boolVal true)
                (png_colour_branch6_ok (s := s) (bd := st.bitDepth) h12 hv)
            · rw [if_neg hv] at h; simp at h
          · have h := hok
            rw [if_neg h0, if_neg h2, if_neg h3, if_neg h4, if_neg h6] at h
            simp at h

/-- Error-only composed top theorem for `ni_png_header` (M4), including the geometry overflow check. -/
theorem ni_png_header_exs (m : Mem) (bd ob size : Nat) (d infoBlk : List UInt8)
    (hmemBd : m bd = some d) (hmemOb : m ob = some infoBlk)
    (hne : bd ≠ ob) (hsz : size ≤ d.length) (hsz64 : size < 18446744073709551616)
    (hszb : size + 4294967308 < 18446744073709551616)
    (hlen : d.length < 18446744073709551616) :
    ∀ e, pngHeader size d = .error e → e ≠ 99 →
      ∃ s', ExS Gen.prog
        ⟨frameLocals [0,1,2] [.ptr bd 0, .int ⟨64,false⟩ size, .ptr ob 0], m, false⟩
        Gen.ni_png_header.body (.ret (some (.int ⟨32,true⟩ e))) s' ∧
        s'.mem bd = some d ∧ s'.ro = false := by
  intro e herr h99
  let s0 : State := ⟨frameLocals [0,1,2] [.ptr bd 0, .int ⟨64,false⟩ size, .ptr ob 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have l1 : s0.locals 1 = some (.int ⟨64,false⟩ size) := rfl
  have l2 : s0.locals 2 = some (.ptr ob 0) := rfl
  obtain ⟨sI, hInit, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11, hi12, hi13, hi14, hi15, hi16, hi17l, hi18, hi19, l0I, l1I, l2I, hmemI, hroI⟩ :=
    png_prologue_init_exs (s := s0)
  have hmemBdI : sI.mem bd = some d := by rw [hmemI]; exact hmemBd
  have hnullF := png_null_guard_false_evE (s := sI) (bd := bd) (ob := ob) l0I l2I
  have hroI' : sI.ro = false := by rw [hroI]
  by_cases hsigBad : size < 8 ∨ pngSigOK d = false
  · have he1 : e = 1 := by
      unfold pngHeader at herr
      simp only [bind, Except.bind] at herr
      rw [if_pos hsigBad] at herr
      simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at herr
      exact herr.symm
    subst e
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
      (boolVal true) :=
      png_sig_guard_true_evE (s := sI) (bd := bd) (size := size) (d := d)
        hmemBdI hlen hsz hsz64 l0I l1I hsigBad
    have hguardsErr : ExS Gen.prog sI Gen.ni_png_header_phase_guards (.ret (some (.int ⟨32, true⟩ 1))) sI :=
      png_guards_ret1_exs (s := sI) hnullF hsigT
    refine ⟨sI, ?_, by rw [hmemI]; exact hmemBd, hroI'⟩
    rw [png_body_phase_chain]
    exact ExS.seq hInit (ExS.seq_ret hguardsErr)
  · have hsize8 : 8 ≤ size := by
      by_contra hlt
      exact hsigBad (Or.inl (by omega))
    have hsigOkB : pngSigOK d = true := by
      cases hh : pngSigOK d
      · exact False.elim (hsigBad (Or.inr hh))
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
    have hroOff : sOff.ro = false := by
      show sI.ro = false; exact hroI'
    have l0Off : sOff.locals 0 = some (.ptr bd 0) := by
      show sI.locals 0 = some (.ptr bd 0); exact l0I
    have l1Off : sOff.locals 1 = some (.int ⟨64,false⟩ size) := by
      show sI.locals 1 = some (.int ⟨64,false⟩ size); exact l1I
    have hloop := ni_png_header_loop_exs_init size bd size 8 d sOff
      hmemOff hlen hsz hszb (by omega) l0Off l1Off hmatchOff hroOff
    unfold pngHeader at herr
    simp only [bind, Except.bind] at herr
    rw [if_neg hsigBad] at herr
    cases hL : pngHeaderLoop size d size 8 pngStInit with
    | error eL =>
      simp only [hL, Except.bind] at herr
      have herr' : e = eL := by
        simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at herr
        exact herr.symm
      subst e
      obtain ⟨sL, hLrun, hmemL, hroL⟩ := hloop.2 eL hL h99
      refine ⟨sL, ?_, by rw [hmemL]; exact hmemOff, hroL⟩
      rw [png_body_phase_chain]
      refine ExS.seq hInit (ExS.seq hguardsOk ?_)
      exact ExS.seq_ret hLrun
    | ok st =>
      simp only [hL, Except.bind] at herr
      by_cases hmiss : st.sawIhdr = false ∨ st.sawIend = false ∨ st.idatSize = 0
      · rw [if_pos hmiss] at herr
        simp only [throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at herr
        have herr17 : e = 17 := herr.symm
        subst e
        obtain ⟨off', sL, hLrun, hmatchL, hmemL, hroL, hrangesL⟩ := hloop.1 st hL
        have hmissG := png_missing_guard_evE hmatchL hmiss
        have hmissErr : ExS Gen.prog sL Gen.ni_png_header_phase_missing
            (.ret (some (.int ⟨32, true⟩ 17))) sL := by
          unfold Gen.ni_png_header_phase_missing
          exact png_header_missing_ret17 hmissG
        refine ⟨sL, ?_, by rw [hmemL]; exact hmemOff, hroL⟩
        rw [png_body_phase_chain]
        exact ExS.seq hInit (ExS.seq hguardsOk (ExS.seq hLrun (ExS.seq_ret hmissErr)))
      · rw [if_neg hmiss] at herr
        -- colour matrix errors (18-25)
        cases hbc : pngBaseChannels st.colorType st.bitDepth st.palEntries with
        | ok bc =>
          simp only [hbc, bind, Except.bind, pure, Except.pure] at herr
          split at herr
          · rename_i bad
            cases herr
            obtain ⟨off', sL, hLrun, hm, hmemL, hroL, hr⟩ := hloop.1 st hL
            have hc := png_color_matrix_ok_exs (st := st) hm.colorType hm.bitDepth
              hm.palEntries hr.bitDepth32 hr.colorType32 hr.palEntries32 hbc
            let sC := { sL with locals := sL.locals.upd 20 (.int ⟨32,false⟩ bc) }
            have hb := png_bounds_exs (s := sC) (w := st.width) (h := st.height)
              (by simpa [sC, Locals.upd] using hm.width)
              (by simpa [sC, Locals.upd] using hm.height) hr.width32 hr.height32
            rw [if_pos bad] at hb
            refine ⟨sC, ?_, by change sL.mem bd = _; rw [hmemL]; exact hmemOff, hroL⟩
            rw [png_body_phase_chain]
            exact ExS.seq hInit (ExS.seq hguardsOk (ExS.seq hLrun
              (ExS.seq (png_missing_skip_exs hm hmiss) (ExS.seq hc (ExS.seq_ret hb)))))
          · contradiction
        | error ebc =>
          have herrE : e = ebc := by
            have h := herr
            simp only [hbc, bind, Except.bind] at h
            simp only [Except.error.injEq] at h
            exact h.symm
          subst e
          obtain ⟨off', sL, hLrun, hmatchL, hmemL, hroL, hrangesL⟩ := hloop.1 st hL
          obtain ⟨sC, hCrun, hCmem, hCro⟩ :=
            png_color_matrix_err_exs (s := sL) (st := st)
              hmatchL.colorType hmatchL.bitDepth hmatchL.palEntries
              hrangesL.bitDepth32 hrangesL.colorType32 hrangesL.palEntries32
              ebc hbc
          have hmissSkip := png_missing_skip_exs (s := sL) hmatchL hmiss
          have hcolErr : ExS Gen.prog sL Gen.ni_png_header_phase_colour
              (.ret (some (.int ⟨32, true⟩ ebc))) sC := by
            unfold Gen.ni_png_header_phase_colour
            exact hCrun
          refine ⟨sC, ?_, by rw [hCmem, hmemL]; exact hmemOff,
            by rw [hCro]; exact hroL⟩
          rw [png_body_phase_chain]
          exact ExS.seq hInit (ExS.seq hguardsOk
            (ExS.seq hLrun (ExS.seq hmissSkip (ExS.seq_ret hcolErr))))

end NANO.C.Proofs
