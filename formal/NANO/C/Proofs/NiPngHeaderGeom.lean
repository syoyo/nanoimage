/-
  Geometry phase of `ni_png_header`: colour-matrix-derived pixel geometry,
  output/row/raw-size arithmetic, and the Adam7 raw-size loop.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiPngHeaderInv
import NANO.C.Proofs.NiPngHeaderTop
import NANO.C.Proofs.NiPngHeaderArith
import NANO.C.Proofs.NiPngHeaderLoop1

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 16000000

namespace NANO.C.Proofs
open NANO NANO.C

private theorem png_locals_upd_ne_eq (l : Locals) {i j : Nat} (w : Val) (h : j ≠ i) :
    (l.upd i w) j = l j := by
  simp [Locals.upd, h]

private theorem png_mem_upd_eq (s : State) (i : Nat) (v : Val) :
    ({ s with locals := s.locals.upd i v } : State).mem = s.mem := rfl
private theorem png_ro_upd_eq (s : State) (i : Nat) (v : Val) :
    ({ s with locals := s.locals.upd i v } : State).ro = s.ro := rfl

/-- `pngBaseChannels` succeeds only for valid bit depths and small base counts. -/
theorem pngBaseChannels_ok_bounds {ct bd pe bc : Nat}
    (h : pngBaseChannels ct bd pe = .ok bc) :
    1 ≤ bc ∧ bc ≤ 4 ∧ 1 ≤ bd ∧ bd ≤ 16 ∧ (ct = 3 → bd ≤ 8) := by
  unfold pngBaseChannels at h
  by_cases h0 : ct = 0
  · rw [if_pos h0] at h
    by_cases hv : bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8 ∨ bd = 16
    · rw [if_pos hv] at h
      have hbc : bc = 1 := by have h' := h; simp at h'; exact h'.symm
      subst bc
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · rcases hv with h | h | h | h | h <;> omega
      · rcases hv with h | h | h | h | h <;> omega
      · intro hc; omega
    · rw [if_neg hv] at h; simp at h
  · rw [if_neg h0] at h
    by_cases h2 : ct = 2
    · rw [if_pos h2] at h
      by_cases hv : bd = 8 ∨ bd = 16
      · rw [if_pos hv] at h
        have hbc : bc = 3 := by have h' := h; simp at h'; exact h'.symm
        subst bc
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · rcases hv with h | h <;> omega
        · rcases hv with h | h <;> omega
        · intro hc; omega
      · rw [if_neg hv] at h; simp at h
    · rw [if_neg h2] at h
      by_cases h3 : ct = 3
      · rw [if_pos h3] at h
        by_cases hv : bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8
        · rw [if_pos hv] at h
          by_cases hp0 : pe = 0
          · rw [if_pos hp0] at h; simp at h
          · rw [if_neg hp0] at h
            by_cases hgt : pe > 2 ^ bd
            · rw [if_pos hgt] at h; simp at h
            · rw [if_neg hgt] at h
              have hbc : bc = 1 := by have h' := h; simp at h'; exact h'.symm
              subst bc
              refine ⟨by omega, by omega, ?_, ?_, ?_⟩
              · rcases hv with h | h | h | h <;> omega
              · rcases hv with h | h | h | h <;> omega
              · intro hc; rcases hv with h | h | h | h <;> omega
        · rw [if_neg hv] at h; simp at h
      · rw [if_neg h3] at h
        by_cases h4 : ct = 4
        · rw [if_pos h4] at h
          by_cases hv : bd = 8 ∨ bd = 16
          · rw [if_pos hv] at h
            have hbc : bc = 2 := by have h' := h; simp at h'; exact h'.symm
            subst bc
            refine ⟨by omega, by omega, ?_, ?_, ?_⟩
            · rcases hv with h | h <;> omega
            · rcases hv with h | h <;> omega
            · intro hc; omega
          · rw [if_neg hv] at h; simp at h
        · rw [if_neg h4] at h
          by_cases h6 : ct = 6
          · rw [if_pos h6] at h
            by_cases hv : bd = 8 ∨ bd = 16
            · rw [if_pos hv] at h
              have hbc : bc = 4 := by have h' := h; simp at h'; exact h'.symm
              subst bc
              refine ⟨by omega, by omega, ?_, ?_, ?_⟩
              · rcases hv with h | h <;> omega
              · rcases hv with h | h <;> omega
              · intro hc; omega
            · rw [if_neg hv] at h; simp at h
          · rw [if_neg h6] at h; simp at h

/-- The suffix of `phase_geom` from `set 25` through the Adam7 branch. -/
private def pngGeomSuffix : Stmt := (.seq (.set 25 (.bin .mul (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10)) (.cast ⟨64, false⟩ (.var 23))) (.cast ⟨64, false⟩ (.var 24))) (.cast ⟨64, false⟩ (.var 11)))) (.seq (.set 26 (.bin .shr (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10)) (.cast ⟨64, false⟩ (.var 21))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) (.const (.int ⟨32, false⟩ 3)))) (.ite (.bin .eq (some ⟨32, false⟩) (.var 14) (.const (.int ⟨32, false⟩ 0))) (.set 27 (.bin .mul (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 26) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.cast ⟨64, false⟩ (.var 11)))) (.seq (.set 27 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (.seq (.set 30 (.const (.int ⟨32, false⟩ 0))) Gen.ni_png_header_loop1)))))

private theorem png_geom_suffix_exs {t : State} {width height bpp out_ch osb interlace : Nat}
    (h10 : t.locals 10 = some (.int ⟨32, false⟩ width))
    (h11 : t.locals 11 = some (.int ⟨32, false⟩ height))
    (h14 : t.locals 14 = some (.int ⟨32, false⟩ interlace))
    (h21 : t.locals 21 = some (.int ⟨32, false⟩ bpp))
    (h23 : t.locals 23 = some (.int ⟨32, false⟩ out_ch))
    (h24 : t.locals 24 = some (.int ⟨32, false⟩ osb))
    (hw32 : width < 4294967296) (hh32 : height < 4294967296)
    (hwidth8 : width + 8 < 4294967296) (hheight8 : height + 8 < 4294967296)
    (hbpp64 : bpp ≤ 64)
    (hout_le : out_ch ≤ 4) (hosb_le : osb ≤ 2) :
    ∃ s', ExS Gen.prog t pngGeomSuffix .normal s' ∧
      s'.locals 25 = some (.int ⟨64, false⟩
        (pngOutputSize width height out_ch osb % 18446744073709551616)) ∧
      s'.locals 26 = some (.int ⟨64, false⟩ (pngRowBytes width bpp)) ∧
      s'.locals 27 = some (.int ⟨64, false⟩
        (pngRawSize width height bpp interlace % 18446744073709551616)) ∧
      s'.locals 10 = some (.int ⟨32, false⟩ width) ∧
      s'.locals 11 = some (.int ⟨32, false⟩ height) ∧
      s'.locals 14 = some (.int ⟨32, false⟩ interlace) ∧
      s'.locals 21 = some (.int ⟨32, false⟩ bpp) ∧
      s'.locals 23 = some (.int ⟨32, false⟩ out_ch) ∧
      s'.locals 24 = some (.int ⟨32, false⟩ osb) ∧
      (∀ k, k < 30 → k ≠ 25 → k ≠ 26 → k ≠ 27 → s'.locals k = t.locals k) ∧
      s'.mem = t.mem ∧ s'.ro = t.ro := by
  have hout32 : out_ch < 4294967296 := by omega
  have hosb32 : osb < 4294967296 := by omega
  have hbpp32 : bpp < 4294967296 := by omega
  have hm1_bound : width * out_ch ≤ 4294967295 * 4 :=
    Nat.mul_le_mul (by omega) hout_le
  have hm1_lt : width * out_ch < 18446744073709551616 := by omega
  have hm2_bound : (width * out_ch) * osb ≤ (4294967295 * 4) * 2 :=
    Nat.mul_le_mul hm1_bound hosb_le
  have hm2_lt : (width * out_ch) * osb < 18446744073709551616 := by omega
  have hsum_bound : width * bpp + 7 ≤ 4294967295 * 64 + 7 := by
    have hm : width * bpp ≤ 4294967295 * 64 := Nat.mul_le_mul (by omega) hbpp64
    omega
  have hsum_lt : width * bpp + 7 < 18446744073709551616 := by omega
  have hrow_le : pngRowBytes width bpp ≤ 4294967295 * 64 + 7 := by
    unfold pngRowBytes
    exact le_trans (Nat.div_le_self _ _) hsum_bound
  have hrow1_lt : pngRowBytes width bpp + 1 < 18446744073709551616 := by omega
  -- set 25: output size
  have hcw : EvE Gen.prog t (.cast ⟨64, false⟩ (.var 10)) (.int ⟨64, false⟩ width) :=
    png_ev_cast_u32_u64 (EvE.var h10) hw32
  have hco : EvE Gen.prog t (.cast ⟨64, false⟩ (.var 23)) (.int ⟨64, false⟩ out_ch) :=
    png_ev_cast_u32_u64 (EvE.var h23) hout32
  have hm1 : EvE Gen.prog t
      (.bin .mul (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 10)) (.cast ⟨64, false⟩ (.var 23)))
      (.int ⟨64, false⟩ (width * out_ch)) :=
    png_ev_u64_mul_exact hcw hco hm1_lt
  have hcs : EvE Gen.prog t (.cast ⟨64, false⟩ (.var 24)) (.int ⟨64, false⟩ osb) :=
    png_ev_cast_u32_u64 (EvE.var h24) hosb32
  have hm2 : EvE Gen.prog t
      (.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩)
          (.cast ⟨64, false⟩ (.var 10)) (.cast ⟨64, false⟩ (.var 23)))
        (.cast ⟨64, false⟩ (.var 24)))
      (.int ⟨64, false⟩ ((width * out_ch) * osb)) :=
    png_ev_u64_mul_exact hm1 hcs hm2_lt
  have hch : EvE Gen.prog t (.cast ⟨64, false⟩ (.var 11)) (.int ⟨64, false⟩ height) :=
    png_ev_cast_u32_u64 (EvE.var h11) hh32
  have hm3 : EvE Gen.prog t
      (.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 10)) (.cast ⟨64, false⟩ (.var 23)))
          (.cast ⟨64, false⟩ (.var 24)))
        (.cast ⟨64, false⟩ (.var 11)))
      (.int ⟨64, false⟩
        (pngOutputSize width height out_ch osb % 18446744073709551616)) := by
    have hwrap := png_ev_u64_mul_wrap hm2 hch
    simpa [pngOutputSize] using hwrap
  let v25 : Val := .int ⟨64, false⟩
    (pngOutputSize width height out_ch osb % 18446744073709551616)
  let s25 : State := { t with locals := t.locals.upd 25 v25 }
  have hset25 : ExS Gen.prog t
      (.set 25 (.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 10)) (.cast ⟨64, false⟩ (.var 23)))
          (.cast ⟨64, false⟩ (.var 24)))
        (.cast ⟨64, false⟩ (.var 11)))) .normal s25 :=
    ExS.set (i := 25) hm3
  have h10_25 : s25.locals 10 = some (.int ⟨32, false⟩ width) := by
    have := png_locals_upd_ne_eq t.locals (i := 25) (j := 10) v25 (by decide)
    exact Eq.trans this h10
  have h11_25 : s25.locals 11 = some (.int ⟨32, false⟩ height) := by
    have := png_locals_upd_ne_eq t.locals (i := 25) (j := 11) v25 (by decide)
    exact Eq.trans this h11
  have h14_25 : s25.locals 14 = some (.int ⟨32, false⟩ interlace) := by
    have := png_locals_upd_ne_eq t.locals (i := 25) (j := 14) v25 (by decide)
    exact Eq.trans this h14
  have h21_25 : s25.locals 21 = some (.int ⟨32, false⟩ bpp) := by
    have := png_locals_upd_ne_eq t.locals (i := 25) (j := 21) v25 (by decide)
    exact Eq.trans this h21
  have h23_25 : s25.locals 23 = some (.int ⟨32, false⟩ out_ch) := by
    have := png_locals_upd_ne_eq t.locals (i := 25) (j := 23) v25 (by decide)
    exact Eq.trans this h23
  have h24_25 : s25.locals 24 = some (.int ⟨32, false⟩ osb) := by
    have := png_locals_upd_ne_eq t.locals (i := 25) (j := 24) v25 (by decide)
    exact Eq.trans this h24
  -- set 26: row bytes
  have hcw25 : EvE Gen.prog s25 (.cast ⟨64, false⟩ (.var 10)) (.int ⟨64, false⟩ width) :=
    png_ev_cast_u32_u64 (EvE.var h10_25) hw32
  have hcb25 : EvE Gen.prog s25 (.cast ⟨64, false⟩ (.var 21)) (.int ⟨64, false⟩ bpp) :=
    png_ev_cast_u32_u64 (EvE.var h21_25) hbpp32
  have hprod_lt : width * bpp < 18446744073709551616 := by
    have hm : width * bpp ≤ 4294967295 * 64 := Nat.mul_le_mul (by omega) hbpp64
    omega
  have hwmul : EvE Gen.prog s25
      (.bin .mul (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 10)) (.cast ⟨64, false⟩ (.var 21)))
      (.int ⟨64, false⟩ (width * bpp)) :=
    png_ev_u64_mul_exact hcw25 hcb25 hprod_lt
  have hc7 : EvE Gen.prog s25 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))
      (.int ⟨64, false⟩ 7) :=
    png_ev_cast_u32_u64 (EvE.const (v := .int ⟨32, false⟩ 7)) (by decide)
  have hadd7 : EvE Gen.prog s25
      (.bin .add (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩)
          (.cast ⟨64, false⟩ (.var 10)) (.cast ⟨64, false⟩ (.var 21)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))
      (.int ⟨64, false⟩ (width * bpp + 7)) :=
    png_ev_u64_add_exact hwmul hc7 hsum_lt
  have hshr26 : EvE Gen.prog s25
      (.bin .shr (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 10)) (.cast ⟨64, false⟩ (.var 21)))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))
        (.const (.int ⟨32, false⟩ 3)))
      (.int ⟨64, false⟩ (pngRowBytes width bpp)) := by
    have h := png_ev_u64_shr3 hadd7
    simpa [pngRowBytes] using h
  let v26 : Val := .int ⟨64, false⟩ (pngRowBytes width bpp)
  let s26 : State := { s25 with locals := s25.locals.upd 26 v26 }
  have hset26 : ExS Gen.prog s25
      (.set 26 (.bin .shr (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 10)) (.cast ⟨64, false⟩ (.var 21)))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))
        (.const (.int ⟨32, false⟩ 3)))) .normal s26 :=
    ExS.set (i := 26) hshr26
  have h25_26 : s26.locals 25 = some v25 := by
    have := png_locals_upd_ne_eq s25.locals (i := 26) (j := 25) v26 (by decide)
    exact Eq.trans this (by simp [s25])
  have h26_26 : s26.locals 26 = some v26 := by simp [s26]
  have h10_26 : s26.locals 10 = some (.int ⟨32, false⟩ width) := by
    have := png_locals_upd_ne_eq s25.locals (i := 26) (j := 10) v26 (by decide)
    exact Eq.trans this h10_25
  have h11_26 : s26.locals 11 = some (.int ⟨32, false⟩ height) := by
    have := png_locals_upd_ne_eq s25.locals (i := 26) (j := 11) v26 (by decide)
    exact Eq.trans this h11_25
  have h14_26 : s26.locals 14 = some (.int ⟨32, false⟩ interlace) := by
    have := png_locals_upd_ne_eq s25.locals (i := 26) (j := 14) v26 (by decide)
    exact Eq.trans this h14_25
  have h21_26 : s26.locals 21 = some (.int ⟨32, false⟩ bpp) := by
    have := png_locals_upd_ne_eq s25.locals (i := 26) (j := 21) v26 (by decide)
    exact Eq.trans this h21_25
  have h23_26 : s26.locals 23 = some (.int ⟨32, false⟩ out_ch) := by
    have := png_locals_upd_ne_eq s25.locals (i := 26) (j := 23) v26 (by decide)
    exact Eq.trans this h23_25
  have h24_26 : s26.locals 24 = some (.int ⟨32, false⟩ osb) := by
    have := png_locals_upd_ne_eq s25.locals (i := 26) (j := 24) v26 (by decide)
    exact Eq.trans this h24_25
  by_cases hz : interlace = 0
  · -- non-interlaced raw size
    have hcondT : EvE Gen.prog s26
        (.bin .eq (some ⟨32, false⟩) (.var 14) (.const (.int ⟨32, false⟩ 0)))
        (boolVal true) :=
      ev_u32_eq_true h14_26 hz
    have hc26 : EvE Gen.prog s26 (.var 26) (.int ⟨64, false⟩ (pngRowBytes width bpp)) :=
      EvE.var h26_26
    have hc1 : EvE Gen.prog s26 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
        (.int ⟨64, false⟩ 1) :=
      png_ev_cast_u32_u64 (EvE.const (v := .int ⟨32, false⟩ 1)) (by decide)
    have hadd1 : EvE Gen.prog s26
        (.bin .add (some ⟨64, false⟩)
          (.var 26) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
        (.int ⟨64, false⟩ (pngRowBytes width bpp + 1)) :=
      png_ev_u64_add_exact hc26 hc1 hrow1_lt
    have hch26 : EvE Gen.prog s26 (.cast ⟨64, false⟩ (.var 11)) (.int ⟨64, false⟩ height) :=
      png_ev_cast_u32_u64 (EvE.var h11_26) hh32
    have hmul27 : EvE Gen.prog s26
        (.bin .mul (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩)
            (.var 26) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
          (.cast ⟨64, false⟩ (.var 11)))
        (.int ⟨64, false⟩
          (pngRawSize width height bpp interlace % 18446744073709551616)) := by
      have hwrap := png_ev_u64_mul_wrap hadd1 hch26
      simpa [pngRawSize, hz] using hwrap
    let v27 : Val := .int ⟨64, false⟩
      (pngRawSize width height bpp interlace % 18446744073709551616)
    let s27d : State := { s26 with locals := s26.locals.upd 27 v27 }
    have hset27 : ExS Gen.prog s26
        (.set 27 (.bin .mul (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩)
            (.var 26) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
          (.cast ⟨64, false⟩ (.var 11)))) .normal s27d :=
      ExS.set (i := 27) hmul27
    have hite : ExS Gen.prog s26
        (.ite (.bin .eq (some ⟨32, false⟩) (.var 14) (.const (.int ⟨32, false⟩ 0)))
          (.set 27 (.bin .mul (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩)
              (.var 26) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
            (.cast ⟨64, false⟩ (.var 11))))
          (.seq (.set 27 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
            (.seq (.set 30 (.const (.int ⟨32, false⟩ 0))) Gen.ni_png_header_loop1)))
        .normal s27d :=
      ExS.ite hcondT (truthy_boolVal true) hset27
    have hsuf : ExS Gen.prog t pngGeomSuffix .normal s27d := by
      unfold pngGeomSuffix
      exact ExS.seq hset25 (ExS.seq hset26 hite)
    have h25f : s27d.locals 25 = some (.int ⟨64, false⟩
        (pngOutputSize width height out_ch osb % 18446744073709551616)) := by
      have := png_locals_upd_ne_eq s26.locals (i := 27) (j := 25) v27 (by decide)
      exact Eq.trans this h25_26
    have h26f : s27d.locals 26 = some (.int ⟨64, false⟩ (pngRowBytes width bpp)) := by
      have := png_locals_upd_ne_eq s26.locals (i := 27) (j := 26) v27 (by decide)
      exact Eq.trans this h26_26
    have h27f : s27d.locals 27 = some (.int ⟨64, false⟩
        (pngRawSize width height bpp interlace % 18446744073709551616)) := by
      change s27d.locals 27 = some v27
      simp [s27d]
    have h10f : s27d.locals 10 = some (.int ⟨32, false⟩ width) := by
      have := png_locals_upd_ne_eq s26.locals (i := 27) (j := 10) v27 (by decide)
      exact Eq.trans this h10_26
    have h11f : s27d.locals 11 = some (.int ⟨32, false⟩ height) := by
      have := png_locals_upd_ne_eq s26.locals (i := 27) (j := 11) v27 (by decide)
      exact Eq.trans this h11_26
    have h14f : s27d.locals 14 = some (.int ⟨32, false⟩ interlace) := by
      have := png_locals_upd_ne_eq s26.locals (i := 27) (j := 14) v27 (by decide)
      exact Eq.trans this h14_26
    have h21f : s27d.locals 21 = some (.int ⟨32, false⟩ bpp) := by
      have := png_locals_upd_ne_eq s26.locals (i := 27) (j := 21) v27 (by decide)
      exact Eq.trans this h21_26
    have h23f : s27d.locals 23 = some (.int ⟨32, false⟩ out_ch) := by
      have := png_locals_upd_ne_eq s26.locals (i := 27) (j := 23) v27 (by decide)
      exact Eq.trans this h23_26
    have h24f : s27d.locals 24 = some (.int ⟨32, false⟩ osb) := by
      have := png_locals_upd_ne_eq s26.locals (i := 27) (j := 24) v27 (by decide)
      exact Eq.trans this h24_26
    have hp27 : ∀ k, k < 30 → k ≠ 25 → k ≠ 26 → k ≠ 27 → s27d.locals k = t.locals k := by
      intro k hk h25 h26 h27
      have hk27 : k ≠ 27 := h27
      have hk26 : k ≠ 26 := h26
      have hk25 : k ≠ 25 := h25
      rw [show s27d.locals k = s26.locals k from png_locals_upd_ne_eq s26.locals (i := 27) (j := k) v27 hk27]
      rw [show s26.locals k = s25.locals k from png_locals_upd_ne_eq s25.locals (i := 26) (j := k) v26 hk26]
      exact Eq.trans (png_locals_upd_ne_eq t.locals (i := 25) (j := k) v25 hk25)
        (by cases h : t.locals k <;> simp [h])
    refine ⟨s27d, hsuf, h25f, h26f, h27f, h10f, h11f, h14f, h21f, h23f, h24f, hp27, rfl, rfl⟩
  · -- interlaced raw size: set 27=0, set 30=0, run the Adam7 loop
    have hcondF : EvE Gen.prog s26
        (.bin .eq (some ⟨32, false⟩) (.var 14) (.const (.int ⟨32, false⟩ 0)))
        (boolVal false) :=
      ev_u32_eq_false h14_26 hz
    have hczero : EvE Gen.prog s26
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))) (.int ⟨64, false⟩ 0) :=
      png_ev_cast_u32_u64 (EvE.const (v := .int ⟨32, false⟩ 0)) (by decide)
    let v27z : Val := .int ⟨64, false⟩ 0
    let s27z : State := { s26 with locals := s26.locals.upd 27 v27z }
    have hset27z : ExS Gen.prog s26
        (.set 27 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s27z :=
      ExS.set (i := 27) hczero
    let v30 : Val := .int ⟨32, false⟩ 0
    let s30 : State := { s27z with locals := s27z.locals.upd 30 v30 }
    have hset30 : ExS Gen.prog s27z
        (.set 30 (.const (.int ⟨32, false⟩ 0))) .normal s30 :=
      ExS.set (i := 30) (EvE.const (v := .int ⟨32, false⟩ 0))
    have h30_s30 : s30.locals 30 = some (.int ⟨32, false⟩ 0) := by
      change s30.locals 30 = some v30
      simp [s30]
    have h27_s27z : s27z.locals 27 = some (.int ⟨64, false⟩ 0) := by
      change s27z.locals 27 = some v27z
      simp [s27z]
    have h27_s30 : s30.locals 27 = some (.int ⟨64, false⟩ 0) := by
      have := png_locals_upd_ne_eq s27z.locals (i := 30) (j := 27) v30 (by decide)
      exact Eq.trans this h27_s27z
    have h10_s30 : s30.locals 10 = some (.int ⟨32, false⟩ width) := by
      have h := png_locals_upd_ne_eq s27z.locals (i := 30) (j := 10) v30 (by decide)
      have h' := png_locals_upd_ne_eq s26.locals (i := 27) (j := 10) v27z (by decide)
      exact Eq.trans h (Eq.trans h' h10_26)
    have h11_s30 : s30.locals 11 = some (.int ⟨32, false⟩ height) := by
      have h := png_locals_upd_ne_eq s27z.locals (i := 30) (j := 11) v30 (by decide)
      have h' := png_locals_upd_ne_eq s26.locals (i := 27) (j := 11) v27z (by decide)
      exact Eq.trans h (Eq.trans h' h11_26)
    have h21_s30 : s30.locals 21 = some (.int ⟨32, false⟩ bpp) := by
      have h := png_locals_upd_ne_eq s27z.locals (i := 30) (j := 21) v30 (by decide)
      have h' := png_locals_upd_ne_eq s26.locals (i := 27) (j := 21) v27z (by decide)
      exact Eq.trans h (Eq.trans h' h21_26)
    obtain ⟨sL, hloop, h30L, h10L, h11L, h21L, hpresL, h27L, hmemL, hroL⟩ :=
      png_header_loop1_exs (s := s30) (width := width) (height := height) (bpp := bpp)
        (acc := 0) (interlace := interlace) (by omega)
        h30_s30 h10_s30 h11_s30 h21_s30 h27_s30 hw32 hh32 hwidth8 hheight8 hbpp64 (by decide)
    have h27val : sL.locals 27 = some (.int ⟨64, false⟩
        (pngRawSize width height bpp interlace % 18446744073709551616)) := by
      rw [h27L]
      congr 2
      rw [Nat.zero_add]
    have hite : ExS Gen.prog s26
        (.ite (.bin .eq (some ⟨32, false⟩) (.var 14) (.const (.int ⟨32, false⟩ 0)))
          (.set 27 (.bin .mul (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩)
              (.var 26) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
            (.cast ⟨64, false⟩ (.var 11))))
          (.seq (.set 27 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
            (.seq (.set 30 (.const (.int ⟨32, false⟩ 0))) Gen.ni_png_header_loop1)))
        .normal sL :=
      ExS.ite hcondF (truthy_boolVal false) (ExS.seq hset27z (ExS.seq hset30 hloop))
    have hsuf : ExS Gen.prog t pngGeomSuffix .normal sL := by
      unfold pngGeomSuffix
      exact ExS.seq hset25 (ExS.seq hset26 hite)
    have h25f : sL.locals 25 = some (.int ⟨64, false⟩
        (pngOutputSize width height out_ch osb % 18446744073709551616)) := by
      have h := hpresL 25 (by decide) (by decide)
      have h' := png_locals_upd_ne_eq s27z.locals (i := 30) (j := 25) v30 (by decide)
      have h'' := png_locals_upd_ne_eq s26.locals (i := 27) (j := 25) v27z (by decide)
      exact Eq.trans h (Eq.trans h' (Eq.trans h'' h25_26))
    have h26f : sL.locals 26 = some (.int ⟨64, false⟩ (pngRowBytes width bpp)) := by
      have h := hpresL 26 (by decide) (by decide)
      have h' := png_locals_upd_ne_eq s27z.locals (i := 30) (j := 26) v30 (by decide)
      have h'' := png_locals_upd_ne_eq s26.locals (i := 27) (j := 26) v27z (by decide)
      exact Eq.trans h (Eq.trans h' (Eq.trans h'' h26_26))
    have h10f : sL.locals 10 = some (.int ⟨32, false⟩ width) :=
      Eq.trans (hpresL 10 (by decide) (by decide)) h10_s30
    have h11f : sL.locals 11 = some (.int ⟨32, false⟩ height) :=
      Eq.trans (hpresL 11 (by decide) (by decide)) h11_s30
    have h14f : sL.locals 14 = some (.int ⟨32, false⟩ interlace) := by
      have h := hpresL 14 (by decide) (by decide)
      have h' := png_locals_upd_ne_eq s27z.locals (i := 30) (j := 14) v30 (by decide)
      have h'' := png_locals_upd_ne_eq s26.locals (i := 27) (j := 14) v27z (by decide)
      exact Eq.trans h (Eq.trans h' (Eq.trans h'' h14_26))
    have h21f : sL.locals 21 = some (.int ⟨32, false⟩ bpp) := h21L
    have h23f : sL.locals 23 = some (.int ⟨32, false⟩ out_ch) := by
      have h := hpresL 23 (by decide) (by decide)
      have h' := png_locals_upd_ne_eq s27z.locals (i := 30) (j := 23) v30 (by decide)
      have h'' := png_locals_upd_ne_eq s26.locals (i := 27) (j := 23) v27z (by decide)
      exact Eq.trans h (Eq.trans h' (Eq.trans h'' h23_26))
    have h24f : sL.locals 24 = some (.int ⟨32, false⟩ osb) := by
      have h := hpresL 24 (by decide) (by decide)
      have h' := png_locals_upd_ne_eq s27z.locals (i := 30) (j := 24) v30 (by decide)
      have h'' := png_locals_upd_ne_eq s26.locals (i := 27) (j := 24) v27z (by decide)
      exact Eq.trans h (Eq.trans h' (Eq.trans h'' h24_26))
    have hp27 : ∀ k, k < 30 → k ≠ 25 → k ≠ 26 → k ≠ 27 → sL.locals k = t.locals k := by
      intro k hk h25 h26 h27
      have h1 := hpresL k hk h27
      have h1' := png_locals_upd_ne_eq s27z.locals (i := 30) (j := k) v30 (by omega)
      have h1'' := png_locals_upd_ne_eq s26.locals (i := 27) (j := k) v27z (by omega)
      have h2 := png_locals_upd_ne_eq s25.locals (i := 26) (j := k) v26 (by omega)
      have h3 := png_locals_upd_ne_eq t.locals (i := 25) (j := k) v25 (by omega)
      exact Eq.trans h1 (Eq.trans h1' (Eq.trans h1'' (Eq.trans h2 (Eq.trans h3 rfl))))
    have hmemf : sL.mem = t.mem := by
      have h1 : sL.mem = s30.mem := hmemL
      have h2 : s30.mem = s27z.mem := rfl
      have h3 : s27z.mem = s26.mem := rfl
      have h4 : s26.mem = s25.mem := rfl
      have h5 : s25.mem = t.mem := rfl
      exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 (Eq.trans h4 h5)))
    have hrof : sL.ro = t.ro := by
      have h1 : sL.ro = s30.ro := hroL
      exact Eq.trans h1 rfl
    exact ⟨sL, hsuf, h25f, h26f, h27val, h10f, h11f, h14f, h21f, h23f, h24f, hp27, hmemf, hrof⟩

private theorem pngOutChannels_le4 {ct bc ha : Nat} (hbc : bc ≤ 4) : pngOutChannels ct bc ha ≤ 4 := by
  unfold pngOutChannels
  split
  · split <;> omega
  · omega

theorem png_geom_phase_exs {s : State} {st : PngSt} {off bc : Nat}
    (hm : PngLocalsMatch off st s) (hr : PngRanges st)
    (h20 : s.locals 20 = some (.int ⟨32, false⟩ bc))
    (hok : pngBaseChannels st.colorType st.bitDepth st.palEntries = .ok bc)
    (hw8 : st.width + 8 < 4294967296) (hh8 : st.height + 8 < 4294967296) :
    ∃ s', ExS Gen.prog s Gen.ni_png_header_phase_geom .normal s' ∧
      s'.locals 21 = some (.int ⟨32, false⟩ (pngBitsPerPixel bc st.bitDepth)) ∧
      s'.locals 22 = some (.int ⟨32, false⟩
        (pngBytesPerFilter (pngBitsPerPixel bc st.bitDepth))) ∧
      s'.locals 23 = some (.int ⟨32, false⟩
        (pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0))) ∧
      s'.locals 24 = some (.int ⟨32, false⟩ (pngOutSampleBytes st.bitDepth)) ∧
      s'.locals 25 = some (.int ⟨64, false⟩
        (pngOutputSize st.width st.height
          (pngOutChannels st.colorType bc (if st.trnsCount > 0 then 1 else 0))
          (pngOutSampleBytes st.bitDepth) % 18446744073709551616)) ∧
      s'.locals 26 = some (.int ⟨64, false⟩
        (pngRowBytes st.width (pngBitsPerPixel bc st.bitDepth))) ∧
      s'.locals 27 = some (.int ⟨64, false⟩
        (pngRawSize st.width st.height (pngBitsPerPixel bc st.bitDepth) st.interlace % 18446744073709551616)) ∧
      (∀ k, k < 21 → s'.locals k = s.locals k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  let bpp := pngBitsPerPixel bc st.bitDepth
  let bpf := pngBytesPerFilter bpp
  let hasAlpha := if st.trnsCount > 0 then 1 else 0
  let out_ch := pngOutChannels st.colorType bc hasAlpha
  let osb := pngOutSampleBytes st.bitDepth
  obtain ⟨hbc1, hbc4, hbd1, hbd16, hct3bd8⟩ := pngBaseChannels_ok_bounds hok
  have hbpp_pos : 0 < bpp := by
    unfold bpp pngBitsPerPixel
    exact Nat.mul_pos hbc1 hbd1
  have hbpp64 : bpp ≤ 64 := by
    unfold bpp pngBitsPerPixel
    have h := Nat.mul_le_mul hbc4 hbd16
    omega
  have hout_le : out_ch ≤ 4 := pngOutChannels_le4 hbc4
  have hosb_le : osb ≤ 2 := by
    unfold osb pngOutSampleBytes
    split <;> omega
  -- set 21: bpp = bc * bitDepth
  have h21ev : EvE Gen.prog s
      (.bin .mul (some ⟨32, false⟩) (.var 20) (.var 12))
      (.int ⟨32, false⟩ bpp) := by
    have h := png_ev_u32_mul_exact (EvE.var h20) (EvE.var hm.bitDepth) (by
      have hb := Nat.mul_le_mul hbc4 hbd16
      omega)
    simpa [bpp, pngBitsPerPixel] using h
  let v21 : Val := .int ⟨32, false⟩ bpp
  let s21 : State := { s with locals := s.locals.upd 21 v21 }
  have hset21 : ExS Gen.prog s
      (.set 21 (.bin .mul (some ⟨32, false⟩) (.var 20) (.var 12))) .normal s21 :=
    ExS.set (i := 21) h21ev
  -- set 22: bytes per filter (bpf)
  have h21_21 : s21.locals 21 = some (.int ⟨32, false⟩ bpp) := by
    change s21.locals 21 = some v21
    simp [s21]
  have hadd7ev : EvE Gen.prog s21
      (.bin .add (some ⟨32, false⟩)
        (.var 21) (.const (.int ⟨32, false⟩ 7)))
      (.int ⟨32, false⟩ (bpp + 7)) :=
    png_ev_u32_add_exact (EvE.var h21_21)
      (EvE.const (v := .int ⟨32, false⟩ 7)) (by omega)
  have hshr22ev : EvE Gen.prog s21
      (.bin .shr (some ⟨32, false⟩)
        (.bin .add (some ⟨32, false⟩)
          (.var 21) (.const (.int ⟨32, false⟩ 7)))
        (.const (.int ⟨32, false⟩ 3)))
      (.int ⟨32, false⟩ ((bpp + 7) / 8)) :=
    png_ev_u32_shr3 hadd7ev
  let v22 : Val := .int ⟨32, false⟩ ((bpp + 7) / 8)
  let s22 : State := { s21 with locals := s21.locals.upd 22 v22 }
  have hset22 : ExS Gen.prog s21
      (.set 22 (.bin .shr (some ⟨32, false⟩)
        (.bin .add (some ⟨32, false⟩)
          (.var 21) (.const (.int ⟨32, false⟩ 7)))
        (.const (.int ⟨32, false⟩ 3)))) .normal s22 :=
    ExS.set (i := 22) hshr22ev
  have h22_22 : s22.locals 22 = some (.int ⟨32, false⟩ ((bpp + 7) / 8)) := by
    change s22.locals 22 = some v22
    simp [s22]
  have hb0pos : 0 < (bpp + 7) / 8 := by
    apply Nat.div_pos
    · omega
    · decide
  have hb0ne : (bpp + 7) / 8 ≠ 0 := by omega
  have hbpf_eq : pngBytesPerFilter bpp = (bpp + 7) / 8 := by
    unfold pngBytesPerFilter
    dsimp
    rw [if_neg hb0ne]
  have hcond22 : EvE Gen.prog s22
      (.bin .eq (some ⟨32, false⟩) (.var 22) (.const (.int ⟨32, false⟩ 0)))
      (boolVal false) :=
    ev_u32_eq_false h22_22 hb0ne
  have hite22 : ExS Gen.prog s22
      (.ite (.bin .eq (some ⟨32, false⟩) (.var 22) (.const (.int ⟨32, false⟩ 0)))
        (.set 22 (.const (.int ⟨32, false⟩ 1))) .skip) .normal s22 :=
    ExS.ite hcond22 (truthy_boolVal false) ExS.skip
  -- facts about s22
  have h10_22 : s22.locals 10 = some (.int ⟨32, false⟩ st.width) := by
    simp [s22, s21, Locals.upd, hm.width]
  have h11_22 : s22.locals 11 = some (.int ⟨32, false⟩ st.height) := by
    simp [s22, s21, Locals.upd, hm.height]
  have h12_22 : s22.locals 12 = some (.int ⟨32, false⟩ st.bitDepth) := by
    simp [s22, s21, Locals.upd, hm.bitDepth]
  have h13_22 : s22.locals 13 = some (.int ⟨32, false⟩ st.colorType) := by
    simp [s22, s21, Locals.upd, hm.colorType]
  have h14_22 : s22.locals 14 = some (.int ⟨32, false⟩ st.interlace) := by
    simp [s22, s21, Locals.upd, hm.interlace]
  have h18_22 : s22.locals 18 = some (.int ⟨32, false⟩ st.trnsCount) := by
    simp [s22, s21, Locals.upd, hm.trnsCount]
  have h20_22 : s22.locals 20 = some (.int ⟨32, false⟩ bc) := by
    simp [s22, s21, Locals.upd, h20]
  have h21_22 : s22.locals 21 = some (.int ⟨32, false⟩ bpp) := by
    simp [s22, s21, Locals.upd, v21]
  have hmem22 : s22.mem = s.mem := rfl
  have hro22 : s22.ro = s.ro := rfl
  have hpres22 : ∀ k, k < 21 → s22.locals k = s.locals k := by
    intro k hk
    simp [s22, s21, Locals.upd, show k ≠ 21 by omega, show k ≠ 22 by omega]
  -- ite colorType == 3, followed by set 23/24
  have h23res : ∃ s24 : State,
      ExS Gen.prog s22
        (.ite (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3)))
          (.seq (.set 23 (.cond (.bin .gt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 0)))
              (.const (.int ⟨32, false⟩ 4)) (.const (.int ⟨32, false⟩ 3))))
            (.set 24 (.const (.int ⟨32, false⟩ 1))))
          (.seq (.set 23 (.var 20))
            (.set 24 (.cond (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))
              (.const (.int ⟨32, false⟩ 2)) (.const (.int ⟨32, false⟩ 1))))))
        .normal s24 ∧
      s24.locals 10 = some (.int ⟨32, false⟩ st.width) ∧
      s24.locals 11 = some (.int ⟨32, false⟩ st.height) ∧
      s24.locals 14 = some (.int ⟨32, false⟩ st.interlace) ∧
      s24.locals 21 = some (.int ⟨32, false⟩ bpp) ∧
      s24.locals 22 = some (.int ⟨32, false⟩ ((bpp + 7) / 8)) ∧
      s24.locals 23 = some (.int ⟨32, false⟩ out_ch) ∧
      s24.locals 24 = some (.int ⟨32, false⟩ osb) ∧
      (∀ k, k < 21 → s24.locals k = s.locals k) ∧
      s24.mem = s.mem ∧ s24.ro = s.ro := by
    by_cases hct3 : st.colorType = 3
    · have hcond3T : EvE Gen.prog s22
          (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3)))
          (boolVal true) :=
        ev_u32_eq_true h13_22 hct3
      have htrcond : EvE Gen.prog s22
          (.cond (.bin .gt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 0)))
            (.const (.int ⟨32, false⟩ 4)) (.const (.int ⟨32, false⟩ 3)))
          (.int ⟨32, false⟩ (if st.trnsCount > 0 then 4 else 3)) := by
        by_cases htr : st.trnsCount > 0
        · have hgt := ev_u32_gt_true h18_22 htr
          have hc : EvE Gen.prog s22
              (.cond (.bin .gt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 0)))
                (.const (.int ⟨32, false⟩ 4)) (.const (.int ⟨32, false⟩ 3)))
              (.int ⟨32, false⟩ 4) :=
            EvE.cond (v := .int ⟨32, false⟩ 4) hgt (truthy_boolVal true)
              (EvE.const (v := .int ⟨32, false⟩ 4))
          simpa [htr] using hc
        · have hgt := ev_u32_gt_false h18_22 htr
          have hc : EvE Gen.prog s22
              (.cond (.bin .gt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 0)))
                (.const (.int ⟨32, false⟩ 4)) (.const (.int ⟨32, false⟩ 3)))
              (.int ⟨32, false⟩ 3) :=
            EvE.cond (v := .int ⟨32, false⟩ 3) hgt (truthy_boolVal false)
              (EvE.const (v := .int ⟨32, false⟩ 3))
          simpa [htr] using hc
      have hout_eq : (if st.trnsCount > 0 then 4 else 3) = out_ch := by
        unfold out_ch hasAlpha pngOutChannels
        rw [if_pos hct3]
        by_cases htr : st.trnsCount > 0 <;> simp [htr]
      have h23ev : EvE Gen.prog s22
          (.cond (.bin .gt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 0)))
            (.const (.int ⟨32, false⟩ 4)) (.const (.int ⟨32, false⟩ 3)))
          (.int ⟨32, false⟩ out_ch) := by
        simpa [hout_eq] using htrcond
      let v23 : Val := .int ⟨32, false⟩ out_ch
      let s23 : State := { s22 with locals := s22.locals.upd 23 v23 }
      have hset23 : ExS Gen.prog s22
          (.set 23 (.cond (.bin .gt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 0)))
            (.const (.int ⟨32, false⟩ 4)) (.const (.int ⟨32, false⟩ 3)))) .normal s23 :=
        ExS.set (i := 23) h23ev
      have hosb_eq : (1 : Nat) = osb := by
        unfold osb pngOutSampleBytes
        have hne16 : st.bitDepth ≠ 16 := by omega
        simp [hne16]
      have h24ev : EvE Gen.prog s23
          (.const (.int ⟨32, false⟩ 1)) (.int ⟨32, false⟩ osb) := by
        have hc : EvE Gen.prog s23
            (.const (.int ⟨32, false⟩ 1)) (.int ⟨32, false⟩ 1) :=
          EvE.const (v := .int ⟨32, false⟩ 1)
        simpa [hosb_eq] using hc
      let v24 : Val := .int ⟨32, false⟩ osb
      let s24 : State := { s23 with locals := s23.locals.upd 24 v24 }
      have hset24 : ExS Gen.prog s23
          (.set 24 (.const (.int ⟨32, false⟩ 1))) .normal s24 :=
        ExS.set (i := 24) h24ev
      have hite : ExS Gen.prog s22
          (.ite (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3)))
            (.seq (.set 23 (.cond (.bin .gt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 0)))
                (.const (.int ⟨32, false⟩ 4)) (.const (.int ⟨32, false⟩ 3))))
              (.set 24 (.const (.int ⟨32, false⟩ 1))))
            (.seq (.set 23 (.var 20))
              (.set 24 (.cond (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))
                (.const (.int ⟨32, false⟩ 2)) (.const (.int ⟨32, false⟩ 1))))))
          .normal s24 :=
        ExS.ite hcond3T (truthy_boolVal true) (ExS.seq hset23 hset24)
      refine ⟨s24, hite, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · simp [s24, s23, s22, s21, Locals.upd, hm.width]
      · simp [s24, s23, s22, s21, Locals.upd, hm.height]
      · simp [s24, s23, s22, s21, Locals.upd, hm.interlace]
      · simp [s24, s23, s22, s21, Locals.upd, v21]
      · simp [s24, s23, s22, Locals.upd, v22]
      · change s24.locals 23 = some v23
        simp [s24, s23]
      · change s24.locals 24 = some v24
        simp [s24, s23]
      · intro k hk
        simp [s24, s23, s22, s21, Locals.upd,
          show k ≠ 21 by omega, show k ≠ 22 by omega,
          show k ≠ 23 by omega, show k ≠ 24 by omega]
    · have hcond3F : EvE Gen.prog s22
          (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3)))
          (boolVal false) :=
        ev_u32_eq_false h13_22 hct3
      have hout_eq : bc = out_ch := by
        unfold out_ch hasAlpha pngOutChannels
        simp [hct3]
      have h23ev : EvE Gen.prog s22 (.var 20) (.int ⟨32, false⟩ out_ch) := by
        have hc : EvE Gen.prog s22 (.var 20) (.int ⟨32, false⟩ bc) := EvE.var h20_22
        simpa [hout_eq] using hc
      let v23 : Val := .int ⟨32, false⟩ out_ch
      let s23 : State := { s22 with locals := s22.locals.upd 23 v23 }
      have hset23 : ExS Gen.prog s22 (.set 23 (.var 20)) .normal s23 :=
        ExS.set (i := 23) h23ev
      have h12_23 : s23.locals 12 = some (.int ⟨32, false⟩ st.bitDepth) := by
        simp [s23, s22, s21, Locals.upd, hm.bitDepth]
      have hbitcond : EvE Gen.prog s23
          (.cond (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))
            (.const (.int ⟨32, false⟩ 2)) (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨32, false⟩ (if st.bitDepth = 16 then 2 else 1)) := by
        by_cases hb16 : st.bitDepth = 16
        · have heq := ev_u32_eq_true h12_23 hb16
          have hc : EvE Gen.prog s23
              (.cond (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))
                (.const (.int ⟨32, false⟩ 2)) (.const (.int ⟨32, false⟩ 1)))
              (.int ⟨32, false⟩ 2) :=
            EvE.cond (v := .int ⟨32, false⟩ 2) heq (truthy_boolVal true)
              (EvE.const (v := .int ⟨32, false⟩ 2))
          simpa [hb16] using hc
        · have heq := ev_u32_eq_false h12_23 hb16
          have hc : EvE Gen.prog s23
              (.cond (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))
                (.const (.int ⟨32, false⟩ 2)) (.const (.int ⟨32, false⟩ 1)))
              (.int ⟨32, false⟩ 1) :=
            EvE.cond (v := .int ⟨32, false⟩ 1) heq (truthy_boolVal false)
              (EvE.const (v := .int ⟨32, false⟩ 1))
          simpa [hb16] using hc
      have h24ev : EvE Gen.prog s23
          (.cond (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))
            (.const (.int ⟨32, false⟩ 2)) (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨32, false⟩ osb) := by
        simpa [osb, pngOutSampleBytes] using hbitcond
      let v24 : Val := .int ⟨32, false⟩ osb
      let s24 : State := { s23 with locals := s23.locals.upd 24 v24 }
      have hset24 : ExS Gen.prog s23
          (.set 24 (.cond (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))
            (.const (.int ⟨32, false⟩ 2)) (.const (.int ⟨32, false⟩ 1)))) .normal s24 :=
        ExS.set (i := 24) h24ev
      have hite : ExS Gen.prog s22
          (.ite (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3)))
            (.seq (.set 23 (.cond (.bin .gt (some ⟨32, false⟩) (.var 18) (.const (.int ⟨32, false⟩ 0)))
                (.const (.int ⟨32, false⟩ 4)) (.const (.int ⟨32, false⟩ 3))))
              (.set 24 (.const (.int ⟨32, false⟩ 1))))
            (.seq (.set 23 (.var 20))
              (.set 24 (.cond (.bin .eq (some ⟨32, false⟩) (.var 12) (.const (.int ⟨32, false⟩ 16)))
                (.const (.int ⟨32, false⟩ 2)) (.const (.int ⟨32, false⟩ 1))))))
          .normal s24 :=
        ExS.ite hcond3F (truthy_boolVal false) (ExS.seq hset23 hset24)
      refine ⟨s24, hite, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · simp [s24, s23, s22, s21, Locals.upd, hm.width]
      · simp [s24, s23, s22, s21, Locals.upd, hm.height]
      · simp [s24, s23, s22, s21, Locals.upd, hm.interlace]
      · simp [s24, s23, s22, s21, Locals.upd, v21]
      · simp [s24, s23, s22, Locals.upd, v22]
      · change s24.locals 23 = some v23
        simp [s24, s23]
      · change s24.locals 24 = some v24
        simp [s24, s23]
      · intro k hk
        simp [s24, s23, s22, s21, Locals.upd,
          show k ≠ 21 by omega, show k ≠ 22 by omega,
          show k ≠ 23 by omega, show k ≠ 24 by omega]
  obtain ⟨s24, hite23, h10_24, h11_24, h14_24, h21_24, h22_24,
    h23_24, h24_24, hpres24, hmem24, hro24⟩ := h23res
  obtain ⟨sFin, hsuf, h25f, h26f, h27f, h10f, h11f, h14f, h21f, h23f, h24f, hpresS, hmemS, hroS⟩ :=
    png_geom_suffix_exs (t := s24) (width := st.width) (height := st.height) (bpp := bpp)
      (out_ch := out_ch) (osb := osb) (interlace := st.interlace)
      h10_24 h11_24 h14_24 h21_24 h23_24 h24_24
      hr.width32 hr.height32 hw8 hh8 hbpp64 hout_le hosb_le
  have hsall : ExS Gen.prog s Gen.ni_png_header_phase_geom .normal sFin := by
    unfold Gen.ni_png_header_phase_geom
    exact ExS.seq hset21 (ExS.seq hset22 (ExS.seq hite22 (ExS.seq hite23 hsuf)))
  have h22fin : sFin.locals 22 = some (.int ⟨32, false⟩ bpf) := by
    have hp := hpresS 22 (by decide) (by decide) (by decide) (by decide)
    have hEq : s24.locals 22 = some (.int ⟨32, false⟩ ((bpp + 7) / 8)) := h22_24
    rw [hp, hEq]
    congr 2
    dsimp [bpf]
    exact hbpf_eq.symm
  have h10fin : sFin.locals 10 = some (.int ⟨32, false⟩ st.width) := h10f
  have h11fin : sFin.locals 11 = some (.int ⟨32, false⟩ st.height) := h11f
  have h14fin : sFin.locals 14 = some (.int ⟨32, false⟩ st.interlace) := h14f
  have h21fin : sFin.locals 21 = some (.int ⟨32, false⟩ bpp) := h21f
  have h23fin : sFin.locals 23 = some (.int ⟨32, false⟩ out_ch) := h23f
  have h24fin : sFin.locals 24 = some (.int ⟨32, false⟩ osb) := h24f
  have hpresfin : ∀ k, k < 21 → sFin.locals k = s.locals k := by
    intro k hk
    have h1 := hpresS k (by omega) (by omega) (by omega) (by omega)
    exact Eq.trans h1 (hpres24 k hk)
  have hmemfin : sFin.mem = s.mem := Eq.trans hmemS hmem24
  have hrofin : sFin.ro = s.ro := Eq.trans hroS hro24
  refine ⟨sFin, hsall, ?_, ?_, ?_, ?_, h25f, h26f, h27f, hpresfin, hmemfin, hrofin⟩
  · simpa [bpp] using h21fin
  · simpa [bpf] using h22fin
  · simpa [out_ch, hasAlpha] using h23fin
  · simpa [osb] using h24fin

end NANO.C.Proofs
