/-
  Split out of `NiPngHeaderStep.lean` to keep per-module elaboration memory
  within budget.  Do not change proof content here without re-checking the split.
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
import NANO.C.Proofs.NiPngHeaderDispatch

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C


set_option maxRecDepth 1048576 in
/-- Fuel induction for the PNG chunk loop. -/
theorem ni_png_header_loop_exs :
    ∀ (n : Nat) (bd size off : Nat) (d : List UInt8) (st : PngSt) (s : State),
      s.mem bd = some d → d.length < 18446744073709551616 → size ≤ d.length →
      size + 4294967308 < 18446744073709551616 →
      off ≤ size →
      s.locals 0 = some (.ptr bd 0) →
      s.locals 1 = some (.int ⟨64, false⟩ size) →
      PngLocalsMatch off st s → PngRanges st → st.idatSize ≤ off → s.ro = false →
      (∀ st', pngHeaderLoop n d size off st = .ok st' →
        ∃ off' s', ExS Gen.prog s Gen.ni_png_header_loop0 .normal s' ∧
          PngLocalsMatch off' st' s' ∧ s'.mem = s.mem ∧ s'.ro = false ∧
          PngRanges st') ∧
      (∀ e, pngHeaderLoop n d size off st = .error e → e ≠ 99 →
        ∃ s', ExS Gen.prog s Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s' ∧
          s'.mem = s.mem ∧ s'.ro = false)
  | 0, bd, size, off, d, st, s, hm, hlen, hsz, hszb, hoff_le, l0, l1, match_, hranges, hidatOff, hro => by
      constructor
      · intro st' hok; simp [pngHeaderLoop] at hok
      · intro e herr hne; simp [pngHeaderLoop] at herr; subst herr; exact absurd rfl hne
  | n + 1, bd, size, off, d, st, s, hm, hlen, hsz, hszb, hoff_le, l0, l1, match_, hranges, hidatOff, hro => by
      by_cases hcond : off + 12 ≤ size
      · have hoff12 : off + 12 < 18446744073709551616 := by omega
        have h4 : off + 4 ≤ d.length := by omega
        have h8 : off + 8 ≤ d.length := by omega
        have htotal_bound : off + (8 + rd32be d off + 4) < 18446744073709551616 := by
          have hclen := rd32be_lt d off; omega
        by_cases htrunc : size < off + (8 + rd32be d off + 4)
        · rw [pngHeaderLoop.eq_2, if_pos hcond, if_pos htrunc]
          constructor
          · intro st' hok; simp at hok
          · intro e herr hne
            simp at herr; subst herr
            obtain ⟨s2, hb, hmem2, hro2⟩ :=
              pngBody_trunc_ret hm hlen h4 l0 l1 match_ htrunc htotal_bound
            refine ⟨s2, ?_, hmem2, ?_⟩
            · exact pngLoop_ret match_.loff l1 hcond hoff12 hb
            · rw [hro2]; exact hro
        · have htotal_le_size : off + (8 + rd32be d off + 4) ≤ size := by omega
          have hcrcBound : off + 4 + (rd32be d off + 4) ≤ d.length := by omega
          by_cases hcrcBad : (pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true
          · rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_pos hcrcBad]
            constructor
            · intro st' hok; simp at hok
            · intro e herr hne
              simp at herr; subst herr
              obtain ⟨s2, hb, hmem2, hro2⟩ :=
                pngBody_crc_ret (st := st) hm hlen hsz h4 hcrcBound l0 l1 match_ htrunc hcrcBad (by omega)
              refine ⟨s2, ?_, hmem2, ?_⟩
              · exact pngLoop_ret match_.loff l1 hcond hoff12 hb
              · rw [hro2]; exact hro
          · have ih : ∀ (off' : Nat) (st' : PngSt) (s' : State),
              s'.mem bd = some d → off' ≤ size →
              s'.locals 0 = some (.ptr bd 0) → s'.locals 1 = some (.int ⟨64, false⟩ size) →
              PngLocalsMatch off' st' s' → PngRanges st' → st'.idatSize ≤ off' → s'.ro = false →
              (∀ st'', pngHeaderLoop n d size off' st' = .ok st'' →
                ∃ off'' s'', ExS Gen.prog s' Gen.ni_png_header_loop0 .normal s'' ∧
                  PngLocalsMatch off'' st'' s'' ∧ s''.mem = s'.mem ∧ s''.ro = false ∧
                  PngRanges st'') ∧
              (∀ e, pngHeaderLoop n d size off' st' = .error e → e ≠ 99 →
                ∃ s'', ExS Gen.prog s' Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s'' ∧
                  s''.mem = s'.mem ∧ s''.ro = false) := by
              intro off' st' s' hm' hoff' l0' l1' match' hranges' hidatOff' hro'
              exact ni_png_header_loop_exs n bd size off' d st' s' hm' hlen hsz hszb hoff' l0' l1' match' hranges' hidatOff' hro'
            exact ni_png_header_loop_dispatch n bd size off d st s
              ⟨ih, hm, hlen, hsz, hszb, hoff_le, l0, l1, match_, hranges, hidatOff, hro,
                hcond, hoff12, h4, h8, htotal_bound, htrunc, htotal_le_size, hcrcBound, hcrcBad⟩
      · have hoff12 : off + 12 < 18446744073709551616 := by omega
        have hloop := png_loop_guard_false match_.loff l1 hoff12 hcond
        rw [pngHeaderLoop.eq_2, if_neg hcond]
        constructor
        · intro st' hok
          simp at hok; subst hok
          exact ⟨off, s, hloop, match_, rfl, hro, hranges⟩
        · intro e herr hne
          simp at herr


/-- Initial-state form of `ni_png_header_loop_exs`.
  `pngStInit.idatSize = 0` and `pngRanges_init` discharge `idatSize ≤ off` and
  `PngRanges`; `off` may be the signature-adjusted initial offset.  Constructing
  `PngLocalsMatch off pngStInit s` is still the prologue's obligation. -/
theorem ni_png_header_loop_exs_init :
    ∀ (n : Nat) (bd size off : Nat) (d : List UInt8) (s : State),
      s.mem bd = some d → d.length < 18446744073709551616 → size ≤ d.length →
      size + 4294967308 < 18446744073709551616 →
      off ≤ size →
      s.locals 0 = some (.ptr bd 0) →
      s.locals 1 = some (.int ⟨64, false⟩ size) →
      PngLocalsMatch off pngStInit s → s.ro = false →
      (∀ st', pngHeaderLoop n d size off pngStInit = .ok st' →
        ∃ off' s', ExS Gen.prog s Gen.ni_png_header_loop0 .normal s' ∧
          PngLocalsMatch off' st' s' ∧ s'.mem = s.mem ∧ s'.ro = false ∧
          PngRanges st') ∧
      (∀ e, pngHeaderLoop n d size off pngStInit = .error e → e ≠ 99 →
        ∃ s', ExS Gen.prog s Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s' ∧
          s'.mem = s.mem ∧ s'.ro = false) := by
  intro n bd size off d s hm hlen hsz hszb hoff_le l0 l1 match_ hro
  exact ni_png_header_loop_exs n bd size off d pngStInit s hm hlen hsz hszb hoff_le l0 l1 match_
    pngRanges_init (by simp [pngStInit]) hro
end NANO.C.Proofs
