/-
  Per-chunk gates of the `ni_png_header` chunk loop (M4).

  One lemma per dispatch arm of `Gen.ni_png_header_loop0` (see `Gen.lean:252`:
  IHDR → PLTE → CgBI → tRNS → IDAT → IEND), each stated at the `EvE` level for
  the arm's guard expression, in the exact generated nesting.  The errors these
  guards raise are codes 4–16 (see `NI_PNG_ERR_*` in `src/nanoimage_core.h`).

  All of these are pure: the arms compare locals and loaded bytes, and only
  `set` locals (no memory writes), so `EvE` is the right level.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiBmpDecode
import NANO.C.Proofs.NiPngHeaderInv
import NANO.C.Proofs.NiPngHeaderChunk

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 6000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Arithmetic helpers for the PLTE / tRNS gates -/

theorem png_bin_u32_mod (a b : Nat) (hb : b ≠ 0) :
    evalBin .mod (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (.int ⟨32, false⟩ (a % b)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, hb]

theorem png_bin_u32_div (a b : Nat) (hb : b ≠ 0) :
    evalBin .div (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (.int ⟨32, false⟩ (a / b)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, hb]

theorem png_bin_u32_gt (a b : Nat) :
    evalBin .gt (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (boolVal (a > b)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus]

/-! ### IHDR gates (codes 4–7) -/

/-- Code 4: `saw_ihdr || clen != 13`. -/
theorem png_ihdr_clen_gate {s : State} {clen saw : Nat} (hsaw : saw = 0 ∨ saw = 1)
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ saw))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hclen : clen < 4294967296) :
    EvE Gen.prog s
      (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13))))
      (boolVal ((saw ≠ 0) || (clen ≠ 13))) :=
  png_lor_evE (png_flag_evE hsaw l4) (png_u32_ne_lit_evE hclen l28)

/-- Code 5: `width == 0 || height == 0`. -/
def pngDimsExpr : Expr :=
  (.lor (.lor (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0))) (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0)))) (.bin .gt (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 2147483647)))) (.bin .gt (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 2147483647))))

theorem png_ihdr_dims_gate {s : State} {w h : Nat}
    (l10 : s.locals 10 = some (.int ⟨32, false⟩ w))
    (l11 : s.locals 11 = some (.int ⟨32, false⟩ h))
    (hw : w < 4294967296) (hh : h < 4294967296) :
    EvE Gen.prog s
      pngDimsExpr
      (boolVal (decide (w = 0 ∨ h = 0 ∨ w > 2147483647 ∨ h > 2147483647))) := by
  have hz := png_lor_evE (png_u32_eq_lit_evE (k := 0) hw l10) (png_u32_eq_lit_evE (k := 0) hh l11)
  have hw' := EvE.bin (EvE.var (p := Gen.prog) (s := s) l10) (EvE.const (.int ⟨32, false⟩ 2147483647)) (bin_u32_gt w 2147483647)
  have hh' := EvE.bin (EvE.var (p := Gen.prog) (s := s) l11) (EvE.const (.int ⟨32, false⟩ 2147483647)) (bin_u32_gt h 2147483647)
  simpa only [pngDimsExpr, Bool.decide_or, Bool.or_assoc] using png_lor_evE (png_lor_evE hz hw') hh'

/-- Code 6: `bytes[18] != 0 || bytes[19] != 0` (compression/filter method). -/
theorem png_ihdr_method_gate {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 20 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off)) :
    EvE Gen.prog s
      (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 18)))) 1)))
          (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 19)))) 1)))
          (.const (.int ⟨32, false⟩ 0))))
      (boolVal (byteAt d (off + 18) ≠ 0 || byteAt d (off + 19) ≠ 0)) :=
  png_lor_evE
    (png_byte_ne_zero_evE (k := 18) hm (by omega) hlen l0 l3 (by omega))
    (png_byte_ne_zero_evE (k := 19) hm (by omega) hlen l0 l3 (by omega))

/-- Code 7: `bytes[20] != 0 && bytes[20] != 1` (interlace). -/
theorem png_ihdr_interlace_gate {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 21 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off)) :
    EvE Gen.prog s
      (.land
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1)))
          (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1)))
          (.const (.int ⟨32, false⟩ 1))))
      (boolVal (byteAt d (off + 20) ≠ 0 && byteAt d (off + 20) ≠ 1)) :=
  png_land_evE
    (png_byte_ne_zero_evE (k := 20) hm (by omega) hlen l0 l3 (by omega))
    (png_byte_ne_lit_evE (k := 20) (lit := 1) hm (by omega) hlen l0 l3 (by omega) (by omega))

/-! ### PLTE gates (codes 8–10) -/

/-- Code 8: `!saw_ihdr || saw_plte || saw_idat || clen == 0 || clen % 3 != 0`. -/
theorem png_plte_order_gate {s : State} {clen sihdr splte sidat : Nat}
    (hihdr : sihdr = 0 ∨ sihdr = 1) (hplte : splte = 0 ∨ splte = 1)
    (hidat : sidat = 0 ∨ sidat = 1)
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l5 : s.locals 5 = some (.int ⟨32, true⟩ splte))
    (l7 : s.locals 7 = some (.int ⟨32, true⟩ sidat))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hclen : clen < 4294967296) :
    EvE Gen.prog s
      (.lor (.lor (.lor (.lor
        (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0)))
        (.var 5)) (.var 7))
        (.bin .eq (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0))))
        (.bin .ne (some ⟨32, false⟩) (.bin .mod (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3)))
          (.const (.int ⟨32, false⟩ 0))))
      (boolVal (sihdr = 0 || splte ≠ 0 || sidat ≠ 0 || clen = 0 || clen % 3 ≠ 0)) := by
  have h4 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0)))
      (boolVal (sihdr = 0)) := png_flag_eq_zero_evE hihdr l4
  have h5 : EvE Gen.prog s (.var 5) (boolVal (splte ≠ 0)) := png_flag_evE hplte l5
  have h7 : EvE Gen.prog s (.var 7) (boolVal (sidat ≠ 0)) := png_flag_evE hidat l7
  have h0 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0)))
      (boolVal (clen = 0)) := png_u32_eq_lit_evE hclen l28
  have hm : EvE Gen.prog s
      (.bin .ne (some ⟨32, false⟩) (.bin .mod (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3)))
        (.const (.int ⟨32, false⟩ 0)))
      (boolVal (clen % 3 ≠ 0)) :=
    EvE.bin (EvE.bin (EvE.var l28) (EvE.const _) (png_bin_u32_mod clen 3 (by omega)))
      (EvE.const _) (bin_u32_ne (clen % 3) 0)
  exact png_lor_evE (png_lor_evE (png_lor_evE (png_lor_evE h4 h5) h7) h0) hm

/-- Code 9: `colorType != 2 && colorType != 3 && colorType != 6`. -/
theorem png_plte_type_gate {s : State} {ct : Nat}
    (l13 : s.locals 13 = some (.int ⟨32, false⟩ ct)) (hct : ct < 4294967296) :
    EvE Gen.prog s
      (.land (.land
        (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2)))
        (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3))))
        (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 6))))
      (boolVal (ct ≠ 2 && ct ≠ 3 && ct ≠ 6)) :=
  png_land_evE
    (png_land_evE (png_u32_ne_lit_evE hct l13) (png_u32_ne_lit_evE hct l13))
    (png_u32_ne_lit_evE hct l13)

/-- Code 10: `clen / 3 > 256`. -/
theorem png_plte_size_gate {s : State} {clen : Nat}
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen)) (hclen : clen < 4294967296) :
    EvE Gen.prog s
      (.bin .gt (some ⟨32, false⟩)
        (.bin .div (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3)))
        (.const (.int ⟨32, false⟩ 256)))
      (boolVal (256 < clen / 3)) :=
  EvE.bin (EvE.bin (EvE.var l28) (EvE.const _) (png_bin_u32_div clen 3 (by omega)))
    (EvE.const _) (png_bin_u32_gt (clen / 3) 256)

/-! ### CgBI gate (code 11) -/

/-- Code 11: `saw_ihdr || is_cgbi`. -/
theorem png_cgbi_gate {s : State} {sihdr scgbi : Nat}
    (hihdr : sihdr = 0 ∨ sihdr = 1) (hcgbi : scgbi = 0 ∨ scgbi = 1)
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l9 : s.locals 9 = some (.int ⟨32, true⟩ scgbi)) :
    EvE Gen.prog s (.lor (.var 4) (.var 9))
      (boolVal (sihdr ≠ 0 || scgbi ≠ 0)) :=
  png_lor_evE (png_flag_evE hihdr l4) (png_flag_evE hcgbi l9)

/-! ### tRNS gates (codes 12–13) -/

/-- Code 12: `!saw_ihdr || saw_trns || saw_idat`. -/
theorem png_trns_order_gate {s : State} {sihdr strns sidat : Nat}
    (hihdr : sihdr = 0 ∨ sihdr = 1) (htrns : strns = 0 ∨ strns = 1)
    (hidat : sidat = 0 ∨ sidat = 1)
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l6 : s.locals 6 = some (.int ⟨32, true⟩ strns))
    (l7 : s.locals 7 = some (.int ⟨32, true⟩ sidat)) :
    EvE Gen.prog s
      (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 6)) (.var 7))
      (boolVal (sihdr = 0 || strns ≠ 0 || sidat ≠ 0)) := by
  have h4 : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0)))
      (boolVal (sihdr = 0)) := png_flag_eq_zero_evE hihdr l4
  exact png_lor_evE (png_lor_evE h4 (png_flag_evE htrns l6)) (png_flag_evE hidat l7)

/-- Code 13: `colorType == 3 && (palEntries == 0 || clen > palEntries)`. -/
theorem png_trns_size_gate {s : State} {ct pe clen : Nat}
    (l13 : s.locals 13 = some (.int ⟨32, false⟩ ct))
    (l16 : s.locals 16 = some (.int ⟨32, false⟩ pe))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hct : ct < 4294967296) (hpe : pe < 4294967296) (hclen : clen < 4294967296) :
    EvE Gen.prog s
      (.land
        (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3)))
        (.lor (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0)))
              (.bin .gt (some ⟨32, false⟩) (.var 28) (.var 16))))
      (boolVal (ct = 3 && (pe = 0 || pe < clen))) :=
  png_land_evE (png_u32_eq_lit_evE hct l13)
    (png_lor_evE (png_u32_eq_lit_evE hpe l16) (png_u32_gt_evE l28 l16))

/-! ### IDAT gate (code 14) -/

/-- Code 14: `saw_ihdr == 0`. -/
theorem png_idat_order_gate {s : State} {sihdr : Nat} (hihdr : sihdr = 0 ∨ sihdr = 1)
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr)) :
    EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0)))
      (boolVal (sihdr = 0)) := png_flag_eq_zero_evE hihdr l4

/-! ### IEND gate (code 16) -/

/-- Code 16: `clen != 0`. -/
theorem png_iend_gate {s : State} {clen : Nat}
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen)) (hclen : clen < 4294967296) :
    EvE Gen.prog s
      (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0)))
      (boolVal (clen ≠ 0)) :=
  png_u32_ne_lit_evE hclen l28

/-- IHDR arm body: the five stores and the `saw_ihdr` flag.
    The gates (codes 4–7) are discharged by the spec's success hypothesis, so
    this is the pure store sequence of the arm. -/
theorem png_ihdr_body_exs {s : State} {bd off clen : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (ho : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hclen : clen < 4294967296) (hclen13 : clen = 13) :
    ∃ s', ExS Gen.prog s
      (.seq (.call (some 10) 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) 1)])
        (.seq (.call (some 11) 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12)))) 1)])
          (.seq (.set 12 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 16)))) 1))))
            (.seq (.set 13 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 17)))) 1))))
              (.seq (.set 14 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1))))
                (.set 4 (.const (.int ⟨32, true⟩ 1))))))))
      .normal s' ∧
      s'.locals 10 = some (.int ⟨32, false⟩ (rd32be d (off + 8))) ∧
      s'.locals 11 = some (.int ⟨32, false⟩ (rd32be d (off + 12))) ∧
      s'.locals 12 = some (.int ⟨32, false⟩ (byteAt d (off + 16))) ∧
      s'.locals 13 = some (.int ⟨32, false⟩ (byteAt d (off + 17))) ∧
      s'.locals 14 = some (.int ⟨32, false⟩ (byteAt d (off + 20))) ∧
      s'.locals 4 = some (.int ⟨32, true⟩ 1) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hw := png_load_u32be_set (dst := 10) (k := 8) hm (by omega) hlen l0 l3 (by omega)
  let s1 : State := { s with locals := s.locals.upd 10 (.int ⟨32, false⟩ (rd32be d (off + 8))) }
  have hm1 : s1.mem bd = some d := by simpa [s1] using hm
  have l0_1 : s1.locals 0 = some (.ptr bd 0) := by simpa [s1, Locals.upd_ne] using l0
  have l3_1 : s1.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [s1, Locals.upd_ne] using l3
  have hh := png_load_u32be_set (dst := 11) (k := 12) hm1 (by omega) hlen l0_1 l3_1 (by omega)
  let s2 : State := { s1 with locals := s1.locals.upd 11 (.int ⟨32, false⟩ (rd32be d (off + 12))) }
  have hm2 : s2.mem bd = some d := by simpa [s2] using hm1
  have l0_2 : s2.locals 0 = some (.ptr bd 0) := by simpa [s2, Locals.upd_ne] using l0_1
  have l3_2 : s2.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [s2, Locals.upd_ne] using l3_1
  have h12 := png_load_byte_set (dst := 12) (k := 16) hm2 (by omega) hlen l0_2 l3_2 (by omega)
  let s3 : State := { s2 with locals := s2.locals.upd 12 (.int ⟨32, false⟩ (byteAt d (off + 16))) }
  have hm3 : s3.mem bd = some d := by simpa [s3] using hm2
  have l0_3 : s3.locals 0 = some (.ptr bd 0) := by simpa [s3, Locals.upd_ne] using l0_2
  have l3_3 : s3.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [s3, Locals.upd_ne] using l3_2
  have h13 := png_load_byte_set (dst := 13) (k := 17) hm3 (by omega) hlen l0_3 l3_3 (by omega)
  let s4 : State := { s3 with locals := s3.locals.upd 13 (.int ⟨32, false⟩ (byteAt d (off + 17))) }
  have hm4 : s4.mem bd = some d := by simpa [s4] using hm3
  have l0_4 : s4.locals 0 = some (.ptr bd 0) := by simpa [s4, Locals.upd_ne] using l0_3
  have l3_4 : s4.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [s4, Locals.upd_ne] using l3_3
  have h14 := png_load_byte_set (dst := 14) (k := 20) hm4 (by omega) hlen l0_4 l3_4 (by omega)
  let s5 : State := { s4 with locals := s4.locals.upd 14 (.int ⟨32, false⟩ (byteAt d (off + 20))) }
  have h4 : ExS Gen.prog s5 (.set 4 (.const (.int ⟨32, true⟩ 1))) .normal
      { s5 with locals := s5.locals.upd 4 (.int ⟨32, true⟩ 1) } := ExS.set (EvE.const _)
  let s6 : State := { s5 with locals := s5.locals.upd 4 (.int ⟨32, true⟩ 1) }
  refine ⟨s6, ExS.seq hw (ExS.seq hh (ExS.seq h12 (ExS.seq h13 (ExS.seq h14 h4)))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [s6, s5, s4, s3, s2, s1]

/-- PLTE arm body: `pal_off`, `pal_entries`, then `saw_plte := 1`. -/
theorem png_plte_body_exs {s : State} {off clen : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hclen : clen < 4294967296) (hoff : off + 8 < 18446744073709551616) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 15 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
        (.seq (.set 16 (.bin .div (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3))))
          (.set 5 (.const (.int ⟨32, true⟩ 1)))))
      .normal s' ∧
      s'.locals 15 = some (.int ⟨64, false⟩ (off + 8)) ∧
      s'.locals 16 = some (.int ⟨32, false⟩ (clen / 3)) ∧
      s'.locals 5 = some (.int ⟨32, true⟩ 1) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have h8 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))) (.int ⟨64, false⟩ 8) :=
    EvE.cast (EvE.const _) (u32_u64_cast 8 (by omega))
  have hset15 : ExS Gen.prog s
      (.set 15 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
      .normal { s with locals := s.locals.upd 15 (.int ⟨64, false⟩ (off + 8)) } := by
    refine ExS.set ?_
    exact EvE.bin (EvE.var l3) h8 (bin_u64_add off 8 (by omega))
  let s1 : State := { s with locals := s.locals.upd 15 (.int ⟨64, false⟩ (off + 8)) }
  have l28_1 : s1.locals 28 = some (.int ⟨32, false⟩ clen) := by simpa [s1, Locals.upd_ne] using l28
  have hset16 : ExS Gen.prog s1
      (.set 16 (.bin .div (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3))))
      .normal { s1 with locals := s1.locals.upd 16 (.int ⟨32, false⟩ (clen / 3)) } := by
    refine ExS.set ?_
    exact EvE.bin (EvE.var l28_1) (EvE.const _) (png_bin_u32_div clen 3 (by omega))
  let s2 : State := { s1 with locals := s1.locals.upd 16 (.int ⟨32, false⟩ (clen / 3)) }
  have hset5 : ExS Gen.prog s2 (.set 5 (.const (.int ⟨32, true⟩ 1))) .normal
      { s2 with locals := s2.locals.upd 5 (.int ⟨32, true⟩ 1) } := ExS.set (EvE.const _)
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.int ⟨32, true⟩ 1) }
  refine ⟨s3, ExS.seq hset15 (ExS.seq hset16 hset5), ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [s3, s2, s1]
/-- CgBI arm body: just `is_cgbi := 1`. -/
theorem png_cgbi_body_exs {s : State} :
    ∃ s', ExS Gen.prog s (.set 9 (.const (.int ⟨32, true⟩ 1))) .normal s' ∧
      s'.locals 9 = some (.int ⟨32, true⟩ 1) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  refine ⟨_, ExS.set (EvE.const _), ?_, rfl, rfl⟩
  simp

/-- tRNS arm body: `trns_off`, `trns_count`, then `saw_trns := 1`. -/
theorem png_trns_body_exs {s : State} {off clen : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hclen : clen < 4294967296) (hoff : off + 8 < 18446744073709551616) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 17 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
        (.seq (.set 18 (.var 28)) (.set 6 (.const (.int ⟨32, true⟩ 1)))))
      .normal s' ∧
      s'.locals 17 = some (.int ⟨64, false⟩ (off + 8)) ∧
      s'.locals 18 = some (.int ⟨32, false⟩ clen) ∧
      s'.locals 6 = some (.int ⟨32, true⟩ 1) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have h8 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))) (.int ⟨64, false⟩ 8) :=
    EvE.cast (EvE.const _) (u32_u64_cast 8 (by omega))
  have hset17 : ExS Gen.prog s
      (.set 17 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
      .normal { s with locals := s.locals.upd 17 (.int ⟨64, false⟩ (off + 8)) } := by
    refine ExS.set ?_
    exact EvE.bin (EvE.var l3) h8 (bin_u64_add off 8 (by omega))
  let s1 : State := { s with locals := s.locals.upd 17 (.int ⟨64, false⟩ (off + 8)) }
  have l28_1 : s1.locals 28 = some (.int ⟨32, false⟩ clen) := by simpa [s1, Locals.upd_ne] using l28
  have hset18 : ExS Gen.prog s1 (.set 18 (.var 28)) .normal
      { s1 with locals := s1.locals.upd 18 (.int ⟨32, false⟩ clen) } :=
    ExS.set (EvE.var l28_1)
  let s2 : State := { s1 with locals := s1.locals.upd 18 (.int ⟨32, false⟩ clen) }
  have hset6 : ExS Gen.prog s2 (.set 6 (.const (.int ⟨32, true⟩ 1))) .normal
      { s2 with locals := s2.locals.upd 6 (.int ⟨32, true⟩ 1) } := ExS.set (EvE.const _)
  let s3 : State := { s2 with locals := s2.locals.upd 6 (.int ⟨32, true⟩ 1) }
  refine ⟨s3, ExS.seq hset17 (ExS.seq hset18 hset6), ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [s3, s2, s1]

/-- IDAT arm body: `idat_size += (u64)clen`, then `saw_idat := 1`. -/
theorem idat_test {s : State} {clen isz : Nat}
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l19 : s.locals 19 = some (.int ⟨64, false⟩ isz))
    (hclen : clen < 4294967296) (hisz : isz < 18446744073709551616)
    (hsum : isz + clen < 18446744073709551616) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 19 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28))))))
        (.set 7 (.const (.int ⟨32, true⟩ 1))))
      .normal s' ∧
      s'.locals 19 = some (.int ⟨64, false⟩ (isz + clen)) ∧
      s'.locals 7 = some (.int ⟨32, true⟩ 1) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hset19 : ExS Gen.prog s
      (.set 19 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28))))))
      .normal { s with locals := s.locals.upd 19 (.int ⟨64, false⟩ (isz + clen)) } := by
    refine ExS.set ?_
    have hc19 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 19)) (.int ⟨64, false⟩ isz) :=
      EvE.cast (EvE.var l19) (crc_evalCast_u64_id isz (by omega))
    have hc28 : EvE Gen.prog s (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28))) (.int ⟨64, false⟩ clen) :=
      EvE.cast (EvE.cast (EvE.var l28) (u32_u64_cast clen hclen))
        (crc_evalCast_u64_id clen (by omega))
    exact EvE.cast (EvE.bin hc19 hc28 (bin_u64_add isz clen hsum))
      (crc_evalCast_u64_id _ (by omega))
  let s1 : State := { s with locals := s.locals.upd 19 (.int ⟨64, false⟩ (isz + clen)) }
  have hset7 : ExS Gen.prog s1 (.set 7 (.const (.int ⟨32, true⟩ 1))) .normal
      { s1 with locals := s1.locals.upd 7 (.int ⟨32, true⟩ 1) } := ExS.set (EvE.const _)
  let s2 : State := { s1 with locals := s1.locals.upd 7 (.int ⟨32, true⟩ 1) }
  refine ⟨s2, ExS.seq hset19 hset7, ?_, ?_, ?_, ?_⟩
  all_goals simp [s2, s1]
/-- IDAT arm body: `idat_size += clen`, then `saw_idat := 1`. -/
theorem png_idat_body_exs {s : State} {clen isz : Nat}
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l19 : s.locals 19 = some (.int ⟨64, false⟩ isz))
    (hclen : clen < 4294967296) (hisz : isz < 18446744073709551616)
    (hsum : isz + clen < 18446744073709551616) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 19 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28))))))
        (.set 7 (.const (.int ⟨32, true⟩ 1))))
      .normal s' ∧
      s'.locals 19 = some (.int ⟨64, false⟩ (isz + clen)) ∧
      s'.locals 7 = some (.int ⟨32, true⟩ 1) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hset19 : ExS Gen.prog s
      (.set 19 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28))))))
      .normal { s with locals := s.locals.upd 19 (.int ⟨64, false⟩ (isz + clen)) } := by
    refine ExS.set ?_
    have hc19 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 19)) (.int ⟨64, false⟩ isz) :=
      EvE.cast (EvE.var l19) (crc_evalCast_u64_id isz (by omega))
    have hc28 : EvE Gen.prog s (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28))) (.int ⟨64, false⟩ clen) :=
      EvE.cast (EvE.cast (EvE.var l28) (u32_u64_cast clen hclen))
        (crc_evalCast_u64_id clen (by omega))
    exact EvE.cast (EvE.bin hc19 hc28 (bin_u64_add isz clen hsum))
      (crc_evalCast_u64_id _ (by omega))
  let s1 : State := { s with locals := s.locals.upd 19 (.int ⟨64, false⟩ (isz + clen)) }
  have hset7 : ExS Gen.prog s1 (.set 7 (.const (.int ⟨32, true⟩ 1))) .normal
      { s1 with locals := s1.locals.upd 7 (.int ⟨32, true⟩ 1) } := ExS.set (EvE.const _)
  let s2 : State := { s1 with locals := s1.locals.upd 7 (.int ⟨32, true⟩ 1) }
  refine ⟨s2, ExS.seq hset19 hset7, ?_, ?_, ?_, ?_⟩
  all_goals simp [s2, s1]
/-- IEND arm body: `saw_iend := 1`, then `break`. -/
theorem png_iend_body_exs {s : State} :
    ∃ s', ExS Gen.prog s (.seq (.set 8 (.const (.int ⟨32, true⟩ 1))) .brk) .brk s' ∧
      s'.locals 8 = some (.int ⟨32, true⟩ 1) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  refine ⟨_, ExS.seq (ExS.set (EvE.const _)) ExS.brk, ?_, rfl, rfl⟩
  simp


/-! ### The dispatch bridge: C kind bytes ↔ spec `PngChunk.kind`

The chunk loop dispatches on `(d.drop (off+4)).take 4`.  `png_kind_bridge`
states the C kind test for a literal quadruple as exactly the spec's
`(d.drop (off+4)).take 4 = [...]` equality, so an arm lemma proved against
`pngKindTest` can be used against `pngStep`'s `c.kind = cXXX`. -/

theorem png_kind_bridge {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 8 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    EvE Gen.prog s (pngKindTest b0 b1 b2 b3)
      (boolVal (decide ((d.drop (off + 4)).take 4 = [b0.toUInt8, b1.toUInt8, b2.toUInt8, b3.toUInt8]))) := by
  have hk := png_kind_evE hm ho hlen l0 l3 b0 b1 b2 b3 h0 h1 h2 h3
  have hlit := take4_eq_lit d (off + 4) b0.toUInt8 b1.toUInt8 b2.toUInt8 b3.toUInt8 (by omega)
  by_cases hb : byteAt d (off + 4) = b0 ∧ byteAt d (off + 5) = b1 ∧
      byteAt d (off + 6) = b2 ∧ byteAt d (off + 7) = b3
  · have t0 : b0.toUInt8.toNat = b0 := by simp [Nat.toUInt8, Nat.mod_eq_of_lt h0]
    have t1 : b1.toUInt8.toNat = b1 := by simp [Nat.toUInt8, Nat.mod_eq_of_lt h1]
    have t2 : b2.toUInt8.toNat = b2 := by simp [Nat.toUInt8, Nat.mod_eq_of_lt h2]
    have t3 : b3.toUInt8.toNat = b3 := by simp [Nat.toUInt8, Nat.mod_eq_of_lt h3]
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
    have hl : decide ((d.drop (off + 4)).take 4 = [b0.toUInt8, b1.toUInt8, b2.toUInt8, b3.toUInt8]) = true := by
      rw [decide_eq_true_eq, hlit]
      rw [t0, t1, t2, t3]
      exact ⟨hb0, hb1, hb2, hb3⟩
    rw [hl]
    simpa [hb0, hb1, hb2, hb3] using hk
  · have t0 : b0.toUInt8.toNat = b0 := by simp [Nat.toUInt8, Nat.mod_eq_of_lt h0]
    have t1 : b1.toUInt8.toNat = b1 := by simp [Nat.toUInt8, Nat.mod_eq_of_lt h1]
    have t2 : b2.toUInt8.toNat = b2 := by simp [Nat.toUInt8, Nat.mod_eq_of_lt h2]
    have t3 : b3.toUInt8.toNat = b3 := by simp [Nat.toUInt8, Nat.mod_eq_of_lt h3]
    have hl : decide ((d.drop (off + 4)).take 4 = [b0.toUInt8, b1.toUInt8, b2.toUInt8, b3.toUInt8]) = false := by
      rw [decide_eq_false_iff_not, hlit]
      rw [t0, t1, t2, t3]
      exact hb
    rw [hl]
    simpa [hb] using hk



/-- The six spec chunk-kind literals, spelled out. -/
theorem png_spec_kind_lits :
    cIHDR = [ 0x49, 0x48, 0x44, 0x52 ] ∧
    cPLTE = [ 0x50, 0x4c, 0x54, 0x45 ] ∧
    cCgBI = [ 0x43, 0x67, 0x42, 0x49 ] ∧
    ctRNS = [ 0x74, 0x52, 0x4e, 0x53 ] ∧
    cIDAT = [ 0x49, 0x44, 0x41, 0x54 ] ∧
    cIEND = [ 0x49, 0x45, 0x4e, 0x44 ] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl


end NANO.C.Proofs
