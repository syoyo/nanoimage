/-
  `pngStep` unfolded per chunk kind (M4).

  Each lemma reduces the spec's `pngStep` on a concrete chunk kind to its gate
  chain plus the accepted state, so the chunk-dispatch arm lemmas can be stated
  against the gates.  Two conventions matter:

  * The spec indexes fields off `dataOff` in places (`dataOff + 4`, `+ 10`, …),
    so some gates appear as `off + 8 + 4` rather than `off + 12`.  The offsets
    are kept exactly as `pngStep` writes them; arm lemmas state `off + 8 + k`.
  * The accepted state is a single-field `let` chain: the multi-field
    `{ st with … }` literal does not parse in this Lean version.

  Proof shape: `unfold`, desugar the `do`/`Except.bind` chain once, then one
  `by_cases` per gate with `simp` closing each branch.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiPngHeaderInv

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### The six kind literals are pairwise distinct

    Needed because `pngStep` tests each kind in turn and the unfold leaves the
    earlier tests in place. -/

@[simp] theorem png_PLTE_ne_IHDR : cPLTE ≠ cIHDR := by decide
@[simp] theorem png_CgBI_ne_IHDR : cCgBI ≠ cIHDR := by decide
@[simp] theorem png_tRNS_ne_IHDR : ctRNS ≠ cIHDR := by decide
@[simp] theorem png_IDAT_ne_IHDR : cIDAT ≠ cIHDR := by decide
@[simp] theorem png_IEND_ne_IHDR : cIEND ≠ cIHDR := by decide
@[simp] theorem png_CgBI_ne_PLTE : cCgBI ≠ cPLTE := by decide
@[simp] theorem png_tRNS_ne_PLTE : ctRNS ≠ cPLTE := by decide
@[simp] theorem png_IDAT_ne_PLTE : cIDAT ≠ cPLTE := by decide
@[simp] theorem png_IEND_ne_PLTE : cIEND ≠ cPLTE := by decide
@[simp] theorem png_tRNS_ne_CgBI : ctRNS ≠ cCgBI := by decide
@[simp] theorem png_IDAT_ne_CgBI : cIDAT ≠ cCgBI := by decide
@[simp] theorem png_IEND_ne_CgBI : cIEND ≠ cCgBI := by decide
@[simp] theorem png_IDAT_ne_tRNS : cIDAT ≠ ctRNS := by decide
@[simp] theorem png_IEND_ne_tRNS : cIEND ≠ ctRNS := by decide
@[simp] theorem png_IEND_ne_IDAT : cIEND ≠ cIDAT := by decide

/-! ### `pngStep` per arm -/

def pngIhdrSt (d : List UInt8) (off : Nat) (st : PngSt) : PngSt :=
  let st := { st with sawIhdr := true }
  let st := { st with width := rd32be d (off + 8) }
  let st := { st with height := rd32be d (off + 12) }
  let st := { st with bitDepth := byteAt d (off + 16) }
  let st := { st with colorType := byteAt d (off + 17) }
  { st with interlace := byteAt d (off + 20) }

theorem pngStep_ihdr (d : List UInt8) (off : Nat) (st : PngSt) (clen : Nat) :
    pngStep d ⟨cIHDR, off + 8, clen⟩ st =
      (if st.sawIhdr = true ∨ clen ≠ 13 then .error 4
       else if rd32be d (off + 8) = 0 ∨ rd32be d (off + 12) = 0 then .error 5
       else if byteAt d (off + 18) ≠ 0 ∨ byteAt d (off + 19) ≠ 0 then .error 6
       else if byteAt d (off + 20) ≠ 0 ∧ byteAt d (off + 20) ≠ 1 then .error 7
       else .ok (pngIhdrSt d off st)) := by
  unfold pngStep pngIhdrSt
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure, Except.pure]
  by_cases h1 : st.sawIhdr = true ∨ clen ≠ 13
  · simp [h1]
  · by_cases h2 : rd32be d (off + 8) = 0 ∨ rd32be d (off + 12) = 0
    · simp [h1, h2]
    · by_cases h3 : byteAt d (off + 18) ≠ 0 ∨ byteAt d (off + 19) ≠ 0
      · simp [h1, h2, h3]
      · by_cases h4 : byteAt d (off + 20) ≠ 0 ∧ byteAt d (off + 20) ≠ 1
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]
def pngPlteSt (clen off : Nat) (st : PngSt) : PngSt :=
  let st := { st with sawPlte := true }
  let st := { st with palOff := off + 8 }
  { st with palEntries := clen / 3 }

theorem pngStep_plte (d : List UInt8) (off : Nat) (st : PngSt) (clen : Nat) :
    pngStep d ⟨cPLTE, off + 8, clen⟩ st =
      (if st.sawIhdr = false ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ clen = 0 ∨ clen % 3 ≠ 0
        then .error 8
       else if st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6 then .error 9
       else if clen / 3 > 256 then .error 10
       else .ok (pngPlteSt clen off st)) := by
  unfold pngStep pngPlteSt
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure, Except.pure,
    png_PLTE_ne_IHDR, png_CgBI_ne_IHDR, png_tRNS_ne_IHDR, png_IDAT_ne_IHDR,
    png_IEND_ne_IHDR, png_CgBI_ne_PLTE, png_tRNS_ne_PLTE, png_IDAT_ne_PLTE,
    png_IEND_ne_PLTE, png_tRNS_ne_CgBI, png_IDAT_ne_CgBI, png_IEND_ne_CgBI,
    png_IDAT_ne_tRNS, png_IEND_ne_tRNS, png_IEND_ne_IDAT]
  by_cases h1 : st.sawIhdr = false ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ clen = 0 ∨ clen % 3 ≠ 0
  · simp [h1]
  · by_cases h2 : st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6
    · simp [h1, h2]
    · by_cases h3 : clen / 3 > 256
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

def pngCgbiSt (st : PngSt) : PngSt := { st with cgbi := true }

theorem pngStep_cgbi (d : List UInt8) (off : Nat) (st : PngSt) (clen : Nat) :
    pngStep d ⟨cCgBI, off + 8, clen⟩ st =
      (if st.sawIhdr = true ∨ st.cgbi = true then .error 11 else .ok (pngCgbiSt st)) := by
  unfold pngStep pngCgbiSt
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure, Except.pure,
    png_PLTE_ne_IHDR, png_CgBI_ne_IHDR, png_tRNS_ne_IHDR, png_IDAT_ne_IHDR,
    png_IEND_ne_IHDR, png_CgBI_ne_PLTE, png_tRNS_ne_PLTE, png_IDAT_ne_PLTE,
    png_IEND_ne_PLTE, png_tRNS_ne_CgBI, png_IDAT_ne_CgBI, png_IEND_ne_CgBI,
    png_IDAT_ne_tRNS, png_IEND_ne_tRNS, png_IEND_ne_IDAT]
  by_cases h1 : st.sawIhdr = true ∨ st.cgbi = true
  · simp [h1]
  · simp [h1]

def pngTrnsSt (clen off : Nat) (st : PngSt) : PngSt :=
  let st := { st with sawTrns := true }
  let st := { st with trnsOff := off + 8 }
  { st with trnsCount := clen }

theorem pngStep_trns (d : List UInt8) (off : Nat) (st : PngSt) (clen : Nat) :
    pngStep d ⟨ctRNS, off + 8, clen⟩ st =
      (if st.sawIhdr = false ∨ st.sawTrns = true ∨ st.sawIdat = true then .error 12
       else if st.colorType = 3 ∧ (st.palEntries = 0 ∨ clen > st.palEntries) then .error 13
       else .ok (pngTrnsSt clen off st)) := by
  unfold pngStep pngTrnsSt
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure, Except.pure,
    png_PLTE_ne_IHDR, png_CgBI_ne_IHDR, png_tRNS_ne_IHDR, png_IDAT_ne_IHDR,
    png_IEND_ne_IHDR, png_CgBI_ne_PLTE, png_tRNS_ne_PLTE, png_IDAT_ne_PLTE,
    png_IEND_ne_PLTE, png_tRNS_ne_CgBI, png_IDAT_ne_CgBI, png_IEND_ne_CgBI,
    png_IDAT_ne_tRNS, png_IEND_ne_tRNS, png_IEND_ne_IDAT]
  by_cases h1 : st.sawIhdr = false ∨ st.sawTrns = true ∨ st.sawIdat = true
  · simp [h1]
  · by_cases h2 : st.colorType = 3 ∧ (st.palEntries = 0 ∨ clen > st.palEntries)
    · simp [h1, h2]
    · simp [h1, h2]

def pngIdatSt (clen : Nat) (st : PngSt) : PngSt :=
  let st := { st with sawIdat := true }
  { st with idatSize := st.idatSize + clen }

theorem pngStep_idat (d : List UInt8) (off : Nat) (st : PngSt) (clen : Nat) :
    pngStep d ⟨cIDAT, off + 8, clen⟩ st =
      (if st.sawIhdr = false then .error 14 else .ok (pngIdatSt clen st)) := by
  unfold pngStep pngIdatSt
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure, Except.pure,
    png_PLTE_ne_IHDR, png_CgBI_ne_IHDR, png_tRNS_ne_IHDR, png_IDAT_ne_IHDR,
    png_IEND_ne_IHDR, png_CgBI_ne_PLTE, png_tRNS_ne_PLTE, png_IDAT_ne_PLTE,
    png_IEND_ne_PLTE, png_tRNS_ne_CgBI, png_IDAT_ne_CgBI, png_IEND_ne_CgBI,
    png_IDAT_ne_tRNS, png_IEND_ne_tRNS, png_IEND_ne_IDAT]
  by_cases h1 : st.sawIhdr = false
  · simp [h1]
  · simp [h1]

def pngIendSt (st : PngSt) : PngSt := { st with sawIend := true }

theorem pngStep_iend (d : List UInt8) (off : Nat) (st : PngSt) (clen : Nat) :
    pngStep d ⟨cIEND, off + 8, clen⟩ st =
      (if clen ≠ 0 then .error 16 else .ok (pngIendSt st)) := by
  unfold pngStep pngIendSt
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure, Except.pure,
    png_PLTE_ne_IHDR, png_CgBI_ne_IHDR, png_tRNS_ne_IHDR, png_IDAT_ne_IHDR,
    png_IEND_ne_IHDR, png_CgBI_ne_PLTE, png_tRNS_ne_PLTE, png_IDAT_ne_PLTE,
    png_IEND_ne_PLTE, png_tRNS_ne_CgBI, png_IDAT_ne_CgBI, png_IEND_ne_CgBI,
    png_IDAT_ne_tRNS, png_IEND_ne_tRNS, png_IEND_ne_IDAT]
  by_cases h1 : clen ≠ 0
  · simp [h1]
  · simp [h1]


end NANO.C.Proofs
