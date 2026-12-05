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
import NANO.C.Proofs.NiPngHeaderChunk
import NANO.C.Proofs.NiPngHeaderGates
import NANO.C.Proofs.NiPngCrc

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


/-- `clen := ni_read_u32be(&bytes[off])` as part of the loop body, then the
    truncation guard. -/
theorem png_head_trunc {s : State} {bd off size : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (h12 : off + 12 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (htr : size < off + (8 + rd32be d off + 4))
    (hoff : off + (8 + rd32be d off + 4) < 18446744073709551616) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 28 (.call 4 [(.index (.var 0) (.var 3) 1)]))
        (.seq (.set 29 (.bin .add (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))
              (.cast ⟨64, false⟩ (.var 28)))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))))
          (.ite (.bin .gt (some ⟨64, false⟩)
              (.bin .add (some ⟨64, false⟩) (.var 3) (.var 29)) (.var 1))
            (.ret (some (.const (.int ⟨32, true⟩ 2)))) .skip)))
      (.ret (some (.int ⟨32, true⟩ 2))) s' := by
  have hclen_lt : rd32be d off < 4294967296 := by
    have := rd32be_lt d off; omega
  have hset28 := png_clen_set_exS hm (by omega) hlen l0 l3
  let s1 : State := { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) }
  have l28_1 : s1.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) := by simp [s1]
  have hset29 := png_total_set_exS l28_1 hclen_lt
  let s2 : State := { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) }
  have l3_2 : s2.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [s2, s1, Locals.upd_ne] using l3
  have l29_2 : s2.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) := by simp [s2]
  have l1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) := by simpa [s2, s1, Locals.upd_ne] using l1
  have hcond : EvE Gen.prog s2
      (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.var 29)) (.var 1))
      (boolVal (decide (size < off + (8 + rd32be d off + 4)))) :=
    png_trunc_evE l3_2 l29_2 l1_2 hoff
  have htr' : truthy (boolVal (decide (size < off + (8 + rd32be d off + 4)))) = .ok true := by
    rw [truthy_boolVal, decide_eq_true_eq.mpr htr]
  have hit : ExS Gen.prog s2
      (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.var 29)) (.var 1))
        (.ret (some (.const (.int ⟨32, true⟩ 2)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 2))) s2 :=
    ExS.ite hcond htr' (ExS.ret (EvE.const _))
  exact ⟨s2, ExS.seq hset28 (ExS.seq hset29 hit)⟩
/-- The CRC gate expression: `ni_png_crc32(&bytes[off+4], clen+4) !=
    ni_read_u32be(&bytes[off+8+clen])`. -/
theorem png_crc_gate_evE {s : State} {bd off clen : Nat} {d : List UInt8}
    (hm : s.mem bd = some d)
    (hlo : off + 4 + (clen + 4) ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hclen : clen < 4294967296)
    (hdlen : off + 8 + clen + 4 ≤ d.length) :
    EvE Gen.prog s
      (.bin .ne (some ⟨32, false⟩)
        (.call 29 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1),
                   (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 28)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))])
        (.call 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (.cast ⟨64, false⟩ (.var 28))) 1)]))
      (boolVal (pngCrc32 ((d.drop (off + 4)).take (clen + 4)) ≠ rd32be d (off + 8 + clen))) := by
  -- index &bytes[off + 4]
  have hk4 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))) (.int ⟨64, false⟩ 4) :=
    EvE.cast (EvE.const _) (u32_u64_cast 4 (by omega))
  have hoff4 : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
      (.int ⟨64, false⟩ (off + 4)) :=
    EvE.bin (EvE.var l3) hk4 (bin_u64_add off 4 (by omega))
  have hidx4 : EvE Gen.prog s
      (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1)
      (.ptr bd (off + 4)) := by
    refine EvE.index (EvE.var l0) hoff4 ?_
    simp [ptrAddN, hm, Nat.le_of_lt (by omega : off + 4 < d.length)]
  -- number of bytes: clen + 4
  have hc4 : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 28)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
      (.int ⟨64, false⟩ (clen + 4)) :=
    EvE.bin (EvE.cast (EvE.var l28) (u32_u64_cast clen hclen)) hk4 (bin_u64_add clen 4 (by omega))
  have hargs : EvArgs Gen.prog s
      [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1),
       (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 28)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))]
      [(.ptr bd (off + 4) : Val), .int ⟨64, false⟩ (clen + 4)] :=
    EvArgs.cons hidx4 (EvArgs.cons hc4 EvArgs.nil)
  obtain ⟨sc, hbody, _, _⟩ := ni_png_crc32_at_exs s.mem bd (off + 4) d hm (clen + 4) hlo true (by omega)
  have hcrc : EvE Gen.prog s
      (.call 29 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1),
                 (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 28)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))])
      (.int ⟨32, false⟩ (pngCrc32 ((d.drop (off + 4)).take (clen + 4)))) :=
    EvE.call hargs (show Gen.prog 29 = some Gen.ni_png_crc32 from rfl)
      (show Gen.ni_png_crc32.params.length = 2 from rfl)
      (by
        show ExS Gen.prog ⟨frameLocals [0, 1] [.ptr bd (off + 4), .int ⟨64, false⟩ (clen + 4)], s.mem, true⟩
          Gen.ni_png_crc32.body _ sc
        exact hbody)
  -- the right-hand side: ni_read_u32be(&bytes[off + 8 + clen])
  have hoff8 : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
        (.cast ⟨64, false⟩ (.var 28)))
      (.int ⟨64, false⟩ (off + 8 + clen)) := by
    refine EvE.bin ?_ (EvE.cast (EvE.var l28) (u32_u64_cast clen hclen)) (bin_u64_add (off + 8) clen (by omega))
    exact EvE.bin (EvE.var l3) (EvE.cast (EvE.const _) (u32_u64_cast 8 (by omega))) (bin_u64_add off 8 (by omega))
  have hidx8 : EvE Gen.prog s
      (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (.cast ⟨64, false⟩ (.var 28))) 1)
      (.ptr bd (off + 8 + clen)) := by
    refine EvE.index (EvE.var l0) hoff8 ?_
    simp [ptrAddN, hm, Nat.le_of_lt (by omega : off + 8 + clen < d.length)]
  have hargs2 : EvArgs Gen.prog s
      [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (.cast ⟨64, false⟩ (.var 28))) 1)]
      [.ptr bd (off + 8 + clen)] :=
    EvArgs.cons hidx8 EvArgs.nil
  have hbodyR := ni_read_u32be_exs s.mem bd d hm (off + 8 + clen) (by omega) hlen true
  have hr : EvE Gen.prog s
      (.call 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (.cast ⟨64, false⟩ (.var 28))) 1)])
      (.int ⟨32, false⟩ (rd32be d (off + 8 + clen))) :=
    EvE.call hargs2 (show Gen.prog 4 = some Gen.ni_read_u32be from rfl)
      (show Gen.ni_read_u32be.params.length = 1 from rfl)
      (by
        show ExS Gen.prog ⟨frameLocals [0] [.ptr bd (off + 8 + clen)], s.mem, true⟩
          Gen.ni_read_u32be.body _ ⟨frameLocals [0] [.ptr bd (off + 8 + clen)], s.mem, true⟩
        exact hbodyR)
  exact EvE.bin hcrc hr (by rw [bin_u32_ne])

/-- The IHDR dispatch branch as a named `Stmt`: the generated taken-branch of
    the first `.ite` in the chunk dispatch. -/
def pngIhdrArm : Stmt :=
  (.seq (.call (some 10) 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) 1)])
        (.seq (.call (some 11) 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12)))) 1)])
          (.seq (.set 12 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 16)))) 1))))
            (.seq (.set 13 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 17)))) 1))))
              (.seq (.ite (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0))) (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip)
                (.seq (.ite (.lor (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 18)))) 1))) (.const (.int ⟨32, false⟩ 0))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 19)))) 1))) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 6)))) .skip)
                  (.seq (.ite (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1))) (.const (.int ⟨32, false⟩ 0))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1))) (.const (.int ⟨32, false⟩ 1)))) (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip)
                    (.seq (.set 14 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1))))
                      (.set 4 (.const (.int ⟨32, true⟩ 1)))))))))))

/-- The Plte dispatch arm as a named `Stmt`. -/
def pngPlteArm : Stmt :=
  (.seq (.ite (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 5)) (.var 7)) (.bin .eq (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0)))) (.bin .ne (some ⟨32, false⟩) (.bin .mod (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3))) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 8)))) .skip) (.seq (.ite (.land (.land (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2))) (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3)))) (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 6)))) (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip) (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.bin .div (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3))) (.const (.int ⟨32, false⟩ 256))) (.ret (some (.const (.int ⟨32, true⟩ 10)))) .skip) (.seq (.set 15 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) (.seq (.set 16 (.bin .div (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3)))) (.set 5 (.const (.int ⟨32, true⟩ 1))))))))

/-- The Cgbi dispatch arm as a named `Stmt`. -/
def pngCgbiArm : Stmt :=
  (.seq (.ite (.lor (.var 4) (.var 9)) (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) (.set 9 (.const (.int ⟨32, true⟩ 1))))

/-- The Trns dispatch arm as a named `Stmt`. -/
def pngTrnsArm : Stmt :=
  (.seq (.ite (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 6)) (.var 7)) (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip) (.seq (.ite (.land (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3))) (.lor (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (.bin .gt (some ⟨32, false⟩) (.var 28) (.var 16)))) (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip) (.seq (.set 17 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) (.seq (.set 18 (.var 28)) (.set 6 (.const (.int ⟨32, true⟩ 1)))))))

/-- The Idat dispatch arm as a named `Stmt`. -/
def pngIdatArm : Stmt :=
  (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip) (.seq (.set 19 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28)))))) (.set 7 (.const (.int ⟨32, true⟩ 1)))))

/-- The Iend dispatch arm as a named `Stmt`. -/
def pngIendArm : Stmt :=
  (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 16)))) .skip) (.seq (.set 8 (.const (.int ⟨32, true⟩ 1))) .brk))
/-- The IHDR arm, in the exact interleaved order the generator emits
    (gate 4, loads 10/11, stores 12/13, gates 5–7, stores 14 and the flag). -/
theorem png_ihdr_arm_exs {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (ho : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hdimW : rd32be d (off + 8) ≠ 0) (hdimH : rd32be d (off + 12) ≠ 0)
    (hmeth : byteAt d (off + 18) = 0 ∧ byteAt d (off + 19) = 0)
    (hinter : ¬ (byteAt d (off + 20) ≠ 0 ∧ byteAt d (off + 20) ≠ 1)) :
    ∃ s', ExS Gen.prog s
      pngIhdrArm .normal s' ∧
      s'.locals 10 = some (.int ⟨32, false⟩ (rd32be d (off + 8))) ∧
      s'.locals 11 = some (.int ⟨32, false⟩ (rd32be d (off + 12))) ∧
      s'.locals 12 = some (.int ⟨32, false⟩ (byteAt d (off + 16))) ∧
      s'.locals 13 = some (.int ⟨32, false⟩ (byteAt d (off + 17))) ∧
      s'.locals 14 = some (.int ⟨32, false⟩ (byteAt d (off + 20))) ∧
      s'.locals 4 = some (.int ⟨32, true⟩ 1) ∧
      (∀ k, k ≠ 4 → k ≠ 10 → k ≠ 11 → k ≠ 12 → k ≠ 13 → k ≠ 14 → s'.locals k = s.locals k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  unfold pngIhdrArm
  have hw := png_load_u32be_set (dst := 10) (k := 8) hm (by omega) hlen l0 l3 (by omega)
  let t1 : State := { s with locals := s.locals.upd 10 (.int ⟨32, false⟩ (rd32be d (off + 8))) }
  have hm1 : t1.mem bd = some d := by simpa [t1] using hm
  have l0_1 : t1.locals 0 = some (.ptr bd 0) := by simpa [t1, Locals.upd_ne] using l0
  have l3_1 : t1.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t1, Locals.upd_ne] using l3
  have hh := png_load_u32be_set (dst := 11) (k := 12) hm1 (by omega) hlen l0_1 l3_1 (by omega)
  let t2 : State := { t1 with locals := t1.locals.upd 11 (.int ⟨32, false⟩ (rd32be d (off + 12))) }
  have hm2 : t2.mem bd = some d := by simpa [t2] using hm1
  have l0_2 : t2.locals 0 = some (.ptr bd 0) := by simpa [t2, Locals.upd_ne] using l0_1
  have l3_2 : t2.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t2, Locals.upd_ne] using l3_1
  have h12 := png_load_byte_set (dst := 12) (k := 16) hm2 (by omega) hlen l0_2 l3_2 (by omega)
  let t3 : State := { t2 with locals := t2.locals.upd 12 (.int ⟨32, false⟩ (byteAt d (off + 16))) }
  have hm3 : t3.mem bd = some d := by simpa [t3] using hm2
  have l0_3 : t3.locals 0 = some (.ptr bd 0) := by simpa [t3, Locals.upd_ne] using l0_2
  have l3_3 : t3.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t3, Locals.upd_ne] using l3_2
  have h13 := png_load_byte_set (dst := 13) (k := 17) hm3 (by omega) hlen l0_3 l3_3 (by omega)
  let t4 : State := { t3 with locals := t3.locals.upd 13 (.int ⟨32, false⟩ (byteAt d (off + 17))) }
  -- the three inner gates evaluate false; their taken-branch is `ret`, which we avoid
  have hw10 : t4.locals 10 = some (.int ⟨32, false⟩ (rd32be d (off + 8))) := by simp [t4, t3, t2, t1]
  have hw11 : t4.locals 11 = some (.int ⟨32, false⟩ (rd32be d (off + 12))) := by simp [t4, t3, t2, t1]
  have h10lt : rd32be d (off + 8) < 4294967296 := by have := rd32be_lt d (off + 8); omega
  have h11lt : rd32be d (off + 12) < 4294967296 := by have := rd32be_lt d (off + 12); omega
  have hdims : EvE Gen.prog t4
      (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0)))) (boolVal false) := by
    have h := png_ihdr_dims_gate hw10 hw11 h10lt h11lt
    rwa [show (rd32be d (off + 8) = 0 || rd32be d (off + 12) = 0) = false from by
      simp [hdimW, hdimH]] at h
  have hg5 : ExS Gen.prog t4
      (.ite (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip)
      .normal t4 :=
    ExS.ite hdims (truthy_boolVal false) ExS.skip
  have hmethE : EvE Gen.prog t4
      (.lor (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 18)))) 1))) (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 19)))) 1))) (.const (.int ⟨32, false⟩ 0)))) (boolVal false) := by
    have h := png_ihdr_method_gate (by simpa [t4, t3, t2, t1] using hm3) (by omega) hlen
      (show t4.locals 0 = some (.ptr bd 0) from by simp [t4, t3, t2, t1, Locals.upd_ne]; exact l0)
      (show t4.locals 3 = some (.int ⟨64, false⟩ off) from by simp [t4, t3, t2, t1, Locals.upd_ne]; exact l3)
    rw [show (byteAt d (off + 18) ≠ 0 || byteAt d (off + 19) ≠ 0) = false from by
      simp [hmeth.1, hmeth.2]] at h
    convert h using 2 <;> simp
  have hg6 : ExS Gen.prog t4
      (.ite (.lor (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 18)))) 1))) (.const (.int ⟨32, false⟩ 0))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 19)))) 1))) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 6)))) .skip)
      .normal t4 :=
    ExS.ite hmethE (truthy_boolVal false) ExS.skip
  have hintE : EvE Gen.prog t4
      (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1))) (.const (.int ⟨32, false⟩ 0))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1))) (.const (.int ⟨32, false⟩ 1)))) (boolVal false) := by
    have h := png_ihdr_interlace_gate (by simpa [t4, t3, t2, t1] using hm3) (by omega) hlen
      (show t4.locals 0 = some (.ptr bd 0) from by simp [t4, t3, t2, t1, Locals.upd_ne]; exact l0)
      (show t4.locals 3 = some (.int ⟨64, false⟩ off) from by simp [t4, t3, t2, t1, Locals.upd_ne]; exact l3)
    rw [show (byteAt d (off + 20) ≠ 0 && byteAt d (off + 20) ≠ 1) = false from by
      by_cases h0 : byteAt d (off + 20) = 0
      · simp [h0]
      · have h1 : byteAt d (off + 20) = 1 := by
          by_contra h1; exact hinter ⟨h0, h1⟩
        simp [h1]] at h
    convert h using 2 <;> simp
  have hg7 : ExS Gen.prog t4
      (.ite (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1))) (.const (.int ⟨32, false⟩ 0))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1))) (.const (.int ⟨32, false⟩ 1)))) (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip)
      .normal t4 :=
    ExS.ite hintE (truthy_boolVal false) ExS.skip
  have hm4 : t4.mem bd = some d := by simpa [t4] using hm3
  have l0_4 : t4.locals 0 = some (.ptr bd 0) := by simpa [t4, Locals.upd_ne] using l0_3
  have l3_4 : t4.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t4, Locals.upd_ne] using l3_3
  have h14 := png_load_byte_set (dst := 14) (k := 20) hm4 (by omega) hlen l0_4 l3_4 (by omega)
  let t5 : State := { t4 with locals := t4.locals.upd 14 (.int ⟨32, false⟩ (byteAt d (off + 20))) }
  have h4 : ExS Gen.prog t5 (.set 4 (.const (.int ⟨32, true⟩ 1))) .normal
      { t5 with locals := t5.locals.upd 4 (.int ⟨32, true⟩ 1) } := ExS.set (EvE.const _)
  let t6 : State := { t5 with locals := t5.locals.upd 4 (.int ⟨32, true⟩ 1) }
  refine ⟨t6, ExS.seq hw (ExS.seq hh (ExS.seq h12 (ExS.seq h13
    (ExS.seq hg5 (ExS.seq hg6 (ExS.seq hg7 (ExS.seq h14 h4))))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp [t6, t5, t4, t3, t2, t1]
  · simp [t6, t5, t4, t3, t2, t1]
  · simp [t6, t5, t4, t3, t2, t1]
  · simp [t6, t5, t4, t3, t2, t1]
  · simp [t6, t5, t4, t3, t2, t1]
  · simp [t6, t5, t4, t3, t2, t1]
  · intro k hk4 hk10 hk11 hk12 hk13 hk14
    have hk4' : k ≠ 4 := fun h => hk4 h
    have hk10' : k ≠ 10 := fun h => hk10 h
    have hk11' : k ≠ 11 := fun h => hk11 h
    have hk12' : k ≠ 12 := fun h => hk12 h
    have hk13' : k ≠ 13 := fun h => hk13 h
    have hk14' : k ≠ 14 := fun h => hk14 h
    simp [t6, t5, t4, t3, t2, t1, Locals.upd_ne, hk4', hk10', hk11', hk12', hk13', hk14']
  · rfl
  · rfl

/-- PLTE arm: gates 8/9/10 (all false) then the three stores. -/
theorem png_plte_arm_exs {s : State} {off clen ct sihdr splte sidat : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l5 : s.locals 5 = some (.int ⟨32, true⟩ splte))
    (l7 : s.locals 7 = some (.int ⟨32, true⟩ sidat))
    (l13 : s.locals 13 = some (.int ⟨32, false⟩ ct))
    (hclen : clen < 4294967296) (hct : ct < 4294967296)
    (hoff : off + 8 < 18446744073709551616)
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hsplte : splte = 0 ∨ splte = 1)
    (hsidat : sidat = 0 ∨ sidat = 1) (hsihdrT : sihdr = 1)
    (hg1 : ¬ (sihdr = 0 ∨ splte ≠ 0 ∨ sidat ≠ 0 ∨ clen = 0 ∨ clen % 3 ≠ 0))
    (hg2 : ¬ (ct ≠ 2 ∧ ct ≠ 3 ∧ ct ≠ 6))
    (hg3 : ¬ (clen / 3 > 256)) :
    ∃ s', ExS Gen.prog s
      pngPlteArm .normal s' ∧
      s'.locals 15 = some (.int ⟨64, false⟩ (off + 8)) ∧
      s'.locals 16 = some (.int ⟨32, false⟩ (clen / 3)) ∧
      s'.locals 5 = some (.int ⟨32, true⟩ 1) ∧
      (∀ k, k ≠ 15 → k ≠ 16 → k ≠ 5 → s'.locals k = s.locals k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  unfold pngPlteArm
  have hg1' : EvE Gen.prog s (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 5)) (.var 7))
            (.bin .eq (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0))))
            (.bin .ne (some ⟨32, false⟩) (.bin .mod (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3))) (.const (.int ⟨32, false⟩ 0)))) (boolVal false) := by
    have h := png_plte_order_gate hsihdr hsplte hsidat l4 l5 l7 l28 hclen
    have hbf : (sihdr = 0 || splte ≠ 0 || sidat ≠ 0 || clen = 0 || clen % 3 ≠ 0) = false := by
      have := hg1; simp only [Bool.or_eq_false_iff, not_or, decide_eq_false_iff_not] at this ⊢
      tauto
    rw [hbf] at h
    exact h
  have hg2' : EvE Gen.prog s (.land (.land (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2)))
              (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3))))
              (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 6)))) (boolVal false) := by
    have h := png_plte_type_gate l13 hct
    have hbf : (ct ≠ 2 && ct ≠ 3 && ct ≠ 6) = false := by
      have := hg2; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at this ⊢
      tauto
    rw [hbf] at h
    exact h
  have hg3' : EvE Gen.prog s (.bin .gt (some ⟨32, false⟩) (.bin .div (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3))) (.const (.int ⟨32, false⟩ 256))) (boolVal false) := by
    have h := png_plte_size_gate l28 hclen
    have hbf : (256 < clen / 3) = false := by
      by_cases hc : 256 < clen / 3
      · exact absurd hc (by omega)
      · simp [hc]
    simp only [hbf, decide_false] at h
    exact h
  have h8 : ExS Gen.prog s (.ite (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 5)) (.var 7))
            (.bin .eq (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0))))
            (.bin .ne (some ⟨32, false⟩) (.bin .mod (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3))) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 8)))) .skip) .normal s :=
    ExS.ite hg1' (truthy_boolVal false) ExS.skip
  have h9 : ExS Gen.prog s (.ite (.land (.land (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2)))
              (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3))))
              (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 6)))) (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip) .normal s :=
    ExS.ite hg2' (truthy_boolVal false) ExS.skip
  have h10 : ExS Gen.prog s (.ite (.bin .gt (some ⟨32, false⟩) (.bin .div (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3))) (.const (.int ⟨32, false⟩ 256))) (.ret (some (.const (.int ⟨32, true⟩ 10)))) .skip) .normal s :=
    ExS.ite hg3' (truthy_boolVal false) ExS.skip
  have hset15 : ExS Gen.prog s
      (.set 15 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
      .normal { s with locals := s.locals.upd 15 (.int ⟨64, false⟩ (off + 8)) } := by
    refine ExS.set ?_
    exact EvE.bin (EvE.var l3) (EvE.cast (EvE.const _) (u32_u64_cast 8 (by omega)))
      (bin_u64_add off 8 (by omega))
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
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h8 (ExS.seq h9 (ExS.seq h10 (ExS.seq hset15 (ExS.seq hset16 hset5))))
  · simp [s3, s2, s1]
  · simp [s3, s2]
  · simp [s3]
  · intro k hk15 hk16 hk5; simp [s3, s2, s1, Locals.upd_ne, hk15, hk16, hk5]
  · rfl
  · rfl
/-- IDAT arm: gate 14 (false), then `idat_size += clen` and the flag. -/
theorem png_idat_arm_exs {s : State} {clen isz : Nat}
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l19 : s.locals 19 = some (.int ⟨64, false⟩ isz))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ 1))
    (hclen : clen < 4294967296) (hisz : isz < 18446744073709551616)
    (hsum : isz + clen < 18446744073709551616) :
    ∃ s', ExS Gen.prog s
      (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip)
        (.seq (.set 19 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19))
            (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28))))))
          (.set 7 (.const (.int ⟨32, true⟩ 1)))))
      .normal s' ∧
      s'.locals 19 = some (.int ⟨64, false⟩ (isz + clen)) ∧
      s'.locals 7 = some (.int ⟨32, true⟩ 1) ∧
      (∀ k, k ≠ 19 → k ≠ 7 → s'.locals k = s.locals k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hgate : EvE Gen.prog s
      (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    have := png_flag_eq_zero_evE (saw := 1) (Or.inr rfl) l4
    simpa using this
  have hg : ExS Gen.prog s
      (.ite (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip)
      .normal s :=
    ExS.ite hgate (truthy_boolVal false) ExS.skip
  have hset19 : ExS Gen.prog s
      (.set 19 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28))))))
      .normal { s with locals := s.locals.upd 19 (.int ⟨64, false⟩ (isz + clen)) } := by
    refine ExS.set ?_
    have hc19 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 19)) (.int ⟨64, false⟩ isz) :=
      EvE.cast (EvE.var l19) (crc_evalCast_u64_id isz hisz)
    have hc28 : EvE Gen.prog s (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28))) (.int ⟨64, false⟩ clen) :=
      EvE.cast (EvE.cast (EvE.var l28) (u32_u64_cast clen hclen)) (crc_evalCast_u64_id clen (by omega))
    exact EvE.cast (EvE.bin hc19 hc28 (bin_u64_add isz clen hsum)) (crc_evalCast_u64_id _ (by omega))
  let s1 : State := { s with locals := s.locals.upd 19 (.int ⟨64, false⟩ (isz + clen)) }
  have hset7 : ExS Gen.prog s1 (.set 7 (.const (.int ⟨32, true⟩ 1))) .normal
      { s1 with locals := s1.locals.upd 7 (.int ⟨32, true⟩ 1) } := ExS.set (EvE.const _)
  let s2 : State := { s1 with locals := s1.locals.upd 7 (.int ⟨32, true⟩ 1) }
  refine ⟨s2, ExS.seq hg (ExS.seq hset19 hset7), ?_, ?_, ?_, ?_, ?_⟩
  · simp [s2, s1]
  · simp [s2]
  · intro k hk19 hk7; simp [s2, s1, Locals.upd_ne, hk19, hk7]
  · rfl
  · rfl

/-- tRNS arm: gates 12/13 (false), then `trns_off`, `trns_count`, `saw_trns`. -/
theorem png_trns_arm_exs {s : State} {off clen ct pe sihdr strns sidat : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l6 : s.locals 6 = some (.int ⟨32, true⟩ strns))
    (l7 : s.locals 7 = some (.int ⟨32, true⟩ sidat))
    (l13 : s.locals 13 = some (.int ⟨32, false⟩ ct))
    (l16 : s.locals 16 = some (.int ⟨32, false⟩ pe))
    (hclen : clen < 4294967296) (hct : ct < 4294967296) (hpe : pe < 4294967296)
    (hoff : off + 8 < 18446744073709551616)
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hstrns : strns = 0 ∨ strns = 1)
    (hsidat : sidat = 0 ∨ sidat = 1)
    (hg12 : ¬ (sihdr = 0 ∨ strns ≠ 0 ∨ sidat ≠ 0))
    (hg13 : ¬ (ct = 3 ∧ (pe = 0 ∨ pe < clen))) :
    ∃ s', ExS Gen.prog s
      pngTrnsArm .normal s' ∧
      s'.locals 17 = some (.int ⟨64, false⟩ (off + 8)) ∧
      s'.locals 18 = some (.int ⟨32, false⟩ clen) ∧
      s'.locals 6 = some (.int ⟨32, true⟩ 1) ∧
      (∀ k, k ≠ 17 → k ≠ 18 → k ≠ 6 → s'.locals k = s.locals k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  unfold pngTrnsArm
  have hg12' : EvE Gen.prog s
      (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 6)) (.var 7))
      (boolVal false) := by
    have h := png_trns_order_gate hsihdr hstrns hsidat l4 l6 l7
    have hbf : (sihdr = 0 || strns ≠ 0 || sidat ≠ 0) = false := by
      by_cases h1 : sihdr = 0 <;> by_cases h2 : strns ≠ 0 <;> by_cases h3 : sidat ≠ 0 <;>
        simp [h1, h2, h3] at hg12 ⊢
    rw [hbf] at h
    exact h
  have hg13' : EvE Gen.prog s
      (.land (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3)))
        (.lor (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0)))
             (.bin .gt (some ⟨32, false⟩) (.var 28) (.var 16)))) (boolVal false) := by
    have h := png_trns_size_gate l13 l16 l28 hct hpe hclen
    have hbf : (ct = 3 && (pe = 0 || pe < clen)) = false := by
      by_cases hc : ct = 3 <;> by_cases hp : pe = 0 <;> by_cases hlt : pe < clen <;>
        simp [hc, hp, hlt] at hg13 ⊢
    rw [hbf] at h
    exact h
  have h12 : ExS Gen.prog s
      (.ite (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 6)) (.var 7)) (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip)
      .normal s := ExS.ite hg12' (truthy_boolVal false) ExS.skip
  have h13 : ExS Gen.prog s
      (.ite (.land (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3)))
        (.lor (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0)))
             (.bin .gt (some ⟨32, false⟩) (.var 28) (.var 16)))) (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip)
      .normal s := ExS.ite hg13' (truthy_boolVal false) ExS.skip
  have hset17 : ExS Gen.prog s
      (.set 17 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
      .normal { s with locals := s.locals.upd 17 (.int ⟨64, false⟩ (off + 8)) } := by
    refine ExS.set ?_
    exact EvE.bin (EvE.var l3) (EvE.cast (EvE.const _) (u32_u64_cast 8 (by omega)))
      (bin_u64_add off 8 (by omega))
  let s1 : State := { s with locals := s.locals.upd 17 (.int ⟨64, false⟩ (off + 8)) }
  have l28_1 : s1.locals 28 = some (.int ⟨32, false⟩ clen) := by simpa [s1, Locals.upd_ne] using l28
  have hset18 : ExS Gen.prog s1 (.set 18 (.var 28)) .normal
      { s1 with locals := s1.locals.upd 18 (.int ⟨32, false⟩ clen) } := ExS.set (EvE.var l28_1)
  let s2 : State := { s1 with locals := s1.locals.upd 18 (.int ⟨32, false⟩ clen) }
  have hset6 : ExS Gen.prog s2 (.set 6 (.const (.int ⟨32, true⟩ 1))) .normal
      { s2 with locals := s2.locals.upd 6 (.int ⟨32, true⟩ 1) } := ExS.set (EvE.const _)
  let s3 : State := { s2 with locals := s2.locals.upd 6 (.int ⟨32, true⟩ 1) }
  refine ⟨s3, ExS.seq h12 (ExS.seq h13 (ExS.seq hset17 (ExS.seq hset18 hset6))),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s3, s2, s1]
  · simp [s3, s2]
  · simp [s3]
  · intro k hk17 hk18 hk6; simp [s3, s2, s1, Locals.upd_ne, hk17, hk18, hk6]
  · rfl
  · rfl
/-- CgBI arm: gate 11 (false), then `is_cgbi := 1`. -/
theorem png_cgbi_arm_exs {s : State} {sihdr scgbi : Nat}
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l9 : s.locals 9 = some (.int ⟨32, true⟩ scgbi))
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hscgbi : scgbi = 0 ∨ scgbi = 1)
    (hg : sihdr = 0 ∧ scgbi = 0) :
    ∃ s', ExS Gen.prog s
      (.seq (.ite (.lor (.var 4) (.var 9)) (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip)
        (.set 9 (.const (.int ⟨32, true⟩ 1))))
      .normal s' ∧
      s'.locals 9 = some (.int ⟨32, true⟩ 1) ∧
      (∀ k, k ≠ 9 → s'.locals k = s.locals k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hgate : EvE Gen.prog s (.lor (.var 4) (.var 9)) (boolVal false) := by
    have h := png_cgbi_gate hsihdr hscgbi l4 l9
    have hbf : (sihdr ≠ 0 || scgbi ≠ 0) = false := by simp [hg.1, hg.2]
    rw [hbf] at h
    exact h
  have hg' : ExS Gen.prog s (.ite (.lor (.var 4) (.var 9)) (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) .normal s :=
    ExS.ite hgate (truthy_boolVal false) ExS.skip
  have hset : ExS Gen.prog s (.set 9 (.const (.int ⟨32, true⟩ 1))) .normal
      { s with locals := s.locals.upd 9 (.int ⟨32, true⟩ 1) } := ExS.set (EvE.const _)
  refine ⟨_, ExS.seq hg' hset, ?_, ?_, rfl, rfl⟩
  · simp
  · intro k hk9; simp [Locals.upd_ne, hk9]

/-- IEND arm: gate 16 (false), then `saw_iend := 1` and `break`. -/
theorem png_iend_arm_exs {s : State} {clen : Nat}
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hclen : clen < 4294967296) (hg : clen = 0) :
    ∃ s', ExS Gen.prog s
      (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 16)))) .skip)
        (.seq (.set 8 (.const (.int ⟨32, true⟩ 1))) .brk))
      .brk s' ∧
      s'.locals 8 = some (.int ⟨32, true⟩ 1) ∧
      (∀ k, k ≠ 8 → s'.locals k = s.locals k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hgate : EvE Gen.prog s
      (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0))) (boolVal false) := by
    have h := png_iend_gate l28 hclen
    have hbf : (clen ≠ 0) = false := by simp [hg]
    subst hg
    simpa using h
  have hg' : ExS Gen.prog s
      (.ite (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 16)))) .skip)
      .normal s := ExS.ite hgate (truthy_boolVal false) ExS.skip
  have hset : ExS Gen.prog s (.set 8 (.const (.int ⟨32, true⟩ 1))) .normal
      { s with locals := s.locals.upd 8 (.int ⟨32, true⟩ 1) } := ExS.set (EvE.const _)
  refine ⟨_, ExS.seq hg' (ExS.seq hset ExS.brk), ?_, ?_, rfl, rfl⟩
  · simp
  · intro k hk8; simp [Locals.upd_ne, hk8]

/-- Frame condition for a chain of `locals.upd`s: a local outside the touched
    set is unchanged.  Each `upd` step is discharged by `Locals.upd_ne`. -/
theorem png_frame_one {s s' : State} {i : Nat} {v : Val}
    (h : s' = { s with locals := s.locals.upd i v }) {k : Nat} (hk : k ≠ i) :
    s'.locals k = s.locals k := by
  subst h; simp [Locals.upd_ne _ _ hk]

/-- If `s'` is `s` with locals from a list of updates, any `k` not in the list
    is unchanged.  Stated as a fold so arm lemmas can use it directly. -/
theorem png_frame_fold : ∀ (s : State) (ups : List (Nat × Val)) {k : Nat},
    (∀ p ∈ ups, k ≠ p.1) →
    (ups.foldl (fun (st : State) p => { st with locals := st.locals.upd p.1 p.2 }) s).locals k
      = s.locals k
  | _, [], _, _ => rfl
  | s, (i, v) :: rest, k, hk => by
    simp only [List.foldl_cons]
    have h1 : k ≠ i := hk (i, v) (List.mem_cons_self ..)
    have ih : (rest.foldl (fun (st : State) p => { st with locals := st.locals.upd p.1 p.2 })
        { s with locals := s.locals.upd i v }).locals k = ({ s with locals := s.locals.upd i v }).locals k :=
      png_frame_fold _ rest (k := k) (fun p hp => hk p (List.mem_cons_of_mem _ hp))
    rw [ih]
    simp [Locals.upd_ne _ _ h1]
/-- If the IHDR kind test is true, the dispatch takes the IHDR branch. -/
theorem png_dispatch_ihdr {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 8 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hk : (d.drop (off + 4)).take 4 = cIHDR) :
    EvE Gen.prog s (pngKindTest 73 72 68 82) (boolVal true) := by
  have h := png_kind_bridge hm ho hlen l0 l3 73 72 68 82
    (by decide) (by decide) (by decide) (by decide)
  rw [show ([Nat.toUInt8 73, Nat.toUInt8 72, Nat.toUInt8 68, Nat.toUInt8 82] : List UInt8)
      = cIHDR from rfl] at h
  rw [hk] at h
  simpa using h

/-- Chunk head gates all pass (the negations of error codes 2 and 3). -/
def PngHeadOK (d : List UInt8) (size off : Nat) : Prop :=
  off + 12 ≤ size ∧
  ¬ (off + (8 + rd32be d off + 4) > size) ∧
  ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)

/-- If the head gates pass and the dispatch errors with `e`, the walk returns `e`. -/
theorem pngHeaderLoop_err (n : Nat) (d : List UInt8) (size off : Nat) (st : PngSt) (e : Nat)
    (hok : PngHeadOK d size off)
    (hstep : pngStep d ⟨(d.drop (off + 4)).take 4, off + 8, rd32be d off⟩ st = .error e) :
    pngHeaderLoop (n + 1) d size off st = .error e := by
  obtain ⟨h1, h2, h3⟩ := hok
  rw [pngHeaderLoop.eq_2, if_pos h1, if_neg h2, if_neg h3]
  simp only [hstep]

/-- If the head gates pass, the dispatch succeeds and the chunk is not IEND, the
    walk recurses. -/
theorem pngHeaderLoop_cont (n : Nat) (d : List UInt8) (size off : Nat) (st st' : PngSt)
    (hok : PngHeadOK d size off)
    (hstep : pngStep d ⟨(d.drop (off + 4)).take 4, off + 8, rd32be d off⟩ st = .ok st')
    (hne : (d.drop (off + 4)).take 4 ≠ cIEND) :
    pngHeaderLoop (n + 1) d size off st
      = pngHeaderLoop n d size (off + (8 + rd32be d off + 4)) st' := by
  obtain ⟨h1, h2, h3⟩ := hok
  rw [pngHeaderLoop.eq_2, if_pos h1, if_neg h2, if_neg h3]
  simp only [hstep]
  rw [if_neg]
  intro h; exact hne (by rw [h]; unfold cIEND; rfl)

/-- If the head gates pass, the dispatch succeeds and the chunk is IEND, the
    walk returns `st'`. -/
theorem pngHeaderLoop_iend (n : Nat) (d : List UInt8) (size off : Nat) (st st' : PngSt)
    (hok : PngHeadOK d size off)
    (hstep : pngStep d ⟨(d.drop (off + 4)).take 4, off + 8, rd32be d off⟩ st = .ok st')
    (hk : (d.drop (off + 4)).take 4 = cIEND) :
    pngHeaderLoop (n + 1) d size off st = .ok st' := by
  obtain ⟨h1, h2, h3⟩ := hok
  rw [pngHeaderLoop.eq_2, if_pos h1, if_neg h2, if_neg h3]
  simp only [hstep]
  rw [hk]
  rw [if_pos (show (cIEND = ([73, 69, 78, 68] : List UInt8)) from by unfold cIEND; rfl)]

/-- The `clen`/`total` prologue only: `clen := read_u32be(&bytes[off])` and
    `total := 8 + clen + 4`. -/
theorem png_clen_total_exS {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (h4 : off + 4 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off)) :
    ∃ s2, ExS Gen.prog s
      (.seq (.set 28 (.call 4 [(.index (.var 0) (.var 3) 1)]))
        (.set 29 (.bin .add (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))
            (.cast ⟨64, false⟩ (.var 28)))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))))
      .normal s2 ∧
      s2.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) ∧
      s2.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) ∧
      (∀ k, k ≠ 28 → k ≠ 29 → s2.locals k = s.locals k) ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  have hclen : rd32be d off < 4294967296 := by have := rd32be_lt d off; omega
  have hset28 := png_clen_set_exS hm h4 hlen l0 l3
  let s1 : State := { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) }
  have l28_1 : s1.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) := by simp [s1]
  have hset29 := png_total_set_exS l28_1 hclen
  let s2 : State := { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) }
  refine ⟨s2, ExS.seq hset28 hset29, ?_, ?_, ?_, ?_, ?_⟩
  · show s2.locals 28 = some (Val.int ⟨32, false⟩ (rd32be d off)); simp [s2, s1]
  · show s2.locals 29 = some (Val.int ⟨64, false⟩ (8 + rd32be d off + 4)); simp [s2]
  · intro k hk28 hk29
    simp [s2, s1, Locals.upd_ne, hk28, hk29]
  · rfl
  · rfl
/-- Guard false ⇒ the loop breaks normally, leaving the state untouched. -/
theorem png_loop_guard_false {s : State} {off size : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (h : off + 12 < 18446744073709551616)
    (hfalse : ¬ (off + 12 ≤ size)) :
    ExS Gen.prog s Gen.ni_png_header_loop0 .normal s := by
  have hcond := png_loop_guard_evE l3 l1 h
  have ht : truthy (boolVal (decide (off + 12 ≤ size))) = .ok false := by
    rw [truthy_boolVal]; simp [hfalse]
  exact ExS.loop_brk (ExS.ite hcond ht ExS.brk)

/-- The offset advance `off := (u64)off + (u64)total`. -/
theorem png_off_advance {s : State} {off total : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l29 : s.locals 29 = some (.int ⟨64, false⟩ total))
    (h : off + total < 18446744073709551616) :
    ExS Gen.prog s
      (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3))
        (.cast ⟨64, false⟩ (.var 29)))))
      .normal { s with locals := s.locals.upd 3 (.int ⟨64, false⟩ (off + total)) } := by
  refine ExS.set ?_
  have hc3 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ off) :=
    EvE.cast (EvE.var l3) (crc_evalCast_u64_id off (by omega))
  have hc29 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 29)) (.int ⟨64, false⟩ total) :=
    EvE.cast (EvE.var l29) (crc_evalCast_u64_id total (by omega))
  exact EvE.cast (EvE.bin hc3 hc29 (bin_u64_add off total h)) (crc_evalCast_u64_id _ (by omega))

/-- One full non-truncating, CRC-passing chunk head: `clen`, `total`, both gates
    false, so the body continues. -/
theorem png_head_ok_exS {s : State} {bd off size : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (h4 : off + 4 ≤ d.length) (hsz : size ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (hdlen : off + 8 + rd32be d off + 4 ≤ d.length)
    (h2 : ¬ (size < off + (8 + rd32be d off + 4)))
    (h3 : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s2, ExS Gen.prog s
      (.seq (.set 28 (.call 4 [(.index (.var 0) (.var 3) 1)]))
        (.seq (.set 29 (.bin .add (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))
              (.cast ⟨64, false⟩ (.var 28)))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))))
          (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.var 29)) (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 2)))) .skip)
            (.ite (.bin .ne (some ⟨32, false⟩) (.call 29 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1), (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 28)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))]) (.call 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (.cast ⟨64, false⟩ (.var 28))) 1)])) (.ret (some (.const (.int ⟨32, true⟩ 3)))) .skip))))
      .normal s2 ∧
      s2.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) ∧
      s2.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) ∧
      (∀ k, k ≠ 28 → k ≠ 29 → s2.locals k = s.locals k) ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  have hclen : rd32be d off < 4294967296 := by have := rd32be_lt d off; omega
  have hset28 := png_clen_set_exS hm h4 hlen l0 l3
  let s1 : State := { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) }
  have l28_1 : s1.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) := by simp [s1]
  have hset29 := png_total_set_exS l28_1 hclen
  let s2 : State := { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) }
  have l3_2 : s2.locals 3 = some (.int ⟨64, false⟩ off) := by simp [s2, s1, Locals.upd_ne]; exact l3
  have l1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) := by simp [s2, s1, Locals.upd_ne]; exact l1
  have l0_2 : s2.locals 0 = some (.ptr bd 0) := by simp [s2, s1, Locals.upd_ne]; exact l0
  have hmem2 : s2.mem bd = some d := by simp [s2, s1]; exact hm
  have h29_2 : s2.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) := by simp [s2]
  have htrunc : EvE Gen.prog s2
      (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.var 29)) (.var 1))
      (boolVal false) := by
    have hh := png_trunc_evE l3_2 h29_2 l1_2 (by omega)
    rw [show decide (size < off + (8 + rd32be d off + 4)) = false from by simp [h2]] at hh
    exact hh
  have ht' : ExS Gen.prog s2
      (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.var 29)) (.var 1))
        (.ret (some (.const (.int ⟨32, true⟩ 2)))) .skip) .normal s2 :=
    ExS.ite htrunc (truthy_boolVal false) ExS.skip
  have hcrcE : EvE Gen.prog s2
      (.bin .ne (some ⟨32, false⟩) (.call 29 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1), (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 28)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))]) (.call 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (.cast ⟨64, false⟩ (.var 28))) 1)]))
      (boolVal false) := by
    have hh := png_crc_gate_evE hmem2 hcrc (by omega) l0_2 l3_2 l28_1 (by omega) hdlen
    rw [show decide (pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) ≠ rd32be d (off + 8 + rd32be d off)) = false from by
      by_cases hc : pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) ≠ rd32be d (off + 8 + rd32be d off)
      · exact absurd (by simp [bne_iff_ne, hc]) h3
      · simp [hc]] at hh
    exact hh
  have hcrc' : ExS Gen.prog s2
      (.ite (.bin .ne (some ⟨32, false⟩) (.call 29 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1), (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 28)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))]) (.call 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (.cast ⟨64, false⟩ (.var 28))) 1)]))
        (.ret (some (.const (.int ⟨32, true⟩ 3)))) .skip) .normal s2 :=
    ExS.ite hcrcE (truthy_boolVal false) ExS.skip
  refine ⟨s2, ExS.seq hset28 (ExS.seq hset29 (ExS.seq ht' hcrc')), ?_, ?_, ?_, ?_, ?_⟩
  · simp [s2, s1]
  · simp [s2]
  · intro k hk28 hk29; simp [s2, s1, Locals.upd_ne, hk28, hk29]
  · rfl
  · rfl


/-- IHDR gate 4 (`saw_ihdr || clen != 13`), taken as false. -/
theorem png_ihdr_gate4_exS {s : State} {clen saw : Nat}
    (hsaw : saw = 0 ∨ saw = 1) (hsaw0 : saw = 0)
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ saw))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hclen : clen < 4294967296) (hclen13 : clen = 13) :
    ExS Gen.prog s
      (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip)
      .normal s := by
  have hgate : EvE Gen.prog s
      (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13))))
      (boolVal false) := by
    have h := png_ihdr_clen_gate hsaw l4 l28 hclen
    subst hsaw0
    have hbf : ((0 ≠ 0) || (clen ≠ 13)) = false := by simp [hclen13]
    rw [hbf] at h
    exact h
  exact ExS.ite hgate (truthy_boolVal false) ExS.skip



/-- The full IHDR dispatch branch: gate 4 (false), then `pngIhdrArm`. -/
theorem png_ihdr_dispatch_exs {s : State} {bd off clen : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (ho : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ 0))
    (hclen : clen < 4294967296) (hclen13 : clen = 13)
    (hdimW : rd32be d (off + 8) ≠ 0) (hdimH : rd32be d (off + 12) ≠ 0)
    (hmeth : byteAt d (off + 18) = 0 ∧ byteAt d (off + 19) = 0)
    (hinter : ¬ (byteAt d (off + 20) ≠ 0 ∧ byteAt d (off + 20) ≠ 1)) :
    ∃ s', ExS Gen.prog s
      (.seq (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip)
        pngIhdrArm) .normal s' := by
  obtain ⟨s1, harm, _⟩ := png_ihdr_arm_exs hm hlen ho l0 l3 hdimW hdimH hmeth hinter
  exact ⟨s1, ExS.seq (png_ihdr_gate4_exS (saw := 0) (Or.inl rfl) rfl l4 l28 hclen hclen13) harm⟩


/-- The generated loop body's taken chain (`set 28`; `set 29`; trunc gate; CRC
    gate; dispatch; advance), named so the refinement proof never re-writes the
    11 KB literal.  `pngBody_eq` shows it is exactly the generated body. -/
def pngBody : Stmt :=
  (.seq (.set 28 (.call 4 [(.index (.var 0) (.var 3) 1)])) (.seq (.set 29 (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))) (.cast ⟨64, false⟩ (.var 28))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.var 29)) (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 2)))) .skip) (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.call 29 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1) , (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 28)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))]) (.call 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (.cast ⟨64, false⟩ (.var 28))) 1)])) (.ret (some (.const (.int ⟨32, true⟩ 3)))) .skip) (.seq (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 72)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 82)))) (.seq (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip) (.seq (.call (some 10) 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) 1)]) (.seq (.call (some 11) 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12)))) 1)]) (.seq (.set 12 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 16)))) 1)))) (.seq (.set 13 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 17)))) 1)))) (.seq (.ite (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0))) (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip) (.seq (.ite (.lor (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 18)))) 1))) (.const (.int ⟨32, false⟩ 0))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 19)))) 1))) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 6)))) .skip) (.seq (.ite (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1))) (.const (.int ⟨32, false⟩ 0))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1))) (.const (.int ⟨32, false⟩ 1)))) (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip) (.seq (.set 14 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1)))) (.set 4 (.const (.int ⟨32, true⟩ 1)))))))))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 80))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 76)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 84)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 69)))) (.seq (.ite (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 5)) (.var 7)) (.bin .eq (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0)))) (.bin .ne (some ⟨32, false⟩) (.bin .mod (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3))) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 8)))) .skip) (.seq (.ite (.land (.land (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2))) (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3)))) (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 6)))) (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip) (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.bin .div (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3))) (.const (.int ⟨32, false⟩ 256))) (.ret (some (.const (.int ⟨32, true⟩ 10)))) .skip) (.seq (.set 15 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) (.seq (.set 16 (.bin .div (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3)))) (.set 5 (.const (.int ⟨32, true⟩ 1)))))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 67))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 103)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 66)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 73)))) (.seq (.ite (.lor (.var 4) (.var 9)) (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) (.set 9 (.const (.int ⟨32, true⟩ 1)))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 116))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 82)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 78)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 83)))) (.seq (.ite (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 6)) (.var 7)) (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip) (.seq (.ite (.land (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3))) (.lor (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (.bin .gt (some ⟨32, false⟩) (.var 28) (.var 16)))) (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip) (.seq (.set 17 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) (.seq (.set 18 (.var 28)) (.set 6 (.const (.int ⟨32, true⟩ 1))))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 65)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 84)))) (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip) (.seq (.set 19 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28)))))) (.set 7 (.const (.int ⟨32, true⟩ 1))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 69)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 78)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 16)))) .skip) (.seq (.set 8 (.const (.int ⟨32, true⟩ 1))) .brk)) .skip)))))) (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.var 29))))))))))

/-- `pngBody` is the generated loop body's taken chain, wrapped in the guard
    `ite` and the `loop`. -/
theorem pngLoop0_eq :
    Gen.ni_png_header_loop0
      = .loop (.ite (.bin .le (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12))))
            (.var 1)) pngBody .brk) .skip := by
  unfold pngBody
  rfl

/-- Loop-body piece: `set 28 := ni_read_u32be(&bytes[off])`. -/
def pngB28 : Stmt :=
  (.set 28 (.call 4 [(.index (.var 0) (.var 3) 1)]))

/-- Loop-body piece: `set 29 := 8 + clen + 4`. -/
def pngB29 : Stmt :=
  (.set 29 (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))) (.cast ⟨64, false⟩ (.var 28))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))))

/-- Loop-body piece: truncation gate (code 2). -/
def pngBTrunc : Stmt :=
  (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.var 29)) (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 2)))) .skip)

/-- Loop-body piece: CRC gate (code 3). -/
def pngBCrc : Stmt :=
  (.ite (.bin .ne (some ⟨32, false⟩) (.call 29 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1) , (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 28)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))]) (.call 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) (.cast ⟨64, false⟩ (.var 28))) 1)])) (.ret (some (.const (.int ⟨32, true⟩ 3)))) .skip)

/-- Loop-body piece: the six-way kind dispatch. -/
def pngBDispatch : Stmt :=
  (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 72)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 82)))) (.seq (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip) (.seq (.call (some 10) 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) 1)]) (.seq (.call (some 11) 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12)))) 1)]) (.seq (.set 12 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 16)))) 1)))) (.seq (.set 13 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 17)))) 1)))) (.seq (.ite (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0))) (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip) (.seq (.ite (.lor (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 18)))) 1))) (.const (.int ⟨32, false⟩ 0))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 19)))) 1))) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 6)))) .skip) (.seq (.ite (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1))) (.const (.int ⟨32, false⟩ 0))) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1))) (.const (.int ⟨32, false⟩ 1)))) (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip) (.seq (.set 14 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1)))) (.set 4 (.const (.int ⟨32, true⟩ 1)))))))))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 80))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 76)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 84)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 69)))) (.seq (.ite (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 5)) (.var 7)) (.bin .eq (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0)))) (.bin .ne (some ⟨32, false⟩) (.bin .mod (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3))) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 8)))) .skip) (.seq (.ite (.land (.land (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2))) (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3)))) (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 6)))) (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip) (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.bin .div (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3))) (.const (.int ⟨32, false⟩ 256))) (.ret (some (.const (.int ⟨32, true⟩ 10)))) .skip) (.seq (.set 15 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) (.seq (.set 16 (.bin .div (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3)))) (.set 5 (.const (.int ⟨32, true⟩ 1)))))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 67))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 103)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 66)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 73)))) (.seq (.ite (.lor (.var 4) (.var 9)) (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) (.set 9 (.const (.int ⟨32, true⟩ 1)))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 116))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 82)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 78)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 83)))) (.seq (.ite (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 6)) (.var 7)) (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip) (.seq (.ite (.land (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3))) (.lor (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (.bin .gt (some ⟨32, false⟩) (.var 28) (.var 16)))) (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip) (.seq (.set 17 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) (.seq (.set 18 (.var 28)) (.set 6 (.const (.int ⟨32, true⟩ 1))))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 65)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 84)))) (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip) (.seq (.set 19 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28)))))) (.set 7 (.const (.int ⟨32, true⟩ 1))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 69)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 78)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 16)))) .skip) (.seq (.set 8 (.const (.int ⟨32, true⟩ 1))) .brk)) .skip))))))

/-- Loop-body piece: `set 3 := off + total`. -/
def pngBAdv : Stmt :=
  (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.var 29)))))

/-- The loop body is the six named pieces, right-nested. -/
theorem pngBody_eq :
    pngBody = .seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))) := by
  unfold pngBody pngB28 pngB29 pngBTrunc pngBCrc pngBDispatch pngBAdv
  rfl

/-- The generated loop body, as guard `ite` around the pieces. -/
def pngLoopBody : Stmt :=
  .loop (.ite (.bin .le (some ⟨64, false⟩)
    (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12))))
    (.var 1)) pngBody .brk) .skip

theorem pngLoop0_eq_loop : Gen.ni_png_header_loop0 = pngLoopBody := by
  simp only [pngLoopBody, pngLoop0_eq]

/-- The first two pieces: clen and total. -/
theorem pngB28_29_exS {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (h4 : off + 4 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off)) :
    ∃ s2, ExS Gen.prog s (.seq pngB28 pngB29) .normal s2 ∧
      s2.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) ∧
      s2.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) ∧
      s2.locals 3 = some (.int ⟨64, false⟩ off) ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  have hclen : rd32be d off < 4294967296 := by have := rd32be_lt d off; omega
  have h28 : ExS Gen.prog s pngB28 .normal
      { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) } := by
    unfold pngB28; exact png_clen_set_exS hm h4 hlen l0 l3
  let s1 : State := { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) }
  have l28_1 : s1.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) := by simp [s1]
  have h29 : ExS Gen.prog s1 pngB29 .normal
      { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) } := by
    unfold pngB29; exact png_total_set_exS l28_1 hclen
  let s2 : State := { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) }
  refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h28 h29
  · show s2.locals 28 = _; simp [s2, s1]
  · show s2.locals 29 = _; simp [s2]
  · show s2.locals 3 = _; simp [s2, s1, Locals.upd_ne]; exact l3
  · rfl
  · rfl

/-- The truncation gate (`pngBTrunc`) taken as false (no truncation). -/
theorem pngBTrunc_exS {s : State} {off size total : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l29 : s.locals 29 = some (.int ⟨64, false⟩ total))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (h : off + total < 18446744073709551616)
    (hnt : ¬ (size < off + total)) :
    ExS Gen.prog s pngBTrunc .normal s := by
  unfold pngBTrunc
  have hc := png_trunc_evE l3 l29 l1 h
  have ht : truthy (boolVal (decide (size < off + total))) = .ok false := by
    rw [truthy_boolVal]; simp [hnt]
  exact ExS.ite hc ht ExS.skip

/-- The truncation gate taken true (code 2). -/
theorem pngBTrunc_ret {s : State} {off size total : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l29 : s.locals 29 = some (.int ⟨64, false⟩ total))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (h : off + total < 18446744073709551616)
    (htr : size < off + total) :
    ExS Gen.prog s pngBTrunc (.ret (some (.int ⟨32, true⟩ 2))) s := by
  unfold pngBTrunc
  have hc := png_trunc_evE l3 l29 l1 h
  have ht : truthy (boolVal (decide (size < off + total))) = .ok true := by
    rw [truthy_boolVal]; simp [htr]
  exact ExS.ite hc ht (ExS.ret (EvE.const _))

/-- The CRC gate (`pngBCrc`) as false (CRC matches), via the offset CRC theorem. -/
theorem pngBCrc_exS {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)))
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (hdlen : off + 8 + rd32be d off + 4 ≤ d.length)
    (hok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ExS Gen.prog s pngBCrc .normal s := by
  unfold pngBCrc
  have hclen : rd32be d off < 4294967296 := by have := rd32be_lt d off; omega
  have hc := png_crc_gate_evE hm hcrc hlen l0 l3 l28 hclen hdlen
  have hbf : (pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = false := by
    by_cases hc' : pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) = rd32be d (off + 8 + rd32be d off)
    · simp [bne_iff_ne, hc']
    · exact absurd (by simp [bne_iff_ne, hc']) hok
  rw [show decide (pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) ≠ rd32be d (off + 8 + rd32be d off)) = false from by
    by_cases hc' : pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) = rd32be d (off + 8 + rd32be d off)
    · simp [hc']
    · exact absurd hc' (by simpa [bne_iff_ne] using hbf)] at hc
  exact ExS.ite hc (truthy_boolVal false) ExS.skip

/-- If the chunk kind is not the literal quadruple, its kind test is false. -/
theorem kindtest_false_of_ne {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 8 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (hne : ((d.drop (off + 4)).take 4) ≠ ([Nat.toUInt8 b0, Nat.toUInt8 b1, Nat.toUInt8 b2, Nat.toUInt8 b3] : List UInt8)) :
    EvE Gen.prog s (pngKindTest b0 b1 b2 b3) (boolVal false) := by
  have h := png_kind_bridge hm ho hlen l0 l3 b0 b1 b2 b3 h0 h1 h2 h3
  rw [show decide ((d.drop (off + 4)).take 4 = [Nat.toUInt8 b0, Nat.toUInt8 b1, Nat.toUInt8 b2, Nat.toUInt8 b3]) = false from by
    by_cases hc : ((d.drop (off + 4)).take 4) = [Nat.toUInt8 b0, Nat.toUInt8 b1, Nat.toUInt8 b2, Nat.toUInt8 b3]
    · exact absurd hc hne
    · simp [hc]] at h
  exact h

/-- The dispatch takes the IHDR branch when the chunk kind is IHDR. -/
theorem pngBDispatch_ihdr_exS {s : State} {bd off clen : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 8 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hk : (d.drop (off + 4)).take 4 = cIHDR)
    (hbody : ExS Gen.prog s (.seq (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip) pngIhdrArm) r s') :
    ExS Gen.prog s pngBDispatch r s' := by
  have hkE : EvE Gen.prog s (pngKindTest 73 72 68 82) (boolVal true) :=
    png_dispatch_ihdr hm ho hlen l0 l3 hk
  rw [show pngBDispatch = .ite (pngKindTest 73 72 68 82)
      (.seq (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip) pngIhdrArm) _ from rfl]
  exact ExS.ite hkE (truthy_boolVal true) hbody

theorem pngIhdrMatch {off : Nat} {st : PngSt} {s s' : State} {d : List UInt8}
    (h : PngLocalsMatch off st s)
    (h4 : s'.locals 4 = some (.int ⟨32, true⟩ 1))
    (h10 : s'.locals 10 = some (.int ⟨32, false⟩ (rd32be d (off + 8))))
    (h11 : s'.locals 11 = some (.int ⟨32, false⟩ (rd32be d (off + 12))))
    (h12 : s'.locals 12 = some (.int ⟨32, false⟩ (byteAt d (off + 16))))
    (h13 : s'.locals 13 = some (.int ⟨32, false⟩ (byteAt d (off + 17))))
    (h14 : s'.locals 14 = some (.int ⟨32, false⟩ (byteAt d (off + 20))))
    (hfr : ∀ k, k ≠ 4 → k ≠ 10 → k ≠ 11 → k ≠ 12 → k ≠ 13 → k ≠ 14 → k ≠ 28 → k ≠ 29 → s'.locals k = s.locals k) :
    PngLocalsMatch off (pngIhdrSt d off st) s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h10, h11, h12, h13, h14, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.loff
  · rw [h4]
    rfl
  · rw [hfr 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.sawPlte
  · rw [hfr 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.sawTrns
  · rw [hfr 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.sawIdat
  · rw [hfr 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.sawIend
  · rw [hfr 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.isCgbi
  · rw [hfr 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.palOff
  · rw [hfr 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.palEntries
  · rw [hfr 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.trnsOff
  · rw [hfr 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.trnsCount
  · rw [hfr 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.idatSize

theorem pngAdvanceMatch {off tot : Nat} {st : PngSt} {s s' : State}
    (h : PngLocalsMatch off st s)
    (e : s'.locals 3 = some (.int ⟨64, false⟩ tot))
    (hfr : ∀ k, k ≠ 3 → s'.locals k = s.locals k) :
    PngLocalsMatch tot st s' := by
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [hfr _ (by omega)]; exact h.sawIhdr)
    | (rw [hfr _ (by omega)]; exact h.sawPlte)
    | (rw [hfr _ (by omega)]; exact h.sawTrns)
    | (rw [hfr _ (by omega)]; exact h.sawIdat)
    | (rw [hfr _ (by omega)]; exact h.sawIend)
    | (rw [hfr _ (by omega)]; exact h.isCgbi)
    | (rw [hfr _ (by omega)]; exact h.width)
    | (rw [hfr _ (by omega)]; exact h.height)
    | (rw [hfr _ (by omega)]; exact h.bitDepth)
    | (rw [hfr _ (by omega)]; exact h.colorType)
    | (rw [hfr _ (by omega)]; exact h.interlace)
    | (rw [hfr _ (by omega)]; exact h.palOff)
    | (rw [hfr _ (by omega)]; exact h.palEntries)
    | (rw [hfr _ (by omega)]; exact h.trnsOff)
    | (rw [hfr _ (by omega)]; exact h.trnsCount)
    | (rw [hfr _ (by omega)]; exact h.idatSize)

/-- One complete non-IEND iteration of the PNG chunk loop where the chunk is
    IHDR: head passes, dispatch takes the IHDR branch, the arm stores its
    fields, and `off` advances.  This is the template for the other five kinds. -/
theorem pngBody_ihdr_exS {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (ho21 : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIHDR)
    (hsaw : st.sawIhdr = false) (hclen13 : rd32be d off = 13)
    (hdimW : rd32be d (off + 8) ≠ 0) (hdimH : rd32be d (off + 12) ≠ 0)
    (hmeth : byteAt d (off + 18) = 0 ∧ byteAt d (off + 19) = 0)
    (hinter : ¬ (byteAt d (off + 20) ≠ 0 ∧ byteAt d (off + 20) ≠ 1))
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hoff : off + (8 + rd32be d off + 4) < 18446744073709551616) :
    ∃ s', ExS Gen.prog s pngBody .normal s' ∧
      PngLocalsMatch (off + (8 + rd32be d off + 4)) (pngIhdrSt d off st) s' ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 := by
  have hclen : rd32be d off < 4294967296 := by have := rd32be_lt d off; omega
  have h28 : ExS Gen.prog s pngB28 .normal
      { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) } := by
    unfold pngB28; exact png_clen_set_exS hm h4 hlen l0 match_.loff
  let s1 : State := { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) }
  have l28_1 : s1.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) := by simp [s1]
  have h29 : ExS Gen.prog s1 pngB29 .normal
      { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) } := by
    unfold pngB29; exact png_total_set_exS l28_1 hclen
  let s2 : State := { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) }
  have l0_2 : s2.locals 0 = some (.ptr bd 0) := by simp [s2, s1, Locals.upd_ne]; exact l0
  have l1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) := by simp [s2, s1, Locals.upd_ne]; exact l1
  have l3_2 : s2.locals 3 = some (.int ⟨64, false⟩ off) := by
    rw [show s2.locals 3 = s.locals 3 from by simp [s2, s1, Locals.upd_ne]]; exact match_.loff
  have l28_2 : s2.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) := by simp [s2, s1, Locals.upd_ne]
  have l29_2 : s2.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) := by simp [s2]
  have hmem2 : s2.mem bd = some d := by simp [s2, s1]; exact hm
  have htrunc : ExS Gen.prog s2 pngBTrunc .normal s2 :=
    pngBTrunc_exS l3_2 l29_2 l1_2 (by omega) hnt
  have hcrcE : ExS Gen.prog s2 pngBCrc .normal s2 :=
    pngBCrc_exS hmem2 hlen l0_2 l3_2 l28_2 hcrc (by omega) hcrcok
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 0) := by
    rw [show s2.locals 4 = s.locals 4 from by simp [s2, s1, Locals.upd_ne]]
    rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 0 from by simp [hsaw]]
  have hgate4 : ExS Gen.prog s2 (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip) .normal s2 :=
    png_ihdr_gate4_exS (saw := 0) (Or.inl rfl) rfl l4_2 l28_2 hclen hclen13
  obtain ⟨s6, harmExB, h10, h11, h12, h13, h14, h4b, hfr, hmem6, hro6⟩ :=
    png_ihdr_arm_exs hmem2 hlen ho21 l0_2 l3_2 hdimW hdimH hmeth hinter
  have harmEx := ExS.seq hgate4 harmExB
  have hdisp : ExS Gen.prog s2 pngBDispatch .normal s6 :=
    pngBDispatch_ihdr_exS (clen := rd32be d off) hmem2 (by omega) hlen l0_2 l3_2 hk harmEx
  have hfr' : ∀ k, k ≠ 4 → k ≠ 10 → k ≠ 11 → k ≠ 12 → k ≠ 13 → k ≠ 14 →
      k ≠ 28 → k ≠ 29 → s6.locals k = s.locals k := by
    intro k a b c dd e f g h
    rw [hfr k a b c dd e f]
    simp only [s2, s1, Locals.upd]
    simp [g, h]
  have hmatch6 : PngLocalsMatch off (pngIhdrSt d off st) s6 :=
    pngIhdrMatch match_ h4b h10 h11 h12 h13 h14 hfr'
  have l3_6 : s6.locals 3 = some (.int ⟨64, false⟩ off) := by
    rw [hfr 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact match_.loff
  have l29_6 : s6.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) := by
    rw [hfr 29 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l29_2
  have hadv : ExS Gen.prog s6 pngBAdv .normal
      { s6 with locals := s6.locals.upd 3 (.int ⟨64, false⟩ (off + (8 + rd32be d off + 4))) } := by
    unfold pngBAdv; exact png_off_advance l3_6 l29_6 hoff
  let s7 : State := { s6 with locals := s6.locals.upd 3 (.int ⟨64, false⟩ (off + (8 + rd32be d off + 4))) }
  have hmatch7 : PngLocalsMatch (off + (8 + rd32be d off + 4)) (pngIhdrSt d off st) s7 := by
    refine pngAdvanceMatch hmatch6 ?_ ?_
    · simp [s7]
    · intro k hk3; simp [s7, Locals.upd_ne, hk3]
  refine ⟨s7, ?_, hmatch7, ?_, ?_, ?_, ?_⟩
  · -- the whole body
    have := ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq hdisp hadv))))
    simpa [pngBody_eq] using this
  · show s7.mem = s.mem
    unfold s7; rw [hmem6]
  · show s7.ro = false
    unfold s7; rw [hro6]; simp [s2, s1]; exact hro
  · show s7.locals 0 = s.locals 0
    unfold s7; simp [Locals.upd_ne]; rw [hfr 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp [s2, s1, Locals.upd_ne, l0]
  · show s7.locals 1 = s.locals 1
    unfold s7; simp [Locals.upd_ne]; rw [hfr 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp [s2, s1, Locals.upd_ne, l1]

/-- The dispatch chain from the PLTE test onward. -/
def pngDPlte : Stmt :=
  (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 80))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 76)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 84)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 69)))) (.seq (.ite (.lor (.lor (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 5)) (.var 7)) (.bin .eq (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0)))) (.bin .ne (some ⟨32, false⟩) (.bin .mod (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3))) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 8)))) .skip) (.seq (.ite (.land (.land (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 2))) (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3)))) (.bin .ne (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 6)))) (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip) (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.bin .div (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3))) (.const (.int ⟨32, false⟩ 256))) (.ret (some (.const (.int ⟨32, true⟩ 10)))) .skip) (.seq (.set 15 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) (.seq (.set 16 (.bin .div (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 3)))) (.set 5 (.const (.int ⟨32, true⟩ 1)))))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 67))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 103)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 66)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 73)))) (.seq (.ite (.lor (.var 4) (.var 9)) (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) (.set 9 (.const (.int ⟨32, true⟩ 1)))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 116))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 82)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 78)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 83)))) (.seq (.ite (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 6)) (.var 7)) (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip) (.seq (.ite (.land (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3))) (.lor (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (.bin .gt (some ⟨32, false⟩) (.var 28) (.var 16)))) (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip) (.seq (.set 17 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) (.seq (.set 18 (.var 28)) (.set 6 (.const (.int ⟨32, true⟩ 1))))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 65)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 84)))) (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip) (.seq (.set 19 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28)))))) (.set 7 (.const (.int ⟨32, true⟩ 1))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 69)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 78)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 16)))) .skip) (.seq (.set 8 (.const (.int ⟨32, true⟩ 1))) .brk)) .skip)))))

/-- The dispatch chain from the CgBI test onward. -/
def pngDCgbi : Stmt :=
  (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 67))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 103)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 66)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 73)))) (.seq (.ite (.lor (.var 4) (.var 9)) (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) (.set 9 (.const (.int ⟨32, true⟩ 1)))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 116))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 82)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 78)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 83)))) (.seq (.ite (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 6)) (.var 7)) (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip) (.seq (.ite (.land (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3))) (.lor (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (.bin .gt (some ⟨32, false⟩) (.var 28) (.var 16)))) (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip) (.seq (.set 17 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) (.seq (.set 18 (.var 28)) (.set 6 (.const (.int ⟨32, true⟩ 1))))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 65)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 84)))) (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip) (.seq (.set 19 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28)))))) (.set 7 (.const (.int ⟨32, true⟩ 1))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 69)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 78)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 16)))) .skip) (.seq (.set 8 (.const (.int ⟨32, true⟩ 1))) .brk)) .skip))))

/-- The dispatch chain from the tRNS test onward. -/
def pngDTrns : Stmt :=
  (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 116))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 82)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 78)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 83)))) (.seq (.ite (.lor (.lor (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.var 6)) (.var 7)) (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip) (.seq (.ite (.land (.bin .eq (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3))) (.lor (.bin .eq (some ⟨32, false⟩) (.var 16) (.const (.int ⟨32, false⟩ 0))) (.bin .gt (some ⟨32, false⟩) (.var 28) (.var 16)))) (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip) (.seq (.set 17 (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) (.seq (.set 18 (.var 28)) (.set 6 (.const (.int ⟨32, true⟩ 1))))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 65)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 84)))) (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip) (.seq (.set 19 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28)))))) (.set 7 (.const (.int ⟨32, true⟩ 1))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 69)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 78)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 16)))) .skip) (.seq (.set 8 (.const (.int ⟨32, true⟩ 1))) .brk)) .skip)))

/-- The dispatch chain from the IDAT test onward. -/
def pngDIdat : Stmt :=
  (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 65)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 84)))) (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip) (.seq (.set 19 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28)))))) (.set 7 (.const (.int ⟨32, true⟩ 1))))) (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 69)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 78)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 16)))) .skip) (.seq (.set 8 (.const (.int ⟨32, true⟩ 1))) .brk)) .skip))

/-- The dispatch chain from the IEND test onward. -/
def pngDIend : Stmt :=
  (.ite (.land (.land (.land (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.const (.int ⟨32, false⟩ 73))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) 1))) (.const (.int ⟨32, false⟩ 69)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1))) (.const (.int ⟨32, false⟩ 78)))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) 1))) (.const (.int ⟨32, false⟩ 68)))) (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 16)))) .skip) (.seq (.set 8 (.const (.int ⟨32, true⟩ 1))) .brk)) .skip)

/-- The dispatch chain unwinds one guard at a time. -/
theorem pngBDispatch_eq :
    pngBDispatch = .ite (pngKindTest 73 72 68 82)
      (.seq (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip) pngIhdrArm)
      pngDPlte := by
  unfold pngBDispatch pngDPlte; rfl


theorem pngDPlte_eq :
    pngDPlte = .ite (pngKindTest 80 76 84 69) pngPlteArm pngDCgbi := by
  unfold pngDPlte pngDCgbi; rfl

theorem pngDCgbi_eq :
    pngDCgbi = .ite (pngKindTest 67 103 66 73) pngCgbiArm pngDTrns := by
  unfold pngDCgbi pngDTrns; rfl

theorem pngDTrns_eq :
    pngDTrns = .ite (pngKindTest 116 82 78 83) pngTrnsArm pngDIdat := by
  unfold pngDTrns pngDIdat; rfl

theorem pngDIdat_eq :
    pngDIdat = .ite (pngKindTest 73 68 65 84) pngIdatArm pngDIend := by
  unfold pngDIdat pngDIend; rfl

theorem pngDIend_eq :
    pngDIend = .ite (pngKindTest 73 69 78 68) pngIendArm .skip := by
  unfold pngDIend pngIendArm; rfl

/-- Generic: the kind test for `lit` is true when the chunk bytes are that kind. -/
theorem kindtest_true_of_eq {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 8 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (heq : ((d.drop (off + 4)).take 4) = [Nat.toUInt8 b0, Nat.toUInt8 b1, Nat.toUInt8 b2, Nat.toUInt8 b3]) :
    EvE Gen.prog s (pngKindTest b0 b1 b2 b3) (boolVal true) := by
  have h := png_kind_bridge hm ho hlen l0 l3 b0 b1 b2 b3 h0 h1 h2 h3
  rw [show decide ((d.drop (off + 4)).take 4 = [Nat.toUInt8 b0, Nat.toUInt8 b1, Nat.toUInt8 b2, Nat.toUInt8 b3]) = true from by
    simp [heq]] at h
  exact h


theorem pngBDispatch_plte_exS {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 8 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hk : (d.drop (off + 4)).take 4 = cPLTE) (r) (s' : State)
    (hbody : ExS Gen.prog s pngPlteArm r s') :
    ExS Gen.prog s pngBDispatch r s' := by
  have hkI := kindtest_false_of_ne hm ho hlen l0 l3 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have hkP := kindtest_true_of_eq hm ho hlen l0 l3 80 76 84 69 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; unfold cPLTE; rfl)
  rw [pngBDispatch_eq]
  refine ExS.ite hkI (truthy_boolVal false) ?_
  rw [pngDPlte_eq]
  exact ExS.ite hkP (truthy_boolVal true) hbody

theorem pngBDispatch_cgbi_exS {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 8 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hk : (d.drop (off + 4)).take 4 = cCgBI) (r) (s' : State)
    (hbody : ExS Gen.prog s pngCgbiArm r s') :
    ExS Gen.prog s pngBDispatch r s' := by
  have h1 := kindtest_false_of_ne hm ho hlen l0 l3 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have h2 := kindtest_false_of_ne hm ho hlen l0 l3 80 76 84 69 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have h3 := kindtest_true_of_eq hm ho hlen l0 l3 67 103 66 73 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; unfold cCgBI; rfl)
  rw [pngBDispatch_eq]
  refine ExS.ite h1 (truthy_boolVal false) ?_
  rw [pngDPlte_eq]
  refine ExS.ite h2 (truthy_boolVal false) ?_
  rw [pngDCgbi_eq]
  exact ExS.ite h3 (truthy_boolVal true) hbody
theorem pngBDispatch_trns_exS {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 8 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hk : (d.drop (off + 4)).take 4 = ctRNS) (r) (s' : State)
    (hbody : ExS Gen.prog s pngTrnsArm r s') :
    ExS Gen.prog s pngBDispatch r s' := by
  have hf0 := kindtest_false_of_ne hm ho hlen l0 l3 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have hf1 := kindtest_false_of_ne hm ho hlen l0 l3 80 76 84 69 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have hf2 := kindtest_false_of_ne hm ho hlen l0 l3 67 103 66 73 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have ht := kindtest_true_of_eq hm ho hlen l0 l3 116 82 78 83 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; unfold ctRNS; rfl)
  rw [pngBDispatch_eq]
  refine ExS.ite hf0 (truthy_boolVal false) ?_
  rw [pngDPlte_eq]
  refine ExS.ite hf1 (truthy_boolVal false) ?_
  rw [pngDCgbi_eq]
  refine ExS.ite hf2 (truthy_boolVal false) ?_
  rw [pngDTrns_eq]
  exact ExS.ite ht (truthy_boolVal true) hbody

theorem pngBDispatch_idat_exS {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 8 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hk : (d.drop (off + 4)).take 4 = cIDAT) (r) (s' : State)
    (hbody : ExS Gen.prog s pngIdatArm r s') :
    ExS Gen.prog s pngBDispatch r s' := by
  have hf0 := kindtest_false_of_ne hm ho hlen l0 l3 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have hf1 := kindtest_false_of_ne hm ho hlen l0 l3 80 76 84 69 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have hf2 := kindtest_false_of_ne hm ho hlen l0 l3 67 103 66 73 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have hf3 := kindtest_false_of_ne hm ho hlen l0 l3 116 82 78 83 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have ht := kindtest_true_of_eq hm ho hlen l0 l3 73 68 65 84 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; unfold cIDAT; rfl)
  rw [pngBDispatch_eq]
  refine ExS.ite hf0 (truthy_boolVal false) ?_
  rw [pngDPlte_eq]
  refine ExS.ite hf1 (truthy_boolVal false) ?_
  rw [pngDCgbi_eq]
  refine ExS.ite hf2 (truthy_boolVal false) ?_
  rw [pngDTrns_eq]
  refine ExS.ite hf3 (truthy_boolVal false) ?_
  rw [pngDIdat_eq]
  exact ExS.ite ht (truthy_boolVal true) hbody

theorem pngBDispatch_iend_exS {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 8 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hk : (d.drop (off + 4)).take 4 = cIEND) (r) (s' : State)
    (hbody : ExS Gen.prog s pngIendArm r s') :
    ExS Gen.prog s pngBDispatch r s' := by
  have hf0 := kindtest_false_of_ne hm ho hlen l0 l3 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have hf1 := kindtest_false_of_ne hm ho hlen l0 l3 80 76 84 69 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have hf2 := kindtest_false_of_ne hm ho hlen l0 l3 67 103 66 73 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have hf3 := kindtest_false_of_ne hm ho hlen l0 l3 116 82 78 83 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have hf4 := kindtest_false_of_ne hm ho hlen l0 l3 73 68 65 84 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; decide)
  have ht := kindtest_true_of_eq hm ho hlen l0 l3 73 69 78 68 (by decide) (by decide) (by decide) (by decide)
    (by rw [hk]; unfold cIEND; rfl)
  rw [pngBDispatch_eq]
  refine ExS.ite hf0 (truthy_boolVal false) ?_
  rw [pngDPlte_eq]
  refine ExS.ite hf1 (truthy_boolVal false) ?_
  rw [pngDCgbi_eq]
  refine ExS.ite hf2 (truthy_boolVal false) ?_
  rw [pngDTrns_eq]
  refine ExS.ite hf3 (truthy_boolVal false) ?_
  rw [pngDIdat_eq]
  refine ExS.ite hf4 (truthy_boolVal false) ?_
  rw [pngDIend_eq]
  exact ExS.ite ht (truthy_boolVal true) hbody

theorem pngPlteMatch {off : Nat} {st : PngSt} {s s' : State} {clen : Nat}
    (h : PngLocalsMatch off st s)
    (h5 : s'.locals 5 = some (.int ⟨32, true⟩ 1))
    (h15 : s'.locals 15 = some (.int ⟨64, false⟩ (off + 8)))
    (h16 : s'.locals 16 = some (.int ⟨32, false⟩ (clen / 3)))
    (hfr : ∀ k, k ≠ 5 → k ≠ 15 → k ≠ 16 → k ≠ 28 → k ≠ 29 → s'.locals k = s.locals k) :
    PngLocalsMatch off (pngPlteSt clen off st) s' := by
  refine ⟨?_, ?_, h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h15, h16, ?_, ?_, ?_⟩
  · rw [hfr 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.loff
  · rw [hfr 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.sawIhdr
  · rw [hfr 6 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.sawTrns
  · rw [hfr 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.sawIdat
  · rw [hfr 8 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.sawIend
  · rw [hfr 9 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.isCgbi
  · rw [hfr 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.width
  · rw [hfr 11 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.height
  · rw [hfr 12 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.bitDepth
  · rw [hfr 13 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.colorType
  · rw [hfr 14 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.interlace
  · rw [hfr 17 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.trnsOff
  · rw [hfr 18 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.trnsCount
  · rw [hfr 19 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.idatSize

/-- One complete non-IEND iteration where the chunk is PLTE. -/
theorem pngBody_plte_exS {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cPLTE)
    (hsawIhdr : st.sawIhdr = true) (hsawPlte : st.sawPlte = false)
    (hsawIdat : st.sawIdat = false) (hclen0 : rd32be d off ≠ 0)
    (hclenmod : rd32be d off % 3 = 0)
    (hct : ¬ (st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6))
    (hsz3 : ¬ (rd32be d off / 3 > 256))
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hoff : off + (8 + rd32be d off + 4) < 18446744073709551616) :
    ∃ s', ExS Gen.prog s pngBody .normal s' ∧
      PngLocalsMatch (off + (8 + rd32be d off + 4)) (pngPlteSt (rd32be d off) off st) s' ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 := by
  have hclen : rd32be d off < 4294967296 := by have := rd32be_lt d off; omega
  have h28 : ExS Gen.prog s pngB28 .normal
      { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) } := by
    unfold pngB28; exact png_clen_set_exS hm h4 hlen l0 match_.loff
  let s1 : State := { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) }
  have l28_1 : s1.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) := by simp [s1]
  have h29 : ExS Gen.prog s1 pngB29 .normal
      { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) } := by
    unfold pngB29; exact png_total_set_exS l28_1 hclen
  let s2 : State := { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) }
  have l0_2 : s2.locals 0 = some (.ptr bd 0) := by simp [s2, s1, Locals.upd_ne]; exact l0
  have l1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) := by simp [s2, s1, Locals.upd_ne]; exact l1
  have l3_2 : s2.locals 3 = some (.int ⟨64, false⟩ off) := by
    rw [show s2.locals 3 = s.locals 3 from by simp [s2, s1, Locals.upd_ne]]; exact match_.loff
  have l28_2 : s2.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) := by simp [s2, s1, Locals.upd_ne]
  have l29_2 : s2.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) := by simp [s2]
  have hmem2 : s2.mem bd = some d := by simp [s2, s1]; exact hm
  have htrunc : ExS Gen.prog s2 pngBTrunc .normal s2 := pngBTrunc_exS l3_2 l29_2 l1_2 (by omega) hnt
  have hcrcE : ExS Gen.prog s2 pngBCrc .normal s2 := pngBCrc_exS hmem2 hlen l0_2 l3_2 l28_2 hcrc (by omega) hcrcok
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 1) := by
    rw [show s2.locals 4 = s.locals 4 from by simp [s2, s1, Locals.upd_ne]]
    rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 1 from by simp [hsawIhdr]]
  have l5_2 : s2.locals 5 = some (.int ⟨32, true⟩ 0) := by
    rw [show s2.locals 5 = s.locals 5 from by simp [s2, s1, Locals.upd_ne]]
    rw [match_.sawPlte, show (if st.sawPlte then 1 else 0) = 0 from by simp [hsawPlte]]
  have l7_2 : s2.locals 7 = some (.int ⟨32, true⟩ 0) := by
    rw [show s2.locals 7 = s.locals 7 from by simp [s2, s1, Locals.upd_ne]]
    rw [match_.sawIdat, show (if st.sawIdat then 1 else 0) = 0 from by simp [hsawIdat]]
  have l13_2 : s2.locals 13 = some (.int ⟨32, false⟩ st.colorType) := by
    rw [show s2.locals 13 = s.locals 13 from by simp [s2, s1, Locals.upd_ne]]; exact match_.colorType
  obtain ⟨s6, hplteEx, h15, h16, h5b, hfr6, hmem6, hro6⟩ :=
    png_plte_arm_exs (clen := rd32be d off) (ct := st.colorType) (sihdr := 1) (splte := 0) (sidat := 0)
      l3_2 l28_2 l4_2 l5_2 l7_2 l13_2 hclen (by omega) (by omega) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) rfl
      (by intro h; rcases h with h|h|h|h|h
          · exact absurd h (by omega)
          · exact h rfl
          · exact h rfl
          · exact hclen0 h
          · exact h hclenmod)
      hct hsz3
  have hdisp : ExS Gen.prog s2 pngBDispatch .normal s6 :=
    pngBDispatch_plte_exS hmem2 (by omega) hlen l0_2 l3_2 hk _ _ hplteEx
  have hfr' : ∀ k, k ≠ 5 → k ≠ 15 → k ≠ 16 → k ≠ 28 → k ≠ 29 → s6.locals k = s.locals k := by
    intro k h5 h15 h16 g g2
    rw [hfr6 k h15 h16 h5]
    simp only [s2, s1, Locals.upd]; simp [g, g2]
  have hmatch6 : PngLocalsMatch off (pngPlteSt (rd32be d off) off st) s6 :=
    pngPlteMatch match_ h5b h15 h16 hfr'
  have l3_6 : s6.locals 3 = some (.int ⟨64, false⟩ off) := by
    rw [hfr6 3 (by omega) (by omega) (by omega)]; exact match_.loff
  have l29_6 : s6.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) := by
    rw [show s6.locals 29 = s2.locals 29 from hfr6 29 (by omega) (by omega) (by omega)]; exact l29_2
  have hadv : ExS Gen.prog s6 pngBAdv .normal
      { s6 with locals := s6.locals.upd 3 (.int ⟨64, false⟩ (off + (8 + rd32be d off + 4))) } := by
    unfold pngBAdv; exact png_off_advance l3_6 l29_6 hoff
  let s7 : State := { s6 with locals := s6.locals.upd 3 (.int ⟨64, false⟩ (off + (8 + rd32be d off + 4))) }
  have hmatch7 : PngLocalsMatch (off + (8 + rd32be d off + 4)) (pngPlteSt (rd32be d off) off st) s7 := by
    refine pngAdvanceMatch hmatch6 ?_ ?_
    · simp [s7]
    · intro k hk3; simp [s7, Locals.upd_ne, hk3]
  refine ⟨s7, ?_, hmatch7, ?_, ?_, ?_, ?_⟩
  · have := ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq hdisp hadv))))
    simpa [pngBody_eq] using this
  · show s7.mem = s.mem; unfold s7; rw [hmem6]
  · show s7.ro = false; unfold s7; rw [hro6]; simp [s2, s1]; exact hro
  · show s7.locals 0 = s.locals 0
    unfold s7; simp [Locals.upd_ne]; rw [hfr6 0 (by omega) (by omega) (by omega)]
    simp [s2, s1, Locals.upd_ne, l0]
  · show s7.locals 1 = s.locals 1
    unfold s7; simp [Locals.upd_ne]; rw [hfr6 1 (by omega) (by omega) (by omega)]
    simp [s2, s1, Locals.upd_ne, l1]


/-- The shared loop-body prefix: `clen`, `total`, truncation gate false, CRC gate
    false.  Leaves state `s2` with `clen`/`total` set and everything else as in
    `s` (frame lemma included). -/
theorem pngHead_exS {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s1 s2, ExS Gen.prog s pngB28 .normal s1 ∧
      ExS Gen.prog s1 pngB29 .normal s2 ∧
      ExS Gen.prog s2 pngBTrunc .normal s2 ∧
      ExS Gen.prog s2 pngBCrc .normal s2 ∧
      s2.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) ∧
      s2.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) ∧
      (∀ k, k ≠ 28 → k ≠ 29 → s2.locals k = s.locals k) ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  have hclen : rd32be d off < 4294967296 := by have := rd32be_lt d off; omega
  have h28 : ExS Gen.prog s pngB28 .normal
      { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) } := by
    unfold pngB28; exact png_clen_set_exS hm h4 hlen l0 l3
  let s1 : State := { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) }
  have l28_1 : s1.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) := by simp [s1]
  have h29 : ExS Gen.prog s1 pngB29 .normal
      { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) } := by
    unfold pngB29; exact png_total_set_exS l28_1 hclen
  let s2 : State := { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) }
  have l0_2 : s2.locals 0 = some (.ptr bd 0) := by simp [s2, s1, Locals.upd_ne]; exact l0
  have l1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) := by simp [s2, s1, Locals.upd_ne]; exact l1
  have l3_2 : s2.locals 3 = some (.int ⟨64, false⟩ off) := by
    rw [show s2.locals 3 = s.locals 3 from by simp [s2, s1, Locals.upd_ne]]; exact l3
  have l28_2 : s2.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) := by simp [s2, s1, Locals.upd_ne]
  have l29_2 : s2.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) := by simp [s2]
  have hmem2 : s2.mem bd = some d := by simp [s2, s1]; exact hm
  have htrunc : ExS Gen.prog s2 pngBTrunc .normal s2 := pngBTrunc_exS l3_2 l29_2 l1_2 (by omega) hnt
  have hcrcE : ExS Gen.prog s2 pngBCrc .normal s2 := pngBCrc_exS hmem2 hlen l0_2 l3_2 l28_2 hcrc (by omega) hcrcok
  refine ⟨s1, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, ?_, ?_, ?_⟩
  · intro k hk28 hk29; simp only [s2, s1, Locals.upd]; simp [hk28, hk29]
  · rfl
  · rfl

/-- `PngLocalsMatch` rebuilt for `pngCgbiSt`. -/
theorem pngCgbiMatch {off : Nat} {st : PngSt} {s s' : State}
    (h : PngLocalsMatch off st s)
    (h9 : s'.locals 9 = some (.int ⟨32, true⟩ 1))
    (hfr : ∀ k, k ≠ 9 → k ≠ 28 → k ≠ 29 → s'.locals k = s.locals k) :
    PngLocalsMatch off (pngCgbiSt st) s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr 3 (by omega) (by omega) (by omega)]; exact h.loff
  · rw [hfr 4 (by omega) (by omega) (by omega)]; exact h.sawIhdr
  · rw [hfr 5 (by omega) (by omega) (by omega)]; exact h.sawPlte
  · rw [hfr 6 (by omega) (by omega) (by omega)]; exact h.sawTrns
  · rw [hfr 7 (by omega) (by omega) (by omega)]; exact h.sawIdat
  · rw [hfr 8 (by omega) (by omega) (by omega)]; exact h.sawIend
  · rw [hfr 10 (by omega) (by omega) (by omega)]; exact h.width
  · rw [hfr 11 (by omega) (by omega) (by omega)]; exact h.height
  · rw [hfr 12 (by omega) (by omega) (by omega)]; exact h.bitDepth
  · rw [hfr 13 (by omega) (by omega) (by omega)]; exact h.colorType
  · rw [hfr 14 (by omega) (by omega) (by omega)]; exact h.interlace
  · rw [hfr 15 (by omega) (by omega) (by omega)]; exact h.palOff
  · rw [hfr 16 (by omega) (by omega) (by omega)]; exact h.palEntries
  · rw [hfr 17 (by omega) (by omega) (by omega)]; exact h.trnsOff
  · rw [hfr 18 (by omega) (by omega) (by omega)]; exact h.trnsCount
  · rw [hfr 19 (by omega) (by omega) (by omega)]; exact h.idatSize

theorem pngBody_cgbi_exS {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cCgBI)
    (hsawIhdr : st.sawIhdr = false) (hcgbi : st.cgbi = false)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hoff : off + (8 + rd32be d off + 4) < 18446744073709551616) :
    ∃ s', ExS Gen.prog s pngBody .normal s' ∧
      PngLocalsMatch (off + (8 + rd32be d off + 4)) (pngCgbiSt st) s' ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 0) := by
    rw [hfr2 4 (by omega) (by omega)]
    rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 0 from by simp [hsawIhdr]]
  have l9_2 : s2.locals 9 = some (.int ⟨32, true⟩ 0) := by
    rw [hfr2 9 (by omega) (by omega)]
    rw [match_.isCgbi, show (if st.cgbi then 1 else 0) = 0 from by simp [hcgbi]]
  obtain ⟨s6, hcgbiEx, h9b, hfr6, hmem6, hro6⟩ :=
    png_cgbi_arm_exs (sihdr := 0) (scgbi := 0) l4_2 l9_2 (Or.inl rfl) (Or.inl rfl) ⟨rfl, rfl⟩
  have hdisp : ExS Gen.prog s2 pngBDispatch .normal s6 :=
    pngBDispatch_cgbi_exS hmem2 (by omega) hlen
      (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) hk _ _ hcgbiEx
  have hfr' : ∀ k, k ≠ 9 → k ≠ 28 → k ≠ 29 → s6.locals k = s.locals k := by
    intro k a g g2
    rw [hfr6 k a]
    rw [hfr2 k g g2]
  have hmatch6 : PngLocalsMatch off (pngCgbiSt st) s6 := pngCgbiMatch match_ h9b hfr'
  have l3_6 : s6.locals 3 = some (.int ⟨64, false⟩ off) := by
    rw [hfr6 3 (by omega)]; rw [hfr2 3 (by omega) (by omega)]; exact match_.loff
  have l29_6 : s6.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) := by
    rw [show s6.locals 29 = s2.locals 29 from hfr6 29 (by omega)]; exact l29_2
  have hadv : ExS Gen.prog s6 pngBAdv .normal
      { s6 with locals := s6.locals.upd 3 (.int ⟨64, false⟩ (off + (8 + rd32be d off + 4))) } := by
    unfold pngBAdv; exact png_off_advance l3_6 l29_6 hoff
  let s7 : State := { s6 with locals := s6.locals.upd 3 (.int ⟨64, false⟩ (off + (8 + rd32be d off + 4))) }
  have hmatch7 : PngLocalsMatch (off + (8 + rd32be d off + 4)) (pngCgbiSt st) s7 := by
    refine pngAdvanceMatch hmatch6 ?_ ?_
    · simp [s7]
    · intro k hk3; simp [s7, Locals.upd_ne, hk3]
  refine ⟨s7, ?_, hmatch7, ?_, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        .normal s7 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq hdisp hadv))))
    simpa [pngBody_eq] using hb
  · show s7.mem = s.mem
    unfold s7; rw [hmem6, hmem2']
  · show s7.ro = false
    unfold s7; rw [hro6, hro2', hro]
  · show s7.locals 0 = s.locals 0
    unfold s7; simp [Locals.upd_ne]; rw [hfr6 0 (by omega), hfr2 0 (by omega) (by omega)]
  · show s7.locals 1 = s.locals 1
    unfold s7; simp [Locals.upd_ne]; rw [hfr6 1 (by omega), hfr2 1 (by omega) (by omega)]

/-- `PngLocalsMatch` rebuilt for `pngIdatSt`. -/
theorem pngIdatMatch {off : Nat} {st : PngSt} {s s' : State} {clen : Nat}
    (h : PngLocalsMatch off st s)
    (h19 : s'.locals 19 = some (.int ⟨64, false⟩ (st.idatSize + clen)))
    (h7 : s'.locals 7 = some (.int ⟨32, true⟩ 1))
    (hfr : ∀ k, k ≠ 19 → k ≠ 7 → k ≠ 28 → k ≠ 29 → s'.locals k = s.locals k) :
    PngLocalsMatch off (pngIdatSt clen st) s' := by
  refine ⟨?_, ?_, ?_, ?_, h7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h19⟩
  · rw [hfr 3 (by omega) (by omega) (by omega) (by omega)]; exact h.loff
  · rw [hfr 4 (by omega) (by omega) (by omega) (by omega)]; exact h.sawIhdr
  · rw [hfr 5 (by omega) (by omega) (by omega) (by omega)]; exact h.sawPlte
  · rw [hfr 6 (by omega) (by omega) (by omega) (by omega)]; exact h.sawTrns
  · rw [hfr 8 (by omega) (by omega) (by omega) (by omega)]; exact h.sawIend
  · rw [hfr 9 (by omega) (by omega) (by omega) (by omega)]; exact h.isCgbi
  · rw [hfr 10 (by omega) (by omega) (by omega) (by omega)]; exact h.width
  · rw [hfr 11 (by omega) (by omega) (by omega) (by omega)]; exact h.height
  · rw [hfr 12 (by omega) (by omega) (by omega) (by omega)]; exact h.bitDepth
  · rw [hfr 13 (by omega) (by omega) (by omega) (by omega)]; exact h.colorType
  · rw [hfr 14 (by omega) (by omega) (by omega) (by omega)]; exact h.interlace
  · rw [hfr 15 (by omega) (by omega) (by omega) (by omega)]; exact h.palOff
  · rw [hfr 16 (by omega) (by omega) (by omega) (by omega)]; exact h.palEntries
  · rw [hfr 17 (by omega) (by omega) (by omega) (by omega)]; exact h.trnsOff
  · rw [hfr 18 (by omega) (by omega) (by omega) (by omega)]; exact h.trnsCount

theorem pngBody_idat_exS {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIDAT)
    (hsawIhdr : st.sawIhdr = true)
    (hidat64 : st.idatSize + rd32be d off < 18446744073709551616)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hoff : off + (8 + rd32be d off + 4) < 18446744073709551616) :
    ∃ s', ExS Gen.prog s pngBody .normal s' ∧
      PngLocalsMatch (off + (8 + rd32be d off + 4)) (pngIdatSt (rd32be d off) st) s' ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 1) := by
    rw [hfr2 4 (by omega) (by omega)]
    rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 1 from by simp [hsawIhdr]]
  have l19_2 : s2.locals 19 = some (.int ⟨64, false⟩ st.idatSize) := by
    rw [hfr2 19 (by omega) (by omega)]; exact match_.idatSize
  obtain ⟨s6, hidatEx, h19b, h7b, hfr6, hmem6, hro6⟩ :=
    png_idat_arm_exs (clen := rd32be d off) (isz := st.idatSize) l28_2 l19_2 l4_2
      (by have := rd32be_lt d off; omega) (by omega) hidat64
  have hdisp : ExS Gen.prog s2 pngBDispatch .normal s6 :=
    pngBDispatch_idat_exS hmem2 (by omega) hlen
      (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) hk _ _ hidatEx
  have hfr' : ∀ k, k ≠ 19 → k ≠ 7 → k ≠ 28 → k ≠ 29 → s6.locals k = s.locals k := by
    intro k a b g g2
    rw [hfr6 k a b]
    rw [hfr2 k g g2]
  have hmatch6 : PngLocalsMatch off (pngIdatSt (rd32be d off) st) s6 :=
    pngIdatMatch match_ h19b h7b hfr'
  have l3_6 : s6.locals 3 = some (.int ⟨64, false⟩ off) := by
    rw [hfr6 3 (by omega) (by omega)]; rw [hfr2 3 (by omega) (by omega)]; exact match_.loff
  have l29_6 : s6.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) := by
    rw [show s6.locals 29 = s2.locals 29 from hfr6 29 (by omega) (by omega)]; exact l29_2
  have hadv : ExS Gen.prog s6 pngBAdv .normal
      { s6 with locals := s6.locals.upd 3 (.int ⟨64, false⟩ (off + (8 + rd32be d off + 4))) } := by
    unfold pngBAdv; exact png_off_advance l3_6 l29_6 hoff
  let s7 : State := { s6 with locals := s6.locals.upd 3 (.int ⟨64, false⟩ (off + (8 + rd32be d off + 4))) }
  have hmatch7 : PngLocalsMatch (off + (8 + rd32be d off + 4)) (pngIdatSt (rd32be d off) st) s7 := by
    refine pngAdvanceMatch hmatch6 ?_ ?_
    · simp [s7]
    · intro k hk3; simp [s7, Locals.upd_ne, hk3]
  refine ⟨s7, ?_, hmatch7, ?_, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        .normal s7 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq hdisp hadv))))
    simpa [pngBody_eq] using hb
  · show s7.mem = s.mem
    unfold s7; rw [hmem6, hmem2']
  · show s7.ro = false
    unfold s7; rw [hro6, hro2', hro]
  · show s7.locals 0 = s.locals 0
    unfold s7; simp [Locals.upd_ne]; rw [hfr6 0 (by omega) (by omega), hfr2 0 (by omega) (by omega)]
  · show s7.locals 1 = s.locals 1
    unfold s7; simp [Locals.upd_ne]; rw [hfr6 1 (by omega) (by omega), hfr2 1 (by omega) (by omega)]

/-- `PngLocalsMatch` rebuilt for `pngTrnsSt`. -/
theorem pngTrnsMatch {off : Nat} {st : PngSt} {s s' : State} {clen : Nat}
    (h : PngLocalsMatch off st s)
    (h6 : s'.locals 6 = some (.int ⟨32, true⟩ 1))
    (h17 : s'.locals 17 = some (.int ⟨64, false⟩ (off + 8)))
    (h18 : s'.locals 18 = some (.int ⟨32, false⟩ clen))
    (hfr : ∀ k, k ≠ 6 → k ≠ 17 → k ≠ 18 → k ≠ 28 → k ≠ 29 → s'.locals k = s.locals k) :
    PngLocalsMatch off (pngTrnsSt clen off st) s' := by
  refine ⟨?_, ?_, ?_, h6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h17, h18, ?_⟩
  · rw [hfr 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.loff
  · rw [hfr 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.sawIhdr
  · rw [hfr 5 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.sawPlte
  · rw [hfr 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.sawIdat
  · rw [hfr 8 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.sawIend
  · rw [hfr 9 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.isCgbi
  · rw [hfr 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.width
  · rw [hfr 11 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.height
  · rw [hfr 12 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.bitDepth
  · rw [hfr 13 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.colorType
  · rw [hfr 14 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.interlace
  · rw [hfr 15 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.palOff
  · rw [hfr 16 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.palEntries
  · rw [hfr 19 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.idatSize

theorem pngBody_trns_exS {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = ctRNS)
    (hsawIhdr : st.sawIhdr = true) (hsawTrns : st.sawTrns = false)
    (hsawIdat : st.sawIdat = false) (hpe32 : st.palEntries < 4294967296)
    (hct32 : st.colorType < 4294967296)
    (h13 : ¬ (st.colorType = 3 ∧ (st.palEntries = 0 ∨ rd32be d off > st.palEntries)))
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hoff : off + (8 + rd32be d off + 4) < 18446744073709551616) :
    ∃ s', ExS Gen.prog s pngBody .normal s' ∧
      PngLocalsMatch (off + (8 + rd32be d off + 4)) (pngTrnsSt (rd32be d off) off st) s' ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 1) := by
    rw [hfr2 4 (by omega) (by omega)]
    rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 1 from by simp [hsawIhdr]]
  have l6_2 : s2.locals 6 = some (.int ⟨32, true⟩ 0) := by
    rw [hfr2 6 (by omega) (by omega)]
    rw [match_.sawTrns, show (if st.sawTrns then 1 else 0) = 0 from by simp [hsawTrns]]
  have l7_2 : s2.locals 7 = some (.int ⟨32, true⟩ 0) := by
    rw [hfr2 7 (by omega) (by omega)]
    rw [match_.sawIdat, show (if st.sawIdat then 1 else 0) = 0 from by simp [hsawIdat]]
  have l13_2 : s2.locals 13 = some (.int ⟨32, false⟩ st.colorType) := by
    rw [hfr2 13 (by omega) (by omega)]; exact match_.colorType
  have l16_2 : s2.locals 16 = some (.int ⟨32, false⟩ st.palEntries) := by
    rw [hfr2 16 (by omega) (by omega)]; exact match_.palEntries
  obtain ⟨s6, htrnsEx, h17, h18, h6b, hfr6, hmem6, hro6⟩ :=
    png_trns_arm_exs (clen := rd32be d off) (ct := st.colorType) (pe := st.palEntries)
      (sihdr := 1) (strns := 0) (sidat := 0) (off := off)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) l28_2 l4_2 l6_2 l7_2 l13_2 l16_2
      (by have := rd32be_lt d off; omega) hct32 hpe32 (by omega)
      (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
      (by intro h; rcases h with h|h|h
          · exact absurd h (by omega)
          · exact h rfl
          · exact h rfl)
      h13
  have hdisp : ExS Gen.prog s2 pngBDispatch .normal s6 :=
    pngBDispatch_trns_exS hmem2 (by omega) hlen
      (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) hk _ _ htrnsEx
  have hfr' : ∀ k, k ≠ 6 → k ≠ 17 → k ≠ 18 → k ≠ 28 → k ≠ 29 → s6.locals k = s.locals k := by
    intro k a b c g g2
    rw [hfr6 k b c a]
    rw [hfr2 k g g2]
  have hmatch6 : PngLocalsMatch off (pngTrnsSt (rd32be d off) off st) s6 :=
    pngTrnsMatch match_ h6b h17 h18 hfr'
  have l3_6 : s6.locals 3 = some (.int ⟨64, false⟩ off) := by
    rw [hfr6 3 (by omega) (by omega) (by omega)]; rw [hfr2 3 (by omega) (by omega)]; exact match_.loff
  have l29_6 : s6.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) := by
    rw [show s6.locals 29 = s2.locals 29 from hfr6 29 (by omega) (by omega) (by omega)]; exact l29_2
  have hadv : ExS Gen.prog s6 pngBAdv .normal
      { s6 with locals := s6.locals.upd 3 (.int ⟨64, false⟩ (off + (8 + rd32be d off + 4))) } := by
    unfold pngBAdv; exact png_off_advance l3_6 l29_6 hoff
  let s7 : State := { s6 with locals := s6.locals.upd 3 (.int ⟨64, false⟩ (off + (8 + rd32be d off + 4))) }
  have hmatch7 : PngLocalsMatch (off + (8 + rd32be d off + 4)) (pngTrnsSt (rd32be d off) off st) s7 := by
    refine pngAdvanceMatch hmatch6 ?_ ?_
    · simp [s7]
    · intro k hk3; simp [s7, Locals.upd_ne, hk3]
  refine ⟨s7, ?_, hmatch7, ?_, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        .normal s7 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq hdisp hadv))))
    simpa [pngBody_eq] using hb
  · show s7.mem = s.mem
    unfold s7; rw [hmem6, hmem2']
  · show s7.ro = false
    unfold s7; rw [hro6, hro2', hro]
  · show s7.locals 0 = s.locals 0
    unfold s7; simp [Locals.upd_ne]; rw [hfr6 0 (by omega) (by omega) (by omega), hfr2 0 (by omega) (by omega)]
  · show s7.locals 1 = s.locals 1
    unfold s7; simp [Locals.upd_ne]; rw [hfr6 1 (by omega) (by omega) (by omega), hfr2 1 (by omega) (by omega)]

/-- `PngLocalsMatch` rebuilt for `pngIendSt`. -/
theorem pngIendMatch {off : Nat} {st : PngSt} {s s' : State}
    (h : PngLocalsMatch off st s)
    (h8 : s'.locals 8 = some (.int ⟨32, true⟩ 1))
    (hfr : ∀ k, k ≠ 8 → k ≠ 28 → k ≠ 29 → s'.locals k = s.locals k) :
    PngLocalsMatch off (pngIendSt st) s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, h8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr 3 (by omega) (by omega) (by omega)]; exact h.loff
  · rw [hfr 4 (by omega) (by omega) (by omega)]; exact h.sawIhdr
  · rw [hfr 5 (by omega) (by omega) (by omega)]; exact h.sawPlte
  · rw [hfr 6 (by omega) (by omega) (by omega)]; exact h.sawTrns
  · rw [hfr 7 (by omega) (by omega) (by omega)]; exact h.sawIdat
  · rw [hfr 9 (by omega) (by omega) (by omega)]; exact h.isCgbi
  · rw [hfr 10 (by omega) (by omega) (by omega)]; exact h.width
  · rw [hfr 11 (by omega) (by omega) (by omega)]; exact h.height
  · rw [hfr 12 (by omega) (by omega) (by omega)]; exact h.bitDepth
  · rw [hfr 13 (by omega) (by omega) (by omega)]; exact h.colorType
  · rw [hfr 14 (by omega) (by omega) (by omega)]; exact h.interlace
  · rw [hfr 15 (by omega) (by omega) (by omega)]; exact h.palOff
  · rw [hfr 16 (by omega) (by omega) (by omega)]; exact h.palEntries
  · rw [hfr 17 (by omega) (by omega) (by omega)]; exact h.trnsOff
  · rw [hfr 18 (by omega) (by omega) (by omega)]; exact h.trnsCount
  · rw [hfr 19 (by omega) (by omega) (by omega)]; exact h.idatSize

/-- The IEND iteration: head passes, dispatch runs the IEND arm, which sets
    `saw_iend` and then `break`s out of the loop.  Outcome is `.brk`. -/
theorem pngBody_iend_exS {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIEND)
    (hclen0 : rd32be d off = 0)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s', ExS Gen.prog s pngBody .brk s' ∧
      PngLocalsMatch off (pngIendSt st) s' ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  obtain ⟨s6, hiendEx, h8b, hfr6, hmem6, hro6⟩ :=
    png_iend_arm_exs (clen := rd32be d off) l28_2 (by have := rd32be_lt d off; omega) hclen0
  have hdisp : ExS Gen.prog s2 pngBDispatch .brk s6 :=
    pngBDispatch_iend_exS hmem2 (by omega) hlen
      (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) hk _ _ hiendEx
  have hfr' : ∀ k, k ≠ 8 → k ≠ 28 → k ≠ 29 → s6.locals k = s.locals k := by
    intro k a g g2
    rw [hfr6 k a]
    rw [hfr2 k g g2]
  have hmatch6 : PngLocalsMatch off (pngIendSt st) s6 := pngIendMatch match_ h8b hfr'
  refine ⟨s6, ?_, hmatch6, ?_, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        .brk s6 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_brk hdisp))))
    simpa [pngBody_eq] using hb
  · show s6.mem = s.mem
    rw [hmem6, hmem2']
  · show s6.ro = false
    rw [hro6, hro2', hro]
  · show s6.locals 0 = s.locals 0
    rw [hfr6 0 (by omega), hfr2 0 (by omega) (by omega)]
  · show s6.locals 1 = s.locals 1
    rw [hfr6 1 (by omega), hfr2 1 (by omega) (by omega)]

/-- CRC-gate failure returns `ret 3`. -/
theorem pngBCrc_ret {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)))
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (hdlen : off + 8 + rd32be d off + 4 ≤ d.length)
    (hbad : (pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true) :
    ExS Gen.prog s pngBCrc (.ret (some (.int ⟨32, true⟩ 3))) s := by
  unfold pngBCrc
  have hclen : rd32be d off < 4294967296 := by have := rd32be_lt d off; omega
  have hc := png_crc_gate_evE hm hcrc hlen l0 l3 l28 hclen hdlen
  rw [show decide (pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) ≠ rd32be d (off + 8 + rd32be d off)) = true by
    simp [bne_iff_ne] at hbad; exact decide_eq_true_eq.mpr hbad] at hc
  exact ExS.ite hc (truthy_boolVal true) (ExS.ret (EvE.const _))

/-- A body error at truncation: the walk returns 2. -/
theorem pngBody_trunc_ret {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (h4 : off + 4 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s)
    (htr : size < off + (8 + rd32be d off + 4))
    (hoff : off + (8 + rd32be d off + 4) < 18446744073709551616) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 2))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  have hclen : rd32be d off < 4294967296 := by have := rd32be_lt d off; omega
  have h28 : ExS Gen.prog s pngB28 .normal
      { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) } := by
    unfold pngB28; exact png_clen_set_exS hm h4 hlen l0 match_.loff
  let s1 : State := { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) }
  have l28_1 : s1.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) := by simp [s1]
  have h29 : ExS Gen.prog s1 pngB29 .normal
      { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) } := by
    unfold pngB29; exact png_total_set_exS l28_1 hclen
  let s2 : State := { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) }
  have l3_2 : s2.locals 3 = some (.int ⟨64, false⟩ off) := by
    rw [show s2.locals 3 = s.locals 3 from by simp [s2, s1, Locals.upd_ne]]; exact match_.loff
  have l29_2 : s2.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) := by simp [s2]
  have l1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) := by simp [s2, s1, Locals.upd_ne]; exact l1
  have htrunc : ExS Gen.prog s2 pngBTrunc (.ret (some (.int ⟨32, true⟩ 2))) s2 :=
    pngBTrunc_ret l3_2 l29_2 l1_2 hoff htr
  have hcomp : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
      (.ret (some (.int ⟨32, true⟩ 2))) s2 :=
    ExS.seq h28 (ExS.seq h29 (ExS.seq_ret htrunc))
  refine ⟨s2, ?_, ?_, ?_⟩
  · simpa [pngBody_eq] using hcomp
  · rfl
  · rfl

/-- A body error at CRC: the walk returns 3. -/
theorem pngBody_crc_ret {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hbad : (pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)
    (hdlen : off + 8 + rd32be d off + 4 ≤ d.length) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 3))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  have hclen : rd32be d off < 4294967296 := by have := rd32be_lt d off; omega
  have h28 : ExS Gen.prog s pngB28 .normal
      { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) } := by
    unfold pngB28; exact png_clen_set_exS hm h4 hlen l0 match_.loff
  let s1 : State := { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) }
  have l28_1 : s1.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) := by simp [s1]
  have h29 : ExS Gen.prog s1 pngB29 .normal
      { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) } := by
    unfold pngB29; exact png_total_set_exS l28_1 hclen
  let s2 : State := { s1 with locals := s1.locals.upd 29 (.int ⟨64, false⟩ (8 + rd32be d off + 4)) }
  have l0_2 : s2.locals 0 = some (.ptr bd 0) := by simp [s2, s1, Locals.upd_ne]; exact l0
  have l1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) := by simp [s2, s1, Locals.upd_ne]; exact l1
  have l3_2 : s2.locals 3 = some (.int ⟨64, false⟩ off) := by
    rw [show s2.locals 3 = s.locals 3 from by simp [s2, s1, Locals.upd_ne]]; exact match_.loff
  have l28_2 : s2.locals 28 = some (.int ⟨32, false⟩ (rd32be d off)) := by simp [s2, s1, Locals.upd_ne]
  have l29_2 : s2.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) := by simp [s2]
  have hmem2 : s2.mem bd = some d := by simp [s2, s1]; exact hm
  have htrunc : ExS Gen.prog s2 pngBTrunc .normal s2 := pngBTrunc_exS l3_2 l29_2 l1_2 (by omega) hnt
  have hcrcE : ExS Gen.prog s2 pngBCrc (.ret (some (.int ⟨32, true⟩ 3))) s2 :=
    pngBCrc_ret hmem2 hlen l0_2 l3_2 l28_2 hcrc hdlen hbad
  have hcomp : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
      (.ret (some (.int ⟨32, true⟩ 3))) s2 :=
    ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq_ret hcrcE)))
  refine ⟨s2, ?_, ?_, ?_⟩
  · simpa [pngBody_eq] using hcomp
  · rfl
  · rfl

/-- IHDR gate 4 taken: returns ret 4. -/
theorem png_ihdr_gate4_ret {s : State} {clen saw : Nat}
    (hsaw : saw = 0 ∨ saw = 1)
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ saw))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hclen : clen < 4294967296)
    (hbad : saw ≠ 0 ∨ clen ≠ 13) :
    ExS Gen.prog s
      (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 4))) s := by
  have hgate : EvE Gen.prog s
      (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13))))
      (boolVal true) := by
    have h := png_ihdr_clen_gate hsaw l4 l28 hclen
    have hbf : ((saw ≠ 0) || (clen ≠ 13)) = true := by
      rcases hbad with h | h <;> simp [h]
    rw [hbf] at h
    exact h
  exact ExS.ite hgate (truthy_boolVal true) (ExS.ret (EvE.const _))

/-- IHDR arm returns 5 when dimensions are invalid. -/
theorem png_ihdr_arm_ret5 {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (ho : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hbad : rd32be d (off + 8) = 0 ∨ rd32be d (off + 12) = 0) :
    ∃ s', ExS Gen.prog s pngIhdrArm (.ret (some (.int ⟨32, true⟩ 5))) s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  unfold pngIhdrArm
  have hw := png_load_u32be_set (dst := 10) (k := 8) hm (by omega) hlen l0 l3 (by omega)
  let t1 : State := { s with locals := s.locals.upd 10 (.int ⟨32, false⟩ (rd32be d (off + 8))) }
  have hm1 : t1.mem bd = some d := by simpa [t1] using hm
  have l0_1 : t1.locals 0 = some (.ptr bd 0) := by simpa [t1, Locals.upd_ne] using l0
  have l3_1 : t1.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t1, Locals.upd_ne] using l3
  have hh := png_load_u32be_set (dst := 11) (k := 12) hm1 (by omega) hlen l0_1 l3_1 (by omega)
  let t2 : State := { t1 with locals := t1.locals.upd 11 (.int ⟨32, false⟩ (rd32be d (off + 12))) }
  have hm2 : t2.mem bd = some d := by simpa [t2] using hm1
  have l0_2 : t2.locals 0 = some (.ptr bd 0) := by simpa [t2, Locals.upd_ne] using l0_1
  have l3_2 : t2.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t2, Locals.upd_ne] using l3_1
  have h12 := png_load_byte_set (dst := 12) (k := 16) hm2 (by omega) hlen l0_2 l3_2 (by omega)
  let t3 : State := { t2 with locals := t2.locals.upd 12 (.int ⟨32, false⟩ (byteAt d (off + 16))) }
  have hm3 : t3.mem bd = some d := by simpa [t3] using hm2
  have l0_3 : t3.locals 0 = some (.ptr bd 0) := by simpa [t3, Locals.upd_ne] using l0_2
  have l3_3 : t3.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t3, Locals.upd_ne] using l3_2
  have h13 := png_load_byte_set (dst := 13) (k := 17) hm3 (by omega) hlen l0_3 l3_3 (by omega)
  let t4 : State := { t3 with locals := t3.locals.upd 13 (.int ⟨32, false⟩ (byteAt d (off + 17))) }
  have hw10 : t4.locals 10 = some (.int ⟨32, false⟩ (rd32be d (off + 8))) := by simp [t4, t3, t2, t1]
  have hw11 : t4.locals 11 = some (.int ⟨32, false⟩ (rd32be d (off + 12))) := by simp [t4, t3, t2, t1]
  have h10lt : rd32be d (off + 8) < 4294967296 := by have := rd32be_lt d (off + 8); omega
  have h11lt : rd32be d (off + 12) < 4294967296 := by have := rd32be_lt d (off + 12); omega
  have hgate : EvE Gen.prog t4
      (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0)))) (boolVal true) := by
    have h := png_ihdr_dims_gate hw10 hw11 h10lt h11lt
    rcases hbad with hb | hb
    · have hb' : (rd32be d (off + 8) = 0 || rd32be d (off + 12) = 0) = true := by simp [hb]
      rw [hb'] at h; exact h
    · have hb' : (rd32be d (off + 8) = 0 || rd32be d (off + 12) = 0) = true := by simp [hb]
      rw [hb'] at h; exact h
  have hret : ExS Gen.prog t4
      (.ite (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 5))) t4 :=
    ExS.ite hgate (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine ⟨t4, ?_, ?_, ?_⟩
  · exact ExS.seq hw (ExS.seq hh (ExS.seq h12 (ExS.seq h13 (ExS.seq_ret hret))))
  · rfl
  · rfl

/-- IHDR arm returns 6 when compression/filter method is invalid. -/
theorem png_ihdr_arm_ret6 {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (ho : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hdimW : rd32be d (off + 8) ≠ 0) (hdimH : rd32be d (off + 12) ≠ 0)
    (hbad : byteAt d (off + 18) ≠ 0 ∨ byteAt d (off + 19) ≠ 0) :
    ∃ s', ExS Gen.prog s pngIhdrArm (.ret (some (.int ⟨32, true⟩ 6))) s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  unfold pngIhdrArm
  have hw := png_load_u32be_set (dst := 10) (k := 8) hm (by omega) hlen l0 l3 (by omega)
  let t1 : State := { s with locals := s.locals.upd 10 (.int ⟨32, false⟩ (rd32be d (off + 8))) }
  have hm1 : t1.mem bd = some d := by simpa [t1] using hm
  have l0_1 : t1.locals 0 = some (.ptr bd 0) := by simpa [t1, Locals.upd_ne] using l0
  have l3_1 : t1.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t1, Locals.upd_ne] using l3
  have hh := png_load_u32be_set (dst := 11) (k := 12) hm1 (by omega) hlen l0_1 l3_1 (by omega)
  let t2 : State := { t1 with locals := t1.locals.upd 11 (.int ⟨32, false⟩ (rd32be d (off + 12))) }
  have hm2 : t2.mem bd = some d := by simpa [t2] using hm1
  have l0_2 : t2.locals 0 = some (.ptr bd 0) := by simpa [t2, Locals.upd_ne] using l0_1
  have l3_2 : t2.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t2, Locals.upd_ne] using l3_1
  have h12 := png_load_byte_set (dst := 12) (k := 16) hm2 (by omega) hlen l0_2 l3_2 (by omega)
  let t3 : State := { t2 with locals := t2.locals.upd 12 (.int ⟨32, false⟩ (byteAt d (off + 16))) }
  have hm3 : t3.mem bd = some d := by simpa [t3] using hm2
  have l0_3 : t3.locals 0 = some (.ptr bd 0) := by simpa [t3, Locals.upd_ne] using l0_2
  have l3_3 : t3.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t3, Locals.upd_ne] using l3_2
  have h13 := png_load_byte_set (dst := 13) (k := 17) hm3 (by omega) hlen l0_3 l3_3 (by omega)
  let t4 : State := { t3 with locals := t3.locals.upd 13 (.int ⟨32, false⟩ (byteAt d (off + 17))) }
  have hw10 : t4.locals 10 = some (.int ⟨32, false⟩ (rd32be d (off + 8))) := by simp [t4, t3, t2, t1]
  have hw11 : t4.locals 11 = some (.int ⟨32, false⟩ (rd32be d (off + 12))) := by simp [t4, t3, t2, t1]
  have h10lt : rd32be d (off + 8) < 4294967296 := by have := rd32be_lt d (off + 8); omega
  have h11lt : rd32be d (off + 12) < 4294967296 := by have := rd32be_lt d (off + 12); omega
  have hdims : EvE Gen.prog t4
      (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0)))) (boolVal false) := by
    have h := png_ihdr_dims_gate hw10 hw11 h10lt h11lt
    have hbf : (rd32be d (off + 8) = 0 || rd32be d (off + 12) = 0) = false := by simp [hdimW, hdimH]
    rw [hbf] at h; exact h
  have hg5 : ExS Gen.prog t4 (.ite (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip) .normal t4 :=
    ExS.ite hdims (truthy_boolVal false) ExS.skip
  -- gate 6
  have hm4 : t4.mem bd = some d := by simpa [t4, t3, t2, t1] using hm
  have l0_4 : t4.locals 0 = some (.ptr bd 0) := by simpa [t4, t3, t2, t1] using l0
  have l3_4 : t4.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t4, t3, t2, t1] using l3
  have hgate6 : EvE Gen.prog t4
      (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 18)))) 1)))
          (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 19)))) 1)))
          (.const (.int ⟨32, false⟩ 0))))
      (boolVal true) := by
    have h := png_ihdr_method_gate hm4 (by omega) hlen l0_4 l3_4
    rcases hbad with hb | hb
    · have hb' : (byteAt d (off + 18) ≠ 0 || byteAt d (off + 19) ≠ 0) = true := by simp [hb]
      rw [hb'] at h; exact h
    · have hb' : (byteAt d (off + 18) ≠ 0 || byteAt d (off + 19) ≠ 0) = true := by simp [hb]
      rw [hb'] at h; exact h
  have hret6 : ExS Gen.prog t4
      (.ite (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 18)))) 1)))
          (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 19)))) 1)))
          (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 6)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 6))) t4 :=
    ExS.ite hgate6 (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine ⟨t4, ?_, ?_, ?_⟩
  · exact ExS.seq hw (ExS.seq hh (ExS.seq h12 (ExS.seq h13 (ExS.seq hg5 (ExS.seq_ret hret6)))))
  · rfl
  · rfl

/-- IHDR arm returns 7 when interlace is invalid. -/
theorem png_ihdr_arm_ret7 {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (ho : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hdimW : rd32be d (off + 8) ≠ 0) (hdimH : rd32be d (off + 12) ≠ 0)
    (hmeth : byteAt d (off + 18) = 0 ∧ byteAt d (off + 19) = 0)
    (hbad : byteAt d (off + 20) ≠ 0 ∧ byteAt d (off + 20) ≠ 1) :
    ∃ s', ExS Gen.prog s pngIhdrArm (.ret (some (.int ⟨32, true⟩ 7))) s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  unfold pngIhdrArm
  have hw := png_load_u32be_set (dst := 10) (k := 8) hm (by omega) hlen l0 l3 (by omega)
  let t1 : State := { s with locals := s.locals.upd 10 (.int ⟨32, false⟩ (rd32be d (off + 8))) }
  have hm1 : t1.mem bd = some d := by simpa [t1] using hm
  have l0_1 : t1.locals 0 = some (.ptr bd 0) := by simpa [t1, Locals.upd_ne] using l0
  have l3_1 : t1.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t1, Locals.upd_ne] using l3
  have hh := png_load_u32be_set (dst := 11) (k := 12) hm1 (by omega) hlen l0_1 l3_1 (by omega)
  let t2 : State := { t1 with locals := t1.locals.upd 11 (.int ⟨32, false⟩ (rd32be d (off + 12))) }
  have hm2 : t2.mem bd = some d := by simpa [t2] using hm1
  have l0_2 : t2.locals 0 = some (.ptr bd 0) := by simpa [t2, Locals.upd_ne] using l0_1
  have l3_2 : t2.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t2, Locals.upd_ne] using l3_1
  have h12 := png_load_byte_set (dst := 12) (k := 16) hm2 (by omega) hlen l0_2 l3_2 (by omega)
  let t3 : State := { t2 with locals := t2.locals.upd 12 (.int ⟨32, false⟩ (byteAt d (off + 16))) }
  have hm3 : t3.mem bd = some d := by simpa [t3] using hm2
  have l0_3 : t3.locals 0 = some (.ptr bd 0) := by simpa [t3, Locals.upd_ne] using l0_2
  have l3_3 : t3.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t3, Locals.upd_ne] using l3_2
  have h13 := png_load_byte_set (dst := 13) (k := 17) hm3 (by omega) hlen l0_3 l3_3 (by omega)
  let t4 : State := { t3 with locals := t3.locals.upd 13 (.int ⟨32, false⟩ (byteAt d (off + 17))) }
  have hw10 : t4.locals 10 = some (.int ⟨32, false⟩ (rd32be d (off + 8))) := by simp [t4, t3, t2, t1]
  have hw11 : t4.locals 11 = some (.int ⟨32, false⟩ (rd32be d (off + 12))) := by simp [t4, t3, t2, t1]
  have h10lt : rd32be d (off + 8) < 4294967296 := by have := rd32be_lt d (off + 8); omega
  have h11lt : rd32be d (off + 12) < 4294967296 := by have := rd32be_lt d (off + 12); omega
  have hdims : EvE Gen.prog t4
      (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0)))) (boolVal false) := by
    have h := png_ihdr_dims_gate hw10 hw11 h10lt h11lt
    have hbf : (rd32be d (off + 8) = 0 || rd32be d (off + 12) = 0) = false := by simp [hdimW, hdimH]
    rw [hbf] at h; exact h
  have hg5 : ExS Gen.prog t4 (.ite (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip) .normal t4 :=
    ExS.ite hdims (truthy_boolVal false) ExS.skip
  have hm4 : t4.mem bd = some d := by simpa [t4, t3, t2, t1] using hm
  have l0_4 : t4.locals 0 = some (.ptr bd 0) := by simpa [t4, t3, t2, t1] using l0
  have l3_4 : t4.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t4, t3, t2, t1] using l3
  have hgate6 : EvE Gen.prog t4
      (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 18)))) 1)))
          (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 19)))) 1)))
          (.const (.int ⟨32, false⟩ 0))))
      (boolVal false) := by
    have h := png_ihdr_method_gate hm4 (by omega) hlen l0_4 l3_4
    have hbf : (byteAt d (off + 18) ≠ 0 || byteAt d (off + 19) ≠ 0) = false := by simp [hmeth.1, hmeth.2]
    rw [hbf] at h; exact h
  have hg6 : ExS Gen.prog t4 (.ite (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 18)))) 1)))
          (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 19)))) 1)))
          (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 6)))) .skip) .normal t4 :=
    ExS.ite hgate6 (truthy_boolVal false) ExS.skip
  -- gate 7
  have hgate7 : EvE Gen.prog t4
      (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1)))
        (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1)))
          (.const (.int ⟨32, false⟩ 1))))
      (boolVal true) := by
    have h := png_ihdr_interlace_gate hm4 (by omega) hlen l0_4 l3_4
    have hbf : (byteAt d (off + 20) ≠ 0 && byteAt d (off + 20) ≠ 1) = true := by
      simp [hbad.1, hbad.2]
    rw [hbf] at h; exact h
  have hret7 : ExS Gen.prog t4
      (.ite (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1)))
        (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1)))
          (.const (.int ⟨32, false⟩ 1))))
        (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 7))) t4 :=
    ExS.ite hgate7 (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine ⟨t4, ?_, ?_, ?_⟩
  · exact ExS.seq hw (ExS.seq hh (ExS.seq h12 (ExS.seq h13 (ExS.seq hg5 (ExS.seq hg6 (ExS.seq_ret hret7))))))
  · rfl
  · rfl

/-- Body error: IHDR gate 4 (saw_ihdr or bad clen) returns 4. -/
theorem pngBody_ihdr_ret4 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIHDR)
    (hbad : (if st.sawIhdr then 1 else 0) ≠ 0 ∨ rd32be d off ≠ 13)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hdlen : off + 8 + rd32be d off + 4 ≤ d.length) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 4))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ (if st.sawIhdr then 1 else 0)) := by
    rw [hfr2 4 (by omega) (by omega)]; exact match_.sawIhdr
  have hsaw : (if st.sawIhdr then 1 else 0) = 0 ∨ (if st.sawIhdr then 1 else 0) = 1 := by
    by_cases h : st.sawIhdr <;> simp [h]
  have hg4 : ExS Gen.prog s2
      (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 4))) s2 :=
    png_ihdr_gate4_ret hsaw l4_2 l28_2 (by have := rd32be_lt d off; omega) hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 4))) s2 := by
    rw [pngBDispatch_eq]
    have hkI : EvE Gen.prog s2 (pngKindTest 73 72 68 82) (boolVal true) :=
      kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
        (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
        (by rw [hk]; unfold cIHDR; rfl)
    exact ExS.ite hkI (truthy_boolVal true) (ExS.seq_ret hg4)
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        (.ret (some (.int ⟨32, true⟩ 4))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']




theorem png_plte_arm_ret8 {s : State} {off clen ct sihdr splte sidat : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l5 : s.locals 5 = some (.int ⟨32, true⟩ splte))
    (l7 : s.locals 7 = some (.int ⟨32, true⟩ sidat))
    (hclen : clen < 4294967296)
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hsplte : splte = 0 ∨ splte = 1) (hsidat : sidat = 0 ∨ sidat = 1)
    (hbad : sihdr = 0 ∨ splte ≠ 0 ∨ sidat ≠ 0 ∨ clen = 0 ∨ clen % 3 ≠ 0) :
    ExS Gen.prog s pngPlteArm (.ret (some (.int ⟨32, true⟩ 8))) s := by
  unfold pngPlteArm
  have h := png_plte_order_gate hsihdr hsplte hsidat l4 l5 l7 l28 hclen
  have hbf : (sihdr = 0 || splte ≠ 0 || sidat ≠ 0 || clen = 0 || clen % 3 ≠ 0) = true := by
    rcases hbad with h | h | h | h | h <;> simp [h]
  rw [hbf] at h
  exact ExS.seq_ret (ExS.ite h (truthy_boolVal true) (ExS.ret (EvE.const _)))

theorem png_plte_arm_ret9 {s : State} {off clen ct sihdr splte sidat : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l5 : s.locals 5 = some (.int ⟨32, true⟩ splte))
    (l7 : s.locals 7 = some (.int ⟨32, true⟩ sidat))
    (l13 : s.locals 13 = some (.int ⟨32, false⟩ ct))
    (hclen : clen < 4294967296) (hct : ct < 4294967296)
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hsplte : splte = 0 ∨ splte = 1) (hsidat : sidat = 0 ∨ sidat = 1)
    (hg1ok : ¬ (sihdr = 0 ∨ splte ≠ 0 ∨ sidat ≠ 0 ∨ clen = 0 ∨ clen % 3 ≠ 0))
    (hbad : ct ≠ 2 ∧ ct ≠ 3 ∧ ct ≠ 6) :
    ExS Gen.prog s pngPlteArm (.ret (some (.int ⟨32, true⟩ 9))) s := by
  unfold pngPlteArm
  have h1 := png_plte_order_gate hsihdr hsplte hsidat l4 l5 l7 l28 hclen
  have hbf1 : (sihdr = 0 || splte ≠ 0 || sidat ≠ 0 || clen = 0 || clen % 3 ≠ 0) = false := by
    revert hg1ok; cases sihdr <;> cases splte <;> cases sidat <;> simp <;> omega
  rw [hbf1] at h1
  have h2 := png_plte_type_gate l13 hct
  have hbf2 : (ct ≠ 2 && ct ≠ 3 && ct ≠ 6) = true := by simp [hbad.1, hbad.2.1, hbad.2.2]
  rw [hbf2] at h2
  exact ExS.seq (ExS.ite h1 (truthy_boolVal false) ExS.skip)
    (ExS.seq_ret (ExS.ite h2 (truthy_boolVal true) (ExS.ret (EvE.const _))))

theorem png_plte_arm_ret10 {s : State} {off clen ct sihdr splte sidat : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l5 : s.locals 5 = some (.int ⟨32, true⟩ splte))
    (l7 : s.locals 7 = some (.int ⟨32, true⟩ sidat))
    (l13 : s.locals 13 = some (.int ⟨32, false⟩ ct))
    (hclen : clen < 4294967296) (hct : ct < 4294967296)
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hsplte : splte = 0 ∨ splte = 1) (hsidat : sidat = 0 ∨ sidat = 1)
    (hg1ok : ¬ (sihdr = 0 ∨ splte ≠ 0 ∨ sidat ≠ 0 ∨ clen = 0 ∨ clen % 3 ≠ 0))
    (hg2ok : ¬ (ct ≠ 2 ∧ ct ≠ 3 ∧ ct ≠ 6))
    (hbad : 256 < clen / 3) :
    ExS Gen.prog s pngPlteArm (.ret (some (.int ⟨32, true⟩ 10))) s := by
  unfold pngPlteArm
  have h1 := png_plte_order_gate hsihdr hsplte hsidat l4 l5 l7 l28 hclen
  have hbf1 : (sihdr = 0 || splte ≠ 0 || sidat ≠ 0 || clen = 0 || clen % 3 ≠ 0) = false := by
    revert hg1ok; cases sihdr <;> cases splte <;> cases sidat <;> simp <;> omega
  rw [hbf1] at h1
  have h2 := png_plte_type_gate l13 hct
  have hbf2 : (ct ≠ 2 && ct ≠ 3 && ct ≠ 6) = false := by
    revert hg2ok; simp only [Bool.and_eq_false_iff, bne_iff_ne, ne_eq, decide_eq_false_iff_not, not_and, not_not]; intro h; tauto
  rw [hbf2] at h2
  have h3 := png_plte_size_gate l28 hclen
  have hbf3 : (256 < clen / 3) = true := by simp [hbad]
  simp only [hbf3] at h3
  exact ExS.seq (ExS.ite h1 (truthy_boolVal false) ExS.skip)
    (ExS.seq (ExS.ite h2 (truthy_boolVal false) ExS.skip)
      (ExS.seq_ret (ExS.ite h3 (truthy_boolVal true) (ExS.ret (EvE.const _)))))

theorem png_cgbi_arm_ret11 {s : State} {sihdr scgbi : Nat}
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l9 : s.locals 9 = some (.int ⟨32, true⟩ scgbi))
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hscgbi : scgbi = 0 ∨ scgbi = 1)
    (hbad : sihdr ≠ 0 ∨ scgbi ≠ 0) :
    ExS Gen.prog s pngCgbiArm (.ret (some (.int ⟨32, true⟩ 11))) s := by
  unfold pngCgbiArm
  have h := png_cgbi_gate hsihdr hscgbi l4 l9
  have hbf : (sihdr ≠ 0 || scgbi ≠ 0) = true := by
    rcases hbad with h | h <;> simp [h]
  rw [hbf] at h
  exact ExS.seq_ret (ExS.ite h (truthy_boolVal true) (ExS.ret (EvE.const _)))

/-- tRNS arm returns 12 when order gate fails. -/
theorem png_trns_arm_ret12 {s : State} {off clen ct pe sihdr strns sidat : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l6 : s.locals 6 = some (.int ⟨32, true⟩ strns))
    (l7 : s.locals 7 = some (.int ⟨32, true⟩ sidat))
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hstrns : strns = 0 ∨ strns = 1) (hsidat : sidat = 0 ∨ sidat = 1)
    (hbad : sihdr = 0 ∨ strns ≠ 0 ∨ sidat ≠ 0) :
    ExS Gen.prog s pngTrnsArm (.ret (some (.int ⟨32, true⟩ 12))) s := by
  unfold pngTrnsArm
  have h := png_trns_order_gate hsihdr hstrns hsidat l4 l6 l7
  have hbf : (sihdr = 0 || strns ≠ 0 || sidat ≠ 0) = true := by
    rcases hbad with h | h | h <;> simp [h]
  rw [hbf] at h
  exact ExS.seq_ret (ExS.ite h (truthy_boolVal true) (ExS.ret (EvE.const _)))

/-- tRNS arm returns 13 when palette gate fails. -/
theorem png_trns_arm_ret13 {s : State} {off clen ct pe sihdr strns sidat : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l6 : s.locals 6 = some (.int ⟨32, true⟩ strns))
    (l7 : s.locals 7 = some (.int ⟨32, true⟩ sidat))
    (l13 : s.locals 13 = some (.int ⟨32, false⟩ ct))
    (l16 : s.locals 16 = some (.int ⟨32, false⟩ pe))
    (hclen : clen < 4294967296) (hct : ct < 4294967296) (hpe : pe < 4294967296)
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hstrns : strns = 0 ∨ strns = 1) (hsidat : sidat = 0 ∨ sidat = 1)
    (hg1ok : ¬ (sihdr = 0 ∨ strns ≠ 0 ∨ sidat ≠ 0))
    (hbad : ct = 3 ∧ (pe = 0 ∨ pe < clen)) :
    ExS Gen.prog s pngTrnsArm (.ret (some (.int ⟨32, true⟩ 13))) s := by
  unfold pngTrnsArm
  have h1 := png_trns_order_gate hsihdr hstrns hsidat l4 l6 l7
  have hbf1 : (sihdr = 0 || strns ≠ 0 || sidat ≠ 0) = false := by
    revert hg1ok; cases sihdr <;> cases strns <;> cases sidat <;> simp <;> omega
  rw [hbf1] at h1
  have h2 := png_trns_size_gate l13 l16 l28 hct hpe hclen
  have hbf2 : (ct = 3 && (pe = 0 || clen > pe)) = true := by
    rcases hbad.2 with h | h <;> simp [hbad.1, h]
  rw [hbf2] at h2
  exact ExS.seq (ExS.ite h1 (truthy_boolVal false) ExS.skip)
    (ExS.seq_ret (ExS.ite h2 (truthy_boolVal true) (ExS.ret (EvE.const _))))

/-- IDAT arm returns 14 when sawIhdr is false. -/
theorem png_idat_arm_ret14 {s : State} {clen isz sihdr : Nat}
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l19 : s.locals 19 = some (.int ⟨64, false⟩ isz))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (hsihdr : sihdr = 0 ∨ sihdr = 1)
    (hbad : sihdr = 0) :
    ExS Gen.prog s pngIdatArm (.ret (some (.int ⟨32, true⟩ 14))) s := by
  unfold pngIdatArm
  have h := png_idat_order_gate hsihdr l4
  have hbf : (sihdr = 0) = true := by simp [hbad]
  simp only [hbf] at h
  exact ExS.seq_ret (ExS.ite h (truthy_boolVal true) (ExS.ret (EvE.const _)))

/-- IEND arm returns 16 when clen != 0. -/
theorem png_iend_arm_ret16 {s : State} {clen : Nat}
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hclen : clen < 4294967296)
    (hbad : clen ≠ 0) :
    ExS Gen.prog s pngIendArm (.ret (some (.int ⟨32, true⟩ 16))) s := by
  unfold pngIendArm
  have h := png_iend_gate l28 hclen
  have hbf : (clen ≠ 0) = true := by simp [hbad]
  simp only [hbf] at h
  exact ExS.seq_ret (ExS.ite h (truthy_boolVal true) (ExS.ret (EvE.const _)))


/-- Body ret 8: PLTE order/length gate. -/
theorem pngBody_plte_ret8 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cPLTE)
    (hsihdr : st.sawIhdr = true) (hsplte : st.sawPlte = false) (hsidat : st.sawIdat = false)
    (hbad : (1:Nat) = 0 ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ rd32be d off = 0 ∨ rd32be d off % 3 ≠ 0)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 8))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 1) := by rw [hfr2 4 (by omega) (by omega)]; rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 1 from by simp [hsihdr]]
  have l5_2 : s2.locals 5 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 5 (by omega) (by omega)]; rw [match_.sawPlte, show (if st.sawPlte then 1 else 0) = 0 from by simp [hsplte]]
  have l7_2 : s2.locals 7 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 7 (by omega) (by omega)]; rw [match_.sawIdat, show (if st.sawIdat then 1 else 0) = 0 from by simp [hsidat]]
  have hsihdr' : (1:Nat) = 0 ∨ (1:Nat) = 1 := Or.inr rfl
  have hsplte' : (0:Nat) = 0 ∨ (0:Nat) = 1 := Or.inl rfl
  have hsidat' : (0:Nat) = 0 ∨ (0:Nat) = 1 := Or.inl rfl
  have harm := png_plte_arm_ret8 (off:=off) (ct:=st.colorType) (sihdr:=1) (splte:=0) (sidat:=0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) l28_2 l4_2 l5_2 l7_2
      (by have := rd32be_lt d off; omega) hsihdr' hsplte' hsidat' (by
        rcases hbad with h | h | h | h | h
        · exact Or.inl h
        · simp [hsplte] at h
        · simp [hsidat] at h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 8))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
      (by rw [hk]; decide)
    have hkP := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide)
      (by rw [hk]; unfold cPLTE; rfl)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    exact ExS.ite hkP (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        (.ret (some (.int ⟨32, true⟩ 8))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body ret 9: PLTE color type gate. -/
theorem pngBody_plte_ret9 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cPLTE)
    (hsihdr : st.sawIhdr = true) (hsplte : st.sawPlte = false) (hsidat : st.sawIdat = false)
    (hg1ok : ¬ ((1:Nat) = 0 ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ rd32be d off = 0 ∨ rd32be d off % 3 ≠ 0))
    (hbad : st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hranges : PngRanges st) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 9))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 1) := by rw [hfr2 4 (by omega) (by omega)]; rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 1 from by simp [hsihdr]]
  have l5_2 : s2.locals 5 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 5 (by omega) (by omega)]; rw [match_.sawPlte, show (if st.sawPlte then 1 else 0) = 0 from by simp [hsplte]]
  have l7_2 : s2.locals 7 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 7 (by omega) (by omega)]; rw [match_.sawIdat, show (if st.sawIdat then 1 else 0) = 0 from by simp [hsidat]]
  have l13_2 : s2.locals 13 = some (.int ⟨32, false⟩ st.colorType) := by rw [hfr2 13 (by omega) (by omega)]; exact match_.colorType
  have harm := png_plte_arm_ret9 (off:=off) (clen:=rd32be d off) (ct:=st.colorType) (sihdr:=1) (splte:=0) (sidat:=0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) l28_2 l4_2 l5_2 l7_2 l13_2
      (by have := rd32be_lt d off; omega) hranges.colorType32
      (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
      (by intro h; apply hg1ok; rcases h with h|h|h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inl (by simp_all))
          · exact Or.inr (Or.inr (Or.inl (by simp_all)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 9))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    have hkP := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; unfold cPLTE; rfl)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    exact ExS.ite hkP (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv))))) (.ret (some (.int ⟨32, true⟩ 9))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body ret 10: PLTE palette size gate. -/
theorem pngBody_plte_ret10 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cPLTE)
    (hsihdr : st.sawIhdr = true) (hsplte : st.sawPlte = false) (hsidat : st.sawIdat = false)
    (hg1ok : ¬ ((1:Nat) = 0 ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ rd32be d off = 0 ∨ rd32be d off % 3 ≠ 0))
    (hg2ok : ¬ (st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6))
    (hbad : 256 < rd32be d off / 3)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 10))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 1) := by rw [hfr2 4 (by omega) (by omega)]; rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 1 from by simp [hsihdr]]
  have l5_2 : s2.locals 5 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 5 (by omega) (by omega)]; rw [match_.sawPlte, show (if st.sawPlte then 1 else 0) = 0 from by simp [hsplte]]
  have l7_2 : s2.locals 7 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 7 (by omega) (by omega)]; rw [match_.sawIdat, show (if st.sawIdat then 1 else 0) = 0 from by simp [hsidat]]
  have l13_2 : s2.locals 13 = some (.int ⟨32, false⟩ st.colorType) := by rw [hfr2 13 (by omega) (by omega)]; exact match_.colorType
  have harm := png_plte_arm_ret10 (off:=off) (clen:=rd32be d off) (ct:=st.colorType) (sihdr:=1) (splte:=0) (sidat:=0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) l28_2 l4_2 l5_2 l7_2 l13_2
      (by have := rd32be_lt d off; omega) (by omega)
      (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
      (by intro h; apply hg1ok; rcases h with h|h|h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inl (by simp_all))
          · exact Or.inr (Or.inr (Or.inl (by simp_all)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      hg2ok hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 10))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    have hkP := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; unfold cPLTE; rfl)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    exact ExS.ite hkP (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv))))) (.ret (some (.int ⟨32, true⟩ 10))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body ret 11: CgBI gate. -/
theorem pngBody_cgbi_ret11 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cCgBI)
    (hbad : st.sawIhdr = true ∨ st.cgbi = true)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 11))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ (if st.sawIhdr then 1 else 0)) := by rw [hfr2 4 (by omega) (by omega)]; exact match_.sawIhdr
  have l9_2 : s2.locals 9 = some (.int ⟨32, true⟩ (if st.cgbi then 1 else 0)) := by rw [hfr2 9 (by omega) (by omega)]; exact match_.isCgbi
  have hsihdr' : (if st.sawIhdr then 1 else 0) = 0 ∨ (if st.sawIhdr then 1 else 0) = 1 := by by_cases h : st.sawIhdr <;> simp [h]
  have hscgbi' : (if st.cgbi then 1 else 0) = 0 ∨ (if st.cgbi then 1 else 0) = 1 := by by_cases h : st.cgbi <;> simp [h]
  have harm := png_cgbi_arm_ret11 l4_2 l9_2 hsihdr' hscgbi' (by
    rcases hbad with h | h <;> simp [h])
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 11))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    have hkP := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkP (truthy_boolVal false) ?_
    rw [pngDCgbi_eq]
    have hkC := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 67 103 66 73 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; unfold cCgBI; rfl)
    exact ExS.ite hkC (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv))))) (.ret (some (.int ⟨32, true⟩ 11))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body ret 12: tRNS order gate. -/
theorem pngBody_trns_ret12 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = ctRNS)
    (hbad : st.sawIhdr = false ∨ st.sawTrns = true ∨ st.sawIdat = true)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 12))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ (if st.sawIhdr then 1 else 0)) := by rw [hfr2 4 (by omega) (by omega)]; exact match_.sawIhdr
  have l6_2 : s2.locals 6 = some (.int ⟨32, true⟩ (if st.sawTrns then 1 else 0)) := by rw [hfr2 6 (by omega) (by omega)]; exact match_.sawTrns
  have l7_2 : s2.locals 7 = some (.int ⟨32, true⟩ (if st.sawIdat then 1 else 0)) := by rw [hfr2 7 (by omega) (by omega)]; exact match_.sawIdat
  have hsihdr' : (if st.sawIhdr then 1 else 0) = 0 ∨ (if st.sawIhdr then 1 else 0) = 1 := by by_cases h : st.sawIhdr <;> simp [h]
  have hstrns' : (if st.sawTrns then 1 else 0) = 0 ∨ (if st.sawTrns then 1 else 0) = 1 := by by_cases h : st.sawTrns <;> simp [h]
  have hsidat' : (if st.sawIdat then 1 else 0) = 0 ∨ (if st.sawIdat then 1 else 0) = 1 := by by_cases h : st.sawIdat <;> simp [h]
  have harm := png_trns_arm_ret12 (off:=off) (clen:=rd32be d off) (ct:=st.colorType) (pe:=st.palEntries)
      (sihdr:=(if st.sawIhdr then 1 else 0)) (strns:=(if st.sawTrns then 1 else 0)) (sidat:=(if st.sawIdat then 1 else 0))
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) l28_2 l4_2 l6_2 l7_2 hsihdr' hstrns' hsidat' (by
        rcases hbad with h | h | h <;> simp [h])
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 12))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    have hkP := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkP (truthy_boolVal false) ?_
    rw [pngDCgbi_eq]
    have hkC := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 67 103 66 73 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkC (truthy_boolVal false) ?_
    rw [pngDTrns_eq]
    have hkT := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 116 82 78 83 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; unfold ctRNS; rfl)
    exact ExS.ite hkT (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv))))) (.ret (some (.int ⟨32, true⟩ 12))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body ret 13: tRNS palette gate. -/
theorem pngBody_trns_ret13 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = ctRNS)
    (hsihdr : st.sawIhdr = true) (hstrns : st.sawTrns = false) (hsidat : st.sawIdat = false)
    (hbad : st.colorType = 3 ∧ (st.palEntries = 0 ∨ st.palEntries < rd32be d off))
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hranges : PngRanges st) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 13))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 1) := by rw [hfr2 4 (by omega) (by omega)]; rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 1 from by simp [hsihdr]]
  have l6_2 : s2.locals 6 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 6 (by omega) (by omega)]; rw [match_.sawTrns, show (if st.sawTrns then 1 else 0) = 0 from by simp [hstrns]]
  have l7_2 : s2.locals 7 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 7 (by omega) (by omega)]; rw [match_.sawIdat, show (if st.sawIdat then 1 else 0) = 0 from by simp [hsidat]]
  have l13_2 : s2.locals 13 = some (.int ⟨32, false⟩ st.colorType) := by rw [hfr2 13 (by omega) (by omega)]; exact match_.colorType
  have l16_2 : s2.locals 16 = some (.int ⟨32, false⟩ st.palEntries) := by rw [hfr2 16 (by omega) (by omega)]; exact match_.palEntries
  have harm := png_trns_arm_ret13 (off:=off) (clen:=rd32be d off) (ct:=st.colorType) (pe:=st.palEntries)
      (sihdr:=1) (strns:=0) (sidat:=0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) l28_2 l4_2 l6_2 l7_2 l13_2 l16_2
      (by have := rd32be_lt d off; omega) hranges.colorType32 hranges.palEntries32
      (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
      (by intro h; rcases h with h|h|h <;> simp_all)
      hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 13))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    have hkP := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkP (truthy_boolVal false) ?_
    rw [pngDCgbi_eq]
    have hkC := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 67 103 66 73 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkC (truthy_boolVal false) ?_
    rw [pngDTrns_eq]
    have hkT := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 116 82 78 83 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; unfold ctRNS; rfl)
    exact ExS.ite hkT (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv))))) (.ret (some (.int ⟨32, true⟩ 13))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body ret 14: IDAT order gate. -/
theorem pngBody_idat_ret14 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIDAT)
    (hbad : st.sawIhdr = false)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 14))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 4 (by omega) (by omega)]; rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 0 from by simp [hbad]]
  have harm := png_idat_arm_ret14 (clen:=rd32be d off) (isz:=st.idatSize) (sihdr:=0) l28_2
      (by rw [hfr2 19 (by omega) (by omega)]; exact match_.idatSize) l4_2 (Or.inl rfl) rfl
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 14))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    have hkP := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkP (truthy_boolVal false) ?_
    rw [pngDCgbi_eq]
    have hkC := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 67 103 66 73 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkC (truthy_boolVal false) ?_
    rw [pngDTrns_eq]
    have hkT := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 116 82 78 83 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkT (truthy_boolVal false) ?_
    rw [pngDIdat_eq]
    have hkD := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 68 65 84 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; unfold cIDAT; rfl)
    exact ExS.ite hkD (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv))))) (.ret (some (.int ⟨32, true⟩ 14))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body ret 16: IEND clen gate. -/
theorem pngBody_iend_ret16 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIEND)
    (hbad : rd32be d off ≠ 0)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 16))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have harm := png_iend_arm_ret16 l28_2 (by have := rd32be_lt d off; omega) hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 16))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    have hkP := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkP (truthy_boolVal false) ?_
    rw [pngDCgbi_eq]
    have hkC := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 67 103 66 73 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkC (truthy_boolVal false) ?_
    rw [pngDTrns_eq]
    have hkT := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 116 82 78 83 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkT (truthy_boolVal false) ?_
    rw [pngDIdat_eq]
    have hkD := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 68 65 84 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkD (truthy_boolVal false) ?_
    rw [pngDIend_eq]
    have hkE := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 69 78 68 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; unfold cIEND; rfl)
    exact ExS.ite hkE (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv))))) (.ret (some (.int ⟨32, true⟩ 16))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body error: IHDR bad dims returns 5. -/
theorem pngBody_ihdr_ret5 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (ho21 : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIHDR)
    (hsaw : st.sawIhdr = false) (hclen13 : rd32be d off = 13)
    (hbad : rd32be d (off + 8) = 0 ∨ rd32be d (off + 12) = 0)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hdlen : off + 8 + rd32be d off + 4 ≤ d.length) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 5))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 0) := by
    rw [hfr2 4 (by omega) (by omega), match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 0 from by simp [hsaw]]
  have hg4ok : ExS Gen.prog s2
      (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip)
      .normal s2 :=
    png_ihdr_gate4_exS (saw := 0) (Or.inl rfl) rfl l4_2 l28_2 (by have := rd32be_lt d off; omega) hclen13
  obtain ⟨s5, harm, hmem5, hro5⟩ := png_ihdr_arm_ret5 hmem2 hlen ho21 (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 5))) s5 := by
    rw [pngBDispatch_eq]
    have hkI : EvE Gen.prog s2 (pngKindTest 73 72 68 82) (boolVal true) :=
      kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
        (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
        (by rw [hk]; unfold cIHDR; rfl)
    exact ExS.ite hkI (truthy_boolVal true) (ExS.seq hg4ok harm)
  refine ⟨s5, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        (.ret (some (.int ⟨32, true⟩ 5))) s5 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem5, hmem2']
  · rw [hro5, hro2']

/-- Body error: IHDR bad compression/filter returns 6. -/
theorem pngBody_ihdr_ret6 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (ho21 : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIHDR)
    (hsaw : st.sawIhdr = false) (hclen13 : rd32be d off = 13)
    (hdimW : rd32be d (off + 8) ≠ 0) (hdimH : rd32be d (off + 12) ≠ 0)
    (hbad : byteAt d (off + 18) ≠ 0 ∨ byteAt d (off + 19) ≠ 0)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hdlen : off + 8 + rd32be d off + 4 ≤ d.length) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 6))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 0) := by
    rw [hfr2 4 (by omega) (by omega), match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 0 from by simp [hsaw]]
  have hg4ok : ExS Gen.prog s2
      (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip)
      .normal s2 :=
    png_ihdr_gate4_exS (saw := 0) (Or.inl rfl) rfl l4_2 l28_2 (by have := rd32be_lt d off; omega) hclen13
  obtain ⟨s6, harm, hmem6, hro6⟩ := png_ihdr_arm_ret6 hmem2 hlen ho21 (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) hdimW hdimH hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 6))) s6 := by
    rw [pngBDispatch_eq]
    have hkI : EvE Gen.prog s2 (pngKindTest 73 72 68 82) (boolVal true) :=
      kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
        (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
        (by rw [hk]; unfold cIHDR; rfl)
    exact ExS.ite hkI (truthy_boolVal true) (ExS.seq hg4ok harm)
  refine ⟨s6, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        (.ret (some (.int ⟨32, true⟩ 6))) s6 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem6, hmem2']
  · rw [hro6, hro2']

/-- Body error: IHDR bad interlace returns 7. -/
theorem pngBody_ihdr_ret7 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (ho21 : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIHDR)
    (hsaw : st.sawIhdr = false) (hclen13 : rd32be d off = 13)
    (hdimW : rd32be d (off + 8) ≠ 0) (hdimH : rd32be d (off + 12) ≠ 0)
    (hmeth : byteAt d (off + 18) = 0 ∧ byteAt d (off + 19) = 0)
    (hbad : byteAt d (off + 20) ≠ 0 ∧ byteAt d (off + 20) ≠ 1)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hdlen : off + 8 + rd32be d off + 4 ≤ d.length) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 7))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 0) := by
    rw [hfr2 4 (by omega) (by omega), match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 0 from by simp [hsaw]]
  have hg4ok : ExS Gen.prog s2
      (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip)
      .normal s2 :=
    png_ihdr_gate4_exS (saw := 0) (Or.inl rfl) rfl l4_2 l28_2 (by have := rd32be_lt d off; omega) hclen13
  obtain ⟨s7, harm, hmem7, hro7⟩ := png_ihdr_arm_ret7 hmem2 hlen ho21 (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) hdimW hdimH hmeth hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 7))) s7 := by
    rw [pngBDispatch_eq]
    have hkI : EvE Gen.prog s2 (pngKindTest 73 72 68 82) (boolVal true) :=
      kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
        (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
        (by rw [hk]; unfold cIHDR; rfl)
    exact ExS.ite hkI (truthy_boolVal true) (ExS.seq hg4ok harm)
  refine ⟨s7, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        (.ret (some (.int ⟨32, true⟩ 7))) s7 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem7, hmem2']
  · rw [hro7, hro2']

/-! ### Fuel induction over the PNG chunk loop -/

/-- The C loop condition is `off + 12 <= size`. -/
private theorem pngGuard_true {off size : Nat} (h : off + 12 ≤ size) :
    truthy (boolVal (decide (off + 12 ≤ size))) = .ok true := by
  rw [truthy_boolVal]; simp [h]

/-- One body iteration: guard true, body normal (advance is inside pngBody), recurse. -/
private theorem pngLoop_next {s s1 s3 : State} {off size : Nat} {r : Outcome}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hcond : off + 12 ≤ size) (hoff12 : off + 12 < 18446744073709551616)
    (hbody : ExS Gen.prog s pngBody .normal s1)
    (hrec : ExS Gen.prog s1 Gen.ni_png_header_loop0 r s3) :
    ExS Gen.prog s Gen.ni_png_header_loop0 r s3 := by
  have hcondEv := png_loop_guard_evE l3 l1 hoff12
  have hite : ExS Gen.prog s (.ite (.bin .le (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12))))
      (.var 1)) pngBody .brk) .normal s1 :=
    ExS.ite hcondEv (pngGuard_true hcond) hbody
  exact ExS.loop_next hite (Or.inl rfl) ExS.skip hrec

/-- Body returns error: loop returns error. -/
private theorem pngLoop_ret {s s1 : State} {off size e : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hcond : off + 12 ≤ size) (hoff12 : off + 12 < 18446744073709551616)
    (hbody : ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ e))) s1) :
    ExS Gen.prog s Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s1 := by
  have hcondEv := png_loop_guard_evE l3 l1 hoff12
  have hite : ExS Gen.prog s (.ite (.bin .le (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12))))
      (.var 1)) pngBody .brk) (.ret (some (.int ⟨32, true⟩ e))) s1 :=
    ExS.ite hcondEv (pngGuard_true hcond) hbody
  exact ExS.loop_ret hite

/-- Body breaks (IEND): loop exits normally. -/
private theorem pngLoop_brk {s s1 : State} {off size : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hcond : off + 12 ≤ size) (hoff12 : off + 12 < 18446744073709551616)
    (hbody : ExS Gen.prog s pngBody .brk s1) :
    ExS Gen.prog s Gen.ni_png_header_loop0 .normal s1 := by
  have hcondEv := png_loop_guard_evE l3 l1 hoff12
  have hite : ExS Gen.prog s (.ite (.bin .le (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12))))
      (.var 1)) pngBody .brk) .brk s1 :=
    ExS.ite hcondEv (pngGuard_true hcond) hbody
  exact ExS.loop_brk hite

/-- PngRanges is preserved by IHDR success. -/
private theorem pngRanges_ihdr {st : PngSt} {d : List UInt8} {off : Nat}
    (hr : PngRanges st) (hw : rd32be d (off + 8) < 4294967296) (hh : rd32be d (off + 12) < 4294967296)
    (hbd : byteAt d (off + 16) < 4294967296) (hct : byteAt d (off + 17) < 4294967296)
    (hil : byteAt d (off + 20) < 4294967296) :
    PngRanges (pngIhdrSt d off st) := by
  refine ⟨hw, hh, hbd, hct, hil, hr.palOff64, hr.palEntries32, hr.trnsOff64, hr.trnsCount32, hr.idatSize64⟩

private theorem pngRanges_plte {st : PngSt} {clen off : Nat}
    (hr : PngRanges st) (hoff : off + 8 < 18446744073709551616) (he : clen / 3 < 4294967296) :
    PngRanges (pngPlteSt clen off st) := by
  refine ⟨hr.width32, hr.height32, hr.bitDepth32, hr.colorType32, hr.interlace32, hoff, he, hr.trnsOff64, hr.trnsCount32, hr.idatSize64⟩

private theorem pngRanges_cgbi {st : PngSt} (hr : PngRanges st) : PngRanges (pngCgbiSt st) := by
  refine ⟨hr.width32, hr.height32, hr.bitDepth32, hr.colorType32, hr.interlace32, hr.palOff64, hr.palEntries32, hr.trnsOff64, hr.trnsCount32, hr.idatSize64⟩

private theorem pngRanges_trns {st : PngSt} {clen off : Nat}
    (hr : PngRanges st) (hoff : off + 8 < 18446744073709551616) (hc : clen < 4294967296) :
    PngRanges (pngTrnsSt clen off st) := by
  refine ⟨hr.width32, hr.height32, hr.bitDepth32, hr.colorType32, hr.interlace32, hr.palOff64, hr.palEntries32, hoff, hc, hr.idatSize64⟩

private theorem pngRanges_idat {st : PngSt} {clen : Nat}
    (hr : PngRanges st) (h : st.idatSize + clen < 18446744073709551616) :
    PngRanges (pngIdatSt clen st) := by
  refine ⟨hr.width32, hr.height32, hr.bitDepth32, hr.colorType32, hr.interlace32, hr.palOff64, hr.palEntries32, hr.trnsOff64, hr.trnsCount32, h⟩

private theorem pngRanges_iend {st : PngSt} (hr : PngRanges st) : PngRanges (pngIendSt st) := by
  refine ⟨hr.width32, hr.height32, hr.bitDepth32, hr.colorType32, hr.interlace32, hr.palOff64, hr.palEntries32, hr.trnsOff64, hr.trnsCount32, hr.idatSize64⟩

/-- Unknown-chunk dispatch: if no known kind matches, pngBDispatch is `.skip`. -/
private theorem pngBDispatch_unknown_exS {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 8 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hneIHDR : (d.drop (off + 4)).take 4 ≠ cIHDR)
    (hnePLTE : (d.drop (off + 4)).take 4 ≠ cPLTE)
    (hneCgBI : (d.drop (off + 4)).take 4 ≠ cCgBI)
    (hneTRNS : (d.drop (off + 4)).take 4 ≠ ctRNS)
    (hneIDAT : (d.drop (off + 4)).take 4 ≠ cIDAT)
    (hneIEND : (d.drop (off + 4)).take 4 ≠ cIEND) :
    ExS Gen.prog s pngBDispatch .normal s := by
  rw [pngBDispatch_eq]
  have hkI := kindtest_false_of_ne hm ho hlen l0 l3 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
    (by intro h; apply hneIHDR; simpa [cIHDR] using h)
  refine ExS.ite hkI (truthy_boolVal false) ?_
  rw [pngDPlte_eq]
  have hkP := kindtest_false_of_ne hm ho hlen l0 l3 80 76 84 69 (by decide) (by decide) (by decide) (by decide)
    (by intro h; apply hnePLTE; simpa [cPLTE] using h)
  refine ExS.ite hkP (truthy_boolVal false) ?_
  rw [pngDCgbi_eq]
  have hkC := kindtest_false_of_ne hm ho hlen l0 l3 67 103 66 73 (by decide) (by decide) (by decide) (by decide)
    (by intro h; apply hneCgBI; simpa [cCgBI] using h)
  refine ExS.ite hkC (truthy_boolVal false) ?_
  rw [pngDTrns_eq]
  have hkT := kindtest_false_of_ne hm ho hlen l0 l3 116 82 78 83 (by decide) (by decide) (by decide) (by decide)
    (by intro h; apply hneTRNS; simpa [ctRNS] using h)
  refine ExS.ite hkT (truthy_boolVal false) ?_
  rw [pngDIdat_eq]
  have hkD := kindtest_false_of_ne hm ho hlen l0 l3 73 68 65 84 (by decide) (by decide) (by decide) (by decide)
    (by intro h; apply hneIDAT; simpa [cIDAT] using h)
  refine ExS.ite hkD (truthy_boolVal false) ?_
  rw [pngDIend_eq]
  have hkE := kindtest_false_of_ne hm ho hlen l0 l3 73 69 78 68 (by decide) (by decide) (by decide) (by decide)
    (by intro h; apply hneIEND; simpa [cIEND] using h)
  exact ExS.ite hkE (truthy_boolVal false) ExS.skip


/-- Induction hypothesis used by the standalone chunk-arm lemmas. -/
private def PngLoopIH (n bd size : Nat) (d : List UInt8) : Prop :=
  ∀ (off' : Nat) (st' : PngSt) (s' : State),
    s'.mem bd = some d → off' ≤ size →
    s'.locals 0 = some (.ptr bd 0) → s'.locals 1 = some (.int ⟨64, false⟩ size) →
    PngLocalsMatch off' st' s' → PngRanges st' → st'.idatSize ≤ off' → s'.ro = false →
    (∀ st'', pngHeaderLoop n d size off' st' = .ok st'' →
      ∃ off'' s'', ExS Gen.prog s' Gen.ni_png_header_loop0 .normal s'' ∧
        PngLocalsMatch off'' st'' s'' ∧ s''.mem = s'.mem ∧ s''.ro = false) ∧
    (∀ e, pngHeaderLoop n d size off' st' = .error e → e ≠ 99 →
      ∃ s'', ExS Gen.prog s' Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s'' ∧
        s''.mem = s'.mem ∧ s''.ro = false)

/-- `PngLocalsMatch` rebuilt after an unknown-chunk advance. -/
private theorem pngUnknownMatch
    (off total : Nat) (d : List UInt8) (st : PngSt) (s s2h s7 : State)
    (match_ : PngLocalsMatch off st s)
    (hfr2 : ∀ k, k ≠ 28 → k ≠ 29 → s2h.locals k = s.locals k)
    (hs7 : s7 = { s2h with locals := s2h.locals.upd 3 (.int ⟨64, false⟩ (off + (8 + rd32be d off + 4))) })
    (htotal_def : total = 8 + rd32be d off + 4) :
    PngLocalsMatch (off + total) st s7 := by
  have hmatch7' : PngLocalsMatch (off + (8 + rd32be d off + 4)) st s7 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hs7]
    · simp [hs7, Locals.upd_ne]; rw [hfr2 4 (by omega) (by omega)]; exact match_.sawIhdr
    · simp [hs7, Locals.upd_ne]; rw [hfr2 5 (by omega) (by omega)]; exact match_.sawPlte
    · simp [hs7, Locals.upd_ne]; rw [hfr2 6 (by omega) (by omega)]; exact match_.sawTrns
    · simp [hs7, Locals.upd_ne]; rw [hfr2 7 (by omega) (by omega)]; exact match_.sawIdat
    · simp [hs7, Locals.upd_ne]; rw [hfr2 8 (by omega) (by omega)]; exact match_.sawIend
    · simp [hs7, Locals.upd_ne]; rw [hfr2 9 (by omega) (by omega)]; exact match_.isCgbi
    · simp [hs7, Locals.upd_ne]; rw [hfr2 10 (by omega) (by omega)]; exact match_.width
    · simp [hs7, Locals.upd_ne]; rw [hfr2 11 (by omega) (by omega)]; exact match_.height
    · simp [hs7, Locals.upd_ne]; rw [hfr2 12 (by omega) (by omega)]; exact match_.bitDepth
    · simp [hs7, Locals.upd_ne]; rw [hfr2 13 (by omega) (by omega)]; exact match_.colorType
    · simp [hs7, Locals.upd_ne]; rw [hfr2 14 (by omega) (by omega)]; exact match_.interlace
    · simp [hs7, Locals.upd_ne]; rw [hfr2 15 (by omega) (by omega)]; exact match_.palOff
    · simp [hs7, Locals.upd_ne]; rw [hfr2 16 (by omega) (by omega)]; exact match_.palEntries
    · simp [hs7, Locals.upd_ne]; rw [hfr2 17 (by omega) (by omega)]; exact match_.trnsOff
    · simp [hs7, Locals.upd_ne]; rw [hfr2 18 (by omega) (by omega)]; exact match_.trnsCount
    · simp [hs7, Locals.upd_ne]; rw [hfr2 19 (by omega) (by omega)]; exact match_.idatSize
  rw [htotal_def]; exact hmatch7'

/-- Unknown-chunk arm, factored out of `ni_png_header_loop_dispatch`. -/
private theorem pngLoop_unknown_exS
    (n bd size off total : Nat) (d : List UInt8) (st : PngSt) (s : State) (k : List UInt8)
    (ih : PngLoopIH n bd size d)
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616) (hsz : size ≤ d.length)
    (h4 : off + 4 ≤ d.length) (h8 : off + 8 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0)) (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hranges : PngRanges st) (hidatOff : st.idatSize ≤ off) (hro : s.ro = false)
    (hcond : off + 12 ≤ size) (hoff12 : off + 12 < 18446744073709551616)
    (hk_def : k = (d.drop (off + 4)).take 4)
    (htotal_def : total = 8 + rd32be d off + 4)
    (htrunc : ¬ size < off + (8 + rd32be d off + 4))
    (hcrcBound : off + 4 + (rd32be d off + 4) ≤ d.length)
    (hcrcBad : ¬ (pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)
    (htotal_le : off + total ≤ size) (hoff_next : off + total < 18446744073709551616)
    (hkIHDR : k ≠ cIHDR) (hkPLTE : k ≠ cPLTE) (hkCgBI : k ≠ cCgBI)
    (hkTRNS : k ≠ ctRNS) (hkIDAT : k ≠ cIDAT) (hkIEND : k ≠ cIEND) :
    (∀ st', pngHeaderLoop (n + 1) d size off st = .ok st' →
      ∃ off' s', ExS Gen.prog s Gen.ni_png_header_loop0 .normal s' ∧
        PngLocalsMatch off' st' s' ∧ s'.mem = s.mem ∧ s'.ro = false) ∧
    (∀ e, pngHeaderLoop (n + 1) d size off st = .error e → e ≠ 99 →
      ∃ s', ExS Gen.prog s Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s' ∧
        s'.mem = s.mem ∧ s'.ro = false) := by
  rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_neg hcrcBad]
  have hkIHDR' : (d.drop (off + 4)).take 4 ≠ cIHDR := by rwa [← hk_def]
  have hkPLTE' : (d.drop (off + 4)).take 4 ≠ cPLTE := by rwa [← hk_def]
  have hkCgBI' : (d.drop (off + 4)).take 4 ≠ cCgBI := by rwa [← hk_def]
  have hkTRNS' : (d.drop (off + 4)).take 4 ≠ ctRNS := by rwa [← hk_def]
  have hkIDAT' : (d.drop (off + 4)).take 4 ≠ cIDAT := by rwa [← hk_def]
  have hkIEND' : (d.drop (off + 4)).take 4 ≠ cIEND := by rwa [← hk_def]
  obtain ⟨s1h, s2h, h28, h29, htruncE, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrcBound l0 l1 match_.loff htrunc hcrcBad
  have hmem2h : s2h.mem bd = some d := by rw [hmem2']; exact hm
  have hdispU : ExS Gen.prog s2h pngBDispatch .normal s2h :=
    pngBDispatch_unknown_exS hmem2h h8 hlen
      (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff)
      hkIHDR' hkPLTE' hkCgBI' hkTRNS' hkIDAT' hkIEND'
  have l3_2h : s2h.locals 3 = some (.int ⟨64, false⟩ off) := by
    rw [hfr2 3 (by omega) (by omega)]; exact match_.loff
  have l29_2h : s2h.locals 29 = some (.int ⟨64, false⟩ (8 + rd32be d off + 4)) := l29_2
  let s7 : State := { s2h with locals := s2h.locals.upd 3 (.int ⟨64, false⟩ (off + (8 + rd32be d off + 4))) }
  have hadv : ExS Gen.prog s2h pngBAdv .normal s7 := by
    unfold pngBAdv
    have h := png_off_advance l3_2h l29_2h (by omega : off + (8 + rd32be d off + 4) < 18446744073709551616)
    simpa [s7] using h
  have hb : ExS Gen.prog s pngBody .normal s7 := by
    have hb' : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        .normal s7 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htruncE (ExS.seq hcrcE (ExS.seq hdispU hadv))))
    simpa [pngBody_eq] using hb'
  have hmatch7 : PngLocalsMatch (off + total) st s7 :=
    pngUnknownMatch off total d st s s2h s7 match_ hfr2 rfl htotal_def
  have hmem7 : s7.mem bd = some d := by simp [s7, hmem2', hm]
  have hl0_7 : s7.locals 0 = some (.ptr bd 0) := by simp [s7, Locals.upd_ne, hfr2, l0]
  have hl1_7 : s7.locals 1 = some (.int ⟨64, false⟩ size) := by simp [s7, Locals.upd_ne, hfr2, l1]
  have hidat7 : st.idatSize ≤ off + total := by omega
  have hro7 : s7.ro = false := by simp [s7, hro2', hro]
  have hrec : PngLoopIH n bd size d →
      (∀ st'', pngHeaderLoop n d size (off + total) st = .ok st'' →
        ∃ off'' s'', ExS Gen.prog s7 Gen.ni_png_header_loop0 .normal s'' ∧
          PngLocalsMatch off'' st'' s'' ∧ s''.mem = s7.mem ∧ s''.ro = false) ∧
      (∀ e, pngHeaderLoop n d size (off + total) st = .error e → e ≠ 99 →
        ∃ s'', ExS Gen.prog s7 Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s'' ∧
          s''.mem = s7.mem ∧ s''.ro = false) := by
    intro ih'
    exact ih' (off + total) st s7 hmem7 htotal_le hl0_7 hl1_7 hmatch7 hranges hidat7 hro7
  constructor
  · intro st' hok
    have hstepU : pngStep d ⟨(d.drop (off + 4)).take 4, off + 8, rd32be d off⟩ st = .ok st := by
      unfold pngStep
      simp only [hkIHDR', hkPLTE', hkCgBI', hkTRNS', hkIDAT', hkIEND', if_false, pure, Except.pure]
    have hkne' : (d.drop (off + 4)).take 4 ≠ cIEND := by rwa [← hk_def]
    have hkneIEND : ¬ (List.take 4 (List.drop (off + 4) d) = [73, 69, 78, 68]) := by
      intro heq; exact hkne' (by simpa [cIEND] using heq)
    simp only [hstepU, hkneIEND, ite_false] at hok
    have hok' : pngHeaderLoop n d size (off + total) st = .ok st' := by
      simpa [htotal_def] using hok
    obtain ⟨off', s', hloop, hmatch', hm', hr'⟩ := (hrec ih).1 st' hok'
    exact ⟨off', s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, hmatch', by rw [hm']; simp [s7, hmem2'], by rw [hr']⟩
  · intro e herr hne
    have hstepU : pngStep d ⟨(d.drop (off + 4)).take 4, off + 8, rd32be d off⟩ st = .ok st := by
      unfold pngStep
      simp only [hkIHDR', hkPLTE', hkCgBI', hkTRNS', hkIDAT', hkIEND', if_false, pure, Except.pure]
    have hkne' : (d.drop (off + 4)).take 4 ≠ cIEND := by rwa [← hk_def]
    have hkneIEND : ¬ (List.take 4 (List.drop (off + 4) d) = [73, 69, 78, 68]) := by
      intro heq; exact hkne' (by simpa [cIEND] using heq)
    simp only [hstepU, hkneIEND, ite_false] at herr
    have herr' : pngHeaderLoop n d size (off + total) st = .error e := by
      simpa [htotal_def] using herr
    obtain ⟨s', hloop, hm', hr'⟩ := (hrec ih).2 e herr' hne
    exact ⟨s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, by rw [hm']; simp [s7, hmem2'], by rw [hr']⟩

set_option maxRecDepth 1048576
set_option maxHeartbeats 1600000

set_option maxRecDepth 1048576 in
set_option maxHeartbeats 1600000 in
private theorem ni_png_header_loop_dispatch
    (n bd size off : Nat) (d : List UInt8) (st : PngSt) (s : State)
    (ih : ∀ (off' : Nat) (st' : PngSt) (s' : State),
      s'.mem bd = some d → off' ≤ size →
      s'.locals 0 = some (.ptr bd 0) → s'.locals 1 = some (.int ⟨64, false⟩ size) →
      PngLocalsMatch off' st' s' → PngRanges st' → st'.idatSize ≤ off' → s'.ro = false →
      (∀ st'', pngHeaderLoop n d size off' st' = .ok st'' →
        ∃ off'' s'', ExS Gen.prog s' Gen.ni_png_header_loop0 .normal s'' ∧
          PngLocalsMatch off'' st'' s'' ∧ s''.mem = s'.mem ∧ s''.ro = false) ∧
      (∀ e, pngHeaderLoop n d size off' st' = .error e → e ≠ 99 →
        ∃ s'', ExS Gen.prog s' Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s'' ∧
          s''.mem = s'.mem ∧ s''.ro = false))
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616) (hsz : size ≤ d.length)
    (hszb : size + 4294967308 < 18446744073709551616)
    (hoff_le : off ≤ size)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hranges : PngRanges st) (hidatOff : st.idatSize ≤ off) (hro : s.ro = false)
    (hcond : off + 12 ≤ size)
    (hoff12 : off + 12 < 18446744073709551616)
    (h4 : off + 4 ≤ d.length) (h8 : off + 8 ≤ d.length)
    (htotal_bound : off + (8 + rd32be d off + 4) < 18446744073709551616)
    (htrunc : ¬ size < off + (8 + rd32be d off + 4))
    (htotal_le_size : off + (8 + rd32be d off + 4) ≤ size)
    (hcrcBound : off + 4 + (rd32be d off + 4) ≤ d.length)
    (hcrcBad : ¬ (pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true) :
    (∀ st', pngHeaderLoop (n + 1) d size off st = .ok st' →
      ∃ off' s', ExS Gen.prog s Gen.ni_png_header_loop0 .normal s' ∧
        PngLocalsMatch off' st' s' ∧ s'.mem = s.mem ∧ s'.ro = false) ∧
    (∀ e, pngHeaderLoop (n + 1) d size off st = .error e → e ≠ 99 →
      ∃ s', ExS Gen.prog s Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s' ∧
        s'.mem = s.mem ∧ s'.ro = false) := by
        rw [pngHeaderLoop.eq_2, if_pos hcond, if_neg htrunc, if_neg hcrcBad]
        set k := (d.drop (off + 4)).take 4 with hk_def
        set clen := rd32be d off with hclen_def
        set total := 8 + clen + 4 with htotal_def
        have hclen32 : clen < 4294967296 := by have := rd32be_lt d off; omega
        have htotal_le : off + total ≤ size := by omega
        have hoff_next : off + total < 18446744073709551616 := by omega
        by_cases hkIHDR : k = cIHDR
        · simp only [hkIHDR, hclen_def]
          rw [pngStep_ihdr]
          by_cases hg4 : st.sawIhdr = true ∨ clen ≠ 13
          · rw [if_pos hg4]; constructor
            · intro st' hok; simp at hok
            · intro e herr hne; simp at herr; subst herr
              have hbad4 : (if st.sawIhdr then 1 else 0) ≠ 0 ∨ rd32be d off ≠ 13 := by
                rcases hg4 with h1 | h2
                · left; simp [h1]
                · right; simpa [hclen_def] using h2
              obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_ihdr_ret4 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkIHDR hbad4 htrunc hcrcBad (by omega)
              exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
          · rw [if_neg hg4]; push_neg at hg4
            have hsawF : st.sawIhdr = false := by cases h : st.sawIhdr <;> simp_all
            have hclen13 : clen = 13 := by omega
            by_cases hg5 : rd32be d (off + 8) = 0 ∨ rd32be d (off + 12) = 0
            · rw [if_pos hg5]; constructor
              · intro st' hok; simp at hok
              · intro e herr hne; simp at herr; subst herr
                obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_ihdr_ret5 (st:=st) hm hlen hsz h4 hcrcBound (by omega) l0 l1 match_ hro hkIHDR hsawF hclen13 hg5 htrunc hcrcBad (by omega)
                exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
            · rw [if_neg hg5]; push_neg at hg5
              by_cases hg6 : byteAt d (off + 18) ≠ 0 ∨ byteAt d (off + 19) ≠ 0
              · rw [if_pos hg6]; constructor
                · intro st' hok; simp at hok
                · intro e herr hne; simp at herr; subst herr
                  obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_ihdr_ret6 (st:=st) hm hlen hsz h4 hcrcBound (by omega) l0 l1 match_ hro hkIHDR hsawF hclen13 hg5.1 hg5.2 hg6 htrunc hcrcBad (by omega)
                  exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
              · rw [if_neg hg6]; push_neg at hg6
                by_cases hg7 : byteAt d (off + 20) ≠ 0 ∧ byteAt d (off + 20) ≠ 1
                · rw [if_pos hg7]; constructor
                  · intro st' hok; simp at hok
                  · intro e herr hne; simp at herr; subst herr
                    obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_ihdr_ret7 (st:=st) hm hlen hsz h4 hcrcBound (by omega) l0 l1 match_ hro hkIHDR hsawF hclen13 hg5.1 hg5.2 ⟨hg6.1, hg6.2⟩ hg7 htrunc hcrcBad (by omega)
                    exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
                · rw [if_neg hg7]
                  have hinter : ¬ (byteAt d (off + 20) ≠ 0 ∧ byteAt d (off + 20) ≠ 1) := hg7
                  obtain ⟨s1, hb, hmatch1, hm1, hr1, hl0_1, hl1_1⟩ :=
                    pngBody_ihdr_exS (st:=st) hm hlen hsz h4 hcrcBound (by omega) l0 l1 match_ hro
                      hkIHDR hsawF hclen13 hg5.1 hg5.2 ⟨hg6.1, hg6.2⟩ hinter htrunc hcrcBad hoff_next
                  have hranges1 : PngRanges (pngIhdrSt d off st) :=
                    pngRanges_ihdr hranges (by have := rd32be_lt d (off+8); omega) (by have := rd32be_lt d (off+12); omega)
                      (by have := byteAt_lt d (off+16); omega) (by have := byteAt_lt d (off+17); omega)
                      (by have := byteAt_lt d (off+20); omega)
                  have hrec := ih (off + total) (pngIhdrSt d off st) s1
                    (by rw [hm1]; exact hm) htotal_le (by rw [hl0_1]; exact l0) (by rw [hl1_1]; exact l1) hmatch1 hranges1 (by simp only [pngIhdrSt, pngPlteSt, pngCgbiSt, pngTrnsSt, pngIdatSt]; omega) hr1
                  constructor
                  · intro st' hok
                    simp only [cIHDR] at hok
                    have : (([73, 72, 68, 82] : List UInt8) == [73, 69, 78, 68]) = false := by decide
                    simp only [this, ite_false, htotal_def, hclen_def] at hok
                    obtain ⟨off', s', hloop, hmatch', hm', hr'⟩ := hrec.1 st' hok
                    exact ⟨off', s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, hmatch', by rw [hm']; exact hm1, hr'⟩
                  · intro e herr hne
                    simp only [cIHDR] at herr
                    have : (([73, 72, 68, 82] : List UInt8) == [73, 69, 78, 68]) = false := by decide
                    simp only [this, ite_false, htotal_def, hclen_def] at herr
                    obtain ⟨s', hloop, hm', hr'⟩ := hrec.2 e herr hne
                    exact ⟨s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, by rw [hm']; exact hm1, hr'⟩
        · -- not IHDR
          by_cases hkPLTE : k = cPLTE
          · simp only [hkPLTE, hclen_def]
            rw [pngStep_plte]
            by_cases hg8 : st.sawIhdr = false ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ clen = 0 ∨ clen % 3 ≠ 0
            · rw [if_pos hg8]; constructor
              · intro st' hok; simp at hok
              · intro e herr hne; simp at herr; subst herr
                obtain ⟨s1h, s2h, h28, h29, htruncE, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
                  pngHead_exS (st := st) hm hlen hsz h4 hcrcBound l0 l1 match_.loff htrunc hcrcBad
                have hmem2h : s2h.mem bd = some d := by rw [hmem2']; exact hm
                have ho8b : off + 8 ≤ d.length := by omega
                have l4_2 : s2h.locals 4 = some (.int ⟨32, true⟩ (if st.sawIhdr then 1 else 0)) := by
                  rw [hfr2 4 (by omega) (by omega)]; exact match_.sawIhdr
                have l5_2 : s2h.locals 5 = some (.int ⟨32, true⟩ (if st.sawPlte then 1 else 0)) := by
                  rw [hfr2 5 (by omega) (by omega)]; exact match_.sawPlte
                have l7_2 : s2h.locals 7 = some (.int ⟨32, true⟩ (if st.sawIdat then 1 else 0)) := by
                  rw [hfr2 7 (by omega) (by omega)]; exact match_.sawIdat
                have hsihdr' : (if st.sawIhdr then 1 else 0) = 0 ∨ (if st.sawIhdr then 1 else 0) = 1 := by by_cases h : st.sawIhdr <;> simp [h]
                have hsplte' : (if st.sawPlte then 1 else 0) = 0 ∨ (if st.sawPlte then 1 else 0) = 1 := by by_cases h : st.sawPlte <;> simp [h]
                have hsidat' : (if st.sawIdat then 1 else 0) = 0 ∨ (if st.sawIdat then 1 else 0) = 1 := by by_cases h : st.sawIdat <;> simp [h]
                have hbad8 : (if st.sawIhdr then 1 else 0) = 0 ∨ (if st.sawPlte then 1 else 0) ≠ 0 ∨ (if st.sawIdat then 1 else 0) ≠ 0 ∨ rd32be d off = 0 ∨ rd32be d off % 3 ≠ 0 := by
                  rcases hg8 with h | h | h | h | h
                  · left; simp [h]
                  · right; left; simp [h]
                  · right; right; left; simp [h]
                  · right; right; right; left; simpa [hclen_def] using h
                  · right; right; right; right; simpa [hclen_def] using h
                have harm8 := png_plte_arm_ret8 (off:=off) (ct:=st.colorType)
                    (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) l28_2 l4_2 l5_2 l7_2
                    (by have := rd32be_lt d off; omega) hsihdr' hsplte' hsidat' hbad8
                have hdisp8 : ExS Gen.prog s2h pngBDispatch (.ret (some (.int ⟨32, true⟩ 8))) s2h := by
                  rw [pngBDispatch_eq]
                  have hkI := kindtest_false_of_ne hmem2h ho8b hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
                    (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
                    (by rw [← hk_def, hkPLTE]; decide)
                  have hkP := kindtest_true_of_eq hmem2h ho8b hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
                    (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide)
                    (by rw [← hk_def, hkPLTE]; rfl)
                  refine ExS.ite hkI (truthy_boolVal false) ?_
                  rw [pngDPlte_eq]
                  exact ExS.ite hkP (truthy_boolVal true) harm8
                have hb : ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 8))) s2h := by
                  have hb' : ExS Gen.prog s
                      (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
                      (.ret (some (.int ⟨32, true⟩ 8))) s2h :=
                    ExS.seq h28 (ExS.seq h29 (ExS.seq htruncE (ExS.seq hcrcE (ExS.seq_ret hdisp8))))
                  simpa [pngBody_eq] using hb'
                exact ⟨s2h, pngLoop_ret match_.loff l1 hcond hoff12 hb, by rw [hmem2'], by rw [hro2']; exact hro⟩
            · rw [if_neg hg8]; push_neg at hg8
              by_cases hg9 : st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6
              · rw [if_pos hg9]; constructor
                · intro st' hok; simp at hok
                · intro e herr hne; simp at herr; subst herr
                  have hct2 : st.colorType ≠ 2 := hg9.1
                  have hct3 : st.colorType ≠ 3 := hg9.2.1
                  have hct6 : st.colorType ≠ 6 := hg9.2.2
                  have hsihdr9 : st.sawIhdr = true := by have := hg8.1; cases h : st.sawIhdr <;> simp_all
                  have hsplte9 : st.sawPlte = false := by simpa using hg8.2.1
                  have hsidat9 : st.sawIdat = false := by simpa using hg8.2.2.1
                  have hg1ok9 : ¬ ((1:Nat) = 0 ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ rd32be d off = 0 ∨ rd32be d off % 3 ≠ 0) := by
                    intro hc; rcases hc with hc | hc | hc | hc | hc
                    · omega
                    · exact hg8.2.1 hc
                    · exact hg8.2.2.1 hc
                    · exact hg8.2.2.2.1 (by simpa [hclen_def] using hc)
                    · exact hc (by simpa [hclen_def] using hg8.2.2.2.2)
                  obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_plte_ret9 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkPLTE
                    hsihdr9 hsplte9 hsidat9 hg1ok9 hg9 htrunc hcrcBad hranges
                  exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
              · rw [if_neg hg9]
                by_cases hg10 : clen / 3 > 256
                · rw [if_pos hg10]; constructor
                  · intro st' hok; simp at hok
                  · intro e herr hne; simp at herr; subst herr
                    have hsihdr10 : st.sawIhdr = true := by have := hg8.1; cases h : st.sawIhdr <;> simp_all
                    have hsplte10 : st.sawPlte = false := by simpa using hg8.2.1
                    have hsidat10 : st.sawIdat = false := by simpa using hg8.2.2.1
                    have hg1ok10 : ¬ ((1:Nat) = 0 ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ rd32be d off = 0 ∨ rd32be d off % 3 ≠ 0) := by
                      intro hc; rcases hc with hc | hc | hc | hc | hc
                      · omega
                      · exact hg8.2.1 hc
                      · exact hg8.2.2.1 hc
                      · exact hg8.2.2.2.1 (by simpa [hclen_def] using hc)
                      · exact hc (by simpa [hclen_def] using hg8.2.2.2.2)
                    have hg2ok10 : ¬ (st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6) := hg9
                    obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_plte_ret10 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkPLTE
                      hsihdr10 hsplte10 hsidat10 hg1ok10 hg2ok10 (by simpa [hclen_def] using hg10) htrunc hcrcBad
                    exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
                · rw [if_neg hg10]
                  obtain ⟨s1, hb, hmatch1, hm1, hr1, hl0_1, hl1_1⟩ :=
                    pngBody_plte_exS (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkPLTE
                      (by have := hg8.1; cases h : st.sawIhdr <;> simp_all)
                      (by simpa using hg8.2.1) (by simpa using hg8.2.2.1)
                      (by simpa [hclen_def] using hg8.2.2.2.1)
                      (by simpa [hclen_def] using hg8.2.2.2.2)
                      (by intro hc; apply hg9; exact hc)
                      (by omega)
                      htrunc hcrcBad hoff_next
                  have hranges1 : PngRanges (pngPlteSt clen off st) :=
                    pngRanges_plte hranges (by omega) (by omega)
                  have hrec := ih (off + total) (pngPlteSt clen off st) s1
                    (by rw [hm1]; exact hm) htotal_le (by rw [hl0_1]; exact l0) (by rw [hl1_1]; exact l1) hmatch1 hranges1 (by simp only [pngIhdrSt, pngPlteSt, pngCgbiSt, pngTrnsSt, pngIdatSt]; omega) hr1
                  constructor
                  · intro st' hok
                    simp only [cPLTE] at hok
                    have : (([80,76,84,69] : List UInt8) == [73,69,78,68]) = false := by decide
                    simp only [this, ite_false, htotal_def, hclen_def] at hok
                    obtain ⟨off', s', hloop, hmatch', hm', hr'⟩ := hrec.1 st' hok
                    exact ⟨off', s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, hmatch', by rw [hm']; exact hm1, hr'⟩
                  · intro e herr hne
                    simp only [cPLTE] at herr
                    have : (([80,76,84,69] : List UInt8) == [73,69,78,68]) = false := by decide
                    simp only [this, ite_false, htotal_def, hclen_def] at herr
                    obtain ⟨s', hloop, hm', hr'⟩ := hrec.2 e herr hne
                    exact ⟨s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, by rw [hm']; exact hm1, hr'⟩
          · -- not PLTE
            by_cases hkCgBI : k = cCgBI
            · simp only [hkCgBI, hclen_def]
              rw [pngStep_cgbi]
              by_cases hg11 : st.sawIhdr = true ∨ st.cgbi = true
              · rw [if_pos hg11]; constructor
                · intro st' hok; simp at hok
                · intro e herr hne; simp at herr; subst herr
                  obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_cgbi_ret11 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkCgBI hg11 htrunc hcrcBad
                  exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
              · rw [if_neg hg11]
                have hsihdrF : st.sawIhdr = false := by cases h : st.sawIhdr <;> simp_all
                have hcgbiF : st.cgbi = false := by cases h : st.cgbi <;> simp_all
                obtain ⟨s1, hb, hmatch1, hm1, hr1, hl0_1, hl1_1⟩ :=
                  pngBody_cgbi_exS (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkCgBI hsihdrF hcgbiF htrunc hcrcBad hoff_next
                have hranges1 : PngRanges (pngCgbiSt st) := pngRanges_cgbi hranges
                have hrec := ih (off + total) (pngCgbiSt st) s1
                  (by rw [hm1]; exact hm) htotal_le (by rw [hl0_1]; exact l0) (by rw [hl1_1]; exact l1) hmatch1 hranges1 (by simp only [pngIhdrSt, pngPlteSt, pngCgbiSt, pngTrnsSt, pngIdatSt]; omega) hr1
                constructor
                · intro st' hok
                  simp only [cCgBI] at hok
                  have : (([67,103,66,73] : List UInt8) == [73,69,78,68]) = false := by decide
                  simp only [this, ite_false, htotal_def, hclen_def] at hok
                  obtain ⟨off', s', hloop, hmatch', hm', hr'⟩ := hrec.1 st' hok
                  exact ⟨off', s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, hmatch', by rw [hm']; exact hm1, hr'⟩
                · intro e herr hne
                  simp only [cCgBI] at herr
                  have : (([67,103,66,73] : List UInt8) == [73,69,78,68]) = false := by decide
                  simp only [this, ite_false, htotal_def, hclen_def] at herr
                  obtain ⟨s', hloop, hm', hr'⟩ := hrec.2 e herr hne
                  exact ⟨s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, by rw [hm']; exact hm1, hr'⟩
            · -- not CgBI
              by_cases hkTRNS : k = ctRNS
              · simp only [hkTRNS, hclen_def]
                rw [pngStep_trns]
                by_cases hg12 : st.sawIhdr = false ∨ st.sawTrns = true ∨ st.sawIdat = true
                · rw [if_pos hg12]; constructor
                  · intro st' hok; simp at hok
                  · intro e herr hne; simp at herr; subst herr
                    obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_trns_ret12 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkTRNS hg12 htrunc hcrcBad
                    exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
                · rw [if_neg hg12]; push_neg at hg12
                  by_cases hg13 : st.colorType = 3 ∧ (st.palEntries = 0 ∨ clen > st.palEntries)
                  · rw [if_pos hg13]; constructor
                    · intro st' hok; simp at hok
                    · intro e herr hne; simp at herr; subst herr
                      have hct3 : st.colorType = 3 := hg13.1
                      have hpe : st.palEntries = 0 ∨ st.palEntries < rd32be d off := by
                        rcases hg13.2 with h | h
                        · exact Or.inl h
                        · exact Or.inr (by simpa [hclen_def] using h)
                      obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_trns_ret13 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkTRNS
                        (by have := hg12.1; cases h : st.sawIhdr <;> simp_all)
                        (by simpa using hg12.2.1) (by simpa using hg12.2.2) ⟨hct3, hpe⟩ htrunc hcrcBad hranges
                      exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
                  · rw [if_neg hg13]
                    obtain ⟨s1, hb, hmatch1, hm1, hr1, hl0_1, hl1_1⟩ :=
                      pngBody_trns_exS (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkTRNS
                        (by have := hg12.1; cases h : st.sawIhdr <;> simp_all)
                        (by simpa using hg12.2.1) (by simpa using hg12.2.2)
                        hranges.palEntries32 hranges.colorType32
                        hg13 htrunc hcrcBad hoff_next
                    have hranges1 : PngRanges (pngTrnsSt clen off st) :=
                      pngRanges_trns hranges (by omega) hclen32
                    have hrec := ih (off + total) (pngTrnsSt clen off st) s1
                      (by rw [hm1]; exact hm) htotal_le (by rw [hl0_1]; exact l0) (by rw [hl1_1]; exact l1) hmatch1 hranges1 (by simp only [pngIhdrSt, pngPlteSt, pngCgbiSt, pngTrnsSt, pngIdatSt]; omega) hr1
                    constructor
                    · intro st' hok
                      simp only [ctRNS] at hok
                      have : (([116,82,78,83] : List UInt8) == [73,69,78,68]) = false := by decide
                      simp only [this, ite_false, htotal_def, hclen_def] at hok
                      obtain ⟨off', s', hloop, hmatch', hm', hr'⟩ := hrec.1 st' hok
                      exact ⟨off', s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, hmatch', by rw [hm']; exact hm1, hr'⟩
                    · intro e herr hne
                      simp only [ctRNS] at herr
                      have : (([116,82,78,83] : List UInt8) == [73,69,78,68]) = false := by decide
                      simp only [this, ite_false, htotal_def, hclen_def] at herr
                      obtain ⟨s', hloop, hm', hr'⟩ := hrec.2 e herr hne
                      exact ⟨s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, by rw [hm']; exact hm1, hr'⟩
              · -- not tRNS
                by_cases hkIDAT : k = cIDAT
                · simp only [hkIDAT, hclen_def]
                  rw [pngStep_idat]
                  by_cases hg14 : st.sawIhdr = false
                  · rw [if_pos hg14]; constructor
                    · intro st' hok; simp at hok
                    · intro e herr hne; simp at herr; subst herr
                      obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_idat_ret14 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkIDAT hg14 htrunc hcrcBad
                      exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
                  · rw [if_neg hg14]
                    have hsihdrT : st.sawIhdr = true := by cases h : st.sawIhdr <;> simp_all
                    by_cases hidatOvf : st.idatSize + clen ≥ 18446744073709551616
                    · exfalso; omega
                    · push_neg at hidatOvf
                      obtain ⟨s1, hb, hmatch1, hm1, hr1, hl0_1, hl1_1⟩ :=
                        pngBody_idat_exS (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkIDAT hsihdrT hidatOvf htrunc hcrcBad hoff_next
                      have hranges1 : PngRanges (pngIdatSt clen st) :=
                        pngRanges_idat hranges hidatOvf
                      have hrec := ih (off + total) (pngIdatSt clen st) s1
                        (by rw [hm1]; exact hm) htotal_le (by rw [hl0_1]; exact l0) (by rw [hl1_1]; exact l1) hmatch1 hranges1 (by simp only [pngIhdrSt, pngPlteSt, pngCgbiSt, pngTrnsSt, pngIdatSt]; omega) hr1
                      constructor
                      · intro st' hok
                        simp only [cIDAT] at hok
                        have : (([73,68,65,84] : List UInt8) == [73,69,78,68]) = false := by decide
                        simp only [this, ite_false, htotal_def, hclen_def] at hok
                        obtain ⟨off', s', hloop, hmatch', hm', hr'⟩ := hrec.1 st' hok
                        exact ⟨off', s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, hmatch', by rw [hm']; exact hm1, hr'⟩
                      · intro e herr hne
                        simp only [cIDAT] at herr
                        have : (([73,68,65,84] : List UInt8) == [73,69,78,68]) = false := by decide
                        simp only [this, ite_false, htotal_def, hclen_def] at herr
                        obtain ⟨s', hloop, hm', hr'⟩ := hrec.2 e herr hne
                        exact ⟨s', pngLoop_next match_.loff l1 hcond hoff12 hb hloop, by rw [hm']; exact hm1, hr'⟩
                · -- not IDAT
                  by_cases hkIEND : k = cIEND
                  · simp only [hkIEND, hclen_def]
                    rw [pngStep_iend]
                    by_cases hg16 : clen ≠ 0
                    · rw [if_pos hg16]; constructor
                      · intro st' hok; simp at hok
                      · intro e herr hne; simp at herr; subst herr
                        obtain ⟨s2, hb, hm2, hr2⟩ := pngBody_iend_ret16 (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkIEND (by simpa [hclen_def] using hg16) htrunc hcrcBad
                        exact ⟨s2, pngLoop_ret match_.loff l1 hcond hoff12 hb, hm2, by rw [hr2]; exact hro⟩
                    · rw [if_neg hg16]
                      have hclen0 : clen = 0 := by omega
                      obtain ⟨s1, hb, hmatch1, hm1, hr1, hl0_1, hl1_1⟩ :=
                        pngBody_iend_exS (st:=st) hm hlen hsz h4 hcrcBound l0 l1 match_ hro hkIEND hclen0 htrunc hcrcBad
                      constructor
                      · intro st' hok
                        simp only [cIEND] at hok
                        have : (([73,69,78,68] : List UInt8) == [73,69,78,68]) = true := by decide
                        simp only [this, ite_true] at hok
                        have hok' : st' = pngIendSt st := by simpa using hok.symm
                        subst hok'
                        exact ⟨off, s1, pngLoop_brk match_.loff l1 hcond hoff12 hb, hmatch1, hm1, hr1⟩
                      · intro e herr hne
                        simp only [cIEND] at herr
                        have : (([73,69,78,68] : List UInt8) == [73,69,78,68]) = true := by decide
                        simp only [this, ite_true] at herr
                        simp at herr
                  · -- unknown kind
                    have htruncU : ¬ size < off + (8 + rd32be d off + 4) := by
                      simpa [htotal_def, hclen_def] using htrunc
                    have hcrcBadU : ¬ (pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4))
                        != rd32be d (off + 8 + rd32be d off)) = true := by
                      simpa [hclen_def] using hcrcBad
                    simpa only [pngHeaderLoop.eq_2, if_pos hcond, if_neg htruncU, if_neg hcrcBadU,
                      GT.gt, htotal_def, hclen_def, hk_def] using
                      pngLoop_unknown_exS n bd size off total d st s k ih
                        hm hlen hsz h4 h8 l0 l1 match_ hranges hidatOff hro hcond hoff12
                        hk_def (by simpa [htotal_def, hclen_def]) htruncU hcrcBound hcrcBadU
                        htotal_le hoff_next hkIHDR hkPLTE hkCgBI hkTRNS hkIDAT hkIEND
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
          PngLocalsMatch off' st' s' ∧ s'.mem = s.mem ∧ s'.ro = false) ∧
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
                  PngLocalsMatch off'' st'' s'' ∧ s''.mem = s'.mem ∧ s''.ro = false) ∧
              (∀ e, pngHeaderLoop n d size off' st' = .error e → e ≠ 99 →
                ∃ s'', ExS Gen.prog s' Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s'' ∧
                  s''.mem = s'.mem ∧ s''.ro = false) := by
              intro off' st' s' hm' hoff' l0' l1' match' hranges' hidatOff' hro'
              exact ni_png_header_loop_exs n bd size off' d st' s' hm' hlen hsz hszb hoff' l0' l1' match' hranges' hidatOff' hro'
            exact ni_png_header_loop_dispatch n bd size off d st s ih hm hlen hsz hszb hoff_le l0 l1 match_ hranges hidatOff hro hcond hoff12 h4 h8 htotal_bound htrunc htotal_le_size hcrcBound hcrcBad
      · have hoff12 : off + 12 < 18446744073709551616 := by omega
        have hloop := png_loop_guard_false match_.loff l1 hoff12 hcond
        rw [pngHeaderLoop.eq_2, if_neg hcond]
        constructor
        · intro st' hok
          simp at hok; subst hok
          exact ⟨off, s, hloop, match_, rfl, hro⟩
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
          PngLocalsMatch off' st' s' ∧ s'.mem = s.mem ∧ s'.ro = false) ∧
      (∀ e, pngHeaderLoop n d size off pngStInit = .error e → e ≠ 99 →
        ∃ s', ExS Gen.prog s Gen.ni_png_header_loop0 (.ret (some (.int ⟨32, true⟩ e))) s' ∧
          s'.mem = s.mem ∧ s'.ro = false) := by
  intro n bd size off d s hm hlen hsz hszb hoff_le l0 l1 match_ hro
  exact ni_png_header_loop_exs n bd size off d pngStInit s hm hlen hsz hszb hoff_le l0 l1 match_
    pngRanges_init (by simp [pngStInit]) hro
