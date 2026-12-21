/-
  Instantiation of the Huffman entropy call for `ni_jpeg_decode_into`.

  `ni_jpeg_decode_huffman_exs` is now proved in `NiJpegHuffmanTop`; this file
  extracts the success branch in the exact frame shape consumed by
  `huffCallFinal` / `ni_jpeg_huffman_call_exs_gen`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegBrGetBits
import NANO.C.Proofs.NiJpegHuffman
import NANO.C.Proofs.NiJpegHuffmanTop
import NANO.C.Proofs.NiJpegDecodeDc

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Success-branch extraction with the stored symbol identified as `r.1`. -/
theorem ni_jpeg_huffman_success_frame_exs_sym (m : Mem) (brPtr infoPtr tbl : Nat)
    (st : JpegSt) (hH : HuffInfoHyp m infoPtr st tbl) (htbl : tbl ≤ 7)
    (ent : List UInt8) (esize bd : Nat) (bp bb bc saw val sym : Nat) (tail : List UInt8)
    (hmbr : m brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hbd : bd < 4294967296) (hbdne : bd ≠ brPtr) (hmdata : m bd = some ent)
    (hesize : esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
    (hsaw : saw < 4294967296) (hbp : bp ≤ esize) (hbc32 : bc ≤ 31)
    (hnw : (bb + 1) * 2 ^ (8 * brSteps 1 bc) ≤ 4294967296)
    (hval : val < 4294967296) (hsym : sym < 256) (hinfo_ne : infoPtr ≠ brPtr)
    (ro : Bool) (hro : ro = false)
    (r : Nat × JBr)
    (hSome : jpegHuffDecode ent esize st tbl ⟨bp, bb, bc⟩ = some r) :
    ∃ s' : State, ∃ val' : Nat, val' < 2 ∧
      ExS Gen.prog
        ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int IntTy.i32 tbl], m, ro⟩
        Gen.ni_jpeg_decode_huffman.body (.ret (some (.int IntTy.i32 1))) s' ∧
      s'.mem brPtr = some (jbrBlockV bd esize r.2.bytePos r.2.bitbuf r.2.bitcount
        saw val' r.1 tail) ∧
      (∀ j, j ≠ brPtr → s'.mem j = m j) := by
  obtain ⟨s', o, hEx, hres⟩ :=
    ni_jpeg_decode_huffman_exs m brPtr infoPtr tbl st hH htbl ent esize bd bp bb bc
      saw val sym tail hmbr hbd hbdne hmdata hesize hesize64 hsaw hbp hbc32 hnw
      hval hsym hinfo_ne ro hro
  rcases hres with hzero | hone
  · exfalso
    have hbad : none = some r := hzero.2.1.symm.trans hSome
    cases hbad
  · obtain ⟨val', hv, r', hSome', hmem', hpres⟩ := hone.2
    have hr : r' = r := by
      have heq := hSome'.symm.trans hSome
      injection heq
    subst hr
    refine ⟨s', val', hv, ?_, hmem', hpres⟩
    rw [hone.1] at hEx
    exact hEx

/-- Success-branch extraction in the historical existential-symbol shape. -/
theorem ni_jpeg_huffman_success_frame_exs (m : Mem) (brPtr infoPtr tbl : Nat)
    (st : JpegSt) (hH : HuffInfoHyp m infoPtr st tbl) (htbl : tbl ≤ 7)
    (ent : List UInt8) (esize bd : Nat) (bp bb bc saw val sym : Nat) (tail : List UInt8)
    (hmbr : m brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hbd : bd < 4294967296) (hbdne : bd ≠ brPtr) (hmdata : m bd = some ent)
    (hesize : esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
    (hsaw : saw < 4294967296) (hbp : bp ≤ esize) (hbc32 : bc ≤ 31)
    (hnw : (bb + 1) * 2 ^ (8 * brSteps 1 bc) ≤ 4294967296)
    (hval : val < 4294967296) (hsym : sym < 256) (hinfo_ne : infoPtr ≠ brPtr)
    (ro : Bool) (hro : ro = false)
    (r : Nat × JBr)
    (hSome : jpegHuffDecode ent esize st tbl ⟨bp, bb, bc⟩ = some r) :
    ∃ s' : State, ∃ val' sym' : Nat, ∃ r' : Nat × JBr,
      ExS Gen.prog
        ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int IntTy.i32 tbl], m, ro⟩
        Gen.ni_jpeg_decode_huffman.body (.ret (some (.int IntTy.i32 1))) s' ∧
      jpegHuffDecode ent esize st tbl ⟨bp, bb, bc⟩ = some r' ∧
      s'.mem brPtr = some (jbrBlockV bd esize r'.2.bytePos r'.2.bitbuf r'.2.bitcount
        saw val' sym' tail) ∧
      (∀ j, j ≠ brPtr → s'.mem j = m j) := by
  obtain ⟨s', val', hv, hEx, hmem, hpres⟩ :=
    ni_jpeg_huffman_success_frame_exs_sym m brPtr infoPtr tbl st hH htbl
      ent esize bd bp bb bc saw val sym tail hmbr hbd hbdne hmdata hesize hesize64
      hsaw hbp hbc32 hnw hval hsym hinfo_ne ro hro r hSome
  exact ⟨s', val', r.1, r, hEx, hSome, hmem, hpres⟩

end NANO.C.Proofs
