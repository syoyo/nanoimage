/-
  The canonical 64-byte `ni_png_info` block written by the `ni_png_header`
  epilogue.  Byte offsets and field order mirror `pngInfoFields`
  (`NiPngHeaderInv.lean`); byte 63 is struct padding, which the epilogue never
  writes, so the block uses 0 there.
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

/-- The 64-byte `ni_png_info` block: the field bytes in declaration order plus
    the padding byte at offset 63. -/
def pngInfoBlock (h : PngInfo) : List UInt8 := pngInfoBytes h ++ [0]

@[simp] theorem pngInfoBlock_length (h : PngInfo) : (pngInfoBlock h).length = 64 := by
  simp [pngInfoBlock, pngInfoBytes_length]


/-- Two 64-byte blocks with the same declared field slices and same padding byte are equal. -/
theorem pngInfoBlock_eq_of_agrees {blk : List UInt8} {h : PngInfo}
    (hlen : blk.length = 64) (hag : PngInfoAgrees blk h) (hpad : blk.getD 63 0 = 0) :
    blk = pngInfoBlock h := by
  -- Use extensionality by index
  apply List.ext_getElem
  · rw [hlen, pngInfoBlock_length]
  · intro i hi1 hi2
    have hi : i < 64 := by simpa [hlen] using hi1
    -- decide by which field i falls into
    have hfield := hag
    unfold PngInfoAgrees at hfield
    -- check each range
    interval_cases i <;> simp_all [pngInfoBlock, pngInfoBytes, pngInfoFields, List.getElem_append, encodeLE, List.getElem_cons, List.getElem_nil]
end NANO.C.Proofs

