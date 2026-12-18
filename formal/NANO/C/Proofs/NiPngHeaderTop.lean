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

end NANO.C.Proofs
