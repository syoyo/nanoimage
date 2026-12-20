/-
  Unfolding lemmas for `jpegHeaderLoop` used by the success-trace construction.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs.LoopEq
open NANO NANO.C

/-- One unfolding step of the marker loop at successor fuel. -/
theorem jpegHeaderLoop_succ (n : Nat) (d : List UInt8) (size off : Nat) (st : JpegSt) :
    jpegHeaderLoop (n + 1) d size off st =
      if off + 1 < size then
        let off1 := jpegSkipFF (size + 1) d size off
        if off1 < size then
          let marker := byteAt d off1
          let off2 := off1 + 1
          if marker = 0xD9 then .error 32
          else if marker = 0xDA then jpegSOS d size off2 st
          else
            match jpegSeg d size marker off2 st with
            | .error e => .error e
            | .ok (st', noff) => jpegHeaderLoop n d size noff st'
        else .error 32
      else .error 32 := rfl

end NANO.C.Proofs.LoopEq
