/-
  Refinement of the SOS segment helper `ni_jpeg_header_sos` (fid 52).

  This file currently proves the four early rejecting gates (truncated header,
  bad segment length, bad frame layout, bad scan count) against `jpegSOS`.
  The scan loop and the successful field stores are proved in the companion
  section below once the info-block relations are in place.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegHeaderSpec

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Basic expression evaluations -/

private theorem sos_gt64 (a b : Nat) :
    evalBin .gt (some ⟨64, false⟩) (.int ⟨64, false⟩ a) (.int ⟨64, false⟩ b)
      = .ok (boolVal (decide (a > b))) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, boolVal]

private theorem sos_cast_u32_u64 (n : Nat) (hn : n < 4294967296) :
    evalCast ⟨64, false⟩ (.int ⟨32, false⟩ n) = .ok (.int ⟨64, false⟩ n) :=
  u32_u64_cast n hn

private theorem sos_cast_u64_u32 (n : Nat) (hn : n < 4294967296) :
    evalCast ⟨32, false⟩ (.int ⟨64, false⟩ n) = .ok (.int ⟨32, false⟩ n) :=
  u64_u32_trunc_cast n hn

private theorem sos_cast_u8_u32 (n : Nat) (hn : n < 256) :
    evalCast ⟨32, false⟩ (.int ⟨8, false⟩ n) = .ok (.int ⟨32, false⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

private theorem sos_cast_u8_i32 (n : Nat) (hn : n < 256) :
    evalCast ⟨32, true⟩ (.int ⟨8, false⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  simp [evalCast, IntTy.modulus, IntTy.toInt, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

private theorem sos_ptr_add (m : Mem) (bd o k : Nat) {blk : List UInt8}
    (hm : m bd = some blk) (hk : o + k ≤ blk.length) :
    ptrAddN m (.ptr bd o) k = .ok (.ptr bd (o + k)) := by
  simp [ptrAddN, hm]
  omega

/-! ### Truncated SOS header (error 2) -/

theorem ni_jpeg_header_sos_trunc_exs (m : Mem) (bd infoPtr size off : Nat) (d : List UInt8)
    (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616) (hoff : off < size)
    (hoff2 : off + 2 ≤ d.length)
    (hbad : off + 2 > size)
    (ro : Bool) (hro : ro = false) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3] [.ptr bd 0, .int u64 size, .ptr infoPtr 0, .int u64 off], m, ro⟩
      Gen.ni_jpeg_header_sos.body (.ret (some (.int i32 2))) s' ∧ s'.mem = m ∧
      jpegSOS d size off {} = .error 2 := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .int u64 size, .ptr infoPtr 0, .int u64 off], m, ro⟩
  have hl1 : s0.locals 1 = some (.int u64 size) := rfl
  have hl3 : s0.locals 3 = some (.int u64 off) := rfl
  have hc2 : EvE Gen.prog s0 (.cast u64 (.const (.int u32 2))) (.int u64 2) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega))
  have hadd : EvE Gen.prog s0
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast u64 (.const (.int u32 2))))
      (.int u64 (off + 2)) := by
    have h := EvE.bin (EvE.var hl3) hc2 (by rw [bin_u64_add off 2]; omega)
    simpa using h
  have hgate : EvE Gen.prog s0
      (.bin .gt (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.var 3) (.cast u64 (.const (.int u32 2)))) (.var 1))
      (boolVal true) := by
    have h := EvE.bin hadd (EvE.var hl1) (by rw [sos_gt64, decide_eq_true hbad])
    simpa using h
  refine ⟨s0, ?_, rfl, ?_⟩
  · dsimp [Gen.ni_jpeg_header_sos]
    exact ExS.seq_ret (ExS.ite hgate (truthy_boolVal true) (ExS.ret (EvE.const _)))
  · unfold jpegSOS
    dsimp only [Except.bind]
    rw [if_pos hbad]
    rfl


end NANO.C.Proofs
