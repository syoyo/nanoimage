/-
  JPEG load composition: `ni_jpeg_header` (fid 38) followed by
  `ni_jpeg_decode_into` (fid 43), the verified part of
  `ni_load_jpeg_from_memory`.  The header writes the info block at `ip`; on
  success the decode writes the flattened `jpegDecode` bytes at `op`.  A
  non-zero header code short-circuits before the decode call.

  The header body refinement is carried as a hypothesis (`JpegHeaderOkExs` /
  `JpegHeaderErrExs`, conclusions of the header top theorems).  The decode
  call is discharged directly by the concrete no-bundle top theorem
  `Final.ni_jpeg_decode_into_result_exs` in `NiJpegDecodeSpec`, from a
  `JpegDecodeReady` contract and the successful spec result `hDec`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Mono
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegDecodeSpec

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Spec-side output bytes -/

/-- The byte block described by the full JPEG decode spec.  `jpegDecode`
    returns an `Except`; memory holds the successful payload (and `[]` on an
    error, which cannot occur under the success hypotheses below). -/
def jpegDecodeBytes (size : Nat) (d : List UInt8) (outCap : Nat) : List UInt8 :=
  match jpegDecode size d outCap with
  | .ok b => b
  | .error _ => []

theorem jpegDecodeBytes_of_headerSt (size : Nat) (d : List UInt8) (outCap : Nat)
    (st : JpegSt) (hHS : jpegHeaderSt size d = .ok st) :
    jpegDecodeBytes size d outCap = jpegDecodeIntoBlock st size d outCap := by
  unfold jpegDecodeBytes jpegDecodeIntoBlock jpegDecode
  rw [hHS]
  rfl

/-! ### The shell-level statement -/

/-- Caller state for the composed load.  Local 3 receives the header return
    code; locals 4..9 are the decode arguments (output buffer, capacity and
    the four scratch blocks). -/
def jpegLoadState (bd ip op bp dp tp brp size outCap : Nat) (m : Mem) (ro : Bool) : State :=
  ⟨frameLocals Gen.ni_jpeg_load_core.params
    ([.ptr bd 0, .int u64 size, .ptr ip 0, .ptr op 0, .int u64 outCap,
      .ptr bp 0, .ptr dp 0, .ptr tp 0, .ptr brp 0] : List Val), m, ro⟩

/-- Header call, error gate, decode call, return decoder status — the statement shape used
    by `ni_load_jpeg_from_memory`. -/
abbrev jpegLoadStmt : Stmt := Gen.ni_jpeg_load_core.body

/-! ### The two function-body refinement hypotheses -/

/-- A successful header run: the body returns 0 and the info block at `ip` is
    `infoBlk`.  The `m.upd` shape is what the relaxed header top theorems
    produce. -/
def JpegHeaderOkExs (m : Mem) (bd ip size : Nat) (infoBlk : List UInt8) (ro : Bool) : Prop :=
  ∃ sH, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 0))) sH ∧
    sH.mem = m.upd ip infoBlk

/-- A header run returning an error code. -/
def JpegHeaderErrExs (m : Mem) (bd ip size e : Nat) (ro : Bool) : Prop :=
  ∃ sH, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 e))) sH ∧
    ∃ blkF, sH.mem = m.upd ip blkF

/-! ### The composed load -/

theorem ni_jpeg_load_result_exs (m : Mem) (bd ip op bp dp tp brp size outCap : Nat)
    (d infoBlk tmpblk : List UInt8) (result : Except Nat (List UInt8)) (st : JpegSt) (ro : Bool)
    (hro : ro = false)
    (hHeader : JpegHeaderOkExs m bd ip size infoBlk ro)
    (hInfo : StateInv.InfoMatches infoBlk st)
    (hReady : JpegDecodeReady m bd size ip op bp dp tp brp outCap st d tmpblk)
    (hDec : jpegDecodeInto st size d outCap = result)
    (hHS : jpegHeaderSt size d = .ok st) :
    ∃ s', ExS Gen.prog (jpegLoadState bd ip op bp dp tp brp size outCap m ro)
        jpegLoadStmt (.ret (some (.int i32 (jpegResultCode result)))) s' ∧
      ∀ outBlk, result = .ok outBlk → s'.mem op = some (jpegDecodeBytes size d outCap) ∧ s'.ro = false := by
  let s0 : State := jpegLoadState bd ip op bp dp tp brp size outCap m ro
  have h0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have h1 : s0.locals 1 = some (.int u64 size) := rfl
  have h2 : s0.locals 2 = some (.ptr ip 0) := rfl
  have h4 : s0.locals 4 = some (.ptr op 0) := rfl
  have h5 : s0.locals 5 = some (.int u64 outCap) := rfl
  have h6 : s0.locals 6 = some (.ptr bp 0) := rfl
  have h7 : s0.locals 7 = some (.ptr dp 0) := rfl
  have h8 : s0.locals 8 = some (.ptr tp 0) := rfl
  have h9 : s0.locals 9 = some (.ptr brp 0) := rfl
  obtain ⟨sH, hHdrBody, hHdrMem⟩ := hHeader
  have hHdrArgs : EvArgs Gen.prog s0 [(.var 0), (.var 1), (.var 2)]
      [.ptr bd 0, .int u64 size, .ptr ip 0] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h2) EvArgs.nil))
  have hHdrCall : ExS Gen.prog s0
      (.call (some 3) 38 [(.var 0), (.var 1), (.var 2)]) .normal
      { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 0) } :=
    ExS.call_dst hHdrArgs (show Gen.prog 38 = some Gen.ni_jpeg_header from rfl)
      (show Gen.ni_jpeg_header.params.length = 3 from rfl) hHdrBody
  let s1 : State := { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 0) }
  have h3_1 : s1.locals 3 = some (.int i32 0) := by
    rw [show s1.locals = s0.locals.upd 3 (.int i32 0) from rfl, Locals.upd_same]
  have hE : EvE Gen.prog s1
      (.bin .ne (some i32) (.var 3) (.const (.int i32 0))) (boolVal false) := by
    have e : EvE Gen.prog s1
        (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (boolVal (decide (IntTy.toInt i32 0 ≠ IntTy.toInt i32 0))) :=
      EvE.bin (EvE.var h3_1) (EvE.const _) (bin_i32_ne 0 0)
    rw [show (decide (IntTy.toInt i32 0 ≠ IntTy.toInt i32 0)) = false from by decide] at e
    exact e
  have hIte : ExS Gen.prog s1
      (.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (.ret (some (.var 3))) .skip) .normal s1 :=
    ExS.ite hE (truthy_boolVal false) ExS.skip
  have h0_1 : s1.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 3 (.int i32 0) 0 (by decide : ¬ (0 : Nat) = 3) h0
  have h1_1 : s1.locals 1 = some (.int u64 size) :=
    locals_upd_extract 3 (.int i32 0) 1 (by decide : ¬ (1 : Nat) = 3) h1
  have h2_1 : s1.locals 2 = some (.ptr ip 0) :=
    locals_upd_extract 3 (.int i32 0) 2 (by decide : ¬ (2 : Nat) = 3) h2
  have h4_1 : s1.locals 4 = some (.ptr op 0) :=
    locals_upd_extract 3 (.int i32 0) 4 (by decide : ¬ (4 : Nat) = 3) h4
  have h5_1 : s1.locals 5 = some (.int u64 outCap) :=
    locals_upd_extract 3 (.int i32 0) 5 (by decide : ¬ (5 : Nat) = 3) h5
  have h6_1 : s1.locals 6 = some (.ptr bp 0) :=
    locals_upd_extract 3 (.int i32 0) 6 (by decide : ¬ (6 : Nat) = 3) h6
  have h7_1 : s1.locals 7 = some (.ptr dp 0) :=
    locals_upd_extract 3 (.int i32 0) 7 (by decide : ¬ (7 : Nat) = 3) h7
  have h8_1 : s1.locals 8 = some (.ptr tp 0) :=
    locals_upd_extract 3 (.int i32 0) 8 (by decide : ¬ (8 : Nat) = 3) h8
  have h9_1 : s1.locals 9 = some (.ptr brp 0) :=
    locals_upd_extract 3 (.int i32 0) 9 (by decide : ¬ (9 : Nat) = 3) h9
  obtain ⟨sD, hDecBody, post⟩ :=
    Final.ni_jpeg_decode_into_result_exs (m.upd ip infoBlk) false rfl
      bd size ip op bp dp tp brp outCap st infoBlk d tmpblk result hInfo
      (JpegDecodeReady.upd_info (infoBlkNew := infoBlk) hReady)
      (Mem.upd_same m ip infoBlk) hDec
  have hDArgs : EvArgs Gen.prog s1
      [(.var 0), (.var 1), (.var 2), (.var 4), (.var 5), (.var 6), (.var 7), (.var 8), (.var 9)]
      [.ptr bd 0, .int u64 size, .ptr ip 0, .ptr op 0, .int u64 outCap,
       .ptr bp 0, .ptr dp 0, .ptr tp 0, .ptr brp 0] :=
    EvArgs.cons (EvE.var h0_1) (EvArgs.cons (EvE.var h1_1) (EvArgs.cons (EvE.var h2_1)
      (EvArgs.cons (EvE.var h4_1) (EvArgs.cons (EvE.var h5_1)
        (EvArgs.cons (EvE.var h6_1) (EvArgs.cons (EvE.var h7_1)
          (EvArgs.cons (EvE.var h8_1) (EvArgs.cons (EvE.var h9_1) EvArgs.nil))))))))
  have hStart :
      ⟨frameLocals Gen.ni_jpeg_decode_into.params
          ([.ptr bd 0, .int u64 size, .ptr ip 0, .ptr op 0, .int u64 outCap,
            .ptr bp 0, .ptr dp 0, .ptr tp 0, .ptr brp 0] : List Val), s1.mem, s1.ro⟩ =
        jpegEntryState bd size ip op bp dp tp brp outCap (m.upd ip infoBlk) false := by
    simp [s1, s0, hHdrMem, hro, jpegEntryState, jpegLoadState, Gen.ni_jpeg_decode_into]
  have hDecCall : ExS Gen.prog s1
      (.call (some 3) 43 [(.var 0), (.var 1), (.var 2), (.var 4), (.var 5),
        (.var 6), (.var 7), (.var 8), (.var 9)]) .normal { s1 with mem := sD.mem, locals := s1.locals.upd 3 (.int i32 (jpegResultCode result)) } := by
    apply ExS.call_dst hDArgs (show Gen.prog 43 = some Gen.ni_jpeg_decode_into from rfl)
      (show Gen.ni_jpeg_decode_into.params.length = 9 from rfl)
    rw [hStart]
    exact hDecBody
  let s2 : State := { s1 with mem := sD.mem, locals := s1.locals.upd 3 (.int i32 (jpegResultCode result)) }
  have hRet : ExS Gen.prog s2 (.ret (some (.var 3)))
      (.ret (some (.int i32 (jpegResultCode result)))) s2 := ExS.ret (EvE.var rfl)
  refine ⟨s2, ExS.seq hHdrCall (ExS.seq hIte (ExS.seq hDecCall hRet)), ?_⟩
  intro out eq
  obtain ⟨hmem, _⟩ := post out eq
  have hOutEq : jpegDecodeIntoBlock st size d outCap = out := by
    unfold jpegDecodeIntoBlock
    rw [hDec, eq]
  rw [jpegDecodeBytes_of_headerSt size d outCap st hHS, hOutEq]
  exact ⟨hmem,hro⟩

theorem ni_jpeg_load_exs (m : Mem) (bd ip op bp dp tp brp size outCap : Nat)
    (d infoBlk tmpblk outBlk : List UInt8) (st : JpegSt) (ro : Bool)
    (hro : ro = false)
    (hHeader : JpegHeaderOkExs m bd ip size infoBlk ro)
    (hInfo : StateInv.InfoMatches infoBlk st)
    (hReady : JpegDecodeReady m bd size ip op bp dp tp brp outCap st d tmpblk)
    (hDec : jpegDecodeInto st size d outCap = .ok outBlk)
    (hHS : jpegHeaderSt size d = .ok st) :
    ∃ s', ExS Gen.prog (jpegLoadState bd ip op bp dp tp brp size outCap m ro)
        jpegLoadStmt (.ret (some (.int i32 0))) s' ∧
      s'.mem op = some (jpegDecodeBytes size d outCap) ∧ s'.ro = false := by
  obtain ⟨t, ret, post⟩ := ni_jpeg_load_result_exs m bd ip op bp dp tp brp size outCap
    d infoBlk tmpblk (.ok outBlk) st ro hro hHeader hInfo hReady hDec hHS
  exact ⟨t, ret, post outBlk rfl⟩

theorem ni_jpeg_load_short_exs (m : Mem) (bd ip op bp dp tp brp size outCap : Nat)
    (e : Nat) (ro : Bool) (hro : ro = false)
    (he0 : e ≠ 0) (he31 : e < 2147483648)
    (hHeader : JpegHeaderErrExs m bd ip size e ro) :
    ∃ s', ExS Gen.prog (jpegLoadState bd ip op bp dp tp brp size outCap m ro)
        jpegLoadStmt (.ret (some (.int i32 e))) s' ∧
      (∃ blkF, s'.mem = m.upd ip blkF) ∧ s'.ro = false := by
  let s0 : State := jpegLoadState bd ip op bp dp tp brp size outCap m ro
  have h0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have h1 : s0.locals 1 = some (.int u64 size) := rfl
  have h2 : s0.locals 2 = some (.ptr ip 0) := rfl
  obtain ⟨sH, hHdrBody, hHdrMem⟩ := hHeader
  have hHdrArgs : EvArgs Gen.prog s0 [(.var 0), (.var 1), (.var 2)]
      [.ptr bd 0, .int u64 size, .ptr ip 0] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h2) EvArgs.nil))
  have hHdrCall : ExS Gen.prog s0
      (.call (some 3) 38 [(.var 0), (.var 1), (.var 2)]) .normal
      { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 e) } :=
    ExS.call_dst hHdrArgs (show Gen.prog 38 = some Gen.ni_jpeg_header from rfl)
      (show Gen.ni_jpeg_header.params.length = 3 from rfl) hHdrBody
  let s1 : State := { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 e) }
  have h3_1 : s1.locals 3 = some (.int i32 e) := by
    rw [show s1.locals = s0.locals.upd 3 (.int i32 e) from rfl, Locals.upd_same]
  have hE : EvE Gen.prog s1
      (.bin .ne (some i32) (.var 3) (.const (.int i32 0))) (boolVal true) := by
    have e' : EvE Gen.prog s1
        (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (boolVal (decide (IntTy.toInt i32 e ≠ IntTy.toInt i32 0))) :=
      EvE.bin (EvE.var h3_1) (EvE.const _) (bin_i32_ne e 0)
    rw [show (decide (IntTy.toInt i32 e ≠ IntTy.toInt i32 0)) = true from by
      rw [toInt_i32_small he31]
      simp [IntTy.toInt, he0]] at e'
    exact e'
  have hIte : ExS Gen.prog s1
      (.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (.ret (some (.var 3))) .skip) (.ret (some (.int i32 e))) s1 :=
    ExS.ite hE (truthy_boolVal true) (ExS.ret (EvE.var h3_1))
  refine ⟨s1, ?_, ?_, ?_⟩
  · exact ExS.seq hHdrCall (ExS.seq_ret hIte)
  · simpa [s1] using hHdrMem
  · simp [s1, s0, jpegLoadState, hro]

#print axioms NANO.C.Proofs.ni_jpeg_load_exs
#print axioms NANO.C.Proofs.ni_jpeg_load_short_exs

end NANO.C.Proofs
