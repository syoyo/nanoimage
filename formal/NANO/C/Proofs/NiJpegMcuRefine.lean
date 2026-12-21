/-
  Outer-loop refinement layer for `ni_jpeg_decode_into` (M3-D).

  The decoder body is a stack of loops:

  * loop 8 (`ni_jpeg_decode_into_loop8`): MCU rows (`by`);
  * loop 7 (`ni_jpeg_decode_into_loop7`): MCU columns (`bx`);
  * loop 3 (`ni_jpeg_decode_into_loop3`): scan components (`c`);
  * loop 2 (`ni_jpeg_decode_into_loop2`): blocks of a component (`bi`);
  * loop 6 (`ni_jpeg_decode_into_loop6`): pixel rows of an MCU (`yy`);
  * loop 5 (`ni_jpeg_decode_into_loop5`): pixel columns of an MCU (`xx`);
  * loop 4 (`ni_jpeg_decode_into_loop4`): sampled scan components (`sc`).

  This module defines the concrete, spec-indexed invariants for the output
  loops (4, 5, 6) and the MCU column loop (7), together with exact
  per-iteration runs built from the already-proved body theorems
  (`NiJpegDecodeBodies`, `NiJpegDecodeLoop5Body`,
  `NiJpegDecodeLoop2Exact`, ...).  The block loop (2/3) and the top row loop
  (8) are glued in `NiJpegDecodeSpec`.

  Loops 5 and 6 can stop early (`break`) at the image boundary: loop 5 breaks
  when `bx*mcuW + xx >= width`, loop 6 when `by*mcuH + yy >= height`.  The
  generic exact-loop inductions below therefore support a body `.brk` branch
  that returns the expected final predicate directly.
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
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiJpegColor
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeOutputLoops
import NANO.C.Proofs.NiJpegDecodeDcStep
import NANO.C.Proofs.NiJpegDecodeAcExact
import NANO.C.Proofs.NiJpegDecodeBodies
import NANO.C.Proofs.NiJpegDecodeLoop4
import NANO.C.Proofs.NiJpegDecodeLoop5
import NANO.C.Proofs.NiJpegDecodeLoop5Body
import NANO.C.Proofs.NiJpegDecodeLoop6
import NANO.C.Proofs.NiJpegDecodeLoop7
import NANO.C.Proofs.NiJpegHeaderInfo
import NANO.C.Proofs.NiJpegHeaderHuffBridge

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C NANO.C.Proofs.StateInv

/-! Local exact-loop helpers (kept self-contained so this module does not
    depend on unrelated Huffman instantiation files). -/

theorem mcu_loop_body_exact_normal {body thenStmt : Stmt} {s s' : State}
    (hc : EvE Gen.prog s (loopCondOf body) (boolVal true))
    (hThen : ExS Gen.prog s thenStmt .normal s')
    (hbody : body = .ite (loopCondOf body) thenStmt .brk) :
    ExS Gen.prog s body .normal s' := by
  rw [hbody]
  exact ExS.ite hc (truthy_boolVal true) hThen

theorem mcu_cast_u8_i32 (n : Nat) (hn : n < 256) :
    evalCast ⟨32, true⟩ (.int ⟨8, false⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  rw [evalCast]
  simp [IntTy.modulus, Nat.mod_eq_of_lt (lt_trans hn (by norm_num : 256 < 4294967296))]

theorem mcu_exs_loop_u8_exact (loopStmt : Stmt) (body step : Stmt)
    (hloop : loopStmt = .loop body step)
    (hbody : body = .ite (loopCondOf body)
      (match body with | .ite _ a _ => a | _ => .skip) .brk)
    (Inv : Nat → State → Prop)
    (id : Nat)
    (hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals id = some (.int ⟨8, false⟩ kk))
    (s : State) (k bound : Nat)
    (hinv : Inv k s) (hle : k ≤ bound)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals id = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' body .normal s1 ∧
        ExS Gen.prog s1 step .normal s2 ∧ Inv (kk + 1) s2) :
    ∃ sFinal : State, ExS Gen.prog s loopStmt .normal sFinal ∧ Inv bound sFinal := by
  have aux : ∀ (d : Nat) (s : State) (k : Nat), k + d = bound →
      Inv k s → ∃ sFinal : State, ExS Gen.prog s loopStmt .normal sFinal ∧
        Inv bound sFinal := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro s k hkd hinv
      by_cases hd0 : d = 0
      · subst d
        have hkbound : k = bound := by omega
        subst k
        have hc := hcond s bound (by omega) hinv (hLoc bound s hinv)
        have hc' : EvE Gen.prog s (loopCondOf body) (boolVal false) := by
          simpa using hc
        have hbrk : ExS Gen.prog s body .brk s := by
          rw [hbody]
          exact ExS.ite hc' (truthy_boolVal false) ExS.brk
        refine ⟨s, ?_, hinv⟩
        rw [hloop]
        exact ExS.loop_brk hbrk
      · have hklt : k < bound := by omega
        obtain ⟨s1, s2, hBody, hStepEx, hinv'⟩ := hstep s k hklt hinv
        have hfuel : bound - (k + 1) < d := by omega
        have hkle : (k + 1) + (bound - (k + 1)) = bound := by omega
        obtain ⟨sFinal, hrec, hfinv⟩ :=
          ih (bound - (k + 1)) hfuel s2 (k + 1) hkle hinv'
        refine ⟨sFinal, ?_, hfinv⟩
        rw [hloop]
        exact ExS.loop_next hBody (Or.inl rfl) hStepEx (by simpa [hloop] using hrec)
  exact aux (bound - k) s k (by omega) hinv

/-! ## Header-layout facts needed by the outer loops -/

/-- Structural facts about a `JpegSt` that are consequences of a successful
    JPEG header and are consumed by the MCU/pixel loops.  Keeping them in one
    predicate avoids threading a dozen individual bounds through every loop. -/
structure JpegLayout (st : JpegSt) : Prop where
  maxH_pos : 0 < st.maxH
  maxV_pos : 0 < st.maxV
  height_pos : 0 < st.height
  maxH_le2 : st.maxH ≤ 2
  maxV_le2 : st.maxV ≤ 2
  nscan_len : st.nscan = st.scanComp.length
  nscan_le3 : st.nscan ≤ 3
  nscan_1or3 : st.nscan = 1 ∨ st.nscan = 3
  channels_eq : st.channels = st.nscan
  scanComp_lt : ∀ c, c < st.nscan → st.scanComp.getD c 0 < st.sofIds.length
  sofH_pos : ∀ j, j < st.sofIds.length → 0 < st.sofH.getD j 1
  sofV_pos : ∀ j, j < st.sofIds.length → 0 < st.sofV.getD j 1
  sofH_le : ∀ j, j < st.sofIds.length → st.sofH.getD j 1 ≤ st.maxH
  sofV_le : ∀ j, j < st.sofIds.length → st.sofV.getD j 1 ≤ st.maxV
  sofH_le2 : ∀ j, j < st.sofIds.length → st.sofH.getD j 1 ≤ 2
  sofV_le2 : ∀ j, j < st.sofIds.length → st.sofV.getD j 1 ≤ 2
  scanDc_le3 : ∀ c, c < st.nscan → st.scanDc.getD c 0 ≤ 3
  scanAc_le3 : ∀ c, c < st.nscan → st.scanAc.getD c 0 ≤ 3
  block_le4 : ∀ c, c < st.nscan →
    st.sofH.getD (st.scanComp.getD c 0) 1 * st.sofV.getD (st.scanComp.getD c 0) 1 ≤ 4
  stride_pos : 0 < st.width * st.channels
  height_cap : st.height ≤ 18446744073709551615 / (st.width * st.channels)
  out_cap_ok : st.width * st.channels * st.height ≤ 18446744073709551616

/-! ## Break-aware exact loop induction -/

/-- Fuel version of the u64-counter exact induction allowing the body to exit
    the loop with `.brk`.  When the counter reaches `bound`, the loop condition
    is false and the loop exits normally at the same state.  `Final` is any
    predicate stable across the endpoint (for loops 5/6 it is the computed
    output memory predicate). -/
theorem exs_loop_u64_exact_brk_fuel (loopStmt : Stmt) (body step : Stmt)
    (hloop : loopStmt = .loop body step)
    (hbody : body = .ite (loopCondOf body)
      (match body with | .ite _ a _ => a | _ => .skip) .brk)
    (Inv : Nat → State → Prop) (Final : State → Prop)
    (id : Nat)
    (hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals id = some (.int ⟨64, false⟩ kk)) :
    ∀ (s : State) (k d bound : Nat),
      Inv k s → k + d = bound →
      (∀ s', Inv bound s' → Final s') →
      (∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
        s'.locals id = some (.int ⟨64, false⟩ kk) →
        EvE Gen.prog s' (loopCondOf body) (boolVal (decide (kk < bound)))) →
      (∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
        (∃ s1 : State, ∃ s2 : State,
          ExS Gen.prog s' body .normal s1 ∧
          ExS Gen.prog s1 step .normal s2 ∧ Inv (kk + 1) s2) ∨
        (∃ s1 : State, ExS Gen.prog s' body .brk s1 ∧ Final s1)) →
      ∃ sFinal : State, ExS Gen.prog s loopStmt .normal sFinal ∧ Final sFinal := by
  intro s k d bound
  induction d using Nat.strong_induction_on generalizing s k bound with
  | h d ih =>
      intro hinv hk hfinish hcond hstep
      by_cases hd0 : d = 0
      · subst d
        have hkbound : k = bound := by omega
        have hinvB : Inv bound s := by rw [← hkbound]; exact hinv
        have hc := hcond s bound (by omega) hinvB (hLoc bound s hinvB)
        have hc' : EvE Gen.prog s (loopCondOf body) (boolVal false) := by
          simpa using hc
        have hbrk : ExS Gen.prog s body .brk s := by
          rw [hbody]
          exact ExS.ite hc' (truthy_boolVal false) ExS.brk
        exact ⟨s, by rw [hloop]; exact ExS.loop_brk hbrk, hfinish s hinvB⟩
      · have hklt : k < bound := by omega
        rcases hstep s k hklt hinv with ⟨s1, s2, hBody, hStep, hinv'⟩ | ⟨s1, hBrk, hFin⟩
        · have hfuel : bound - (k + 1) < d := by omega
          have hkle : (k + 1) + (bound - (k + 1)) = bound := by omega
          obtain ⟨sFinal, hrec, hFinal⟩ :=
            ih (bound - (k + 1)) hfuel s2 (k + 1) bound hinv' hkle hfinish hcond hstep
          refine ⟨sFinal, ?_, hFinal⟩
          rw [hloop]
          exact ExS.loop_next hBody (Or.inl rfl) hStep
            (by simpa [hloop] using hrec)
        · refine ⟨s1, ?_, hFin⟩
          rw [hloop]
          exact ExS.loop_brk hBrk

theorem exs_loop_u64_exact_brk (loopStmt : Stmt) (body step : Stmt)
    (hloop : loopStmt = .loop body step)
    (hbody : body = .ite (loopCondOf body)
      (match body with | .ite _ a _ => a | _ => .skip) .brk)
    (Inv : Nat → State → Prop) (Final : State → Prop)
    (id : Nat)
    (hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals id = some (.int ⟨64, false⟩ kk))
    (s : State) (k bound : Nat)
    (hinv : Inv k s) (hle : k ≤ bound)
    (hfinish : ∀ s', Inv bound s' → Final s')
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals id = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf body) (boolVal (decide (kk < bound))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      (∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' body .normal s1 ∧
        ExS Gen.prog s1 step .normal s2 ∧ Inv (kk + 1) s2) ∨
      (∃ s1 : State, ExS Gen.prog s' body .brk s1 ∧ Final s1)) :
    ∃ sFinal : State, ExS Gen.prog s loopStmt .normal sFinal ∧ Final sFinal :=
  exs_loop_u64_exact_brk_fuel loopStmt body step hloop hbody Inv Final id
    hLoc s k (bound - k) bound hinv (by omega) hfinish hcond hstep


/-! ## Decoder context and persistent global state facts -/

/-- Fixed memory pointers used by one `ni_jpeg_decode_into` run. -/
structure JpegPtrs where
  infoPtr : Nat
  blockPtr : Nat
  declkPtr : Nat
  tmpPtr : Nat
  brPtr : Nat
  outPtr : Nat
  bd : Nat

/-- Pairwise distinctness of the decoder buffers (the caller supplies distinct
    objects; the header/decoder rely on writes to one pointer not disturbing
    another). -/
structure JpegPtrDistinct (p : JpegPtrs) : Prop where
  infoPtr_blockPtr : p.infoPtr ≠ p.blockPtr
  infoPtr_declkPtr : p.infoPtr ≠ p.declkPtr
  infoPtr_tmpPtr : p.infoPtr ≠ p.tmpPtr
  infoPtr_brPtr : p.infoPtr ≠ p.brPtr
  infoPtr_outPtr : p.infoPtr ≠ p.outPtr
  infoPtr_bd : p.infoPtr ≠ p.bd
  blockPtr_declkPtr : p.blockPtr ≠ p.declkPtr
  blockPtr_tmpPtr : p.blockPtr ≠ p.tmpPtr
  blockPtr_brPtr : p.blockPtr ≠ p.brPtr
  blockPtr_outPtr : p.blockPtr ≠ p.outPtr
  blockPtr_bd : p.blockPtr ≠ p.bd
  declkPtr_tmpPtr : p.declkPtr ≠ p.tmpPtr
  declkPtr_brPtr : p.declkPtr ≠ p.brPtr
  declkPtr_outPtr : p.declkPtr ≠ p.outPtr
  declkPtr_bd : p.declkPtr ≠ p.bd
  tmpPtr_brPtr : p.tmpPtr ≠ p.brPtr
  tmpPtr_outPtr : p.tmpPtr ≠ p.outPtr
  tmpPtr_bd : p.tmpPtr ≠ p.bd
  brPtr_outPtr : p.brPtr ≠ p.outPtr
  brPtr_bd : p.brPtr ≠ p.bd
  outPtr_bd : p.outPtr ≠ p.bd

/-- All fixed, caller-derived data of one decode run. -/
structure JpegCtx where
  st : JpegSt
  size : Nat
  data : List UInt8
  infoBlk : List UInt8
  p : JpegPtrs
  hInfoM : StateInv.InfoMatches infoBlk st
  hLayout : JpegLayout st
  hPtrDist : JpegPtrDistinct p
  hScanLe : st.scanOffset ≤ data.length
  hScanSize : st.scanOffset ≤ size
  hSizeLe : size ≤ data.length
  hBd32 : p.bd < 4294967296
  hScan32 : st.scanOffset < 4294967295
  hSize64 : size < 18446744073709551616
  hScan64 : st.scanOffset < 18446744073709551616

/-- Persistent state facts (fixed pointers, header fields and constant input
    blocks).  Every loop body only modifies locals outside `0..18 \ {4}` and
    memory blocks other than the info block and the input data block. -/
structure JpegGlobal (ctx : JpegCtx) (s : State) : Prop where
  hinfo : s.mem ctx.p.infoPtr = some ctx.infoBlk
  hdata : s.mem ctx.p.bd = some ctx.data
  hro : s.ro = false
  hl0 : s.locals 0 = some (.ptr ctx.p.bd 0)
  hl1 : s.locals 1 = some (.int ⟨64, false⟩ ctx.size)
  hl2 : s.locals 2 = some (.ptr ctx.p.infoPtr 0)
  hl3 : s.locals 3 = some (.ptr ctx.p.outPtr 0)
  hl5 : s.locals 5 = some (.ptr ctx.p.blockPtr 0)
  hl6 : s.locals 6 = some (.ptr ctx.p.declkPtr 0)
  hl7 : s.locals 7 = some (.ptr ctx.p.tmpPtr 0)
  hl8 : s.locals 8 = some (.ptr ctx.p.brPtr 0)
  hl9 : s.locals 9 = some (.int ⟨32, false⟩ ctx.st.width)
  hl10 : s.locals 10 = some (.int ⟨32, false⟩ ctx.st.height)
  hl11 : s.locals 11 = some (.int ⟨8, false⟩ ctx.st.channels)
  hl12 : s.locals 12 = some (.int ⟨64, false⟩ (ctx.st.width * ctx.st.channels))
  hl13 : s.locals 13 = some (.int ⟨64, false⟩ ctx.st.maxH)
  hl14 : s.locals 14 = some (.int ⟨64, false⟩ ctx.st.maxV)
  hl15 : s.locals 15 = some (.int ⟨64, false⟩ (ctx.st.maxH * 8))
  hl16 : s.locals 16 = some (.int ⟨64, false⟩ (ctx.st.maxV * 8))
  hl17 : s.locals 17 = some (.int ⟨64, false⟩
    ((ctx.st.width + ctx.st.maxH * 8 - 1) / (ctx.st.maxH * 8)))
  hl18 : s.locals 18 = some (.int ⟨64, false⟩
    ((ctx.st.height + ctx.st.maxV * 8 - 1) / (ctx.st.maxV * 8)))

theorem JpegGlobal.upd_locals (ctx : JpegCtx) (s : State) (g : JpegGlobal ctx s)
    (i : Nat) (v : Val) (hi : i = 4 ∨ 19 ≤ i) :
    JpegGlobal ctx { s with locals := s.locals.upd i v } := by
  rcases g with ⟨hinfo, hdata, hro, hl0, hl1, hl2, hl3, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18⟩
  refine ⟨hinfo, hdata, hro, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : (0 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl0
  · have hne : (1 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl1
  · have hne : (2 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl2
  · have hne : (3 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl3
  · have hne : (5 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl5
  · have hne : (6 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl6
  · have hne : (7 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl7
  · have hne : (8 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl8
  · have hne : (9 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl9
  · have hne : (10 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl10
  · have hne : (11 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl11
  · have hne : (12 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl12
  · have hne : (13 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl13
  · have hne : (14 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl14
  · have hne : (15 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl15
  · have hne : (16 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl16
  · have hne : (17 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl17
  · have hne : (18 : Nat) ≠ i := by omega
    simpa [Locals.upd, hne] using hl18
theorem JpegGlobal.upd_mem (ctx : JpegCtx) (s : State) (g : JpegGlobal ctx s)
    (p : Nat) (blk : List UInt8)
    (hpInfo : p ≠ ctx.p.infoPtr) (hpBd : p ≠ ctx.p.bd) :
    JpegGlobal ctx { s with mem := s.mem.upd p blk } := by
  rcases g with ⟨hinfo, hdata, hro, hl0, hl1, hl2, hl3, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18⟩
  refine ⟨?_, ?_, hro, hl0, hl1, hl2, hl3, hl5, hl6, hl7, hl8, hl9, hl10,
    hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18⟩
  · simpa [Mem.upd, hpInfo, Ne.symm hpInfo] using hinfo
  · simpa [Mem.upd, hpBd, Ne.symm hpBd] using hdata

/-! ## Spec-side MCU extraction -/

/-- The spec sample expression of `jpegMCU` at MCU pixel `(xx, yy)`, scan
    component `sc`. -/
def jpegSampleVal (st : JpegSt) (dj : DJ) (sc xx yy : Nat) : UInt8 :=
  let sofIdx := st.scanComp.getD sc 0
  let compH := st.sofH.getD sofIdx 1
  let compV := st.sofV.getD sofIdx 1
  let sx := (xx * compH) / st.maxH
  let sy := (yy * compV) / st.maxV
  let blockI := (sy / 8) * compH + (sx / 8)
  let inX := sx % 8
  let inY := sy % 8
  dj.dec.getD ((sc * 4 + blockI) * 64 + inY * 8 + inX) 0

/-- The spec MCU block loop (`cs` inside `jpegMCU`). -/
def jpegMcuBlocks (st : JpegSt) (ent : List UInt8) (esize : Nat) (dj : DJ) :
    Except Nat DJ :=
  NANO.jpegMCU.cs st ent esize (st.nscan + 1) 0 dj

/-- The spec MCU output (the `ys`/`xs` loops inside `jpegMCU`). -/
def jpegMcuOut (st : JpegSt) (dj : DJ) (out : List UInt8) (mcuRow mcuCol : Nat) :
    List UInt8 :=
  NANO.jpegMCU.ys st mcuRow mcuCol dj (st.maxH * 8) (st.maxV * 8)
    (st.width * st.channels) (st.maxV * 8 + 1) 0 out

theorem jpegMCU_eq_spec (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (dj : DJ) (out : List UInt8) (mcuRow mcuCol : Nat) :
    jpegMCU st ent esize dj out mcuRow mcuCol =
      (match jpegMcuBlocks st ent esize dj with
       | .error e => .error e
       | .ok dj' => .ok (dj', jpegMcuOut st dj' out mcuRow mcuCol)) := by
  unfold jpegMcuBlocks jpegMcuOut
  cases h : NANO.jpegMCU.cs st ent esize (st.nscan + 1) 0 dj with
  | error e => simp [jpegMCU, h]
  | ok dj' => simp [jpegMCU, h]

theorem jpegMcuCS_zero (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (c : Nat) (dj : DJ) :
    NANO.jpegMCU.cs st ent esize 0 c dj = .ok dj :=
  NANO.jpegMCU.cs.eq_1 st ent esize c dj

theorem jpegMcuCS_succ (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (n c : Nat) (dj : DJ) :
    NANO.jpegMCU.cs st ent esize (n + 1) c dj =
      if c ≥ st.nscan then .ok dj
      else
        let sofIdx := st.scanComp.getD c 0
        let qtbl := st.sofQ.getD sofIdx 0
        let compH := st.sofH.getD sofIdx 1
        let compV := st.sofV.getD sofIdx 1
        let bc := compH * compV
        let dcTbl := st.scanDc.getD c 0
        let acTbl := 4 + st.scanAc.getD c 0
        Except.bind
          (NANO.jpegMCU.cs.bs st ent esize c qtbl bc dcTbl acTbl (bc + 1) 0 dj)
          (fun dj' => NANO.jpegMCU.cs st ent esize n (c + 1) dj') :=
  NANO.jpegMCU.cs.eq_2 st ent esize c dj n

theorem jpegMcuBS_zero (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (c qtbl bc dcTbl acTbl bi : Nat) (dj : DJ) :
    NANO.jpegMCU.cs.bs st ent esize c qtbl bc dcTbl acTbl 0 bi dj = .ok dj :=
  NANO.jpegMCU.cs.bs.eq_1 st ent esize c qtbl bc dcTbl acTbl bi dj

theorem jpegMcuBS_succ (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (c qtbl bc dcTbl acTbl m bi : Nat) (dj : DJ) :
    NANO.jpegMCU.cs.bs st ent esize c qtbl bc dcTbl acTbl (m + 1) bi dj =
      if bi ≥ bc then .ok dj
      else
        Except.bind
          (jpegDecodeBlock st ent esize dj c ((c * 4 + bi) * 64) qtbl dcTbl acTbl)
          (fun dj' =>
            NANO.jpegMCU.cs.bs st ent esize c qtbl bc dcTbl acTbl m (bi + 1) dj') :=
  NANO.jpegMCU.cs.bs.eq_2 st ent esize c qtbl bc dcTbl acTbl bi dj m

theorem jpegMcuYS_zero (st : JpegSt) (mcuRow mcuCol : Nat) (dj : DJ)
    (mcuW mcuH stride : Nat) (yy : Nat) (out : List UInt8) :
    NANO.jpegMCU.ys st mcuRow mcuCol dj mcuW mcuH stride 0 yy out = out :=
  NANO.jpegMCU.ys.eq_1 st mcuRow mcuCol dj mcuW mcuH stride yy out

theorem jpegMcuYS_succ (st : JpegSt) (mcuRow mcuCol : Nat) (dj : DJ)
    (mcuW mcuH stride : Nat) (n yy : Nat) (out : List UInt8) :
    NANO.jpegMCU.ys st mcuRow mcuCol dj mcuW mcuH stride (n + 1) yy out =
      let py := mcuRow * mcuH + yy
      if py ≥ st.height then out
      else
        NANO.jpegMCU.ys st mcuRow mcuCol dj mcuW mcuH stride n (yy + 1)
          (NANO.jpegMCU.ys.xs st mcuCol dj mcuW stride yy py (mcuW + 1) 0 out) :=
  NANO.jpegMCU.ys.eq_2 st mcuRow mcuCol dj mcuW mcuH stride yy out n

theorem jpegMcuXS_zero (st : JpegSt) (mcuCol : Nat) (dj : DJ)
    (mcuW stride yy py : Nat) (xx : Nat) (out : List UInt8) :
    NANO.jpegMCU.ys.xs st mcuCol dj mcuW stride yy py 0 xx out = out :=
  NANO.jpegMCU.ys.xs.eq_1 st mcuCol dj mcuW stride yy py xx out

theorem jpegMcuXS_succ (st : JpegSt) (mcuCol : Nat) (dj : DJ)
    (mcuW stride yy py : Nat) (m : Nat) (xx : Nat) (out : List UInt8) :
    NANO.jpegMCU.ys.xs st mcuCol dj mcuW stride yy py (m + 1) xx out =
      let px := mcuCol * mcuW + xx
      if px ≥ st.width then out
      else
        let s0 := jpegSampleVal st dj 0 xx yy
        let out :=
          if st.channels = 1 then out.set (py * stride + px) s0
          else
            let s1 := jpegSampleVal st dj 1 xx yy
            let s2 := jpegSampleVal st dj 2 xx yy
            let yv := (s0.toNat : Int)
            let cb := (s1.toNat : Int) - 128
            let cr := (s2.toNat : Int) - 128
            let rr := yv + jpegAshr (91881 * cr) 16
            let gg := yv - jpegAshr (22554 * cb + 46802 * cr) 16
            let bb := yv + jpegAshr (116130 * cb) 16
            let out := out.set (py * stride + px * 3) (jpegClamp rr)
            let out := out.set (py * stride + px * 3 + 1) (jpegClamp gg)
            let out := out.set (py * stride + px * 3 + 2) (jpegClamp bb)
            out
        NANO.jpegMCU.ys.xs st mcuCol dj mcuW stride yy py m (xx + 1) out := by
  simpa [jpegSampleVal] using
    NANO.jpegMCU.ys.xs.eq_2 st mcuCol dj mcuW stride yy py xx out m


theorem JpegGlobal.congr (ctx : JpegCtx) (s s' : State) (g : JpegGlobal ctx s)
    (hinfoS : s'.mem ctx.p.infoPtr = s.mem ctx.p.infoPtr)
    (hdataS : s'.mem ctx.p.bd = s.mem ctx.p.bd)
    (hroS : s'.ro = s.ro)
    (hloc : ∀ j, j < 19 → j ≠ 4 → s'.locals j = s.locals j) :
    JpegGlobal ctx s' := by
  rcases g with ⟨hinfo, hdata, hro, hl0, hl1, hl2, hl3, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hinfoS]; exact hinfo
  · rw [hdataS]; exact hdata
  · rw [hroS]; exact hro
  · rw [hloc 0 (by omega) (by omega)]
    exact hl0
  · rw [hloc 1 (by omega) (by omega)]
    exact hl1
  · rw [hloc 2 (by omega) (by omega)]
    exact hl2
  · rw [hloc 3 (by omega) (by omega)]
    exact hl3
  · rw [hloc 5 (by omega) (by omega)]
    exact hl5
  · rw [hloc 6 (by omega) (by omega)]
    exact hl6
  · rw [hloc 7 (by omega) (by omega)]
    exact hl7
  · rw [hloc 8 (by omega) (by omega)]
    exact hl8
  · rw [hloc 9 (by omega) (by omega)]
    exact hl9
  · rw [hloc 10 (by omega) (by omega)]
    exact hl10
  · rw [hloc 11 (by omega) (by omega)]
    exact hl11
  · rw [hloc 12 (by omega) (by omega)]
    exact hl12
  · rw [hloc 13 (by omega) (by omega)]
    exact hl13
  · rw [hloc 14 (by omega) (by omega)]
    exact hl14
  · rw [hloc 15 (by omega) (by omega)]
    exact hl15
  · rw [hloc 16 (by omega) (by omega)]
    exact hl16
  · rw [hloc 17 (by omega) (by omega)]
    exact hl17
  · rw [hloc 18 (by omega) (by omega)]
    exact hl18

theorem JpegGlobal.locals_upd_ge19 (ctx : JpegCtx) (s : State) (g : JpegGlobal ctx s)
    (i : Nat) (v : Val) (hi : 19 ≤ i) :
    JpegGlobal ctx { s with locals := s.locals.upd i v } := by
  refine JpegGlobal.congr ctx s { s with locals := s.locals.upd i v } g rfl rfl rfl ?_
  intro j hj19 hj4
  simpa [Locals.upd, show j ≠ i by omega]

/-! ## Loop 4 invariant (sampling scan components) -/

/-- Concrete invariant at scan component `kk` of loop 4.  The decoded buffer
    is exactly `dj.dec`, so the sampled byte read by the body is
    `jpegSampleVal`; the already-sampled components are recorded in locals
    44/45/46. -/
structure JpegSampleInv (ctx : JpegCtx) (dj : DJ) (xx yy kk : Nat) (s : State) : Type where
  g : JpegGlobal ctx s
  hdec : s.mem ctx.p.declkPtr = some dj.dec
  hdeclen : dj.dec.length = ctx.st.nscan * 4 * 64
  hl21 : s.locals 21 = some (.int ⟨8, false⟩ kk)
  hl41 : s.locals 41 = some (.int ⟨64, false⟩ xx)
  hl40 : s.locals 40 = some (.int ⟨64, false⟩ yy)
  bx : Nat
  row : Nat
  px : Nat
  py : Nat
  outBlk : List UInt8
  hl19 : s.locals 19 = some (.int ⟨64, false⟩ bx)
  hl20 : s.locals 20 = some (.int ⟨64, false⟩ row)
  hl43 : s.locals 43 = some (.int ⟨64, false⟩ px)
  hl42 : s.locals 42 = some (.int ⟨64, false⟩ py)
  hout : s.mem ctx.p.outPtr = some outBlk
  hxxlt : xx < ctx.st.maxH * 8
  hyylt : yy < ctx.st.maxV * 8
  hkkle : kk ≤ ctx.st.nscan
  s0 : Nat
  s1 : Nat
  s2 : Nat
  hs0 : s.locals 44 = some (.int ⟨8, false⟩ s0)
  hs1 : s.locals 45 = some (.int ⟨8, false⟩ s1)
  hs2 : s.locals 46 = some (.int ⟨8, false⟩ s2)
  hs0v : 0 < kk → s0 = (jpegSampleVal ctx.st dj 0 xx yy).toNat
  hs1v : 1 < kk → s1 = (jpegSampleVal ctx.st dj 1 xx yy).toNat
  hs2v : 2 < kk → s2 = (jpegSampleVal ctx.st dj 2 xx yy).toNat

/-- Unsigned u8 counter increment (the shape shared by loop 4 / loop 2 and
    the component loop). -/
theorem jpeg_u8_inc_exs (s : State) (id k : Nat) (hk : k < 256) (hk1 : k + 1 < 256)
    (hl : s.locals id = some (.int ⟨8, false⟩ k)) :
    ExS Gen.prog s
      (.set id (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var id)) (.const (.int ⟨32, true⟩ 1)))))
      .normal { s with locals := s.locals.upd id (.int ⟨8, false⟩ (k + 1)) } := by
  have hk31 : k < 2147483648 := lt_trans hk (by norm_num)
  have hk131 : k + 1 < 2147483648 := by omega
  have hAdd : evalBin .add (some ⟨32, true⟩) (.int ⟨32, true⟩ k) (.int ⟨32, true⟩ 1) =
      .ok (.int ⟨32, true⟩ (k + 1)) := by
    rw [bin_i32_add, toInt_i32_small hk31,
      toInt_i32_small (by norm_num : (1 : Nat) < 2147483648)]
    have hz : (k : Int) + 1 = ((k + 1 : Nat) : Int) := by norm_num
    change arith ⟨32, true⟩ ((k : Int) + 1) = Res.ok (.int ⟨32, true⟩ (k + 1))
    rw [hz]
    unfold arith
    have hin : IntTy.inRange ⟨32, true⟩ ((k + 1 : Nat) : Int) = true := by
      simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.signed, IntTy.width]
      omega
    simp only [Bool.decide_true, IntTy.signed, hin, ↓reduceIte, Bool.true_eq]
    exact congrArg (fun n => Res.ok (Val.int ⟨32, true⟩ n)) (wrap_i32_ofNat hk131)
  have hCast : evalCast ⟨8, false⟩ (.int ⟨32, true⟩ (k + 1)) =
      .ok (.int ⟨8, false⟩ (k + 1)) := by
    rw [evalCast]
    simp only [toInt_i32_small hk131]
    change Res.ok (Val.int ⟨8, false⟩ (((k + 1 : Nat) : Int) % 256).toNat) =
      Res.ok (Val.int ⟨8, false⟩ (k + 1))
    congr
    have hm : ((k + 1 : Nat) : Int) % (256 : Int) = ((k + 1 : Nat) : Int) := by omega
    rw [hm]
    norm_num
  apply ExS.set
  exact EvE.cast (EvE.bin
    (EvE.cast (EvE.var hl) (mcu_cast_u8_i32 k hk)) (EvE.const _) hAdd) hCast

/-- The loop-4 condition as an `EvE` at a state satisfying the invariant. -/
theorem jpegSample_cond_ev (ctx : JpegCtx) (dj : DJ) (xx yy kk : Nat) (s : State)
    (inv : JpegSampleInv ctx dj xx yy kk s) (hklt : kk < ctx.st.nscan) :
    EvE Gen.prog s (loopCondOf loop4Body) (boolVal true) := by
  have hinfo := inv.g.hinfo
  have hlen : ctx.infoBlk.length = 3328 := ctx.hInfoM.hlen
  have hptr : ptrAddN s.mem (.ptr ctx.p.infoPtr 0) 3312 = .ok (.ptr ctx.p.infoPtr 3312) :=
    ptrAddN_ok hinfo (by omega)
  have hLoad : load s.mem (.int ⟨8, false⟩) (.ptr ctx.p.infoPtr 3312) =
      .ok (.int ⟨8, false⟩ ctx.st.nscan) :=
    (infoLoad_of_matches s.mem ctx.p.infoPtr ctx.infoBlk ctx.st hinfo ctx.hInfoM).nscan
  have hLoadEv : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))
      (.int ⟨8, false⟩ ctx.st.nscan) :=
    EvE.load (EvE.field (EvE.var inv.g.hl2) hptr) hLoad
  have hkk256 : kk < 256 := by
    have := ctx.hLayout.nscan_le3; omega
  have hn256 : ctx.st.nscan < 256 := by
    have := ctx.hLayout.nscan_le3; omega
  dsimp [loopCondOf, loop4Body]
  refine EvE.bin (EvE.cast (EvE.var inv.hl21) (mcu_cast_u8_i32 kk hkk256))
    (EvE.cast hLoadEv (mcu_cast_u8_i32 ctx.st.nscan hn256)) ?_
  rw [bin_i32_lt, toInt_i32_small (by omega : kk < 2147483648),
    toInt_i32_small (by omega : ctx.st.nscan < 2147483648)]
  have hlt : ((kk : Int) < (ctx.st.nscan : Int)) ↔ kk < ctx.st.nscan := by omega
  simp [hlt, decide_eq_true hklt]


theorem loop4ThenFinal_locals_lt44 (s : State) (kk comp h v px py s52 s53 s54 v55 : Nat)
    (j : Nat) (hj : j < 44) :
    (loop4ThenFinal s kk comp h v px py s52 s53 s54 v55).locals j = s.locals j := by
  have h44 : j ≠ 44 := by omega
  have h45 : j ≠ 45 := by omega
  have h46 : j ≠ 46 := by omega
  have h47 : j ≠ 47 := by omega
  have h48 : j ≠ 48 := by omega
  have h49 : j ≠ 49 := by omega
  have h50 : j ≠ 50 := by omega
  have h51 : j ≠ 51 := by omega
  have h52 : j ≠ 52 := by omega
  have h53 : j ≠ 53 := by omega
  have h54 : j ≠ 54 := by omega
  have h55 : j ≠ 55 := by omega
  by_cases h0 : kk = 0
  · simp [loop4ThenFinal, h0, Locals.upd, h44, h45, h46, h47, h48, h49, h50,
      h51, h52, h53, h54, h55]
  · by_cases h1 : kk = 1
    · simp [loop4ThenFinal, h0, h1, Locals.upd, h44, h45, h46, h47, h48, h49, h50,
        h51, h52, h53, h54, h55]
    · simp [loop4ThenFinal, h0, h1, Locals.upd, h44, h45, h46, h47, h48, h49, h50,
        h51, h52, h53, h54, h55]

theorem jpegSample_step (ctx : JpegCtx) (dj : DJ) (xx yy kk : Nat) (s : State)
    (inv : JpegSampleInv ctx dj xx yy kk s) (hklt : kk < ctx.st.nscan) :
    ∃ s1 s2 : State,
      ExS Gen.prog s loop4Body .normal s1 ∧
      ExS Gen.prog s1 loop4Step .normal s2 ∧
      ∃ hN : JpegSampleInv ctx dj xx yy (kk + 1) s2,
        hN.bx = inv.bx ∧ hN.row = inv.row ∧ hN.px = inv.px ∧
        hN.py = inv.py ∧ hN.outBlk = inv.outBlk := by
  have hnle3 : ctx.st.nscan ≤ 3 := ctx.hLayout.nscan_le3
  have hmaxHpos : 0 < ctx.st.maxH := ctx.hLayout.maxH_pos
  have hmaxVpos : 0 < ctx.st.maxV := ctx.hLayout.maxV_pos
  have hmaxHle2 : ctx.st.maxH ≤ 2 := ctx.hLayout.maxH_le2
  have hmaxVle2 : ctx.st.maxV ≤ 2 := ctx.hLayout.maxV_le2
  have hkk3 : kk < 3 := by omega
  have hkk256 : kk < 256 := by omega
  have hnscan256 : ctx.st.nscan < 256 := by omega
  have hlen := ctx.hInfoM.hlen
  let comp := ctx.st.scanComp.getD kk 0
  have hcompLt : comp < ctx.st.sofIds.length := ctx.hLayout.scanComp_lt kk hklt
  have hcomp256 : comp < 256 := by
    have := ctx.hInfoM.ncomp8
    omega
  let h := ctx.st.sofH.getD comp 1
  let v := ctx.st.sofV.getD comp 1
  have hh256 : h < 256 := by
    have := ctx.hInfoM.layout.sofHBound comp hcompLt
    simpa [h] using this
  have hv256 : v < 256 := by
    have := ctx.hInfoM.layout.sofVBound comp hcompLt
    simpa [v] using this
  have hhle : h ≤ ctx.st.maxH := by simpa [h] using ctx.hLayout.sofH_le comp hcompLt
  have hvle : v ≤ ctx.st.maxV := by simpa [v] using ctx.hLayout.sofV_le comp hcompLt
  have hhpos : 0 < h := by simpa [h] using ctx.hLayout.sofH_pos comp hcompLt
  have hvpos : 0 < v := by simpa [v] using ctx.hLayout.sofV_pos comp hcompLt
  have hhle2 : h ≤ 2 := by
    have := ctx.hLayout.sofH_le2 comp hcompLt
    simpa [h] using this
  have hvle2 : v ≤ 2 := by
    have := ctx.hLayout.sofV_le2 comp hcompLt
    simpa [v] using this
  have hxx16 : xx ≤ 15 := by
    have := inv.hxxlt
    omega
  have hyy16 : yy ≤ 15 := by
    have := inv.hyylt
    omega
  let px := (xx * h) / ctx.st.maxH
  let py := (yy * v) / ctx.st.maxV
  let s52 := (py / 8) * h + px / 8
  let s53 := px % 8
  let s54 := py % 8
  let off := (kk * 4 + s52) * 64 + s54 * 8 + s53
  have hmaxHne : ctx.st.maxH ≠ 0 := by omega
  have hmaxVne : ctx.st.maxV ≠ 0 := by omega
  have hmulxx : xx * h < 18446744073709551616 := by
    have : xx * h ≤ 15 * 2 := Nat.mul_le_mul hxx16 hhle2
    omega
  have hmulyy : yy * v < 18446744073709551616 := by
    have : yy * v ≤ 15 * 2 := Nat.mul_le_mul hyy16 hvle2
    omega
  have hpy_lt : py < v * 8 := by
    have h1 : yy * v < (ctx.st.maxV * 8) * v :=
      Nat.mul_lt_mul_of_pos_right inv.hyylt hvpos
    have h2 : yy * v < (8 * v) * ctx.st.maxV := by
      rw [show (ctx.st.maxV * 8) * v = (8 * v) * ctx.st.maxV by ring] at h1
      exact h1
    have h3 := (Nat.div_lt_iff_lt_mul hmaxVpos).2 h2
    simpa [py, Nat.mul_comm] using h3
  have hpydiv : py / 8 ≤ 1 := by
    have : py < 16 := by
      have hv2 := hvle2
      omega
    omega
  have hpx_lt : px < h * 8 := by
    have h1 : xx * h < (ctx.st.maxH * 8) * h :=
      Nat.mul_lt_mul_of_pos_right inv.hxxlt hhpos
    have h2 : xx * h < (8 * h) * ctx.st.maxH := by
      rw [show (ctx.st.maxH * 8) * h = (8 * h) * ctx.st.maxH by ring] at h1
      exact h1
    have h3 := (Nat.div_lt_iff_lt_mul hmaxHpos).2 h2
    simpa [px, Nat.mul_comm] using h3
  have hpxdiv : px / 8 < h := by omega
  have hs52le : s52 < 4 := by
    have hpyh_le : (py / 8) * h ≤ 1 * 2 := Nat.mul_le_mul hpydiv hhle2
    have hpxd : px / 8 ≤ h - 1 := by omega
    have hh2 := hhle2
    simp only [s52]
    omega
  have hs52small : s52 + 1 ≤ 4 := by omega
  have hs54lt : s54 < 8 := Nat.mod_lt _ (by norm_num)
  have hpyh : (py / 8) * h < 18446744073709551616 := by
    have : (py / 8) * h ≤ 2 := by
      have := Nat.mul_le_mul hpydiv hhle2
      omega
    omega
  have hs52lt : s52 < 18446744073709551616 := by omega
  have hkk4lt : kk * 4 < 18446744073709551616 := by omega
  have hbaselt : kk * 4 + s52 < 18446744073709551616 := by omega
  have hmul64lt : (kk * 4 + s52) * 64 < 18446744073709551616 := by
    have : kk * 4 + s52 ≤ 3 * 4 + 3 := by omega
    omega
  have hmul8lt : s54 * 8 < 18446744073709551616 := by
    have := hs54lt; omega
  have haddAlt : (kk * 4 + s52) * 64 + s54 * 8 < 18446744073709551616 := by
    have h1 : kk * 4 + s52 ≤ 15 := by omega
    have h2 : s54 * 8 ≤ 56 := by have := hs54lt; omega
    omega
  have hofflen : off + 1 ≤ dj.dec.length := by
    rw [inv.hdeclen]
    have h1 : kk * 4 + s52 ≤ ctx.st.nscan * 4 - 1 := by omega
    have h2 : (kk * 4 + s52) * 64 + 63 < ctx.st.nscan * 4 * 64 := by
      have := Nat.mul_lt_mul_of_pos_left (show kk * 4 + s52 < ctx.st.nscan * 4 by omega)
        (by omega : 0 < 64)
      nlinarith
    have hs53lt : s53 < 8 := Nat.mod_lt _ (by norm_num)
    simp only [off]
    nlinarith
  have hsampleIdx : off = (kk * 4 + ((py / 8) * h + px / 8)) * 64 +
      (py % 8) * 8 + (px % 8) := by
    rfl
  let v55 : Nat := (jpegSampleVal ctx.st dj kk xx yy).toNat
  have hv55 : v55 = byteAt dj.dec off := by
    dsimp [v55, jpegSampleVal]
    rw [hsampleIdx]
    rfl
  have hLoadComp : load s.mem (.int ⟨8, false⟩) (.ptr ctx.p.infoPtr (3313 + kk)) =
      .ok (.int ⟨8, false⟩ comp) :=
    (infoLoad_of_matches s.mem ctx.p.infoPtr ctx.infoBlk ctx.st inv.g.hinfo ctx.hInfoM).scanComp kk hklt
  have hLoadH : load s.mem (.int ⟨8, false⟩) (.ptr ctx.p.infoPtr (26 + comp)) =
      .ok (.int ⟨8, false⟩ h) :=
    (infoLoad_of_matches s.mem ctx.p.infoPtr ctx.infoBlk ctx.st inv.g.hinfo ctx.hInfoM).sofH comp hcompLt
  have hLoadV : load s.mem (.int ⟨8, false⟩) (.ptr ctx.p.infoPtr (29 + comp)) =
      .ok (.int ⟨8, false⟩ v) :=
    (infoLoad_of_matches s.mem ctx.p.infoPtr ctx.infoBlk ctx.st inv.g.hinfo ctx.hInfoM).sofV comp hcompLt
  have hLoadSample : load s.mem (.int ⟨8, false⟩) (.ptr ctx.p.declkPtr off) =
      .ok (.int ⟨8, false⟩ v55) := by
    rw [hv55]
    exact load_u8_at s.mem ctx.p.declkPtr off dj.dec inv.hdec (by omega)
  have hThen := loop4_body_exact s ctx.p.infoPtr ctx.p.declkPtr kk comp h v ctx.st.maxH ctx.st.maxV
    xx yy px py s52 s53 s54 off v55 ctx.infoBlk dj.dec
    inv.g.hl2 inv.g.hl6 inv.hl21 inv.hl41 inv.hl40 inv.g.hl13 inv.g.hl14
    hkk256 hcomp256 hh256 hv256 hmaxHne hmaxVne rfl rfl rfl rfl rfl rfl
    hmulxx hmulyy hpyh hs52lt hkk4lt hbaselt hmul64lt hmul8lt haddAlt
    inv.g.hinfo (by omega) (by omega) (by omega)
    hLoadComp hLoadH hLoadV inv.hdec (by omega) hLoadSample
  let s1 : State := loop4ThenFinal s kk comp h v px py s52 s53 s54 v55
  have hBody : ExS Gen.prog s loop4Body .normal s1 :=
    mcu_loop_body_exact_normal (jpegSample_cond_ev ctx dj xx yy kk s inv hklt) hThen rfl
  have kk1 : kk + 1 < 256 := by omega
  have hl21s1 : s1.locals 21 = some (.int ⟨8, false⟩ kk) := by
    dsimp [s1, loop4ThenFinal]
    by_cases h0 : kk = 0 <;> by_cases h1 : kk = 1 <;> simp [h0, h1, Locals.upd, inv.hl21]
  have hInc : ExS Gen.prog s1 loop4Step .normal
      { s1 with locals := s1.locals.upd 21 (.int ⟨8, false⟩ (kk + 1)) } := by
    simpa [loop4Step] using jpeg_u8_inc_exs s1 21 kk hkk256 kk1 hl21s1
  let s2 : State := { s1 with locals := s1.locals.upd 21 (.int ⟨8, false⟩ (kk + 1)) }
  have hs0s1 : s1.locals 44 = some (.int ⟨8, false⟩ (if kk = 0 then v55 else inv.s0)) := by
    dsimp [s1, loop4ThenFinal, Locals.upd]
    by_cases h0 : kk = 0
    · simp [h0]
    · by_cases h1 : kk = 1
      · simp [h0, h1, inv.hs0]
      · simp [h0, h1, inv.hs0]
  have hs1s1 : s1.locals 45 = some (.int ⟨8, false⟩ (if kk = 1 then v55 else inv.s1)) := by
    dsimp [s1, loop4ThenFinal, Locals.upd]
    by_cases h0 : kk = 0
    · simp [h0, inv.hs1]
    · by_cases h1 : kk = 1
      · simp [h0, h1]
      · simp [h0, h1, inv.hs1]
  have hs2s1 : s1.locals 46 = some (.int ⟨8, false⟩ (if kk = 2 then v55 else inv.s2)) := by
    dsimp [s1, loop4ThenFinal, Locals.upd]
    by_cases h0 : kk = 0
    · simp [h0, inv.hs2]
    · by_cases h1 : kk = 1
      · simp [h0, h1, inv.hs2]
      · by_cases h2 : kk = 2
        · simp [h0, h1, h2, Locals.upd]
        · have hkkle2 : kk ≤ 2 := by omega
          omega
  let s0' := if kk = 0 then v55 else inv.s0
  let s1' := if kk = 1 then v55 else inv.s1
  let s2' := if kk = 2 then v55 else inv.s2
  have hg2 : JpegGlobal ctx s2 := by
    apply JpegGlobal.congr ctx s1 s2 _ rfl rfl rfl
    · intro j hj19 hj4
      dsimp [s2]
      rw [Locals.upd_ne _ _ (by omega : j ≠ 21)]
    · -- global of s1
      refine JpegGlobal.congr ctx s s1 inv.g rfl rfl rfl ?_
      intro j hj19 hj4
      exact loop4ThenFinal_locals_lt44 s kk comp h v px py s52 s53 s54 v55 j (by omega)
  have hl21s2 : s2.locals 21 = some (.int ⟨8, false⟩ (kk + 1)) := by simp [s2]
  have hl41s2 : s2.locals 41 = some (.int ⟨64, false⟩ xx) := by
    have h41s1 : s1.locals 41 = some (.int ⟨64, false⟩ xx) := by
      have h := loop4ThenFinal_locals_lt44 s kk comp h v px py s52 s53 s54 v55 41 (by omega)
      exact h.trans inv.hl41
    have : s2.locals 41 = s1.locals 41 := by
      dsimp [s2]; rw [Locals.upd_ne _ _ (by omega : (41:Nat) ≠ 21)]
    rw [this, h41s1]
  have hl40s2 : s2.locals 40 = some (.int ⟨64, false⟩ yy) := by
    have h40s1 : s1.locals 40 = some (.int ⟨64, false⟩ yy) := by
      have h := loop4ThenFinal_locals_lt44 s kk comp h v px py s52 s53 s54 v55 40 (by omega)
      exact h.trans inv.hl40
    have : s2.locals 40 = s1.locals 40 := by
      dsimp [s2]; rw [Locals.upd_ne _ _ (by omega : (40:Nat) ≠ 21)]
    rw [this, h40s1]
  have hs0s2 : s2.locals 44 = some (.int ⟨8, false⟩ s0') := by
    have : s2.locals 44 = s1.locals 44 := by
      dsimp [s2]; rw [Locals.upd_ne _ _ (by omega : (44:Nat) ≠ 21)]
    rw [this]
    simpa [s0'] using hs0s1
  have hs1s2 : s2.locals 45 = some (.int ⟨8, false⟩ s1') := by
    have : s2.locals 45 = s1.locals 45 := by
      dsimp [s2]; rw [Locals.upd_ne _ _ (by omega : (45:Nat) ≠ 21)]
    rw [this]
    simpa [s1'] using hs1s1
  have hs2s2 : s2.locals 46 = some (.int ⟨8, false⟩ s2') := by
    have : s2.locals 46 = s1.locals 46 := by
      dsimp [s2]; rw [Locals.upd_ne _ _ (by omega : (46:Nat) ≠ 21)]
    rw [this]
    simpa [s2'] using hs2s1
  have hspec0 : 0 < kk + 1 → s0' = (jpegSampleVal ctx.st dj 0 xx yy).toNat := by
    intro _
    dsimp [s0']
    by_cases h0 : kk = 0
    · simp [h0, v55]
    · have hkv := inv.hs0v (by omega)
      simp [h0, hkv]
  have hspec1 : 1 < kk + 1 → s1' = (jpegSampleVal ctx.st dj 1 xx yy).toNat := by
    intro hk1
    dsimp [s1']
    by_cases h1 : kk = 1
    · simp [h1, v55]
    · have hkv := inv.hs1v (by omega)
      simp [h1, hkv]
  have hspec2 : 2 < kk + 1 → s2' = (jpegSampleVal ctx.st dj 2 xx yy).toNat := by
    intro hk2
    have h2 : kk = 2 := by omega
    simp [s2', h2, v55]
  refine ⟨s1, s2, hBody, hInc, ?_⟩
  refine ⟨{
    g := hg2
    hdec := by
      change s1.mem ctx.p.declkPtr = some dj.dec
      simpa [s1, loop4ThenFinal] using inv.hdec
    hdeclen := inv.hdeclen
    hl21 := hl21s2
    hl41 := hl41s2
    hl40 := hl40s2
    bx := inv.bx
    row := inv.row
    px := inv.px
    py := inv.py
    outBlk := inv.outBlk
    hl19 := by
      dsimp [s2]
      rw [Locals.upd_ne _ _ (by omega : (19:Nat) ≠ 21)]
      exact (loop4ThenFinal_locals_lt44 s kk comp h v px py s52 s53 s54 v55 19 (by omega)).trans inv.hl19
    hl20 := by
      dsimp [s2]
      rw [Locals.upd_ne _ _ (by omega : (20:Nat) ≠ 21)]
      exact (loop4ThenFinal_locals_lt44 s kk comp h v px py s52 s53 s54 v55 20 (by omega)).trans inv.hl20
    hl43 := by
      dsimp [s2]
      rw [Locals.upd_ne _ _ (by omega : (43:Nat) ≠ 21)]
      exact (loop4ThenFinal_locals_lt44 s kk comp h v px py s52 s53 s54 v55 43 (by omega)).trans inv.hl43
    hl42 := by
      dsimp [s2]
      rw [Locals.upd_ne _ _ (by omega : (42:Nat) ≠ 21)]
      exact (loop4ThenFinal_locals_lt44 s kk comp h v px py s52 s53 s54 v55 42 (by omega)).trans inv.hl42
    hout := by
      simpa [s2, s1, loop4ThenFinal] using inv.hout
    hxxlt := inv.hxxlt
    hyylt := inv.hyylt
    hkkle := by omega
    s0 := s0'
    s1 := s1'
    s2 := s2'
    hs0 := hs0s2
    hs1 := hs1s2
    hs2 := hs2s2
    hs0v := hspec0
    hs1v := hspec1
    hs2v := hspec2
  }, rfl, rfl, rfl, rfl, rfl⟩

/-- The loop-4 condition as an `EvE` for any counter `kk ≤ nscan` (the
    boolean value is `decide (kk < nscan)`). -/
theorem jpegSample_cond_ev_le (ctx : JpegCtx) (dj : DJ) (xx yy kk : Nat) (s : State)
    (inv : JpegSampleInv ctx dj xx yy kk s) :
    EvE Gen.prog s (loopCondOf loop4Body) (boolVal (decide (kk < ctx.st.nscan))) := by
  have hinfo := inv.g.hinfo
  have hlen : ctx.infoBlk.length = 3328 := ctx.hInfoM.hlen
  have hptr : ptrAddN s.mem (.ptr ctx.p.infoPtr 0) 3312 = .ok (.ptr ctx.p.infoPtr 3312) :=
    ptrAddN_ok hinfo (by omega)
  have hLoad : load s.mem (.int ⟨8, false⟩) (.ptr ctx.p.infoPtr 3312) =
      .ok (.int ⟨8, false⟩ ctx.st.nscan) :=
    (infoLoad_of_matches s.mem ctx.p.infoPtr ctx.infoBlk ctx.st hinfo ctx.hInfoM).nscan
  have hLoadEv : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))
      (.int ⟨8, false⟩ ctx.st.nscan) :=
    EvE.load (EvE.field (EvE.var inv.g.hl2) hptr) hLoad
  have hkk256 : kk < 256 := by
    have := inv.hkkle; have := ctx.hLayout.nscan_le3; omega
  have hn256 : ctx.st.nscan < 256 := by
    have := ctx.hLayout.nscan_le3; omega
  dsimp [loopCondOf, loop4Body]
  refine EvE.bin (EvE.cast (EvE.var inv.hl21) (mcu_cast_u8_i32 kk hkk256))
    (EvE.cast hLoadEv (mcu_cast_u8_i32 ctx.st.nscan hn256)) ?_
  rw [bin_i32_lt, toInt_i32_small (by omega : kk < 2147483648),
    toInt_i32_small (by omega : ctx.st.nscan < 2147483648)]
  have hlt : ((kk : Int) < (ctx.st.nscan : Int)) ↔ kk < ctx.st.nscan := by omega
  simp [hlt]

/-- Exact loop-4 run from a concrete `JpegSampleInv`. -/
theorem jpegSample_loop_exact (ctx : JpegCtx) (dj : DJ) (xx yy : Nat) (s : State)
    (h : JpegSampleInv ctx dj xx yy 0 s)
    (bx row px py : Nat) (outBlk : List UInt8)
    (hbx : h.bx = bx) (hrow : h.row = row) (hpx : h.px = px)
    (hpy : h.py = py) (hout0 : h.outBlk = outBlk) :
    ∃ s4 : State,
      ExS Gen.prog s Gen.ni_jpeg_decode_into_loop4 .normal s4 ∧
      ∃ hi : JpegSampleInv ctx dj xx yy ctx.st.nscan s4,
        hi.bx = bx ∧ hi.row = row ∧ hi.px = px ∧
        hi.py = py ∧ hi.outBlk = outBlk := by
  let Inv : Nat → State → Prop := fun kk s' =>
    ∃ hi : JpegSampleInv ctx dj xx yy kk s',
      hi.bx = bx ∧ hi.row = row ∧ hi.px = px ∧
      hi.py = py ∧ hi.outBlk = outBlk
  have hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) := by
    intro kk s' h'; rcases h' with ⟨h'', _⟩; exact h''.hl21
  have hcond : ∀ (s' : State) (kk : Nat), kk ≤ ctx.st.nscan → Inv kk s' →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop4Body)
        (boolVal (decide (kk < ctx.st.nscan))) := by
    intro s' kk _ h' _; rcases h' with ⟨h'', _⟩
    exact jpegSample_cond_ev_le ctx dj xx yy kk s' h''
  have hstep : ∀ (s' : State) (kk : Nat), kk < ctx.st.nscan → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' loop4Body .normal s1 ∧
        ExS Gen.prog s1 loop4Step .normal s2 ∧ Inv (kk + 1) s2 := by
    intro s' kk hklt h'
    rcases h' with ⟨hi, hbxI, hrowI, hpxI, hpyI, houtI⟩
    obtain ⟨s1, s2, hB, hI, hN, hNbx, hNrow, hNpx, hNpy, hNout⟩ :=
      jpegSample_step ctx dj xx yy kk s' hi hklt
    exact ⟨s1, s2, hB, hI, hN, hNbx.trans hbxI, hNrow.trans hrowI,
      hNpx.trans hpxI, hNpy.trans hpyI, hNout.trans houtI⟩
  have h0 : Inv 0 s := ⟨h, hbx, hrow, hpx, hpy, hout0⟩
  obtain ⟨s4, hEx, hInv⟩ :=
    mcu_exs_loop_u8_exact Gen.ni_jpeg_decode_into_loop4 loop4Body loop4Step
      loop4_body_eq loop4Body_shape Inv 21 hLoc s 0 ctx.st.nscan h0 (by omega) hcond hstep
  rcases hInv with ⟨hi, hbx', hrow', hpx', hpy', hout'⟩
  exact ⟨s4, hEx, hi, hbx', hrow', hpx', hpy', hout'⟩

/-! ## Concrete fixed-output spec and grey loop-5 body -/

/-- Write one output pixel with the sample values of one MCU pixel. -/
def jpegPixelSet (st : JpegSt) (dj : DJ) (mcuCol yy py xx : Nat)
    (out : List UInt8) : List UInt8 :=
  let px := mcuCol * (st.maxH * 8) + xx
  let stride := st.width * st.channels
  let s0 := jpegSampleVal st dj 0 xx yy
  if st.channels = 1 then out.set (py * stride + px) s0
  else
    let s1 := jpegSampleVal st dj 1 xx yy
    let s2 := jpegSampleVal st dj 2 xx yy
    let yv : Int := (s0.toNat : Int)
    let cb : Int := (s1.toNat : Int) - 128
    let cr : Int := (s2.toNat : Int) - 128
    let rr : Int := yv + jpegAshr (91881 * cr) 16
    let gg : Int := yv - jpegAshr (22554 * cb + 46802 * cr) 16
    let bb : Int := yv + jpegAshr (116130 * cb) 16
    let out := out.set (py * stride + px * 3) (jpegClamp rr)
    let out := out.set (py * stride + px * 3 + 1) (jpegClamp gg)
    out.set (py * stride + px * 3 + 2) (jpegClamp bb)

def jpegXSFixed (st : JpegSt) (dj : DJ) (mcuCol yy py : Nat) :
    Nat → Nat → List UInt8 → List UInt8
  | 0, _, out => out
  | m + 1, xx, out =>
      let px := mcuCol * (st.maxH * 8) + xx
      if px ≥ st.width then out
      else
        jpegXSFixed st dj mcuCol yy py m (xx + 1) (jpegPixelSet st dj mcuCol yy py xx out)

def jpegYSFixed (st : JpegSt) (dj : DJ) (mcuRow mcuCol : Nat) :
    Nat → Nat → List UInt8 → List UInt8
  | 0, _, out => out
  | m + 1, yy, out =>
      let py := mcuRow * (st.maxV * 8) + yy
      if py ≥ st.height then out
      else
        jpegYSFixed st dj mcuRow mcuCol m (yy + 1)
          (jpegXSFixed st dj mcuCol yy py (st.maxH * 8) 0 out)

def jpegMcuOutFixed (st : JpegSt) (dj : DJ) (out : List UInt8)
    (mcuRow mcuCol : Nat) : List UInt8 :=
  jpegYSFixed st dj mcuRow mcuCol (st.maxV * 8) 0 out

/-- Concrete loop-5 grey-pixel body (`channels = 1`). -/
theorem ni_jpeg_decode_loop5_body_grey_exs
    (s s4 : State) (xx mcuW bx px width py stride channels outPtr : Nat)
    (s0 : Nat) (outBlk : List UInt8)
    (hl41 : s.locals 41 = some (.int u64 xx))
    (hl15 : s.locals 15 = some (.int u64 mcuW))
    (hl19 : s.locals 19 = some (.int u64 bx))
    (hl9 : s.locals 9 = some (.int u32 width))
    (hpx : px = bx * mcuW + xx)
    (hxxlt : xx < mcuW) (hpxwidth : px < width)
    (hmulbx : bx * mcuW < 2 ^ 64)
    (hwidth32 : width < 4294967296)
    (hch8 : channels < 256) (hchEq : channels = 1)
    (hmulpy : py * stride < 2 ^ 64)
    (hadd : py * stride + px < 2 ^ 64)
    (houtlen : py * stride + px < outBlk.length)
    (hl44 : s4.locals 44 = some (.int u8 s0))
    (hs08 : s0 < 256)
    (hl43_4 : s4.locals 43 = some (.int u64 px))
    (hl42_4 : s4.locals 42 = some (.int u64 py))
    (hl12_4 : s4.locals 12 = some (.int u64 stride))
    (hl3_4 : s4.locals 3 = some (.ptr outPtr 0))
    (hl11_4 : s4.locals 11 = some (.int u8 channels))
    (hm4 : s4.mem outPtr = some outBlk)
    (h4ro : s4.ro = false)
    (hloop4 : ExS Gen.prog (loop5PreLoop4 s px) Gen.ni_jpeg_decode_into_loop4 .normal s4) :
    ExS Gen.prog s loop5Body .normal
      (loop5GreyFinal s4 outPtr (py * stride + px) outBlk s0.toUInt8) := by
  have hc0 : evalCast u8 (.int u32 0) = .ok (.int u8 0) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
  have hcond1 : EvE Gen.prog s (loopCondOf loop5Body) (boolVal true) := by
    dsimp [loop5Body, loopCondOf]
    refine EvE.bin (EvE.var hl41) (EvE.var hl15) ?_
    simpa [hxxlt] using (bin_u64_lt xx mcuW)
  have hpxrev : bx * mcuW + xx = px := by omega
  have hset43 : ExS Gen.prog s
      (.set 43 (.bin .add (some u64) (.bin .mul (some u64) (.var 19) (.var 15)) (.var 41)))
      .normal ({ s with locals := s.locals.upd 43 (.int u64 px) }) := by
    apply ExS.set
    refine EvE.bin (EvE.bin (EvE.var hl19) (EvE.var hl15)
      (bin_u64_mul bx mcuW hmulbx)) (EvE.var hl41) ?_
    simpa [hpxrev] using (bin_u64_add (bx * mcuW) xx (by omega : bx * mcuW + xx < 2 ^ 64))
  have hset44 : ExS Gen.prog ({ s with locals := s.locals.upd 43 (.int u64 px) })
      (.set 44 (.cast u8 (.const (.int u32 0)))) .normal
      ({ s with locals := ((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)) }) := by
    apply ExS.set
    exact EvE.cast (loop5_ev_const_u32_zero _) hc0
  have hset45 : ExS Gen.prog
      ({ s with locals := ((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)) })
      (.set 45 (.cast u8 (.const (.int u32 0)))) .normal
      ({ s with locals := (((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)).upd 45 (.int u8 0)) }) := by
    apply ExS.set
    exact EvE.cast (loop5_ev_const_u32_zero _) hc0
  have hset46 : ExS Gen.prog
      ({ s with locals := (((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)).upd 45 (.int u8 0)) })
      (.set 46 (.cast u8 (.const (.int u32 0)))) .normal
      ({ s with locals := loop5InitLocals s px }) := by
    apply ExS.set
    exact EvE.cast (loop5_ev_const_u32_zero _) hc0
  have hcond2 : EvE Gen.prog ({ s with locals := loop5InitLocals s px })
      (.bin .ge (some u64) (.var 43) (.cast u64 (.var 9))) (boolVal false) := by
    refine EvE.bin (EvE.var (by rfl : ({ s with locals := loop5InitLocals s px }).locals 43 = some (.int u64 px)))
      (EvE.cast (EvE.var hl9) (u32_u64_cast width hwidth32)) ?_
    simpa [hpxwidth] using (bin_u64_ge_false px width hpxwidth)
  have hset21 : ExS Gen.prog ({ s with locals := loop5InitLocals s px })
      (.set 21 (.cast u8 (.const (.int u32 0)))) .normal (loop5PreLoop4 s px) := by
    apply ExS.set
    exact EvE.cast (loop5_ev_const_u32_zero _) hc0
  have hcondCh : EvE Gen.prog s4
      (.bin .eq (some u32) (.cast u32 (.var 11)) (.const (.int u32 1))) (boolVal true) := by
    refine EvE.bin (EvE.cast (EvE.var hl11_4) (loop5_cast_u8_u32 (by omega : channels < 4294967296)))
      (loop5_ev_const_u32_one s4) ?_
    rw [bin_u32_eq]
    simp [hchEq]
  let addr : Nat := py * stride + px
  have hbins : EvE Gen.prog s4
      (.bin .add (some u64) (.bin .mul (some u64) (.var 42) (.var 12)) (.var 43))
      (.int u64 addr) := by
    dsimp [addr]
    exact EvE.bin
      (EvE.bin (EvE.var hl42_4) (EvE.var hl12_4) (bin_u64_mul py stride hmulpy))
      (EvE.var hl43_4) (bin_u64_add (py * stride) px hadd)
  have hidx := ev_jpeg_index_out (s := s4) hl3_4 hbins outBlk hm4 (by dsimp [addr]; omega)
  have hstore : ExS Gen.prog s4
      (.store (.int u8) (.index (.var 3) (.bin .add (some u64)
        (.bin .mul (some u64) (.var 42) (.var 12)) (.var 43)) 1) (.var 44)) .normal
      (loop5GreyFinal s4 outPtr addr outBlk s0.toUInt8) := by
    apply ExS.store hidx (EvE.var hl44) h4ro
    have hpatch := jpeg_store_u8_at s4.mem outPtr addr s0 outBlk hs08 hm4 houtlen
    change store s4.mem (.int u8) (.ptr outPtr addr) (.int u8 s0) =
      .ok ((loop5GreyFinal s4 outPtr addr outBlk s0.toUInt8).mem)
    rw [hpatch]
    simp [loop5GreyFinal]
    have hseteq := patch_one_eq_set outBlk addr s0.toUInt8 (by omega)
    simp only [List.append_assoc, List.singleton_append] at hseteq
    simpa [loop5GreyFinal, jbrPatch] using
      congrArg (fun l => s4.mem.upd outPtr l) hseteq
  dsimp [loop5Body]
  apply ExS.ite hcond1 (truthy_boolVal true)
  apply ExS.seq hset43
  apply ExS.seq hset44
  apply ExS.seq hset45
  apply ExS.seq hset46
  apply ExS.seq (ExS.ite hcond2 (truthy_boolVal false) ExS.skip)
  apply ExS.seq (ExS.seq hset21 hloop4)
  apply ExS.ite hcondCh (truthy_boolVal true)
  exact hstore

/-! ## Loop 5 (pixel column) invariant and loop -/

/-- Concrete invariant at pixel `(bx, row, yy, xx)`, with the current decoded
block buffer `dj.dec` and output buffer `out0`. -/
structure JpegPixelInv (ctx : JpegCtx) (dj : DJ) (bx row yy xx : Nat)
    (out0 : List UInt8) (s : State) : Type where
  g : JpegGlobal ctx s
  hdec : s.mem ctx.p.declkPtr = some dj.dec
  hdeclen : dj.dec.length = ctx.st.nscan * 4 * 64
  hl19 : s.locals 19 = some (.int ⟨64, false⟩ bx)
  hl20 : s.locals 20 = some (.int ⟨64, false⟩ row)
  hl40 : s.locals 40 = some (.int ⟨64, false⟩ yy)
  hl41 : s.locals 41 = some (.int ⟨64, false⟩ xx)
  hl42 : s.locals 42 = some (.int ⟨64, false⟩ (row * (ctx.st.maxV * 8) + yy))
  hout : s.mem ctx.p.outPtr = some out0
  houtlen : out0.length = ctx.st.width * ctx.st.channels * ctx.st.height
  hxxle : xx ≤ ctx.st.maxH * 8
  hyylt : yy < ctx.st.maxV * 8
  hbxlt : bx < (ctx.st.width + ctx.st.maxH * 8 - 1) / (ctx.st.maxH * 8)
  hrowlt : row < (ctx.st.height + ctx.st.maxV * 8 - 1) / (ctx.st.maxV * 8)
  hpylt : row * (ctx.st.maxV * 8) + yy < ctx.st.height

/-- Postcondition of the loop-5 column loop.  The output buffer equals the
    corrected spec prefix for the remaining columns. -/
structure JpegPixelDone (ctx : JpegCtx) (dj : DJ) (bx row yy xx : Nat)
    (out0 : List UInt8) (s : State) : Prop where
  g : JpegGlobal ctx s
  hdec : s.mem ctx.p.declkPtr = some dj.dec
  hdeclen : dj.dec.length = ctx.st.nscan * 4 * 64
  hl19 : s.locals 19 = some (.int ⟨64, false⟩ bx)
  hl20 : s.locals 20 = some (.int ⟨64, false⟩ row)
  hl40 : s.locals 40 = some (.int ⟨64, false⟩ yy)
  hl42 : s.locals 42 = some (.int ⟨64, false⟩ (row * (ctx.st.maxV * 8) + yy))
  hout : s.mem ctx.p.outPtr = some
    (jpegXSFixed ctx.st dj bx yy (row * (ctx.st.maxV * 8) + yy)
      (ctx.st.maxH * 8 - xx) xx out0)

theorem JpegGlobal.loop5Pre (ctx : JpegCtx) (s : State) (g : JpegGlobal ctx s)
    (px : Nat) : JpegGlobal ctx (loop5PreLoop4 s px) := by
  refine JpegGlobal.congr ctx s (loop5PreLoop4 s px) g rfl rfl rfl ?_
  intro j hj19 hj4
  have h21 : j ≠ 21 := by omega
  have h43 : j ≠ 43 := by omega
  have h44 : j ≠ 44 := by omega
  have h45 : j ≠ 45 := by omega
  have h46 : j ≠ 46 := by omega
  simp [loop5PreLoop4, loop5InitLocals, Locals.upd, h21, h43, h44, h45, h46]

/-- Lift a pixel invariant to the loop-4 pre-state. -/
def jpegPixel_samplePre (ctx : JpegCtx) (dj : DJ) (bx row yy xx : Nat)
    (out0 : List UInt8) (s : State)
    (inv : JpegPixelInv ctx dj bx row yy xx out0 s)
    (hxxlt : xx < ctx.st.maxH * 8) :
    JpegSampleInv ctx dj xx yy 0 (loop5PreLoop4 s (bx * (ctx.st.maxH * 8) + xx)) := by
  let px := bx * (ctx.st.maxH * 8) + xx
  have hpre := loop5PreLoop4 s px
  have hg := JpegGlobal.loop5Pre ctx s inv.g px
  have hl21 : (loop5PreLoop4 s px).locals 21 = some (.int ⟨8, false⟩ 0) := by
    simp [loop5PreLoop4, loop5InitLocals, Locals.upd, loop5PreLoop4]
  have hl44 : (loop5PreLoop4 s px).locals 44 = some (.int ⟨8, false⟩ 0) := by
    simp [loop5PreLoop4, loop5InitLocals, Locals.upd]
  have hl45 : (loop5PreLoop4 s px).locals 45 = some (.int ⟨8, false⟩ 0) := by
    simp [loop5PreLoop4, loop5InitLocals, Locals.upd]
  have hl46 : (loop5PreLoop4 s px).locals 46 = some (.int ⟨8, false⟩ 0) := by
    simp [loop5PreLoop4, loop5InitLocals, Locals.upd]
  have hl41 : (loop5PreLoop4 s px).locals 41 = some (.int ⟨64, false⟩ xx) := by
    have h := inv.hl41
    simp [loop5PreLoop4, loop5InitLocals, Locals.upd] at h ⊢
    exact h
  have hl40 : (loop5PreLoop4 s px).locals 40 = some (.int ⟨64, false⟩ yy) := by
    have h := inv.hl40
    simp [loop5PreLoop4, loop5InitLocals, Locals.upd] at h ⊢
    exact h
  have hl19 : (loop5PreLoop4 s px).locals 19 = some (.int ⟨64, false⟩ bx) := by
    have h := inv.hl19
    simp [loop5PreLoop4, loop5InitLocals, Locals.upd] at h ⊢
    exact h
  have hl20 : (loop5PreLoop4 s px).locals 20 = some (.int ⟨64, false⟩ row) := by
    have h := inv.hl20
    simp [loop5PreLoop4, loop5InitLocals, Locals.upd] at h ⊢
    exact h
  have hl43 : (loop5PreLoop4 s px).locals 43 = some (.int ⟨64, false⟩ px) := by
    simp [loop5PreLoop4, loop5InitLocals, Locals.upd, px]
  have hl42 : (loop5PreLoop4 s px).locals 42 = some (.int ⟨64, false⟩
      (row * (ctx.st.maxV * 8) + yy)) := by
    have h := inv.hl42
    simp [loop5PreLoop4, loop5InitLocals, Locals.upd] at h ⊢
    exact h
  exact {
    g := hg
    hdec := by simpa [loop5PreLoop4] using inv.hdec
    hdeclen := inv.hdeclen
    hl21 := hl21
    hl41 := hl41
    hl40 := hl40
    bx := bx
    row := row
    px := px
    py := row * (ctx.st.maxV * 8) + yy
    outBlk := out0
    hl19 := hl19
    hl20 := hl20
    hl43 := hl43
    hl42 := hl42
    hout := by simpa [loop5PreLoop4] using inv.hout
    hxxlt := hxxlt
    hyylt := inv.hyylt
    hkkle := by omega
    s0 := 0
    s1 := 0
    s2 := 0
    hs0 := hl44
    hs1 := hl45
    hs2 := hl46
    hs0v := by omega
    hs1v := by omega
    hs2v := by omega
  }


theorem jpegPixelSet_length (st : JpegSt) (dj : DJ) (mcuCol yy py xx : Nat)
    (out : List UInt8) :
    (jpegPixelSet st dj mcuCol yy py xx out).length = out.length := by
  unfold jpegPixelSet
  dsimp only
  split_ifs
  · simp [List.length_set]
  · simp [jpegPixelSetBytes, List.length_set]

theorem jpegPixelSet_eq_color (st : JpegSt) (dj : DJ) (mcuCol yy py xx : Nat)
    (out : List UInt8) (hch : st.channels = 3) :
    jpegPixelSet st dj mcuCol yy py xx out =
      jpegPixelSetBytes out
        (py * (st.width * st.channels) + (mcuCol * (st.maxH * 8) + xx) * 3)
        (jpegClamp (((jpegSampleVal st dj 0 xx yy).toNat : Int) +
          jpegAshr (91881 * (((jpegSampleVal st dj 2 xx yy).toNat : Int) - 128)) 16))
        (jpegClamp (((jpegSampleVal st dj 0 xx yy).toNat : Int) -
          jpegAshr (22554 * (((jpegSampleVal st dj 1 xx yy).toNat : Int) - 128) +
            46802 * (((jpegSampleVal st dj 2 xx yy).toNat : Int) - 128)) 16))
        (jpegClamp (((jpegSampleVal st dj 0 xx yy).toNat : Int) +
          jpegAshr (116130 * (((jpegSampleVal st dj 1 xx yy).toNat : Int) - 128)) 16)) := by
  simp [jpegPixelSet, jpegPixelSetBytes, hch]

theorem jpegPixelSet_eq_grey (st : JpegSt) (dj : DJ) (mcuCol yy py xx : Nat)
    (out : List UInt8) (hch : st.channels = 1) :
    jpegPixelSet st dj mcuCol yy py xx out =
      out.set (py * (st.width * st.channels) + (mcuCol * (st.maxH * 8) + xx))
        (jpegSampleVal st dj 0 xx yy) := by
  simp [jpegPixelSet, hch]

theorem uint8_toNat_toUInt8 (v : UInt8) : v.toNat.toUInt8 = v := by
  apply UInt8.toBitVec_inj.1
  simp [Nat.toUInt8, UInt8.toBitVec_ofNat, UInt8.toBitVec]


/-- Package one normal loop-5 body run into the next pixel invariant. -/
theorem jpegPixel_next_pack (ctx : JpegCtx) (dj : DJ) (bx row yy xx : Nat)
    (out0 out1 : List UInt8) (s sBody : State)
    (inv : JpegPixelInv ctx dj bx row yy xx out0 s)
    (hBody : ExS Gen.prog s loop5Body .normal sBody)
    (hg : JpegGlobal ctx sBody)
    (hdec : sBody.mem ctx.p.declkPtr = some dj.dec)
    (hl19 : sBody.locals 19 = some (.int ⟨64, false⟩ bx))
    (hl20 : sBody.locals 20 = some (.int ⟨64, false⟩ row))
    (hl40 : sBody.locals 40 = some (.int ⟨64, false⟩ yy))
    (hl42 : sBody.locals 42 = some (.int ⟨64, false⟩ (row * (ctx.st.maxV * 8) + yy)))
    (hl41 : sBody.locals 41 = some (.int ⟨64, false⟩ xx))
    (hmem : sBody.mem ctx.p.outPtr = some out1)
    (hlen1 : out1.length = out0.length)
    (hxxle : xx + 1 ≤ ctx.st.maxH * 8) :
    ∃ sNext : State,
      ExS Gen.prog s loop5Body .normal sBody ∧
      ExS Gen.prog sBody loop5Step .normal sNext ∧
      Nonempty (JpegPixelInv ctx dj bx row yy (xx + 1) out1 sNext) := by
  let sNext : State := { sBody with locals := sBody.locals.upd 41 (.int ⟨64, false⟩ (xx + 1)) }
  have hInc : ExS Gen.prog sBody loop5Step .normal sNext := by
    apply loop5_inc_exs sBody xx hl41
    have h1 := inv.hxxle
    have h2 := ctx.hLayout.maxH_le2
    omega
  have hgNext : JpegGlobal ctx sNext := by
    have h := JpegGlobal.upd_locals ctx sBody hg 41 (.int ⟨64, false⟩ (xx + 1))
      (Or.inr (by omega))
    simpa [sNext] using h
  refine ⟨sNext, hBody, hInc, ?_⟩
  exact Nonempty.intro {
    g := hgNext
    hdec := by simpa [sNext, Locals.upd] using hdec
    hdeclen := inv.hdeclen
    hl19 := by simpa [sNext, Locals.upd] using hl19
    hl20 := by simpa [sNext, Locals.upd] using hl20
    hl40 := by simpa [sNext, Locals.upd] using hl40
    hl41 := by simp [sNext]
    hl42 := by simpa [sNext, Locals.upd] using hl42
    hout := by simpa [sNext, Locals.upd] using hmem
    houtlen := by rw [hlen1]; exact inv.houtlen
    hxxle := hxxle
    hyylt := inv.hyylt
    hbxlt := inv.hbxlt
    hrowlt := inv.hrowlt
    hpylt := inv.hpylt
  }


theorem jpegLoop5_cond (s : State) (xx mcuW : Nat)
    (hl41 : s.locals 41 = some (.int u64 xx))
    (hl15 : s.locals 15 = some (.int u64 mcuW)) :
    EvE Gen.prog s (loopCondOf loop5Body) (boolVal (decide (xx < mcuW))) := by
  dsimp [loopCondOf, loop5Body]
  exact EvE.bin (EvE.var hl41) (EvE.var hl15) (bin_u64_lt xx mcuW)

theorem jpegPixel_loop_exact_grey (ctx : JpegCtx) (dj : DJ) (bx row yy xx : Nat)
    (out0 : List UInt8) (s : State) (hch1 : ctx.st.channels = 1)
    (inv : JpegPixelInv ctx dj bx row yy xx out0 s) :
    ∃ sF : State,
      ExS Gen.prog s Gen.ni_jpeg_decode_into_loop5 .normal sF ∧
      JpegPixelDone ctx dj bx row yy xx out0 sF := by
  let Motive : Nat → Prop := fun d =>
    ∀ (out0 : List UInt8) (xx : Nat) (s : State), xx + d = ctx.st.maxH * 8 →
      JpegPixelInv ctx dj bx row yy xx out0 s →
      ∃ sF : State,
        ExS Gen.prog s Gen.ni_jpeg_decode_into_loop5 .normal sF ∧
        JpegPixelDone ctx dj bx row yy xx out0 sF
  have hmain : ∀ d, Motive d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro out0 xx s hxd inv
      have hmaxHpos : 0 < ctx.st.maxH := ctx.hLayout.maxH_pos
      have hmcuWpos : 0 < ctx.st.maxH * 8 := by omega
      have hmaxHle2 : ctx.st.maxH ≤ 2 := ctx.hLayout.maxH_le2
      have hmcuWle16 : ctx.st.maxH * 8 ≤ 16 := by omega
      have hwidth32 : ctx.st.width < 4294967296 := ctx.hInfoM.width32
      have hch8 : ctx.st.channels < 256 := ctx.hInfoM.channels8
      have hstrpos : 0 < ctx.st.width * ctx.st.channels := ctx.hLayout.stride_pos
      have hchpos : 0 < ctx.st.channels := by
        have := ctx.hLayout.channels_eq
        have := ctx.hLayout.nscan_1or3
        omega
      have hwpos : 0 < ctx.st.width := by
        by_contra hw
        have : ctx.st.width = 0 := by omega
        rw [this] at hstrpos
        simp at hstrpos
      by_cases hd0 : d = 0
      · subst d
        have hxxeq : xx = ctx.st.maxH * 8 := by omega
        have hcond : EvE Gen.prog s (loopCondOf loop5Body) (boolVal false) := by
          have hc := jpegLoop5_cond s xx (ctx.st.maxH * 8) inv.hl41 inv.g.hl15
          rw [show decide (xx < ctx.st.maxH * 8) = false by simp [hxxeq]] at hc
          exact hc
        have hbody : ExS Gen.prog s loop5Body .brk s := by
          rw [loop5Body_shape]
          exact ExS.ite hcond (truthy_boolVal false) ExS.brk
        have hloop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop5 .normal s := by
          rw [loop5_body_eq]
          exact ExS.loop_brk hbody
        refine ⟨s, hloop, ?_⟩
        refine {
          g := inv.g
          hdec := inv.hdec
          hdeclen := inv.hdeclen
          hl19 := inv.hl19
          hl20 := inv.hl20
          hl40 := inv.hl40
          hl42 := inv.hl42
          hout := by
            have h0 : ctx.st.maxH * 8 - xx = 0 := by omega
            have hfx : jpegXSFixed ctx.st dj bx yy (row * (ctx.st.maxV * 8) + yy)
                (ctx.st.maxH * 8 - xx) xx out0 = out0 := by
              simp [jpegXSFixed, h0]
            simpa [hfx] using inv.hout
        }
      · have hxdpos : xx < ctx.st.maxH * 8 := by omega
        let mcuW := ctx.st.maxH * 8
        let mcuH := ctx.st.maxV * 8
        let stride := ctx.st.width * ctx.st.channels
        let px := bx * mcuW + xx
        let py := row * mcuH + yy
        have hmcuW_l : mcuW = ctx.st.maxH * 8 := rfl
        have hmcuH_l : mcuH = ctx.st.maxV * 8 := rfl
        have hstride_l : stride = ctx.st.width * ctx.st.channels := rfl
        have hpx_l : px = bx * mcuW + xx := rfl
        have hpy_l : py = row * mcuH + yy := rfl
        have hcond1 : EvE Gen.prog s (loopCondOf loop5Body) (boolVal true) := by
          have hc := jpegLoop5_cond s xx (ctx.st.maxH * 8) inv.hl41 inv.g.hl15
          simpa [hxdpos] using hc
        have hmcuXle : (ctx.st.width + mcuW - 1) / mcuW ≤ ctx.st.width := by
          refine (Nat.div_le_iff_le_mul_add_pred hmcuWpos).2 ?_
          have hle : ctx.st.width ≤ mcuW * ctx.st.width := by
            calc ctx.st.width = 1 * ctx.st.width := by ring
              _ ≤ mcuW * ctx.st.width := Nat.mul_le_mul_right _ (by omega)
          rw [hmcuW_l] at hle ⊢
          omega
        have hbxw : bx < ctx.st.width := lt_of_lt_of_le (by simpa [mcuW] using inv.hbxlt) hmcuXle
        have hmulbx36 : bx * mcuW < 2 ^ 36 := by
          have h1 : bx * mcuW ≤ (ctx.st.width - 1) * 16 :=
            Nat.mul_le_mul (by omega) (by simpa [mcuW] using hmcuWle16)
          have h2 : (ctx.st.width - 1) * 16 < 2 ^ 36 := by
            have : ctx.st.width - 1 < 4294967296 := by omega
            nlinarith
          omega
        have hmulbx : bx * mcuW < 2 ^ 64 := by omega
        have hpylt : py < ctx.st.height := by simpa [py] using inv.hpylt
        have hmulpy : py * stride < 2 ^ 64 := by
          have h1 : py * stride < ctx.st.height * stride :=
            Nat.mul_lt_mul_of_pos_right hpylt (by simpa [stride] using hstrpos)
          have h2 : ctx.st.height * stride ≤ 2 ^ 64 := by
            rw [show ctx.st.height * stride = ctx.st.width * ctx.st.channels * ctx.st.height by
              dsimp [stride]; rw [Nat.mul_comm]]
            exact ctx.hLayout.out_cap_ok
          omega
        have hc0 : evalCast u8 (.int u32 0) = .ok (.int u8 0) := by
          simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
        have hset43 : ExS Gen.prog s
            (.set 43 (.bin .add (some u64) (.bin .mul (some u64) (.var 19) (.var 15)) (.var 41)))
            .normal ({ s with locals := s.locals.upd 43 (.int u64 px) }) := by
          apply ExS.set
          refine EvE.bin (EvE.bin (EvE.var inv.hl19) (EvE.var inv.g.hl15)
            (by simpa [mcuW, px] using bin_u64_mul bx (ctx.st.maxH * 8) hmulbx))
            (EvE.var inv.hl41) ?_
          have hpxrev : bx * (ctx.st.maxH * 8) + xx = px := rfl
          simpa [hpxrev] using
            (bin_u64_add (bx * (ctx.st.maxH * 8)) xx (by omega : bx * (ctx.st.maxH * 8) + xx < 2 ^ 64))
        have hset44 : ExS Gen.prog ({ s with locals := s.locals.upd 43 (.int u64 px) })
            (.set 44 (.cast u8 (.const (.int u32 0)))) .normal
            ({ s with locals := ((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)) }) := by
          apply ExS.set
          exact EvE.cast (loop5_ev_const_u32_zero _) hc0
        have hset45 : ExS Gen.prog
            ({ s with locals := ((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)) })
            (.set 45 (.cast u8 (.const (.int u32 0)))) .normal
            ({ s with locals := (((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)).upd 45 (.int u8 0)) }) := by
          apply ExS.set
          exact EvE.cast (loop5_ev_const_u32_zero _) hc0
        have hset46 : ExS Gen.prog
            ({ s with locals := (((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)).upd 45 (.int u8 0)) })
            (.set 46 (.cast u8 (.const (.int u32 0)))) .normal
            ({ s with locals := loop5InitLocals s px }) := by
          apply ExS.set
          exact EvE.cast (loop5_ev_const_u32_zero _) hc0
        by_cases hpxw : px < ctx.st.width
        · -- normal grey pixel
          have hcond2 : EvE Gen.prog ({ s with locals := loop5InitLocals s px })
              (.bin .ge (some u64) (.var 43) (.cast u64 (.var 9))) (boolVal false) := by
            refine EvE.bin (EvE.var (by rfl : ({ s with locals := loop5InitLocals s px }).locals 43 = some (.int u64 px)))
              (EvE.cast (EvE.var inv.g.hl9) (u32_u64_cast ctx.st.width hwidth32)) ?_
            simpa [hpxw] using (bin_u64_ge_false px ctx.st.width hpxw)
          have hset21 : ExS Gen.prog ({ s with locals := loop5InitLocals s px })
              (.set 21 (.cast u8 (.const (.int u32 0)))) .normal (loop5PreLoop4 s px) := by
            apply ExS.set
            exact EvE.cast (loop5_ev_const_u32_zero _) hc0
          let hPreV : JpegSampleInv ctx dj xx yy 0 (loop5PreLoop4 s (bx * (ctx.st.maxH * 8) + xx)) :=
            jpegPixel_samplePre ctx dj bx row yy xx out0 s inv hxdpos
          obtain ⟨s4, hLoop4, hi4, hibx, hirow, hipx, hipy, hiout⟩ :=
            jpegSample_loop_exact ctx dj xx yy (loop5PreLoop4 s (bx * (ctx.st.maxH * 8) + xx)) hPreV
              bx row px py out0 rfl rfl
              (by dsimp [hPreV, jpegPixel_samplePre, px, mcuW])
              (by dsimp [hPreV, jpegPixel_samplePre, py, mcuH]) rfl
          have hl19_4 : s4.locals 19 = some (.int u64 bx) := by
            simpa [hibx] using hi4.hl19
          have hl43_4 : s4.locals 43 = some (.int u64 px) := by
            simpa [hipx] using hi4.hl43
          have hl42_4 : s4.locals 42 = some (.int u64 py) := by
            simpa [hipy] using hi4.hl42
          have hm4 : s4.mem ctx.p.outPtr = some out0 := by
            simpa [hiout] using hi4.hout
          have h4ro : s4.ro = false := hi4.g.hro
          have hloop4' : ExS Gen.prog (loop5PreLoop4 s px) Gen.ni_jpeg_decode_into_loop4 .normal s4 := by
            simpa [px, mcuW] using hLoop4
          let s0 := (jpegSampleVal ctx.st dj 0 xx yy).toNat
          have hs0lt : s0 < 256 := UInt8.toNat_lt _
          have hs0eq : hi4.s0 = s0 := by
            have hpos : 0 < ctx.st.nscan := by
              have := ctx.hLayout.channels_eq; omega
            simpa [s0] using hi4.hs0v hpos
          have hl44 : s4.locals 44 = some (.int u8 s0) := by
            simpa [hs0eq] using hi4.hs0
          have houtg : py * stride + px < out0.length := by
            have hpxs : px < stride := by dsimp [stride]; rw [hch1]; simpa using hpxw
            have h1 : py * stride + px < (py + 1) * stride := by
              have hadd : (py + 1) * stride = py * stride + stride := by ring
              rw [hadd]; omega
            have h2 : (py + 1) * stride ≤ ctx.st.height * stride :=
              Nat.mul_le_mul_right stride (by omega)
            have h3 : ctx.st.height * stride = out0.length := by
              rw [inv.houtlen]; dsimp [stride]
              rw [hch1, Nat.mul_one, Nat.mul_comm]
            omega
          have haddg : py * stride + px < 2 ^ 64 := by
            have hle : out0.length ≤ 2 ^ 64 := by
              rw [inv.houtlen]; exact ctx.hLayout.out_cap_ok
            omega
          have hBody : ExS Gen.prog s loop5Body .normal
              (loop5GreyFinal s4 ctx.p.outPtr (py * stride + px) out0 s0.toUInt8) := by
            exact ni_jpeg_decode_loop5_body_grey_exs s s4 xx mcuW bx px ctx.st.width py stride
              ctx.st.channels ctx.p.outPtr s0 out0 inv.hl41 inv.g.hl15 inv.hl19 inv.g.hl9
              (by simp [px]) hxdpos hpxw (by simpa [mcuW] using hmulbx) hwidth32 hch8 hch1
              (by simpa [stride] using hmulpy) haddg houtg hl44 hs0lt hl43_4 hl42_4
              (by simpa [stride] using hi4.g.hl12) hi4.g.hl3 hi4.g.hl11 hm4 h4ro hloop4'
          let out1 := jpegPixelSet ctx.st dj bx yy py xx out0
          have hu : s0.toUInt8 = jpegSampleVal ctx.st dj 0 xx yy := by
            dsimp [s0]; exact uint8_toNat_toUInt8 _
          have hout1set : out1 = out0.set (py * stride + px) s0.toUInt8 := by
            dsimp [out1]
            have h := jpegPixelSet_eq_grey ctx.st dj bx yy py xx out0 hch1
            simpa [px, py, stride, mcuW, hu] using h
          have hmemBody : (loop5GreyFinal s4 ctx.p.outPtr (py * stride + px) out0 s0.toUInt8).mem
              ctx.p.outPtr = some out1 := by
            have hval : (loop5GreyFinal s4 ctx.p.outPtr (py * stride + px) out0 s0.toUInt8).mem
                ctx.p.outPtr = some (out0.set (py * stride + px) s0.toUInt8) := by
              simp [loop5GreyFinal, Mem.upd]
            simpa [hout1set] using hval
          have hdecBody : (loop5GreyFinal s4 ctx.p.outPtr (py * stride + px) out0 s0.toUInt8).mem
              ctx.p.declkPtr = some dj.dec := by
            simpa [loop5GreyFinal, Mem.upd, ctx.hPtrDist.declkPtr_outPtr] using hi4.hdec
          have hgBody : JpegGlobal ctx
              (loop5GreyFinal s4 ctx.p.outPtr (py * stride + px) out0 s0.toUInt8) := by
            have h := JpegGlobal.upd_mem ctx s4 hi4.g ctx.p.outPtr
              (out0.set (py * stride + px) s0.toUInt8)
              ctx.hPtrDist.infoPtr_outPtr.symm ctx.hPtrDist.outPtr_bd
            simpa [loop5GreyFinal] using h
          have hl19B : (loop5GreyFinal s4 ctx.p.outPtr (py * stride + px) out0 s0.toUInt8).locals 19 =
              some (.int ⟨64, false⟩ bx) := by
            simpa [loop5GreyFinal, hl19_4] using hl19_4
          have hl20B : (loop5GreyFinal s4 ctx.p.outPtr (py * stride + px) out0 s0.toUInt8).locals 20 =
              some (.int ⟨64, false⟩ row) := by
            simpa [loop5GreyFinal, hirow] using hi4.hl20
          have hl40B : (loop5GreyFinal s4 ctx.p.outPtr (py * stride + px) out0 s0.toUInt8).locals 40 =
              some (.int ⟨64, false⟩ yy) := by
            simpa [loop5GreyFinal] using hi4.hl40
          have hl42B : (loop5GreyFinal s4 ctx.p.outPtr (py * stride + px) out0 s0.toUInt8).locals 42 =
              some (.int ⟨64, false⟩ (row * (ctx.st.maxV * 8) + yy)) := by
            simpa [loop5GreyFinal, py, mcuH] using hl42_4
          have hl41B : (loop5GreyFinal s4 ctx.p.outPtr (py * stride + px) out0 s0.toUInt8).locals 41 =
              some (.int ⟨64, false⟩ xx) := by
            simpa [loop5GreyFinal] using hi4.hl41
          have hlen1 : out1.length = out0.length := by
            dsimp [out1]; exact jpegPixelSet_length ctx.st dj bx yy py xx out0
          have hxxle : xx + 1 ≤ ctx.st.maxH * 8 := by omega
          obtain ⟨sNext, hBodyPack, hInc, hInvN⟩ :=
            jpegPixel_next_pack ctx dj bx row yy xx out0 out1 s
              (loop5GreyFinal s4 ctx.p.outPtr (py * stride + px) out0 s0.toUInt8) inv
              hBody hgBody hdecBody hl19B hl20B hl40B hl42B hl41B hmemBody hlen1 hxxle
          rcases hInvN with ⟨invNext⟩
          have hxdnext : xx + 1 + (d - 1) = ctx.st.maxH * 8 := by omega
          obtain ⟨sF, hF, hDone⟩ := ih (d - 1) (by omega) out1 (xx + 1) sNext hxdnext invNext
          have hfixeq : jpegXSFixed ctx.st dj bx yy (row * (ctx.st.maxV * 8) + yy)
                (ctx.st.maxH * 8 - xx) xx out0 =
              jpegXSFixed ctx.st dj bx yy (row * (ctx.st.maxV * 8) + yy)
                (ctx.st.maxH * 8 - (xx + 1)) (xx + 1) out1 := by
            have hd : ctx.st.maxH * 8 - xx = (ctx.st.maxH * 8 - (xx + 1)) + 1 := by omega
            have hnot : ¬ (bx * (ctx.st.maxH * 8) + xx) ≥ ctx.st.width := by
              have : px = bx * (ctx.st.maxH * 8) + xx := by simp [px, mcuW]
              omega
            rw [hd]
            simp [jpegXSFixed, out1, hnot, py, mcuH]
          have hLoop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop5 .normal sF := by
            rw [loop5_body_eq]
            exact ExS.loop_next hBodyPack (Or.inl rfl) hInc
              (by simpa [loop5_body_eq] using hF)
          refine ⟨sF, hLoop, ?_⟩
          exact {
            g := hDone.g
            hdec := hDone.hdec
            hdeclen := hDone.hdeclen
            hl19 := hDone.hl19
            hl20 := hDone.hl20
            hl40 := hDone.hl40
            hl42 := hDone.hl42
            hout := by rw [hfixeq]; exact hDone.hout
          }
        · -- px >= width: break the loop
          have hcond2t : EvE Gen.prog ({ s with locals := loop5InitLocals s px })
              (.bin .ge (some u64) (.var 43) (.cast u64 (.var 9))) (boolVal true) := by
            refine EvE.bin (EvE.var (by rfl : ({ s with locals := loop5InitLocals s px }).locals 43 = some (.int u64 px)))
              (EvE.cast (EvE.var inv.g.hl9) (u32_u64_cast ctx.st.width hwidth32)) ?_
            simpa using (bin_u64_ge_true px ctx.st.width (by omega))
          have hbrk : ExS Gen.prog ({ s with locals := loop5InitLocals s px })
              (.ite (.bin .ge (some u64) (.var 43) (.cast u64 (.var 9))) .brk .skip)
              .brk (loop5BrkPost s px) := by
            exact ExS.ite hcond2t (truthy_boolVal true) ExS.brk
          have hbrkSeq : ExS Gen.prog ({ s with locals := loop5InitLocals s px })
              (.seq (.ite (.bin .ge (some u64) (.var 43) (.cast u64 (.var 9))) .brk .skip)
                (.seq (.seq (.set 21 (.cast u8 (.const (.int u32 0)))) Gen.ni_jpeg_decode_into_loop4)
                  (.ite (.bin .eq (some u32) (.cast u32 (.var 11)) (.const (.int u32 1)))
                    (.store (.int u8) (.index (.var 3) (.bin .add (some u64)
                      (.bin .mul (some u64) (.var 42) (.var 12)) (.var 43)) 1) (.var 44))
                    (.seq (.set 56 (.cast i32 (.var 44))) (.seq (.set 57 (.bin .sub (some i32)
                      (.cast i32 (.var 45)) (.const (.int i32 128)))) (.seq (.set 58 (.bin .sub (some i32)
                      (.cast i32 (.var 46)) (.const (.int i32 128)))) (.seq (.set 59 (.bin .add (some i32)
                      (.var 56) (.bin .shr (some i32) (.bin .mul (some i32) (.const (.int i32 91881)) (.var 58))
                      (.const (.int i32 16))))) (.seq (.set 60 (.bin .sub (some i32) (.var 56)
                      (.bin .shr (some i32) (.bin .add (some i32)
                      (.bin .mul (some i32) (.const (.int i32 22554)) (.var 57))
                      (.bin .mul (some i32) (.const (.int i32 46802)) (.var 58))) (.const (.int i32 16)))))
                      (.seq (.set 61 (.bin .add (some i32) (.var 56)
                      (.bin .shr (some i32) (.bin .mul (some i32) (.const (.int i32 116130)) (.var 57))
                      (.const (.int i32 16))))) (.seq (.store (.int u8) (.index (.var 3)
                      (.bin .add (some u64) (.bin .mul (some u64) (.var 42) (.var 12))
                      (.bin .mul (some u64) (.var 43) (.cast u64 (.const (.int u32 3))))) 1)
                      (.call 7 [(.var 59)])) (.seq (.store (.int u8) (.index (.var 3)
                      (.bin .add (some u64) (.bin .add (some u64)
                      (.bin .mul (some u64) (.var 42) (.var 12))
                      (.bin .mul (some u64) (.var 43) (.cast u64 (.const (.int u32 3)))))
                      (.cast u64 (.const (.int u32 1)))) 1) (.call 7 [(.var 60)]))
                      (.store (.int u8) (.index (.var 3) (.bin .add (some u64)
                      (.bin .add (some u64) (.bin .mul (some u64) (.var 42) (.var 12))
                      (.bin .mul (some u64) (.var 43) (.cast u64 (.const (.int u32 3)))))
                      (.cast u64 (.const (.int u32 2)))) 1) (.call 7 [(.var 61)])))))))))))))
              .brk (loop5BrkPost s px) := ExS.seq_brk hbrk
          have hBodyBrk : ExS Gen.prog s loop5Body .brk (loop5BrkPost s px) := by
            dsimp [loop5Body]
            exact ExS.ite hcond1 (truthy_boolVal true)
              (ExS.seq hset43 (ExS.seq hset44 (ExS.seq hset45 (ExS.seq hset46 hbrkSeq))))
          have hLoop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop5 .normal (loop5BrkPost s px) := by
            rw [loop5_body_eq]
            exact ExS.loop_brk hBodyBrk
          have hspec : jpegXSFixed ctx.st dj bx yy (row * (ctx.st.maxV * 8) + yy)
              (ctx.st.maxH * 8 - xx) xx out0 = out0 := by
            have hd : ctx.st.maxH * 8 - xx = (ctx.st.maxH * 8 - xx - 1) + 1 := by omega
            have hge : (bx * (ctx.st.maxH * 8) + xx) ≥ ctx.st.width := by
              have : px = bx * (ctx.st.maxH * 8) + xx := by simp [px, mcuW]
              omega
            rw [hd]
            simp [jpegXSFixed, hge]
          refine ⟨loop5BrkPost s px, hLoop, ?_⟩
          have hgB : JpegGlobal ctx (loop5BrkPost s px) := by
            refine JpegGlobal.congr ctx s (loop5BrkPost s px) inv.g rfl rfl rfl ?_
            intro j hj19 hj4
            have h43 : j ≠ 43 := by omega
            have h44 : j ≠ 44 := by omega
            have h45 : j ≠ 45 := by omega
            have h46 : j ≠ 46 := by omega
            simp [loop5BrkPost, loop5InitLocals, Locals.upd, h43, h44, h45, h46]
          refine {
            g := hgB
            hdec := by simpa [loop5BrkPost, loop5InitLocals, Locals.upd] using inv.hdec
            hdeclen := inv.hdeclen
            hl19 := by simpa [loop5BrkPost, loop5InitLocals, Locals.upd] using inv.hl19
            hl20 := by simpa [loop5BrkPost, loop5InitLocals, Locals.upd] using inv.hl20
            hl40 := by simpa [loop5BrkPost, loop5InitLocals, Locals.upd] using inv.hl40
            hl42 := by simpa [loop5BrkPost, loop5InitLocals, Locals.upd] using inv.hl42
            hout := by rw [hspec]; exact inv.hout
          }
  have hxxb := inv.hxxle
  exact hmain (ctx.st.maxH * 8 - xx) out0 xx s (by omega) inv


theorem jpegPixel_loop_exact_color (ctx : JpegCtx) (dj : DJ) (bx row yy xx : Nat)
    (out0 : List UInt8) (s : State) (hch3 : ctx.st.channels = 3)
    (inv : JpegPixelInv ctx dj bx row yy xx out0 s) :
    ∃ sF : State,
      ExS Gen.prog s Gen.ni_jpeg_decode_into_loop5 .normal sF ∧
      JpegPixelDone ctx dj bx row yy xx out0 sF := by
  let Motive : Nat → Prop := fun d =>
    ∀ (out0 : List UInt8) (xx : Nat) (s : State), xx + d = ctx.st.maxH * 8 →
      JpegPixelInv ctx dj bx row yy xx out0 s →
      ∃ sF : State,
        ExS Gen.prog s Gen.ni_jpeg_decode_into_loop5 .normal sF ∧
        JpegPixelDone ctx dj bx row yy xx out0 sF
  have hmain : ∀ d, Motive d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro out0 xx s hxd inv
      have hmaxHpos : 0 < ctx.st.maxH := ctx.hLayout.maxH_pos
      have hmcuWpos : 0 < ctx.st.maxH * 8 := by omega
      have hmaxHle2 : ctx.st.maxH ≤ 2 := ctx.hLayout.maxH_le2
      have hmcuWle16 : ctx.st.maxH * 8 ≤ 16 := by omega
      have hwidth32 : ctx.st.width < 4294967296 := ctx.hInfoM.width32
      have hch8 : ctx.st.channels < 256 := ctx.hInfoM.channels8
      have hstrpos : 0 < ctx.st.width * ctx.st.channels := ctx.hLayout.stride_pos
      have hchpos : 0 < ctx.st.channels := by
        have := ctx.hLayout.channels_eq
        have := ctx.hLayout.nscan_1or3
        omega
      have hwpos : 0 < ctx.st.width := by
        by_contra hw
        have : ctx.st.width = 0 := by omega
        rw [this] at hstrpos
        simp at hstrpos
      by_cases hd0 : d = 0
      · subst d
        have hxxeq : xx = ctx.st.maxH * 8 := by omega
        have hcond : EvE Gen.prog s (loopCondOf loop5Body) (boolVal false) := by
          have hc := jpegLoop5_cond s xx (ctx.st.maxH * 8) inv.hl41 inv.g.hl15
          rw [show decide (xx < ctx.st.maxH * 8) = false by simp [hxxeq]] at hc
          exact hc
        have hbody : ExS Gen.prog s loop5Body .brk s := by
          rw [loop5Body_shape]
          exact ExS.ite hcond (truthy_boolVal false) ExS.brk
        have hloop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop5 .normal s := by
          rw [loop5_body_eq]
          exact ExS.loop_brk hbody
        refine ⟨s, hloop, ?_⟩
        refine {
          g := inv.g
          hdec := inv.hdec
          hdeclen := inv.hdeclen
          hl19 := inv.hl19
          hl20 := inv.hl20
          hl40 := inv.hl40
          hl42 := inv.hl42
          hout := by
            have h0 : ctx.st.maxH * 8 - xx = 0 := by omega
            have hfx : jpegXSFixed ctx.st dj bx yy (row * (ctx.st.maxV * 8) + yy)
                (ctx.st.maxH * 8 - xx) xx out0 = out0 := by
              simp [jpegXSFixed, h0]
            simpa [hfx] using inv.hout
        }
      · have hxdpos : xx < ctx.st.maxH * 8 := by omega
        let mcuW := ctx.st.maxH * 8
        let mcuH := ctx.st.maxV * 8
        let stride := ctx.st.width * ctx.st.channels
        let px := bx * mcuW + xx
        let py := row * mcuH + yy
        have hmcuW_l : mcuW = ctx.st.maxH * 8 := rfl
        have hmcuH_l : mcuH = ctx.st.maxV * 8 := rfl
        have hstride_l : stride = ctx.st.width * ctx.st.channels := rfl
        have hpx_l : px = bx * mcuW + xx := rfl
        have hpy_l : py = row * mcuH + yy := rfl
        have hcond1 : EvE Gen.prog s (loopCondOf loop5Body) (boolVal true) := by
          have hc := jpegLoop5_cond s xx (ctx.st.maxH * 8) inv.hl41 inv.g.hl15
          simpa [hxdpos] using hc
        have hmcuXle : (ctx.st.width + mcuW - 1) / mcuW ≤ ctx.st.width := by
          refine (Nat.div_le_iff_le_mul_add_pred hmcuWpos).2 ?_
          have hle : ctx.st.width ≤ mcuW * ctx.st.width := by
            calc ctx.st.width = 1 * ctx.st.width := by ring
              _ ≤ mcuW * ctx.st.width := Nat.mul_le_mul_right _ (by omega)
          rw [hmcuW_l] at hle ⊢
          omega
        have hbxw : bx < ctx.st.width := lt_of_lt_of_le (by simpa [mcuW] using inv.hbxlt) hmcuXle
        have hmulbx36 : bx * mcuW < 2 ^ 36 := by
          have h1 : bx * mcuW ≤ (ctx.st.width - 1) * 16 :=
            Nat.mul_le_mul (by omega) (by simpa [mcuW] using hmcuWle16)
          have h2 : (ctx.st.width - 1) * 16 < 2 ^ 36 := by
            have : ctx.st.width - 1 < 4294967296 := by omega
            nlinarith
          omega
        have hmulbx : bx * mcuW < 2 ^ 64 := by omega
        have hpylt : py < ctx.st.height := by simpa [py] using inv.hpylt
        have hmulpy : py * stride < 2 ^ 64 := by
          have h1 : py * stride < ctx.st.height * stride :=
            Nat.mul_lt_mul_of_pos_right hpylt (by simpa [stride] using hstrpos)
          have h2 : ctx.st.height * stride ≤ 2 ^ 64 := by
            rw [show ctx.st.height * stride = ctx.st.width * ctx.st.channels * ctx.st.height by
              dsimp [stride]; rw [Nat.mul_comm]]
            exact ctx.hLayout.out_cap_ok
          omega
        have hc0 : evalCast u8 (.int u32 0) = .ok (.int u8 0) := by
          simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
        have hset43 : ExS Gen.prog s
            (.set 43 (.bin .add (some u64) (.bin .mul (some u64) (.var 19) (.var 15)) (.var 41)))
            .normal ({ s with locals := s.locals.upd 43 (.int u64 px) }) := by
          apply ExS.set
          refine EvE.bin (EvE.bin (EvE.var inv.hl19) (EvE.var inv.g.hl15)
            (by simpa [mcuW, px] using bin_u64_mul bx (ctx.st.maxH * 8) hmulbx))
            (EvE.var inv.hl41) ?_
          have hpxrev : bx * (ctx.st.maxH * 8) + xx = px := rfl
          simpa [hpxrev] using
            (bin_u64_add (bx * (ctx.st.maxH * 8)) xx (by omega : bx * (ctx.st.maxH * 8) + xx < 2 ^ 64))
        have hset44 : ExS Gen.prog ({ s with locals := s.locals.upd 43 (.int u64 px) })
            (.set 44 (.cast u8 (.const (.int u32 0)))) .normal
            ({ s with locals := ((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)) }) := by
          apply ExS.set
          exact EvE.cast (loop5_ev_const_u32_zero _) hc0
        have hset45 : ExS Gen.prog
            ({ s with locals := ((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)) })
            (.set 45 (.cast u8 (.const (.int u32 0)))) .normal
            ({ s with locals := (((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)).upd 45 (.int u8 0)) }) := by
          apply ExS.set
          exact EvE.cast (loop5_ev_const_u32_zero _) hc0
        have hset46 : ExS Gen.prog
            ({ s with locals := (((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)).upd 45 (.int u8 0)) })
            (.set 46 (.cast u8 (.const (.int u32 0)))) .normal
            ({ s with locals := loop5InitLocals s px }) := by
          apply ExS.set
          exact EvE.cast (loop5_ev_const_u32_zero _) hc0
        by_cases hpxw : px < ctx.st.width
        · -- normal grey pixel
          have hcond2 : EvE Gen.prog ({ s with locals := loop5InitLocals s px })
              (.bin .ge (some u64) (.var 43) (.cast u64 (.var 9))) (boolVal false) := by
            refine EvE.bin (EvE.var (by rfl : ({ s with locals := loop5InitLocals s px }).locals 43 = some (.int u64 px)))
              (EvE.cast (EvE.var inv.g.hl9) (u32_u64_cast ctx.st.width hwidth32)) ?_
            simpa [hpxw] using (bin_u64_ge_false px ctx.st.width hpxw)
          have hset21 : ExS Gen.prog ({ s with locals := loop5InitLocals s px })
              (.set 21 (.cast u8 (.const (.int u32 0)))) .normal (loop5PreLoop4 s px) := by
            apply ExS.set
            exact EvE.cast (loop5_ev_const_u32_zero _) hc0
          let hPreV : JpegSampleInv ctx dj xx yy 0 (loop5PreLoop4 s (bx * (ctx.st.maxH * 8) + xx)) :=
            jpegPixel_samplePre ctx dj bx row yy xx out0 s inv hxdpos
          obtain ⟨s4, hLoop4, hi4, hibx, hirow, hipx, hipy, hiout⟩ :=
            jpegSample_loop_exact ctx dj xx yy (loop5PreLoop4 s (bx * (ctx.st.maxH * 8) + xx)) hPreV
              bx row px py out0 rfl rfl
              (by dsimp [hPreV, jpegPixel_samplePre, px, mcuW])
              (by dsimp [hPreV, jpegPixel_samplePre, py, mcuH]) rfl
          have hl19_4 : s4.locals 19 = some (.int u64 bx) := by
            simpa [hibx] using hi4.hl19
          have hl43_4 : s4.locals 43 = some (.int u64 px) := by
            simpa [hipx] using hi4.hl43
          have hl42_4 : s4.locals 42 = some (.int u64 py) := by
            simpa [hipy] using hi4.hl42
          have hm4 : s4.mem ctx.p.outPtr = some out0 := by
            simpa [hiout] using hi4.hout
          have h4ro : s4.ro = false := hi4.g.hro
          have hloop4' : ExS Gen.prog (loop5PreLoop4 s px) Gen.ni_jpeg_decode_into_loop4 .normal s4 := by
            simpa [px, mcuW] using hLoop4
          have hnscan3 : ctx.st.nscan = 3 := by
            have := ctx.hLayout.channels_eq; omega
          let s0 := (jpegSampleVal ctx.st dj 0 xx yy).toNat
          let s1 := (jpegSampleVal ctx.st dj 1 xx yy).toNat
          let s2 := (jpegSampleVal ctx.st dj 2 xx yy).toNat
          have hs0lt : s0 < 256 := UInt8.toNat_lt _
          have hs1lt : s1 < 256 := UInt8.toNat_lt _
          have hs2lt : s2 < 256 := UInt8.toNat_lt _
          have hs0eq : hi4.s0 = s0 := by
            simpa [s0] using hi4.hs0v (by omega : 0 < ctx.st.nscan)
          have hs1eq : hi4.s1 = s1 := by
            simpa [s1] using hi4.hs1v (by omega : 1 < ctx.st.nscan)
          have hs2eq : hi4.s2 = s2 := by
            simpa [s2] using hi4.hs2v (by omega : 2 < ctx.st.nscan)
          have hl44 : s4.locals 44 = some (.int u8 s0) := by
            simpa [hs0eq] using hi4.hs0
          have hl45 : s4.locals 45 = some (.int u8 s1) := by
            simpa [hs1eq] using hi4.hs1
          have hl46 : s4.locals 46 = some (.int u8 s2) := by
            simpa [hs2eq] using hi4.hs2
          have hmulpx : px * 3 < 2 ^ 64 := by
            have hp32 : px < 4294967296 := by omega
            nlinarith
          have hstr3 : stride = ctx.st.width * 3 := by dsimp [stride]; rw [hch3]
          have houtlenC : py * stride + px * 3 + 2 < out0.length := by
            have hsub : px * 3 + 2 < stride := by rw [hstr3]; omega
            have h1 : py * stride + (px * 3 + 2) < (py + 1) * stride := by
              have hadd : (py + 1) * stride = py * stride + stride := by ring
              rw [hadd]; omega
            have h2 : (py + 1) * stride ≤ ctx.st.height * stride :=
              Nat.mul_le_mul_right stride (by omega)
            have h3 : ctx.st.height * stride = out0.length := by
              rw [inv.houtlen]; dsimp [stride]; ring
            omega
          have hadd2 : py * stride + px * 3 + 2 < 2 ^ 64 := by
            have hle : out0.length ≤ 2 ^ 64 := by
              rw [inv.houtlen]; exact ctx.hLayout.out_cap_ok
            omega
          have haddbase : py * stride + px * 3 < 2 ^ 64 := by omega
          let yv : Int := (s0 : Int)
          let cb : Int := (s1 : Int) - 128
          let cr : Int := (s2 : Int) - 128
          let rr : Int := yv + jpegAshr (91881 * cr) 16
          let gg : Int := yv - jpegAshr (22554 * cb + 46802 * cr) 16
          let bb : Int := yv + jpegAshr (116130 * cb) 16
          let addr : Nat := py * stride + px * 3
          have hBody : ExS Gen.prog s loop5Body .normal
              (loop5ColorFinal s4 ctx.p.outPtr addr out0 yv cb cr rr gg bb) := by
            have h := ni_jpeg_decode_loop5_body_concrete_exs s s4 xx mcuW bx px ctx.st.width py
              stride ctx.st.channels ctx.p.outPtr s0 s1 s2 out0
              inv.hl41 inv.g.hl15 inv.hl19 inv.g.hl9 (by simp [px]) hxdpos hpxw
              (by simpa [mcuW] using hmulbx) hwidth32 hch8 (by omega : ctx.st.channels ≠ 1)
              (by simpa [stride] using hmulpy) hmulpx haddbase hadd2 houtlenC
              hl44 hl45 hl46 hs0lt hs1lt hs2lt hl43_4 hl42_4
              (by simpa [stride] using hi4.g.hl12) hi4.g.hl3 hi4.g.hl11 hm4 h4ro hloop4'
            simpa [addr, yv, cb, cr, rr, gg, bb] using h
          let out1 := jpegPixelSet ctx.st dj bx yy py xx out0
          have hout1set : out1 = jpegPixelSetBytes out0 addr
              (jpegClamp rr) (jpegClamp gg) (jpegClamp bb) := by
            dsimp [out1]
            have h := jpegPixelSet_eq_color ctx.st dj bx yy py xx out0 hch3
            simpa [s0, s1, s2, yv, cb, cr, rr, gg, bb, addr, px, py, stride, mcuW] using h
          have hmemBody : (loop5ColorFinal s4 ctx.p.outPtr addr out0 yv cb cr rr gg bb).mem
              ctx.p.outPtr = some out1 := by
            have hval : (loop5ColorFinal s4 ctx.p.outPtr addr out0 yv cb cr rr gg bb).mem
                ctx.p.outPtr = some (jpegPixelSetBytes out0 addr
                  (jpegClamp rr) (jpegClamp gg) (jpegClamp bb)) := by
              simp [loop5ColorFinal, Mem.upd]
            simpa [hout1set] using hval
          have hdecBody : (loop5ColorFinal s4 ctx.p.outPtr addr out0 yv cb cr rr gg bb).mem
              ctx.p.declkPtr = some dj.dec := by
            simpa [loop5ColorFinal, Mem.upd, ctx.hPtrDist.declkPtr_outPtr] using hi4.hdec
          have hgBody : JpegGlobal ctx
              (loop5ColorFinal s4 ctx.p.outPtr addr out0 yv cb cr rr gg bb) := by
            refine JpegGlobal.congr ctx s4
              (loop5ColorFinal s4 ctx.p.outPtr addr out0 yv cb cr rr gg bb) hi4.g ?_ ?_ ?_ ?_
            · simp [loop5ColorFinal, Mem.upd, ctx.hPtrDist.infoPtr_outPtr]
            · simp [loop5ColorFinal, Mem.upd, ctx.hPtrDist.outPtr_bd.symm]
            · rfl
            · intro j hj19 hj4
              have h56 : j ≠ 56 := by omega
              have h57 : j ≠ 57 := by omega
              have h58 : j ≠ 58 := by omega
              have h59 : j ≠ 59 := by omega
              have h60 : j ≠ 60 := by omega
              have h61 : j ≠ 61 := by omega
              simp [loop5ColorFinal, Locals.upd, h56, h57, h58, h59, h60, h61]
          have hl19B : (loop5ColorFinal s4 ctx.p.outPtr addr out0 yv cb cr rr gg bb).locals 19 =
              some (.int ⟨64, false⟩ bx) := by
            simpa [loop5ColorFinal, Locals.upd, hl19_4] using hl19_4
          have hl20B : (loop5ColorFinal s4 ctx.p.outPtr addr out0 yv cb cr rr gg bb).locals 20 =
              some (.int ⟨64, false⟩ row) := by
            simpa [loop5ColorFinal, Locals.upd, hirow] using hi4.hl20
          have hl40B : (loop5ColorFinal s4 ctx.p.outPtr addr out0 yv cb cr rr gg bb).locals 40 =
              some (.int ⟨64, false⟩ yy) := by
            simpa [loop5ColorFinal, Locals.upd] using hi4.hl40
          have hl42B : (loop5ColorFinal s4 ctx.p.outPtr addr out0 yv cb cr rr gg bb).locals 42 =
              some (.int ⟨64, false⟩ (row * (ctx.st.maxV * 8) + yy)) := by
            simpa [loop5ColorFinal, Locals.upd, py, mcuH] using hl42_4
          have hl41B : (loop5ColorFinal s4 ctx.p.outPtr addr out0 yv cb cr rr gg bb).locals 41 =
              some (.int ⟨64, false⟩ xx) := by
            simpa [loop5ColorFinal, Locals.upd] using hi4.hl41
          have hlen1 : out1.length = out0.length := by
            dsimp [out1]; exact jpegPixelSet_length ctx.st dj bx yy py xx out0
          have hxxle : xx + 1 ≤ ctx.st.maxH * 8 := by omega
          obtain ⟨sNext, hBodyPack, hInc, hInvN⟩ :=
            jpegPixel_next_pack ctx dj bx row yy xx out0 out1 s
              (loop5ColorFinal s4 ctx.p.outPtr addr out0 yv cb cr rr gg bb) inv
              hBody hgBody hdecBody hl19B hl20B hl40B hl42B hl41B hmemBody hlen1 hxxle
          rcases hInvN with ⟨invNext⟩
          have hxdnext : xx + 1 + (d - 1) = ctx.st.maxH * 8 := by omega
          obtain ⟨sF, hF, hDone⟩ := ih (d - 1) (by omega) out1 (xx + 1) sNext hxdnext invNext
          have hfixeq : jpegXSFixed ctx.st dj bx yy (row * (ctx.st.maxV * 8) + yy)
                (ctx.st.maxH * 8 - xx) xx out0 =
              jpegXSFixed ctx.st dj bx yy (row * (ctx.st.maxV * 8) + yy)
                (ctx.st.maxH * 8 - (xx + 1)) (xx + 1) out1 := by
            have hd : ctx.st.maxH * 8 - xx = (ctx.st.maxH * 8 - (xx + 1)) + 1 := by omega
            have hnot : ¬ (bx * (ctx.st.maxH * 8) + xx) ≥ ctx.st.width := by
              have : px = bx * (ctx.st.maxH * 8) + xx := by simp [px, mcuW]
              omega
            rw [hd]
            simp [jpegXSFixed, out1, hnot, py, mcuH]
          have hLoop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop5 .normal sF := by
            rw [loop5_body_eq]
            exact ExS.loop_next hBodyPack (Or.inl rfl) hInc
              (by simpa [loop5_body_eq] using hF)
          refine ⟨sF, hLoop, ?_⟩
          exact {
            g := hDone.g
            hdec := hDone.hdec
            hdeclen := hDone.hdeclen
            hl19 := hDone.hl19
            hl20 := hDone.hl20
            hl40 := hDone.hl40
            hl42 := hDone.hl42
            hout := by rw [hfixeq]; exact hDone.hout
          }
        · -- px >= width: break the loop
          have hcond2t : EvE Gen.prog ({ s with locals := loop5InitLocals s px })
              (.bin .ge (some u64) (.var 43) (.cast u64 (.var 9))) (boolVal true) := by
            refine EvE.bin (EvE.var (by rfl : ({ s with locals := loop5InitLocals s px }).locals 43 = some (.int u64 px)))
              (EvE.cast (EvE.var inv.g.hl9) (u32_u64_cast ctx.st.width hwidth32)) ?_
            simpa using (bin_u64_ge_true px ctx.st.width (by omega))
          have hbrk : ExS Gen.prog ({ s with locals := loop5InitLocals s px })
              (.ite (.bin .ge (some u64) (.var 43) (.cast u64 (.var 9))) .brk .skip)
              .brk (loop5BrkPost s px) := by
            exact ExS.ite hcond2t (truthy_boolVal true) ExS.brk
          have hbrkSeq : ExS Gen.prog ({ s with locals := loop5InitLocals s px })
              (.seq (.ite (.bin .ge (some u64) (.var 43) (.cast u64 (.var 9))) .brk .skip)
                (.seq (.seq (.set 21 (.cast u8 (.const (.int u32 0)))) Gen.ni_jpeg_decode_into_loop4)
                  (.ite (.bin .eq (some u32) (.cast u32 (.var 11)) (.const (.int u32 1)))
                    (.store (.int u8) (.index (.var 3) (.bin .add (some u64)
                      (.bin .mul (some u64) (.var 42) (.var 12)) (.var 43)) 1) (.var 44))
                    (.seq (.set 56 (.cast i32 (.var 44))) (.seq (.set 57 (.bin .sub (some i32)
                      (.cast i32 (.var 45)) (.const (.int i32 128)))) (.seq (.set 58 (.bin .sub (some i32)
                      (.cast i32 (.var 46)) (.const (.int i32 128)))) (.seq (.set 59 (.bin .add (some i32)
                      (.var 56) (.bin .shr (some i32) (.bin .mul (some i32) (.const (.int i32 91881)) (.var 58))
                      (.const (.int i32 16))))) (.seq (.set 60 (.bin .sub (some i32) (.var 56)
                      (.bin .shr (some i32) (.bin .add (some i32)
                      (.bin .mul (some i32) (.const (.int i32 22554)) (.var 57))
                      (.bin .mul (some i32) (.const (.int i32 46802)) (.var 58))) (.const (.int i32 16)))))
                      (.seq (.set 61 (.bin .add (some i32) (.var 56)
                      (.bin .shr (some i32) (.bin .mul (some i32) (.const (.int i32 116130)) (.var 57))
                      (.const (.int i32 16))))) (.seq (.store (.int u8) (.index (.var 3)
                      (.bin .add (some u64) (.bin .mul (some u64) (.var 42) (.var 12))
                      (.bin .mul (some u64) (.var 43) (.cast u64 (.const (.int u32 3))))) 1)
                      (.call 7 [(.var 59)])) (.seq (.store (.int u8) (.index (.var 3)
                      (.bin .add (some u64) (.bin .add (some u64)
                      (.bin .mul (some u64) (.var 42) (.var 12))
                      (.bin .mul (some u64) (.var 43) (.cast u64 (.const (.int u32 3)))))
                      (.cast u64 (.const (.int u32 1)))) 1) (.call 7 [(.var 60)]))
                      (.store (.int u8) (.index (.var 3) (.bin .add (some u64)
                      (.bin .add (some u64) (.bin .mul (some u64) (.var 42) (.var 12))
                      (.bin .mul (some u64) (.var 43) (.cast u64 (.const (.int u32 3)))))
                      (.cast u64 (.const (.int u32 2)))) 1) (.call 7 [(.var 61)])))))))))))))
              .brk (loop5BrkPost s px) := ExS.seq_brk hbrk
          have hBodyBrk : ExS Gen.prog s loop5Body .brk (loop5BrkPost s px) := by
            dsimp [loop5Body]
            exact ExS.ite hcond1 (truthy_boolVal true)
              (ExS.seq hset43 (ExS.seq hset44 (ExS.seq hset45 (ExS.seq hset46 hbrkSeq))))
          have hLoop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop5 .normal (loop5BrkPost s px) := by
            rw [loop5_body_eq]
            exact ExS.loop_brk hBodyBrk
          have hspec : jpegXSFixed ctx.st dj bx yy (row * (ctx.st.maxV * 8) + yy)
              (ctx.st.maxH * 8 - xx) xx out0 = out0 := by
            have hd : ctx.st.maxH * 8 - xx = (ctx.st.maxH * 8 - xx - 1) + 1 := by omega
            have hge : (bx * (ctx.st.maxH * 8) + xx) ≥ ctx.st.width := by
              have : px = bx * (ctx.st.maxH * 8) + xx := by simp [px, mcuW]
              omega
            rw [hd]
            simp [jpegXSFixed, hge]
          refine ⟨loop5BrkPost s px, hLoop, ?_⟩
          have hgB : JpegGlobal ctx (loop5BrkPost s px) := by
            refine JpegGlobal.congr ctx s (loop5BrkPost s px) inv.g rfl rfl rfl ?_
            intro j hj19 hj4
            have h43 : j ≠ 43 := by omega
            have h44 : j ≠ 44 := by omega
            have h45 : j ≠ 45 := by omega
            have h46 : j ≠ 46 := by omega
            simp [loop5BrkPost, loop5InitLocals, Locals.upd, h43, h44, h45, h46]
          refine {
            g := hgB
            hdec := by simpa [loop5BrkPost, loop5InitLocals, Locals.upd] using inv.hdec
            hdeclen := inv.hdeclen
            hl19 := by simpa [loop5BrkPost, loop5InitLocals, Locals.upd] using inv.hl19
            hl20 := by simpa [loop5BrkPost, loop5InitLocals, Locals.upd] using inv.hl20
            hl40 := by simpa [loop5BrkPost, loop5InitLocals, Locals.upd] using inv.hl40
            hl42 := by simpa [loop5BrkPost, loop5InitLocals, Locals.upd] using inv.hl42
            hout := by rw [hspec]; exact inv.hout
          }
  have hxxb := inv.hxxle
  exact hmain (ctx.st.maxH * 8 - xx) out0 xx s (by omega) inv


theorem jpegXSFixed_length (st : JpegSt) (dj : DJ) (mcuCol yy py : Nat) :
    ∀ (fuel xx : Nat) (out : List UInt8),
      (jpegXSFixed st dj mcuCol yy py fuel xx out).length = out.length := by
  intro fuel
  induction fuel with
  | zero => intro xx out; rfl
  | succ m ih =>
      intro xx out
      simp only [jpegXSFixed]
      split_ifs with h
      · rfl
      · rw [ih (xx + 1) (jpegPixelSet st dj mcuCol yy py xx out)]
        exact jpegPixelSet_length st dj mcuCol yy py xx out

theorem jpegYSFixed_length (st : JpegSt) (dj : DJ) (mcuRow mcuCol : Nat) :
    ∀ (fuel yy : Nat) (out : List UInt8),
      (jpegYSFixed st dj mcuRow mcuCol fuel yy out).length = out.length := by
  intro fuel
  induction fuel with
  | zero => intro yy out; rfl
  | succ m ih =>
      intro yy out
      simp only [jpegYSFixed]
      split_ifs with h
      · rfl
      · rw [ih (yy + 1) (jpegXSFixed st dj mcuCol yy (mcuRow * (st.maxV * 8) + yy)
          (st.maxH * 8) 0 out)]
        exact jpegXSFixed_length st dj mcuCol yy (mcuRow * (st.maxV * 8) + yy)
          (st.maxH * 8) 0 out

theorem jpegPixel_loop_exact (ctx : JpegCtx) (dj : DJ) (bx row yy xx : Nat)
    (out0 : List UInt8) (s : State)
    (inv : JpegPixelInv ctx dj bx row yy xx out0 s) :
    ∃ sF : State,
      ExS Gen.prog s Gen.ni_jpeg_decode_into_loop5 .normal sF ∧
      JpegPixelDone ctx dj bx row yy xx out0 sF := by
  have h13 : ctx.st.channels = 1 ∨ ctx.st.channels = 3 := by
    have := ctx.hLayout.channels_eq
    have := ctx.hLayout.nscan_1or3
    omega
  rcases h13 with h1 | h3
  · exact jpegPixel_loop_exact_grey ctx dj bx row yy xx out0 s h1 inv
  · exact jpegPixel_loop_exact_color ctx dj bx row yy xx out0 s h3 inv

def mcuRowSet42 (s : State) (py : Nat) : State :=
  { s with locals := s.locals.upd 42 (.int ⟨64, false⟩ py) }

def mcuRowSet41 (s : State) (py : Nat) : State :=
  { mcuRowSet42 s py with
      locals := (mcuRowSet42 s py).locals.upd 41 (.int ⟨64, false⟩ 0) }

/-- Concrete loop-5 invariant at a row-loop-invariant state with row position. -/
structure JpegRowInv (ctx : JpegCtx) (dj : DJ) (bx row yy : Nat)
    (out0 : List UInt8) (s : State) : Type where
  g : JpegGlobal ctx s
  hdec : s.mem ctx.p.declkPtr = some dj.dec
  hdeclen : dj.dec.length = ctx.st.nscan * 4 * 64
  hl19 : s.locals 19 = some (.int ⟨64, false⟩ bx)
  hl20 : s.locals 20 = some (.int ⟨64, false⟩ row)
  hl40 : s.locals 40 = some (.int ⟨64, false⟩ yy)
  hout : s.mem ctx.p.outPtr = some out0
  houtlen : out0.length = ctx.st.width * ctx.st.channels * ctx.st.height
  hyyle : yy ≤ ctx.st.maxV * 8
  hbxlt : bx < (ctx.st.width + ctx.st.maxH * 8 - 1) / (ctx.st.maxH * 8)
  hrowlt : row < (ctx.st.height + ctx.st.maxV * 8 - 1) / (ctx.st.maxV * 8)
  hheightpos : 0 < ctx.st.height

/-- Postcondition of the loop-6 row loop. -/
structure JpegRowDone (ctx : JpegCtx) (dj : DJ) (bx row yy : Nat)
    (out0 : List UInt8) (s : State) : Prop where
  g : JpegGlobal ctx s
  hdec : s.mem ctx.p.declkPtr = some dj.dec
  hdeclen : dj.dec.length = ctx.st.nscan * 4 * 64
  hl19 : s.locals 19 = some (.int ⟨64, false⟩ bx)
  hl20 : s.locals 20 = some (.int ⟨64, false⟩ row)
  hout : s.mem ctx.p.outPtr = some
    (jpegYSFixed ctx.st dj row bx (ctx.st.maxV * 8 - yy) yy out0)

theorem jpegLoop6_cond (s : State) (yy mcuH : Nat)
    (hl40 : s.locals 40 = some (.int u64 yy))
    (hl16 : s.locals 16 = some (.int u64 mcuH)) :
    EvE Gen.prog s (loopCondOf loop6Body) (boolVal (decide (yy < mcuH))) := by
  dsimp [loopCondOf, loop6Body]
  exact EvE.bin (EvE.var hl40) (EvE.var hl16) (bin_u64_lt yy mcuH)


def jpegRowPixelInv (ctx : JpegCtx) (dj : DJ) (bx row yy py : Nat)
    (out0 : List UInt8) (s : State) (inv : JpegRowInv ctx dj bx row yy out0 s)
    (hyylt : yy < ctx.st.maxV * 8) (hpylt : py < ctx.st.height)
    (hpydef : py = row * (ctx.st.maxV * 8) + yy) :
    JpegPixelInv ctx dj bx row yy 0 out0 (mcuRowSet41 s py) := by
  let s1 := mcuRowSet42 s py
  let s2 := mcuRowSet41 s py
  have hg1 : JpegGlobal ctx s1 := by
    have h := JpegGlobal.upd_locals ctx s inv.g 42 (.int ⟨64, false⟩ py) (Or.inr (by omega))
    simpa [s1, mcuRowSet42] using h
  have hg2 : JpegGlobal ctx s2 := by
    have h := JpegGlobal.upd_locals ctx s1 hg1 41 (.int ⟨64, false⟩ 0) (Or.inr (by omega))
    simpa [s2, s1, mcuRowSet41, mcuRowSet42] using h
  refine {
    g := hg2
    hdec := by simpa [s2, s1, mcuRowSet41, mcuRowSet42, Locals.upd] using inv.hdec
    hdeclen := inv.hdeclen
    hl19 := by simpa [s2, s1, mcuRowSet41, mcuRowSet42, Locals.upd] using inv.hl19
    hl20 := by simpa [s2, s1, mcuRowSet41, mcuRowSet42, Locals.upd] using inv.hl20
    hl40 := by simpa [s2, s1, mcuRowSet41, mcuRowSet42, Locals.upd] using inv.hl40
    hl41 := by simp [s2, s1, mcuRowSet41, mcuRowSet42, Locals.upd]
    hl42 := by
      have : s2.locals 42 = some (.int ⟨64, false⟩ py) := by
        simp [s2, s1, mcuRowSet41, mcuRowSet42, Locals.upd]
      simpa [hpydef, s2, s1, mcuRowSet41, mcuRowSet42] using this
    hout := by simpa [s2, s1, mcuRowSet41, mcuRowSet42, Locals.upd] using inv.hout
    houtlen := inv.houtlen
    hxxle := by omega
    hyylt := hyylt
    hbxlt := inv.hbxlt
    hrowlt := inv.hrowlt
    hpylt := by simpa [hpydef] using hpylt
  }


/-- Exact loop-6 run from a concrete row invariant. -/
theorem jpegRow_loop_exact (ctx : JpegCtx) (dj : DJ) (bx row yy : Nat)
    (out0 : List UInt8) (s : State)
    (inv : JpegRowInv ctx dj bx row yy out0 s) :
    ∃ sF : State,
      ExS Gen.prog s Gen.ni_jpeg_decode_into_loop6 .normal sF ∧
      JpegRowDone ctx dj bx row yy out0 sF := by
  let Motive : Nat → Prop := fun d =>
    ∀ (out0 : List UInt8) (yy : Nat) (s : State),
      yy + d = ctx.st.maxV * 8 →
      JpegRowInv ctx dj bx row yy out0 s →
      ∃ sF : State,
        ExS Gen.prog s Gen.ni_jpeg_decode_into_loop6 .normal sF ∧
        JpegRowDone ctx dj bx row yy out0 sF
  have hmain : ∀ d, Motive d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro out0 yy s hyd inv
      let mcuH := ctx.st.maxV * 8
      let mcuW := ctx.st.maxH * 8
      let py := row * mcuH + yy
      have hmcuH_l : mcuH = ctx.st.maxV * 8 := rfl
      have hmcuW_l : mcuW = ctx.st.maxH * 8 := rfl
      have hpy_l : py = row * mcuH + yy := rfl
      have hmcuHpos : 0 < mcuH := by
        have := ctx.hLayout.maxV_pos; omega
      have hmcuWpos : 0 < mcuW := by
        have := ctx.hLayout.maxH_pos; omega
      have hmaxVle2 : ctx.st.maxV ≤ 2 := ctx.hLayout.maxV_le2
      have hmcuHle16 : mcuH ≤ 16 := by omega
      have hheight32 : ctx.st.height < 4294967296 := ctx.hInfoM.height32
      have hwidth32 : ctx.st.width < 4294967296 := ctx.hInfoM.width32
      have hstrpos : 0 < ctx.st.width * ctx.st.channels := ctx.hLayout.stride_pos
      have hmcuYle : (ctx.st.height + mcuH - 1) / mcuH ≤ ctx.st.height := by
        refine (Nat.div_le_iff_le_mul_add_pred hmcuHpos).2 ?_
        have hle : ctx.st.height ≤ mcuH * ctx.st.height := by
          calc ctx.st.height = 1 * ctx.st.height := by ring
            _ ≤ mcuH * ctx.st.height := Nat.mul_le_mul_right _ (by omega)
        rw [hmcuH_l] at hle ⊢
        omega
      have hrowltH : row < ctx.st.height :=
        lt_of_lt_of_le (by simpa [mcuH] using inv.hrowlt) hmcuYle
      have hrowm36 : row * mcuH < 2 ^ 36 := by
        have h1 : row * mcuH ≤ (ctx.st.height - 1) * 16 :=
          Nat.mul_le_mul (by omega) hmcuHle16
        have h2 : (ctx.st.height - 1) * 16 < 2 ^ 36 := by
          have : ctx.st.height - 1 < 4294967296 := by omega
          nlinarith
        omega
      have hpy64 : py < 2 ^ 64 := by
        have hyyle16 : yy ≤ 16 := by
          have := inv.hyyle; omega
        have : py < 2 ^ 36 + 16 := by
          have h1 : row * mcuH + yy < 2 ^ 36 + 16 := by omega
          simpa [py, mcuH] using h1
        omega
      by_cases hd0 : d = 0
      · subst d
        have hyyeq : yy = ctx.st.maxV * 8 := by omega
        have hcond : EvE Gen.prog s (loopCondOf loop6Body) (boolVal false) := by
          have hc := jpegLoop6_cond s yy mcuH inv.hl40 (by simpa [mcuH] using inv.g.hl16)
          rw [show decide (yy < mcuH) = false by simp [hyyeq, mcuH]] at hc
          exact hc
        have hbody : ExS Gen.prog s loop6Body .brk s := by
          rw [loop6Body_shape]
          exact ExS.ite hcond (truthy_boolVal false) ExS.brk
        have hloop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop6 .normal s := by
          rw [loop6_body_eq]
          exact ExS.loop_brk hbody
        refine ⟨s, hloop, ?_⟩
        refine ⟨inv.g, inv.hdec, inv.hdeclen, inv.hl19, inv.hl20, ?_⟩
        have h0 : ctx.st.maxV * 8 - yy = 0 := by omega
        have hfx : jpegYSFixed ctx.st dj row bx (ctx.st.maxV * 8 - yy) yy out0 = out0 := by
          simp [jpegYSFixed, h0]
        simpa [hfx] using inv.hout
      · have hydlt : yy < mcuH := by omega
        have hyylt : yy < ctx.st.maxV * 8 := by simpa [mcuH] using hydlt
        have hcondTrue : EvE Gen.prog s (loopCondOf loop6Body) (boolVal true) := by
          have hc := jpegLoop6_cond s yy mcuH inv.hl40 (by simpa [mcuH] using inv.g.hl16)
          simpa [hydlt] using hc
        have hEvPy : EvE Gen.prog s loop6PyExpr (.int u64 py) := by
          dsimp [loop6PyExpr]
          have hmulrow : row * (ctx.st.maxV * 8) < 2 ^ 64 := by
            have h : row * mcuH < 2 ^ 64 := by omega
            simpa [mcuH] using h
          have hsum : row * (ctx.st.maxV * 8) + yy < 2 ^ 64 := by
            have h1 : row * (ctx.st.maxV * 8) < 2 ^ 36 := by simpa [mcuH] using hrowm36
            have h2 : yy < 16 := by omega
            omega
          refine EvE.bin
            (EvE.bin (EvE.var inv.hl20)
              (EvE.var (by simpa [mcuH] using inv.g.hl16))
              (by simpa [mcuH] using bin_u64_mul row (ctx.st.maxV * 8) hmulrow))
            (EvE.var inv.hl40) ?_
          simpa [py, mcuH] using
            (bin_u64_add (row * (ctx.st.maxV * 8)) yy hsum)
        let s1 := mcuRowSet42 s py
        let s2 := mcuRowSet41 s py
        have hSet42 : ExS Gen.prog s (.set 42 loop6PyExpr) .normal s1 := by
          simpa [s1, mcuRowSet42] using (ExS.set hEvPy (p := Gen.prog) (s := s) (i := 42))
        by_cases hpylt : py < ctx.st.height
        · -- normal pixel row
          have hloc42_s1 : s1.locals 42 = some (.int u64 py) := by
            simp [s1, mcuRowSet42]
          have hcmpFalse : EvE Gen.prog s1
              (.bin .ge (some u64) (.var 42) (.cast u64 (.var 10))) (boolVal false) := by
            refine EvE.bin (EvE.var hloc42_s1)
              (EvE.cast (EvE.var inv.g.hl10) (u32_u64_cast ctx.st.height hheight32)) ?_
            have hpyexpr : py = row * (ctx.st.maxV * 8) + yy := by simp [py, mcuH]
            simpa [hpyexpr] using (bin_u64_ge_false py ctx.st.height hpylt)
          have hSkip : ExS Gen.prog s1
              (.ite (.bin .ge (some u64) (.var 42) (.cast u64 (.var 10))) .brk .skip)
              .normal s1 :=
            ExS.ite hcmpFalse (truthy_boolVal false) ExS.skip
          have hSet41 : ExS Gen.prog s1
              (.set 41 (.cast u64 (.const (.int u32 0)))) .normal s2 := by
            have hcast : EvE Gen.prog s1 (.cast u64 (.const (.int u32 0))) (.int u64 0) :=
              EvE.cast (loop5_ev_const_u32_zero s1) (u32_u64_cast 0 (by norm_num))
            exact ExS.set hcast
          have hPixInv : JpegPixelInv ctx dj bx row yy 0 out0 s2 := by
            have h := jpegRowPixelInv ctx dj bx row yy py out0 s inv hyylt hpylt
              (by simp [py, mcuH])
            simpa [s2] using h
          obtain ⟨s3, hLoop5, hPixDone⟩ := jpegPixel_loop_exact ctx dj bx row yy 0 out0 s2 hPixInv
          have hThen : ExS Gen.prog s loop6Then .normal s3 := by
            simpa [loop6Then] using
              ExS.seq hSet42 (ExS.seq hSkip (ExS.seq hSet41 hLoop5))
          have hBody : ExS Gen.prog s loop6Body .normal s3 := by
            rw [loop6Body_shape]
            exact ExS.ite hcondTrue (truthy_boolVal true) hThen
          have hInc : ExS Gen.prog s3 loop6Step .normal
              { s3 with locals := s3.locals.upd 40 (.int ⟨64, false⟩ (yy + 1)) } := by
            apply loop6_inc_exs s3 yy hPixDone.hl40
            omega
          let out1 := jpegXSFixed ctx.st dj bx yy py (ctx.st.maxH * 8) 0 out0
          have hout1 : s3.mem ctx.p.outPtr = some out1 := by
            have h := hPixDone.hout
            -- h : some (jpegXSFixed ... (maxH*8 - 0) 0 out0)
            simpa [out1, py, mcuH] using h
          have hlen1 : out1.length = out0.length := by
            dsimp [out1]
            exact jpegXSFixed_length ctx.st dj bx yy py (ctx.st.maxH * 8) 0 out0
          let sNext := { s3 with locals := s3.locals.upd 40 (.int ⟨64, false⟩ (yy + 1)) }
          have hInvN : JpegRowInv ctx dj bx row (yy + 1) out1 sNext := by
            have hg : JpegGlobal ctx sNext := by
              have h := JpegGlobal.upd_locals ctx s3 hPixDone.g 40
                (.int ⟨64, false⟩ (yy + 1)) (Or.inr (by omega))
              simpa [sNext] using h
            refine ⟨hg, ?_, hPixDone.hdeclen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simpa [sNext, Locals.upd] using hPixDone.hdec
            · simpa [sNext, Locals.upd] using hPixDone.hl19
            · simpa [sNext, Locals.upd] using hPixDone.hl20
            · simp [sNext]
            · simpa [sNext, Locals.upd] using hout1
            · rw [hlen1]; exact inv.houtlen
            · omega
            · exact inv.hbxlt
            · exact inv.hrowlt
            · exact inv.hheightpos
          have hyn : yy + 1 + (d - 1) = ctx.st.maxV * 8 := by omega
          obtain ⟨sF, hF, hDone⟩ := ih (d - 1) (by omega) out1 (yy + 1) sNext hyn hInvN
          have hfixrow : jpegYSFixed ctx.st dj row bx (ctx.st.maxV * 8 - yy) yy out0 =
              jpegYSFixed ctx.st dj row bx (ctx.st.maxV * 8 - (yy + 1)) (yy + 1) out1 := by
            have hd : ctx.st.maxV * 8 - yy = (ctx.st.maxV * 8 - (yy + 1)) + 1 := by omega
            have hnot : ¬ row * (ctx.st.maxV * 8) + yy ≥ ctx.st.height := by
              have : py = row * (ctx.st.maxV * 8) + yy := by simp [py, mcuH]
              omega
            rw [hd]
            simp [jpegYSFixed, hnot, out1, py, mcuH]
          have hLoop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop6 .normal sF := by
            rw [loop6_body_eq]
            exact ExS.loop_next hBody (Or.inl rfl) hInc
              (by simpa [loop6_body_eq] using hF)
          refine ⟨sF, hLoop, ⟨hDone.g, hDone.hdec, hDone.hdeclen, hDone.hl19, hDone.hl20, ?_⟩⟩
          rw [hfixrow]; exact hDone.hout
        · -- early row break (py >= height)
          have hloc42_s1 : s1.locals 42 = some (.int u64 py) := by
            simp [s1, mcuRowSet42]
          have hcmpTrue : EvE Gen.prog s1
              (.bin .ge (some u64) (.var 42) (.cast u64 (.var 10))) (boolVal true) := by
            refine EvE.bin (EvE.var hloc42_s1)
              (EvE.cast (EvE.var inv.g.hl10) (u32_u64_cast ctx.st.height hheight32)) ?_
            have hpyexpr : py = row * (ctx.st.maxV * 8) + yy := by simp [py, mcuH]
            simpa [hpyexpr] using (bin_u64_ge_true py ctx.st.height (by omega))
          have hbrkStmt : ExS Gen.prog s1
              (.ite (.bin .ge (some u64) (.var 42) (.cast u64 (.var 10))) .brk .skip)
              .brk s1 :=
            ExS.ite hcmpTrue (truthy_boolVal true) ExS.brk
          have hThenBrk : ExS Gen.prog s loop6Then .brk s1 := by
            simpa [loop6Then] using ExS.seq hSet42 (ExS.seq_brk hbrkStmt)
          have hBodyBrk : ExS Gen.prog s loop6Body .brk s1 := by
            rw [loop6Body_shape]
            exact ExS.ite hcondTrue (truthy_boolVal true) hThenBrk
          have hLoop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop6 .normal s1 := by
            rw [loop6_body_eq]
            exact ExS.loop_brk hBodyBrk
          have hgB : JpegGlobal ctx s1 := by
            have h := JpegGlobal.upd_locals ctx s inv.g 42 (.int ⟨64, false⟩ py) (Or.inr (by omega))
            simpa [s1, mcuRowSet42] using h
          have hspec : jpegYSFixed ctx.st dj row bx (ctx.st.maxV * 8 - yy) yy out0 = out0 := by
            have hd : ctx.st.maxV * 8 - yy = (ctx.st.maxV * 8 - yy - 1) + 1 := by omega
            have hge : row * (ctx.st.maxV * 8) + yy ≥ ctx.st.height := by
              have : py = row * (ctx.st.maxV * 8) + yy := by simp [py, mcuH]
              omega
            rw [hd]
            simp [jpegYSFixed, hge]
          refine ⟨s1, hLoop, ⟨hgB, ?_, inv.hdeclen, ?_, ?_, ?_⟩⟩
          · simpa [s1, mcuRowSet42, Locals.upd] using inv.hdec
          · simpa [s1, mcuRowSet42, Locals.upd] using inv.hl19
          · simpa [s1, mcuRowSet42, Locals.upd] using inv.hl20
          · rw [hspec]; simpa [s1, mcuRowSet42, Locals.upd] using inv.hout
  have hyyle := inv.hyyle
  exact hmain (ctx.st.maxV * 8 - yy) out0 yy s (by omega) inv


def mcuSet40 (s : State) : State :=
  { s with locals := s.locals.upd 40 (.int ⟨64, false⟩ 0) }

/-- Invariant of the MCU-column loop (loop 7).  The decoded buffer at the
    current column is not part of the state invariant; the component loop
    supplies it as a callback so that this wrapper is independent of the
    block-level refinement interface. -/
structure JpegColumnInv (ctx : JpegCtx) (bx row : Nat) (out0 : List UInt8)
    (s : State) : Type where
  g : JpegGlobal ctx s
  hl19 : s.locals 19 = some (.int ⟨64, false⟩ bx)
  hl20 : s.locals 20 = some (.int ⟨64, false⟩ row)
  hout : s.mem ctx.p.outPtr = some out0
  houtlen : out0.length = ctx.st.width * ctx.st.channels * ctx.st.height
  hrowlt : row < (ctx.st.height + ctx.st.maxV * 8 - 1) / (ctx.st.maxV * 8)
  hheightpos : 0 < ctx.st.height

/-- Postcondition of the MCU-column loop. -/
structure JpegColumnDone (ctx : JpegCtx) (row : Nat) (outF : List UInt8)
    (s : State) : Prop where
  g : JpegGlobal ctx s
  hl20 : s.locals 20 = some (.int ⟨64, false⟩ row)
  hout : s.mem ctx.p.outPtr = some outF
  houtlen : outF.length = ctx.st.width * ctx.st.channels * ctx.st.height

/-- Exact loop-7 wrapper, parameterized by the concrete component-loop run
    (`hMcuRun`).  The loop extracts the row invariant, runs loop 6, and
    increments the column counter. -/
theorem jpegColumn_loop_exact (ctx : JpegCtx) (bx0 row : Nat)
    (out0 : List UInt8) (s0 : State)
    (inv : JpegColumnInv ctx bx0 row out0 s0)
    (hbx0le : bx0 ≤ (ctx.st.width + ctx.st.maxH * 8 - 1) / (ctx.st.maxH * 8))
    (hMcuRun : ∀ (bx row : Nat) (out0 : List UInt8) (sA : State),
      bx < (ctx.st.width + ctx.st.maxH * 8 - 1) / (ctx.st.maxH * 8) →
      row < (ctx.st.height + ctx.st.maxV * 8 - 1) / (ctx.st.maxV * 8) →
      0 < ctx.st.height →
      sA.locals 21 = some (.int ⟨8, false⟩ 0) →
      JpegGlobal ctx sA →
      sA.locals 19 = some (.int ⟨64, false⟩ bx) →
      sA.locals 20 = some (.int ⟨64, false⟩ row) →
      sA.mem ctx.p.outPtr = some out0 →
      out0.length = ctx.st.width * ctx.st.channels * ctx.st.height →
      ∃ (dj1 : DJ) (sB : State),
        ExS Gen.prog sA Gen.ni_jpeg_decode_into_loop3 .normal sB ∧
        Nonempty (JpegRowInv ctx dj1 bx row 0 out0 (mcuSet40 sB))) :
    ∃ (outF : List UInt8) (sF : State),
      ExS Gen.prog s0 Gen.ni_jpeg_decode_into_loop7 .normal sF ∧
      JpegColumnDone ctx row outF sF := by
  let mcuX := (ctx.st.width + ctx.st.maxH * 8 - 1) / (ctx.st.maxH * 8)
  let Motive : Nat → Prop := fun d =>
    ∀ (out0 : List UInt8) (bx : Nat) (s : State),
      bx + d = mcuX →
      JpegColumnInv ctx bx row out0 s →
      ∃ (outF : List UInt8) (sF : State),
        ExS Gen.prog s Gen.ni_jpeg_decode_into_loop7 .normal sF ∧
        JpegColumnDone ctx row outF sF
  have hmain : ∀ d, Motive d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro out0 bx s hxd inv
      have hmcuXpos : 0 < ctx.st.maxH * 8 := by
        have := ctx.hLayout.maxH_pos; omega
      have hwidth32 : ctx.st.width < 4294967296 := ctx.hInfoM.width32
      by_cases hd0 : d = 0
      · subst d
        have hbxeq : bx = mcuX := by omega
        have hcond : EvE Gen.prog s (loopCondOf loop7Body) (boolVal false) := by
          dsimp [loopCondOf, loop7Body]
          refine EvE.bin (EvE.var inv.hl19) (EvE.var inv.g.hl17) ?_
          rw [bin_u64_lt]
          simp [hbxeq, mcuX]
        have hbody : ExS Gen.prog s loop7Body .brk s := by
          rw [loop7Body_shape]
          exact ExS.ite hcond (truthy_boolVal false) ExS.brk
        have hloop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop7 .normal s := by
          rw [loop7_body_eq]
          exact ExS.loop_brk hbody
        exact ⟨out0, s, hloop, ⟨inv.g, inv.hl20, inv.hout, inv.houtlen⟩⟩
      · have hbxlt : bx < mcuX := by omega
        have hcondTrue : EvE Gen.prog s (loopCondOf loop7Body) (boolVal true) := by
          dsimp [loopCondOf, loop7Body]
          refine EvE.bin (EvE.var inv.hl19) (EvE.var inv.g.hl17) ?_
          rw [bin_u64_lt]
          simp [hbxlt, mcuX]
        -- set local 21 = 0
        have hc0u8 : evalCast u8 (.int u32 0) = .ok (.int u8 0) := by
          simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
        let sA := { s with locals := s.locals.upd 21 (.int ⟨8, false⟩ 0) }
        have hSet21 : ExS Gen.prog s
            (.set 21 (.cast u8 (.const (.int u32 0)))) .normal sA := by
          apply ExS.set
          exact EvE.cast (loop5_ev_const_u32_zero s) hc0u8
        have hgA : JpegGlobal ctx sA := by
          have h := JpegGlobal.upd_locals ctx s inv.g 21 (.int ⟨8, false⟩ 0) (Or.inr (by omega))
          simpa [sA] using h
        have hl21A : sA.locals 21 = some (.int ⟨8, false⟩ 0) := by simp [sA]
        have hl19A : sA.locals 19 = some (.int ⟨64, false⟩ bx) := by
          simpa [sA, Locals.upd] using inv.hl19
        have hl20A : sA.locals 20 = some (.int ⟨64, false⟩ row) := by
          simpa [sA, Locals.upd] using inv.hl20
        have houtA : sA.mem ctx.p.outPtr = some out0 := by simpa [sA] using inv.hout
        obtain ⟨dj1, sB, hLoop3, hRowInvC⟩ :=
          hMcuRun bx row out0 sA hbxlt inv.hrowlt inv.hheightpos hl21A hgA hl19A hl20A houtA inv.houtlen
        rcases hRowInvC with ⟨hRowInvC'⟩
        let sC := mcuSet40 sB
        have hc64 : evalCast u64 (.int u32 0) = .ok (.int u64 0) := u32_u64_cast 0 (by norm_num)
        have hSet40 : ExS Gen.prog sB
            (.set 40 (.cast u64 (.const (.int u32 0)))) .normal sC := by
          apply ExS.set
          exact EvE.cast (loop5_ev_const_u32_zero sB) hc64
        have hRowInvC'' : JpegRowInv ctx dj1 bx row 0 out0 sC := hRowInvC'
        obtain ⟨sD, hLoop6, hRowDone⟩ :=
          jpegRow_loop_exact ctx dj1 bx row 0 out0 sC hRowInvC'
        let out1 := jpegYSFixed ctx.st dj1 row bx (ctx.st.maxV * 8) 0 out0
        have hout1 : sD.mem ctx.p.outPtr = some out1 := by
          have h := hRowDone.hout
          -- fuel is maxV*8 - 0
          simpa [out1] using h
        have hbxsmall : bx + 1 < 18446744073709551616 := by
          have hmcuXle : mcuX ≤ ctx.st.width := by
            refine (Nat.div_le_iff_le_mul_add_pred hmcuXpos).2 ?_
            have hle : ctx.st.width ≤ ctx.st.maxH * 8 * ctx.st.width := by
              calc ctx.st.width = 1 * ctx.st.width := by ring
                _ ≤ ctx.st.maxH * 8 * ctx.st.width := Nat.mul_le_mul_right _ (by omega)
            omega
          have := lt_of_lt_of_le hbxlt hmcuXle
          omega
        have hInc : ExS Gen.prog sD loop7Step .normal
            { sD with locals := sD.locals.upd 19 (.int ⟨64, false⟩ (bx + 1)) } :=
          loop7_inc_exs sD bx hRowDone.hl19 hbxsmall
        let sNext := { sD with locals := sD.locals.upd 19 (.int ⟨64, false⟩ (bx + 1)) }
        have hInvNext : JpegColumnInv ctx (bx + 1) row out1 sNext := by
          have hg : JpegGlobal ctx sNext := by
            have h := JpegGlobal.upd_locals ctx sD hRowDone.g 19
              (.int ⟨64, false⟩ (bx + 1)) (Or.inr (by omega))
            simpa [sNext] using h
          refine ⟨hg, ?_, ?_, ?_, ?_, inv.hrowlt, inv.hheightpos⟩
          · simp [sNext]
          · simpa [sNext, Locals.upd] using hRowDone.hl20
          · simpa [sNext, Locals.upd] using hout1
          · rw [show out1.length = out0.length from by
              dsimp [out1]; exact jpegYSFixed_length ctx.st dj1 row bx (ctx.st.maxV * 8) 0 out0]
            exact inv.houtlen
        have hxdnext : bx + 1 + (d - 1) = mcuX := by omega
        obtain ⟨outF, sF, hRec, hDone⟩ := ih (d - 1) (by omega) out1 (bx + 1) sNext hxdnext hInvNext
        have hThen : ExS Gen.prog s loop7Then .normal sD := by
          exact loop7_step_exs s sA sB sC sD hSet21 hLoop3 hSet40 hLoop6
        have hBody : ExS Gen.prog s loop7Body .normal sD := by
          rw [loop7Body_shape]
          exact ExS.ite hcondTrue (truthy_boolVal true) hThen
        have hLoop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop7 .normal sF := by
          rw [loop7_body_eq]
          exact ExS.loop_next hBody (Or.inl rfl) hInc (by simpa [loop7_body_eq] using hRec)
        exact ⟨outF, sF, hLoop, hDone⟩
  exact hmain (mcuX - bx0) out0 bx0 s0 (by omega) inv

end NANO.C.Proofs
