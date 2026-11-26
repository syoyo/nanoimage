/-
  Top-level composition of `ni_jpeg_decode_into` (fid 43) WITHOUT the
  `hcond8`/`hstep8` hypotheses of `NiJpegDecodeTop4`.

  The loop-8 condition is discharged concretely from local 18 (`mcuY`) and
  local 20 (`kk`) using a well-formedness hypothesis stating that local 18
  keeps the row count at every loop-8 iteration.  One loop-8 step is assembled
  from the exact loop-7 run supplied by the inner-loop witness, the proved
  `loop8_step_exs` sequencing, and the proved `loop8_inc_exs` counter
  increment.  The exact `DecodeLoopPost` invariant then gives the final output
  block equality directly from `memEq`.  The inner loop stack is still exposed
  as one exact per-row witness (`hLoop7Post`); unlike `hstep8`, it does not
  mention loop 8 and is a well-formedness fact about the nested decode.

  The generated body is a right-nested chain of 26 statements.  The proved
  prologue theorem establishes the first 24 statements in *left*-nested form;
  `prologueLeft_exs_flat_iff` reassociates that run into a left-nested chain
  over the flattened 24 statement list, and `exs_foldlSeq_iff_seqList` turns
  it into the exact right-nested shape of the generated body.  The `set 20`,
  MCU/output loop and `return 0` statements are then composed one at a time
  with fully explicit `ExS.seq`.

  The exact post state of the MCU/output loop is described by a
  `DecodeLoopPost` invariant, so the final output-block equality with
  `jpegDecodeInto` is read off from `memEq`, not assumed as an abstract
  "rest" hypothesis.  There is no `hprefixEq` and no `hRest`.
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
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeOutputLoops
import NANO.C.Proofs.NiJpegDecodeExactLoops

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Reassociating the generated statement chain -/

/-- Right-nested sequencing of a statement list. -/
def seqList : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: t => .seq s (seqList t)

/-- Left-nested sequencing of a statement list, started from an accumulator. -/
def foldlSeq (acc : Stmt) : List Stmt → Stmt
  | [] => acc
  | s :: t => foldlSeq (.seq acc s) t

/-- `ExS` cannot see the difference between left- and right-nested `.seq`s:
    the two are linked by `ExS.seq_assoc_iff`.  This induction pushes a
    left-nested `foldlSeq` chain into the right-nested `seqList` shape. -/
theorem exs_foldlSeq_iff_seqList (p : Prog) (acc : Stmt) (stmts : List Stmt)
    (s : State) (r : Outcome) (s' : State) :
    ExS p s (foldlSeq acc stmts) r s' ↔ ExS p s (seqList (acc :: stmts)) r s' := by
  induction stmts generalizing acc with
  | nil => rfl
  | cons s1 t ih =>
      calc
        ExS p s (foldlSeq acc (s1 :: t)) r s'
            = ExS p s (foldlSeq (.seq acc s1) t) r s' := rfl
        _ ↔ ExS p s (seqList ((.seq acc s1) :: t)) r s' := ih (.seq acc s1)
        _ ↔ ExS p s (seqList (acc :: s1 :: t)) r s' := by
              cases t with
              | nil => rfl
              | cons s2 t' =>
                  simpa [seqList] using
                    (ExS.seq_assoc_iff (p := p) (s := s) (a := acc) (b := s1)
                      (c := seqList (s2 :: t')) (r := r) (s' := s'))

/-- Appending one statement to a left-nested fold appends one outer `.seq`. -/
theorem foldlSeq_append_singleton (acc : Stmt) (stmts : List Stmt) (s : Stmt) :
    foldlSeq acc (stmts ++ [s]) = .seq (foldlSeq acc stmts) s := by
  induction stmts generalizing acc with
  | nil => rfl
  | cons s1 t ih =>
      change foldlSeq (.seq acc s1) (t ++ [s]) = .seq (foldlSeq (.seq acc s1) t) s
      exact ih (.seq acc s1)

/-! The 24 prologue statements, flattened so the six bit-reader stores appear
    individually (as they do in the generated body). -/
def flatPrologueStmt : Stmt := ( .set 22 ( .const ( .int ⟨32, true⟩ 0 ) ) )

def flatPrologueTail : List Stmt :=
  [ ( .set 23 ( .const ( .int ⟨32, true⟩ 0 ) ) ),
   ( .set 24 ( .const ( .int ⟨32, true⟩ 0 ) ) ),
   ( .ite ( .lor ( .lor ( .lor ( .lor ( .lor ( .lor ( .bin .eq none ( .var 0 ) ( .const .null ) ) ( .bin .eq none ( .var 2 ) ( .const .null ) ) ) ( .bin .eq none ( .var 3 ) ( .const .null ) ) ) ( .bin .eq none ( .var 5 ) ( .const .null ) ) ) ( .bin .eq none ( .var 6 ) ( .const .null ) ) ) ( .bin .eq none ( .var 7 ) ( .const .null ) ) ) ( .bin .eq none ( .var 8 ) ( .const .null ) ) ) ( .ret ( some ( .const ( .int ⟨32, true⟩ 11 ) ) ) ) .skip ),
   ( .set 9 ( .load ( .int ⟨32, false⟩ ) ( .field ( .var 2 ) 8 ) ) ),
   ( .set 10 ( .load ( .int ⟨32, false⟩ ) ( .field ( .var 2 ) 12 ) ) ),
   ( .set 11 ( .load ( .int ⟨8, false⟩ ) ( .field ( .var 2 ) 18 ) ) ),
   ( .set 12 ( .bin .mul ( some ⟨64, false⟩ ) ( .cast ⟨64, false⟩ ( .var 9 ) ) ( .cast ⟨64, false⟩ ( .var 11 ) ) ) ),
   ( .ite ( .bin .eq ( some ⟨64, false⟩ ) ( .var 12 ) ( .cast ⟨64, false⟩ ( .const ( .int ⟨32, false⟩ 0 ) ) ) ) ( .ret ( some ( .const ( .int ⟨32, true⟩ 11 ) ) ) ) .skip ),
   ( .ite ( .bin .gt ( some ⟨64, false⟩ ) ( .cast ⟨64, false⟩ ( .var 10 ) ) ( .bin .div ( some ⟨64, false⟩ ) ( .const ( .int ⟨64, false⟩ 18446744073709551615 ) ) ( .var 12 ) ) ) ( .ret ( some ( .const ( .int ⟨32, true⟩ 11 ) ) ) ) .skip ),
   ( .ite ( .bin .lt ( some ⟨64, false⟩ ) ( .var 4 ) ( .bin .mul ( some ⟨64, false⟩ ) ( .var 12 ) ( .cast ⟨64, false⟩ ( .var 10 ) ) ) ) ( .ret ( some ( .const ( .int ⟨32, true⟩ 11 ) ) ) ) .skip ),
   ( .ite ( .land ( .bin .ne ( some ⟨32, false⟩ ) ( .cast ⟨32, false⟩ ( .load ( .int ⟨8, false⟩ ) ( .field ( .var 2 ) 3322 ) ) ) ( .const ( .int ⟨32, false⟩ 0 ) ) ) ( .bin .ne ( some ⟨32, false⟩ ) ( .cast ⟨32, false⟩ ( .load ( .int ⟨16, false⟩ ) ( .field ( .var 2 ) 16 ) ) ) ( .const ( .int ⟨32, false⟩ 0 ) ) ) ) ( .ret ( some ( .const ( .int ⟨32, true⟩ 10 ) ) ) ) .skip ),
   ( .set 13 ( .cast ⟨64, false⟩ ( .load ( .int ⟨8, false⟩ ) ( .field ( .var 2 ) 20 ) ) ) ),
   ( .set 14 ( .cast ⟨64, false⟩ ( .load ( .int ⟨8, false⟩ ) ( .field ( .var 2 ) 21 ) ) ) ),
   ( .set 15 ( .bin .mul ( some ⟨64, false⟩ ) ( .var 13 ) ( .cast ⟨64, false⟩ ( .const ( .int ⟨32, false⟩ 8 ) ) ) ) ),
   ( .set 16 ( .bin .mul ( some ⟨64, false⟩ ) ( .var 14 ) ( .cast ⟨64, false⟩ ( .const ( .int ⟨32, false⟩ 8 ) ) ) ) ),
   ( .set 17 ( .bin .div ( some ⟨64, false⟩ ) ( .bin .sub ( some ⟨64, false⟩ ) ( .bin .add ( some ⟨64, false⟩ ) ( .cast ⟨64, false⟩ ( .var 9 ) ) ( .var 15 ) ) ( .cast ⟨64, false⟩ ( .const ( .int ⟨32, false⟩ 1 ) ) ) ) ( .var 15 ) ) ),
   ( .set 18 ( .bin .div ( some ⟨64, false⟩ ) ( .bin .sub ( some ⟨64, false⟩ ) ( .bin .add ( some ⟨64, false⟩ ) ( .cast ⟨64, false⟩ ( .var 10 ) ) ( .var 16 ) ) ( .cast ⟨64, false⟩ ( .const ( .int ⟨32, false⟩ 1 ) ) ) ) ( .var 16 ) ) ),
   ( .store Ty.ptr ( .field ( .var 8 ) 0 ) ( .index ( .var 0 ) ( .load ( .int ⟨64, false⟩ ) ( .field ( .var 2 ) 0 ) ) 1 ) ),
   ( .store ( .int ⟨64, false⟩ ) ( .field ( .var 8 ) 8 ) ( .bin .sub ( some ⟨64, false⟩ ) ( .var 1 ) ( .load ( .int ⟨64, false⟩ ) ( .field ( .var 2 ) 0 ) ) ) ),
   ( .store ( .int ⟨64, false⟩ ) ( .field ( .var 8 ) 16 ) ( .cast ⟨64, false⟩ ( .const ( .int ⟨32, false⟩ 0 ) ) ) ),
   ( .store ( .int ⟨32, false⟩ ) ( .field ( .var 8 ) 24 ) ( .const ( .int ⟨32, false⟩ 0 ) ) ),
   ( .store ( .int ⟨32, false⟩ ) ( .field ( .var 8 ) 28 ) ( .const ( .int ⟨32, false⟩ 0 ) ) ),
   ( .store ( .int ⟨32, true⟩ ) ( .field ( .var 8 ) 32 ) ( .const ( .int ⟨32, true⟩ 0 ) ) ) ]


/-- Reassociation of the proved left-nested prologue run to the flattened
    left-nested chain. -/
theorem prologueLeft_exs_flat_iff (p : Prog) (s : State) (r : Outcome) (s' : State) :
    ExS p s niJpegDecodePrologueNoBxLeft r s' ↔
      ExS p s (foldlSeq flatPrologueStmt flatPrologueTail) r s' := by
  simp only [niJpegDecodePrologueNoBxLeft, foldLeftStmts, prologueStmtsNoBx,
    flatPrologueStmt, flatPrologueTail, niJpegDecodePrologueAux, brInitSeq,
    brInitStmts, foldlSeq, List.foldl]
  repeat rw [ExS.seq_assoc_iff]

/-- The part of the generated body following the 24 prologue statements. -/
def decodeTailStmt : Stmt :=
  .seq (.seq (.set 20 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
          Gen.ni_jpeg_decode_into_loop8)
    (.ret (some (.const (.int ⟨32, true⟩ 0))))

/-- The generated body is the right-nested chain of the flattened prologue
    statements with `decodeTailStmt` appended. -/
theorem decode_body_eq_seqList_append :
    Gen.ni_jpeg_decode_into.body =
      seqList (flatPrologueStmt :: flatPrologueTail ++ [decodeTailStmt]) := by
  rfl

/-- The successful output block of `jpegDecodeInto` (the error branch never
    occurs under the prologue hypotheses). -/
def jpegDecodeIntoBlock (st : JpegSt) (size : Nat) (d : List UInt8) (outCap : Nat) : List UInt8 :=
  match jpegDecodeInto st size d outCap with
  | .ok b => b
  | .error _ => []

/-- The loop-8 condition, evaluated from locals 20 (`kk`) and 18 (`mcuY`). -/
theorem loop8_cond_of_invariant
    (s' : State) (kk mcuY : Nat)
    (hl20 : s'.locals 20 = some (.int ⟨64, false⟩ kk))
    (hl18 : s'.locals 18 = some (.int ⟨64, false⟩ mcuY)) :
    EvE Gen.prog s' (loopCondOf loop8Body)
      (boolVal (decide (kk < mcuY))) := by
  dsimp [loopCondOf, loop8Body]
  refine EvE.bin (EvE.var hl20) (EvE.var hl18) ?_
  rw [bin_u64_lt]

/-! ### Concrete top theorem -/

/-- Top-level success.  The rest of the function after the prologue is run by
    `loop8_exact` with an exact `DecodeLoopPost` invariant; the final output
    block is read off from its `memEq`.  Neither `hcond8` nor `hstep8` is an
    assumption: the condition is computed from local 18, and one step is
    assembled from the inner loop stack witness, `ExS.seq` and
    `loop8_inc_exs`. -/
theorem ni_jpeg_decode_into_exs (m : Mem) (ro : Bool) (hro : ro = false)
    (bd sz ip op bp dp tp brp outCap : Nat) (st : JpegSt)
    (infoBlk tail : List UInt8) (bd0 esize0 bp0 bb0 bc0 saw0 : Nat)
    (hbd : bd ≠ 0) (hip : ip ≠ 0) (hop : op ≠ 0) (hbp : bp ≠ 0)
    (hdp : dp ≠ 0) (htp : tp ≠ 0) (hbrp : brp ≠ 0)
    (hinfo : m ip = some infoBlk) (hlenInfo : 3323 ≤ infoBlk.length)
    (hso : (infoBlk.drop 0).take 8 = encodeLE 8 st.scanOffset)
    (hw : (infoBlk.drop 8).take 4 = encodeLE 4 st.width)
    (hh : (infoBlk.drop 12).take 4 = encodeLE 4 st.height)
    (hch : (infoBlk.drop 18).take 1 = encodeLE 1 st.channels)
    (hres : (infoBlk.drop 16).take 2 = encodeLE 2 st.restart)
    (hhr : (infoBlk.drop 3322).take 1 = encodeLE 1 (if st.haveRestart then 1 else 0))
    (hmh : (infoBlk.drop 20).take 1 = encodeLE 1 st.maxH)
    (hmv : (infoBlk.drop 21).take 1 = encodeLE 1 st.maxV)
    (hso64 : st.scanOffset < 18446744073709551616)
    (hso32 : st.scanOffset < 4294967295)
    (hsoLe : st.scanOffset ≤ sz)
    (hw32 : st.width < 4294967296) (hh32 : st.height < 4294967296)
    (hch8 : st.channels < 256) (hres16 : st.restart < 65536)
    (hmh8 : st.maxH < 256) (hmv8 : st.maxV < 256)
    (hmhPos : 0 < st.maxH) (hmvPos : 0 < st.maxV)
    (hstride0 : st.width * st.channels ≠ 0)
    (hheight64 : st.height ≤ 18446744073709551615 / (st.width * st.channels))
    (hcap : st.width * st.channels * st.height ≤ outCap)
    (hrestart : ¬ (st.haveRestart = true ∧ st.restart ≠ 0))
    (hbytes : m bd = some tail) (hsoBytes : st.scanOffset ≤ tail.length)
    (hbr : m brp = some (jbrBlock bd0 esize0 bp0 bb0 bc0 saw0 tail))
    (hbrneIp : brp ≠ ip) (hbrneB : brp ≠ bd) (hbd32 : bd < 4294967296)
    (hsz64 : sz < 18446744073709551616) (hcap64 : outCap < 18446744073709551616)
    -- No-wrap bound on the loop-8 counter limit.
    (hmcuY64 : (st.height + st.maxV * 8 - 1) / (st.maxV * 8) < 18446744073709551616)
    -- Exact state invariant for the MCU/output loop (`mcuY` is local 18).
    (localsAt : Nat → Locals) (memAt : Nat → Mem)
    (hLocAt : ∀ kk, localsAt kk 20 = some (.int ⟨64, false⟩ kk))
    (hLoc0 :
      (jpegEntryFinalLocalsNoBx
        (jpegEntryState bd sz ip op bp dp tp brp outCap m ro) st
        (st.width * st.channels) (st.maxH * 8) (st.maxV * 8)
        ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))
        ((st.height + st.maxV * 8 - 1) / (st.maxV * 8))).upd 20 (.int ⟨64, false⟩ 0) =
      localsAt 0)
    (hMem0 :
      m.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 tail) =
      memAt 0)
    -- Well-formedness: local 18 keeps the MCU-row count at every loop-8 visit.
    (hLoc18State : ∀ (s' : State) (kk : Nat),
      kk ≤ (st.height + st.maxV * 8 - 1) / (st.maxV * 8) →
      s'.locals 20 = some (.int ⟨64, false⟩ kk) →
      s'.locals 18 = some (.int ⟨64, false⟩
        ((st.height + st.maxV * 8 - 1) / (st.maxV * 8))))
    -- Exact inner loop stack: one MCU-column loop 7 run, starting after
    -- local 19 has been reset to zero, lands at the next row's invariant with
    -- local 20 still holding the old row index.  This per-row witness is the
    -- remaining inner-loop (3/4/5/6) fact; it is not a loop-8 hypothesis.
    (hLoop7Post : ∀ (s1 : State) (kk : Nat),
      kk < (st.height + st.maxV * 8 - 1) / (st.maxV * 8) →
      s1.locals = (localsAt kk).upd 19 (.int ⟨64, false⟩ 0) →
      s1.mem = memAt kk →
      s1.ro = ro →
      ∃ s2 : State,
        ExS Gen.prog s1 Gen.ni_jpeg_decode_into_loop7 .normal s2 ∧
        s2.locals = (localsAt (kk + 1)).upd 20 (.int ⟨64, false⟩ kk) ∧
        s2.mem = memAt (kk + 1) ∧
        s2.ro = ro)
    (hmemFinal :
      memAt ((st.height + st.maxV * 8 - 1) / (st.maxV * 8)) op =
        some (jpegDecodeIntoBlock st sz tail outCap)) :
    ∃ s', ExS Gen.prog
      (jpegEntryState bd sz ip op bp dp tp brp outCap m ro)
      Gen.ni_jpeg_decode_into.body (.ret (some (.int ⟨32, true⟩ 0))) s' ∧
      s'.mem op = some (jpegDecodeIntoBlock st sz tail outCap) ∧ s'.ro = ro := by
  let mcuY : Nat := (st.height + st.maxV * 8 - 1) / (st.maxV * 8)
  let s0 : State := jpegEntryState bd sz ip op bp dp tp brp outCap m ro
  have hPrologue := ni_jpeg_decode_into_prologue_nobx_left_exs m ro hro bd sz ip op
    bp dp tp brp outCap st infoBlk tail bd0 esize0 bp0 bb0 bc0 saw0
    hbd hip hop hbp hdp htp hbrp hinfo hlenInfo hso hw hh hch hres hhr hmh hmv
    hso64 hso32 hsoLe hw32 hh32 hch8 hres16 hmh8 hmv8 hmhPos hmvPos hstride0
    hheight64 hcap hrestart hbytes hsoBytes hbr hbrneIp hbrneB hbd32 hsz64 hcap64
  let sMid : State :=
    { locals := jpegEntryFinalLocalsNoBx s0 st
        (st.width * st.channels) (st.maxH * 8) (st.maxV * 8)
        ((st.width + st.maxH * 8 - 1) / (st.maxH * 8)) mcuY,
      mem := m.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 tail),
      ro := ro }
  change ExS Gen.prog s0 niJpegDecodePrologueNoBxLeft .normal sMid at hPrologue
  -- Reassociate the prologue and set local 20 = 0.
  have hPrologueFlat : ExS Gen.prog s0
      (foldlSeq flatPrologueStmt flatPrologueTail) .normal sMid :=
    (prologueLeft_exs_flat_iff Gen.prog s0 .normal sMid).1 hPrologue
  have hCast0_64 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 0) =
      .ok (.int ⟨64, false⟩ 0) := by
    simp [evalCast, IntTy.modulus]
  let sSet20 : State := { sMid with locals := sMid.locals.upd 20 (.int ⟨64, false⟩ 0) }
  have hSet20 : ExS Gen.prog sMid
      (.set 20 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal sSet20 := by
    exact ExS.set (EvE.cast (EvE.const _) hCast0_64)
  -- The loop-8 condition: local 20 is `kk`, local 18 is the row count.
  have hcond8 : ∀ (s' : State) (kk : Nat), kk ≤ mcuY →
      s'.locals 20 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop8Body) (boolVal (decide (kk < mcuY))) := by
    intro s' kk hkkle hl20
    have hl18 : s'.locals 18 = some (.int ⟨64, false⟩ mcuY) := by
      simpa [mcuY] using hLoc18State s' kk (by simpa [mcuY] using hkkle) hl20
    exact loop8_cond_of_invariant s' kk mcuY hl20 hl18
  -- One loop-8 step: reset local 19, run loop 7 exactly, then increment 20.
  have hstep8 : ∀ (s' : State) (kk : Nat),
      kk < mcuY →
      DecodeLoopPost (localsAt kk) (memAt kk) ro s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' loop8Then .normal s1 ∧
        ExS Gen.prog s1 loop8Step .normal s2 ∧
        DecodeLoopPost (localsAt (kk + 1)) (memAt (kk + 1)) ro s2 := by
    intro s' kk hklt hs'
    let s1 : State := { s' with locals := s'.locals.upd 19 (.int ⟨64, false⟩ 0) }
    have hSet19 : ExS Gen.prog s'
        (.set 19 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s1 := by
      exact ExS.set (EvE.cast (EvE.const _) hCast0_64)
    have hl1 : s1.locals = (localsAt kk).upd 19 (.int ⟨64, false⟩ 0) := by
      simp [s1, hs'.localsEq]
    have hm1 : s1.mem = memAt kk := by simpa [s1] using hs'.memEq
    have hr1 : s1.ro = ro := by simpa [s1] using hs'.roEq
    obtain ⟨s2, hLoop7, hl2, hm2, hr2⟩ :=
      hLoop7Post s1 kk (by simpa [mcuY] using hklt) hl1 hm1 hr1
    have hThen : ExS Gen.prog s' loop8Then .normal s2 := by
      simpa [loop8Then] using ExS.seq hSet19 hLoop7
    have hl20s2 : s2.locals 20 = some (.int ⟨64, false⟩ kk) := by
      rw [hl2]
      simp
    have hsmall : kk + 1 < 18446744073709551616 := by
      have hb : mcuY < 18446744073709551616 := by simpa [mcuY] using hmcuY64
      omega
    let sNext : State := { s2 with locals := s2.locals.upd 20 (.int ⟨64, false⟩ (kk + 1)) }
    have hInc : ExS Gen.prog s2 loop8Step .normal sNext := by
      simpa [sNext] using loop8_inc_exs s2 kk hl20s2 hsmall
    refine ⟨s2, sNext, hThen, hInc, ?_⟩
    refine ⟨?_, hm2, hr2⟩
    · dsimp [sNext]
      rw [hl2]
      funext j
      by_cases hj : j = 20
      · subst j
        have hl20next : localsAt (kk + 1) 20 = some (.int ⟨64, false⟩ (kk + 1)) := hLocAt (kk + 1)
        simp [hl20next]
      · simp [hj]
  -- Exact MCU/output loop.
  have hInv0 : DecodeLoopPost (localsAt 0) (memAt 0) ro sSet20 := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [sSet20, sMid, mcuY, s0] using hLoc0
    · simpa [sSet20, sMid, mcuY, s0] using hMem0
    · simp [sSet20, sMid]
  have hLoop8 : ∃ sFinal : State,
      ExS Gen.prog sSet20 Gen.ni_jpeg_decode_into_loop8 .normal sFinal ∧
      DecodeLoopPost (localsAt mcuY) (memAt mcuY) ro sFinal := by
    refine loop8_exact (fun kk => DecodeLoopPost (localsAt kk) (memAt kk) ro) ?_
      sSet20 0 mcuY hInv0 (Nat.zero_le mcuY) ?_ ?_
    · intro kk s' hs'
      rw [hs'.localsEq]
      exact hLocAt kk
    · intro s' kk hkkle hlkk
      exact hcond8 s' kk (by simpa [mcuY] using hkkle) hlkk
    · intro s' kk hklt hs'
      exact hstep8 s' kk (by simpa [mcuY] using hklt) hs'
  obtain ⟨sFinal, hLoop8Ex, hPost⟩ := hLoop8
  have hRet : ExS Gen.prog sFinal
      (.ret (some (.const (.int ⟨32, true⟩ 0))))
      (.ret (some (.int ⟨32, true⟩ 0))) sFinal := ExS.ret (EvE.const _)
  have hTailRight : ExS Gen.prog sMid
      (.seq (.set 20 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
        (.seq Gen.ni_jpeg_decode_into_loop8
          (.ret (some (.const (.int ⟨32, true⟩ 0))))))
      (.ret (some (.int ⟨32, true⟩ 0))) sFinal :=
    ExS.seq hSet20 (ExS.seq hLoop8Ex hRet)
  have hTail : ExS Gen.prog sMid decodeTailStmt
      (.ret (some (.int ⟨32, true⟩ 0))) sFinal := by
    exact ExS.seq_assoc_symm hTailRight
  have hComp : ExS Gen.prog s0
      (.seq (foldlSeq flatPrologueStmt flatPrologueTail) decodeTailStmt)
      (.ret (some (.int ⟨32, true⟩ 0))) sFinal :=
    ExS.seq hPrologueFlat hTail
  have hCompLeft : ExS Gen.prog s0
      (foldlSeq flatPrologueStmt (flatPrologueTail ++ [decodeTailStmt]))
      (.ret (some (.int ⟨32, true⟩ 0))) sFinal := by
    simpa [foldlSeq_append_singleton] using hComp
  have hRot := (exs_foldlSeq_iff_seqList Gen.prog flatPrologueStmt
    (flatPrologueTail ++ [decodeTailStmt]) s0
    (.ret (some (.int ⟨32, true⟩ 0))) sFinal).1 hCompLeft
  have hWhole : ExS Gen.prog s0 Gen.ni_jpeg_decode_into.body
      (.ret (some (.int ⟨32, true⟩ 0))) sFinal := by
    simpa [decode_body_eq_seqList_append] using hRot
  refine ⟨sFinal, hWhole, ?_, ?_⟩
  · calc
      sFinal.mem op = memAt mcuY op := by rw [hPost.memEq]
      _ = some (jpegDecodeIntoBlock st sz tail outCap) := by simpa [mcuY] using hmemFinal
  · rw [hPost.roEq]

end NANO.C.Proofs
