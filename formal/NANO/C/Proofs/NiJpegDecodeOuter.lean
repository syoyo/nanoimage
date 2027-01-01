/-
  Strengthened outer-loop refinement for `ni_jpeg_decode_into` (loops 7/8).

  The older `NiJpegMcuRefine` / `NiJpegDecodeSpec` stack proves the concrete
  pixel/output loops but does not carry the spec `DJ`, output block or bit
  reader into loop 8.  This module adds a wrapper invariant that does:

  * `JpegStateCorr` ties the machine state to a spec `DJ` (block words,
    decoded buffer, bit reader, predictors 22..24) and to the spec output
    block;
  * `JpegLoop7Inv` / `JpegLoop8Inv` additionally carry the remaining
    `jpegDecodeInto` MCU list and its `go` computation;
  * `JpegMcuRun` is a clean per-MCU callback contract.  It consumes one
    machine state together with the current spec `DJ`/output and returns the
    machine state and next spec `DJ`/output after one complete MCU
    (`ni_jpeg_decode_into_loop7`'s `loop7Then`: set21 + loop3 + set40 +
    loop6).  It is intended to be discharged from block/loop3 refinement.

  The output relation is deliberately *prefix based*: `jpegMcuOut` (the spec
  `jpegMCU` output loop) uses fuel `mcuH + 1`/`mcuW + 1` and writes an extra
  border row/column, while concrete loop 6 writes exactly the MCU rectangle.
  The extra writes are always overwritten by the following MCUs, so final
  outputs agree; `JpegOutPrefix` records agreement on the already-committed
  rectangle and becomes full equality when the last MCU row is finished.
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
import NANO.C.Proofs.NiJpegAcSpec
import NANO.C.Proofs.NiJpegBrGetBits
import NANO.C.Proofs.NiJpegBrOffset
import NANO.C.Proofs.NiJpegMcuRefine
import NANO.C.Proofs.NiJpegDecodeLoop8
import NANO.C.Proofs.NiJpegBlockCtx
import NANO.C.Proofs.NiJpegBlockFacts

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- LP64 reader padding after the one-byte symbol at offset 40. -/
def jpegReaderPadding : Block := List.replicate 7 0

theorem jpeg_reader_size (bd off size bp bb bc saw val sym : Nat) :
    (jbrBlockVO bd off size bp bb bc saw val sym jpegReaderPadding).length = 48 := by
  rw [jbrBlockVO_length]; rfl

/-! ## Spec list and `go` of `jpegDecodeInto` -/

def jpegStMcuX (st : JpegSt) : Nat :=
  (st.width + st.maxH * 8 - 1) / (st.maxH * 8)

def jpegStMcuY (st : JpegSt) : Nat :=
  (st.height + st.maxV * 8 - 1) / (st.maxV * 8)

def jpegMcuX (ctx : JpegCtx) : Nat := jpegStMcuX ctx.st

def jpegMcuY (ctx : JpegCtx) : Nat := jpegStMcuY ctx.st

/-- All MCUs in the exact order used by `jpegDecodeInto`. -/
def jpegMcuList (st : JpegSt) : List (Nat × Nat) :=
  (List.range (jpegStMcuY st)).flatMap (fun rw =>
    (List.range (jpegStMcuX st)).map (fun cl => (rw, cl)))

/-- Remaining MCUs from `(row, col)`: the rest of the current MCU row followed
    by all later MCU rows. -/
def jpegMcuRest (st : JpegSt) (row col : Nat) : List (Nat × Nat) :=
  if row < jpegStMcuY st then
    (List.range (jpegStMcuX st - col)).map (fun d => (row, col + d)) ++
      (List.range (jpegStMcuY st - (row + 1))).flatMap (fun d =>
        (List.range (jpegStMcuX st)).map (fun cl => (row + 1 + d, cl)))
  else []

/-- The spec `go` loop of `jpegDecodeInto`, extracted as a named function. -/
def jpegDecodeGo (st : JpegSt) (ent : List UInt8) (esize : Nat) :
    Nat → List (Nat × Nat) → DJ → List UInt8 → Except Nat (List UInt8)
  | 0, _, _, _ => .error 11
  | n + 1, [], _, out => .ok out
  | n + 1, (rw, cl) :: rest, dj, out =>
      match jpegMCU st ent esize dj out rw cl with
      | .error e => .error e
      | .ok p => jpegDecodeGo st ent esize n rest p.1 p.2

def jpegDecodeInitDJ (st : JpegSt) : DJ :=
  { blocks := List.replicate (st.nscan * 4 * 64) 0,
    dec := List.replicate (st.nscan * 4 * 64) 0 }

def jpegInitOut (st : JpegSt) : List UInt8 :=
  List.replicate (st.width * st.channels * st.height) 0

/-- Recursive spec-level no-i32-overflow condition for `bs` blocks:
    every attempted block, including a failing one, starts with `DcSignedRanges`. -/
def JpegBsDcSafe (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (c qtbl bc dcTbl acTbl : Nat) : Nat → Nat → DJ → Prop
  | 0, _, _ => True
  | m + 1, bi, dj =>
      if bi ≥ bc then True
      else
        match jpegDecodeBlock st ent esize dj c ((c * 4 + bi) * 64) qtbl dcTbl acTbl with
        | .error _ => DcSignedRanges dj c
        | .ok dj' =>
            DcSignedRanges dj c ∧
              JpegBsDcSafe st ent esize c qtbl bc dcTbl acTbl m (bi + 1) dj'

/-- Recursive spec-level no-i32-overflow condition for the component loop `cs`. -/
def JpegCsDcSafe (st : JpegSt) (ent : List UInt8) (esize : Nat) :
    Nat → Nat → DJ → Prop
  | 0, _, _ => True
  | n + 1, c, dj =>
      if c ≥ st.nscan then True
      else
        let sofIdx := st.scanComp.getD c 0
        let qtbl := st.sofQ.getD sofIdx 0
        let compH := st.sofH.getD sofIdx 1
        let compV := st.sofV.getD sofIdx 1
        let bc := compH * compV
        let dcTbl := st.scanDc.getD c 0
        let acTbl := 4 + st.scanAc.getD c 0
        match NANO.jpegMCU.cs.bs st ent esize c qtbl bc dcTbl acTbl (bc + 1) 0 dj with
        | .error _ => JpegBsDcSafe st ent esize c qtbl bc dcTbl acTbl (bc + 1) 0 dj
        | .ok dj' =>
            JpegBsDcSafe st ent esize c qtbl bc dcTbl acTbl (bc + 1) 0 dj ∧
              JpegCsDcSafe st ent esize n (c + 1) dj'

/-- Safety of the block phase of one MCU. -/
def JpegMcuDcSafe (st : JpegSt) (ent : List UInt8) (esize : Nat) (dj : DJ) : Prop :=
  match jpegMcuBlocks st ent esize dj with
  | .error _ => JpegCsDcSafe st ent esize (st.nscan + 1) 0 dj
  | .ok _ => JpegCsDcSafe st ent esize (st.nscan + 1) 0 dj

/-- Safety through the first error on the `jpegDecodeGo` trajectory. -/
def JpegGoDcSafe (st : JpegSt) (ent : List UInt8) (esize : Nat) :
    Nat → List (Nat × Nat) → DJ → List UInt8 → Prop
  | 0, _, _, _ => True
  | n + 1, [], _, _ => True
  | n + 1, (rw, cl) :: rest, dj, out =>
      match jpegMCU st ent esize dj out rw cl with
      | .error _ => JpegMcuDcSafe st ent esize dj
      | .ok p =>
          JpegMcuDcSafe st ent esize dj ∧
            JpegGoDcSafe st ent esize n rest p.1 p.2

theorem jpegDecodeInto_go_eq (st : JpegSt) (ent : List UInt8) (esize : Nat) :
    ∀ (n : Nat) (rest : List (Nat × Nat)) (dj : DJ) (out : List UInt8),
      NANO.jpegDecodeInto.go st ent esize n rest dj out =
        jpegDecodeGo st ent esize n rest dj out := by
  intro n
  induction n with
  | zero =>
      intro rest dj out
      rw [NANO.jpegDecodeInto.go.eq_1]
      rfl
  | succ n ih =>
      intro rest dj out
      rw [NANO.jpegDecodeInto.go.eq_def]
      cases rest with
      | nil => rfl
      | cons rc rest =>
          rcases rc with ⟨rw, cl⟩
          dsimp only [jpegDecodeGo]
          cases h : jpegMCU st ent esize dj out rw cl with
          | error e => rfl
          | ok p => exact ih rest p.1 p.2

theorem jpegDecodeInto_eq_go (st : JpegSt) (size : Nat) (d : List UInt8)
    (outCap : Nat) :
    jpegDecodeInto st size d outCap =
      (if st.width * st.channels = 0 then .error 11
       else if outCap < st.width * st.channels * st.height then .error 11
       else if st.haveRestart = true ∧ st.restart ≠ 0 then .error 10
       else jpegDecodeGo st (d.drop st.scanOffset) (size - st.scanOffset)
         ((jpegMcuList st).length + 1) (jpegMcuList st)
         (jpegDecodeInitDJ st) (jpegInitOut st)) := by
  unfold jpegDecodeInto jpegMcuList jpegStMcuX jpegStMcuY
    jpegDecodeInitDJ jpegInitOut
  dsimp only
  rw [jpegDecodeInto_go_eq]
  split_ifs <;> rfl

theorem jpegDecodeInto_ok_go (st : JpegSt) (size : Nat) (d : List UInt8)
    (outCap : Nat) (outBlk : List UInt8)
    (hDec : jpegDecodeInto st size d outCap = .ok outBlk) :
    jpegDecodeGo st (d.drop st.scanOffset) (size - st.scanOffset)
      ((jpegMcuList st).length + 1) (jpegMcuList st)
      (jpegDecodeInitDJ st) (jpegInitOut st) = .ok outBlk := by
  rw [jpegDecodeInto_eq_go] at hDec
  by_cases h1 : st.width * st.channels = 0
  · rw [if_pos h1] at hDec
    cases hDec
  rw [if_neg h1] at hDec
  by_cases h2 : outCap < st.width * st.channels * st.height
  · rw [if_pos h2] at hDec
    cases hDec
  rw [if_neg h2] at hDec
  by_cases h3 : st.haveRestart = true ∧ st.restart ≠ 0
  · rw [if_pos h3] at hDec
    cases hDec
  rw [if_neg h3] at hDec
  exact hDec

@[simp] theorem jpegDecodeGo_zero (st ent esize rest dj out) :
    jpegDecodeGo st ent esize 0 rest dj out = .error 11 := rfl

@[simp] theorem jpegDecodeGo_nil (st ent esize n dj out) :
    jpegDecodeGo st ent esize (n + 1) [] dj out = .ok out := rfl

theorem jpegDecodeGo_cons (st ent esize n rw cl rest dj out) :
    jpegDecodeGo st ent esize (n + 1) ((rw, cl) :: rest) dj out =
      match jpegMCU st ent esize dj out rw cl with
      | .error e => .error e
      | .ok p => jpegDecodeGo st ent esize n rest p.1 p.2 := rfl

/-! ## Remaining-list algebra -/

private theorem jpegMcuRowTail_succ (st : JpegSt) (row col : Nat)
    (hcol : col < jpegStMcuX st) :
    (List.range (jpegStMcuX st - col)).map (fun d => (row, col + d)) =
      (row, col) ::
        (List.range (jpegStMcuX st - (col + 1))).map (fun d => (row, (col + 1) + d)) := by
  have hk : jpegStMcuX st - col = (jpegStMcuX st - (col + 1)) + 1 := by omega
  rw [hk, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply]
  congr 1
  omega

private theorem jpegMcuRest_back_rows (st : JpegSt) (row : Nat)
    (hrow : row < jpegStMcuY st) (hrow1 : row + 1 < jpegStMcuY st) :
    (List.range (jpegStMcuY st - (row + 1))).flatMap (fun d =>
        (List.range (jpegStMcuX st)).map (fun cl => (row + 1 + d, cl))) =
      (List.range (jpegStMcuX st)).map (fun cl => (row + 1, cl)) ++
        (List.range (jpegStMcuY st - (row + 2))).flatMap (fun d =>
          (List.range (jpegStMcuX st)).map (fun cl => (row + 2 + d, cl))) := by
  have hK : jpegStMcuY st - (row + 1) =
      (jpegStMcuY st - (row + 2)) + 1 := by omega
  rw [hK, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  have hhead : (List.range (jpegStMcuX st)).map (fun cl => (row + 1 + 0, cl)) =
      (List.range (jpegStMcuX st)).map (fun cl => (row + 1, cl)) := by simp
  rw [hhead]
  congr 1
  apply List.flatMap_congr
  intro x hx
  apply List.map_congr_left
  intro cl hcl
  congr 1
  omega

theorem jpegMcuRest_start (st : JpegSt) :
    jpegMcuList st = jpegMcuRest st 0 0 := by
  by_cases hY : jpegStMcuY st = 0
  · simp [jpegMcuList, jpegMcuRest, hY]
  · have hYpos : 0 < jpegStMcuY st := Nat.pos_of_ne_zero hY
    have hsplit : jpegStMcuY st = (jpegStMcuY st - 1) + 1 := by omega
    have hT : 0 < jpegStMcuY st := hYpos
    unfold jpegMcuList jpegMcuRest
    conv_lhs => rw [hsplit]
    rw [List.range_succ_eq_map]
    simp only [List.flatMap_cons, List.map_map]
    simp only [if_pos hT, Nat.sub_zero, Nat.zero_add]
    rw [List.flatMap_map]
    congr 1
    apply List.flatMap_congr
    intro d hd
    apply List.map_congr_left
    intro cl hcl
    congr 1
    omega

theorem jpegMcuRest_cons (st : JpegSt) (row col : Nat)
    (hrow : row < jpegStMcuY st) (hcol : col < jpegStMcuX st) :
    jpegMcuRest st row col = (row, col) :: jpegMcuRest st row (col + 1) := by
  simp only [jpegMcuRest, if_pos hrow]
  rw [jpegMcuRowTail_succ st row col hcol]
  simp only [List.cons_append]

theorem jpegMcuRest_row_end (st : JpegSt) (row : Nat)
    (hrow : row < jpegStMcuY st) :
    jpegMcuRest st row (jpegStMcuX st) = jpegMcuRest st (row + 1) 0 := by
  unfold jpegMcuRest
  rw [if_pos hrow]
  rw [Nat.sub_self, List.range_zero, List.map_nil, List.nil_append]
  by_cases hrow1 : row + 1 < jpegStMcuY st
  · rw [if_pos hrow1]
    rw [Nat.sub_zero]
    rw [jpegMcuRest_back_rows st row hrow hrow1]
    simp [show row + 1 + 1 = row + 2 by omega]
  · rw [if_neg hrow1]
    have hy : jpegStMcuY st - (row + 1) = 0 := by omega
    rw [hy, List.range_zero, List.flatMap_nil]

theorem jpegMcuRest_empty (st : JpegSt) (row col : Nat)
    (hrow : ¬ row < jpegStMcuY st) :
    jpegMcuRest st row col = [] := by
  simp [jpegMcuRest, hrow]

/-! ## Output prefix relation -/

/-- Flat byte index `i` is committed at MCU position `(row, col)`: either it is
    in a completed MCU row, or in a completed MCU column of the current row. -/
def jpegCommitted (ctx : JpegCtx) (row col i : Nat) : Prop :=
  let stride := ctx.st.width * ctx.st.channels
  let py := i / stride
  let rem := i % stride
  let px := rem / ctx.st.channels
  let ch := rem % ctx.st.channels
  ch < ctx.st.channels ∧ px < ctx.st.width ∧
    (py < Nat.min (row * (ctx.st.maxV * 8)) ctx.st.height ∨
      (py < Nat.min ((row + 1) * (ctx.st.maxV * 8)) ctx.st.height ∧
        px < Nat.min (col * (ctx.st.maxH * 8)) ctx.st.width))

def JpegOutPrefix (ctx : JpegCtx) (row col : Nat) (outM outS : List UInt8) : Prop :=
  ∀ i, jpegCommitted ctx row col i → outM.getD i 0 = outS.getD i 0

theorem JpegOutPrefix.refl (ctx : JpegCtx) (row col : Nat) (out : List UInt8) :
    JpegOutPrefix ctx row col out out := fun _ _ => rfl

private theorem jpegMcuX_mul_mcuW_ge (st : JpegSt) (hmH : 0 < st.maxH) :
    st.width ≤ jpegStMcuX st * (st.maxH * 8) := by
  have hmWpos : 0 < st.maxH * 8 := by omega
  have h := Nat.div_add_mod (st.width + st.maxH * 8 - 1) (st.maxH * 8)
  have hmod := Nat.mod_lt (st.width + st.maxH * 8 - 1) hmWpos
  have h' : ((st.width + st.maxH * 8 - 1) / (st.maxH * 8)) * (st.maxH * 8) +
      (st.width + st.maxH * 8 - 1) % (st.maxH * 8) = st.width + st.maxH * 8 - 1 := by
    rw [Nat.mul_comm]; exact h
  unfold jpegStMcuX
  omega

private theorem height_le_mcuY_mul (st : JpegSt) (hmV : 0 < st.maxV) :
    st.height ≤ jpegStMcuY st * (st.maxV * 8) := by
  have hmHpos : 0 < st.maxV * 8 := by omega
  have h := Nat.div_add_mod (st.height + st.maxV * 8 - 1) (st.maxV * 8)
  have hmod := Nat.mod_lt (st.height + st.maxV * 8 - 1) hmHpos
  have h' : ((st.height + st.maxV * 8 - 1) / (st.maxV * 8)) * (st.maxV * 8) +
      (st.height + st.maxV * 8 - 1) % (st.maxV * 8) = st.height + st.maxV * 8 - 1 := by
    rw [Nat.mul_comm]; exact h
  unfold jpegStMcuY
  omega

theorem JpegOutPrefix.row_end (ctx : JpegCtx) (row : Nat)
    (outM outS : List UInt8)
    (hpre : JpegOutPrefix ctx row (jpegMcuX ctx) outM outS) :
    JpegOutPrefix ctx (row + 1) 0 outM outS := by
  intro i hi
  unfold jpegCommitted at hi
  rcases hi with ⟨hch, hpx, hpy⟩
  have hmin : Nat.min (jpegMcuX ctx * (ctx.st.maxH * 8)) ctx.st.width = ctx.st.width := by
    unfold jpegMcuX
    exact Nat.min_eq_right (jpegMcuX_mul_mcuW_ge ctx.st ctx.hLayout.maxH_pos)
  have hcomm : jpegCommitted ctx row (jpegMcuX ctx) i := by
    refine ⟨hch, hpx, Or.inr ⟨?_, ?_⟩⟩
    · rcases hpy with h1 | ⟨h2, hzero⟩
      · exact h1
      · simp at hzero
    · rw [hmin]; exact hpx
  exact hpre i hcomm

theorem JpegOutPrefix.eq_of_full (ctx : JpegCtx) (outM outS : List UInt8)
    (hlenM : outM.length = ctx.st.width * ctx.st.channels * ctx.st.height)
    (hlenS : outS.length = ctx.st.width * ctx.st.channels * ctx.st.height)
    (hpre : JpegOutPrefix ctx (jpegMcuY ctx) 0 outM outS) :
    outM = outS := by
  have hstrpos : 0 < ctx.st.width * ctx.st.channels := ctx.hLayout.stride_pos
  have hchpos : 0 < ctx.st.channels := by
    by_contra h
    have : ctx.st.channels = 0 := by omega
    rw [this] at hstrpos; simp at hstrpos
  have hwpos : 0 < ctx.st.width := by
    by_contra h
    have : ctx.st.width = 0 := by omega
    rw [this] at hstrpos; simp at hstrpos
  have hmYle : ctx.st.height ≤ jpegMcuY ctx * (ctx.st.maxV * 8) :=
    height_le_mcuY_mul ctx.st ctx.hLayout.maxV_pos
  apply List.ext_getElem
  · rw [hlenM, hlenS]
  · intro i hiM hiS
    have hi : i < ctx.st.width * ctx.st.channels * ctx.st.height := by
      simpa [hlenM] using hiM
    let stride := ctx.st.width * ctx.st.channels
    let py := i / stride
    let rem := i % stride
    let px := rem / ctx.st.channels
    let ch := rem % ctx.st.channels
    have hpy : py < ctx.st.height := by
      have hmul : i < ctx.st.height * stride := by
        simpa [stride, Nat.mul_comm, Nat.mul_assoc] using hi
      exact (Nat.div_lt_iff_lt_mul hstrpos).2 (by simpa [stride, Nat.mul_comm] using hmul)
    have hch : ch < ctx.st.channels := Nat.mod_lt rem hchpos
    have hrem : rem < stride := Nat.mod_lt i hstrpos
    have hpx : px < ctx.st.width := by
      have h := (Nat.div_lt_iff_lt_mul (k := ctx.st.channels) hchpos (x := rem)
        (y := ctx.st.width)).2 ?_
      · simpa [px] using h
      · have hrem' : rem < ctx.st.width * ctx.st.channels := by simpa [stride] using hrem
        simpa [Nat.mul_comm] using hrem'
    have hcomm : jpegCommitted ctx (jpegMcuY ctx) 0 i := by
      refine ⟨hch, hpx, ?_⟩
      left
      have hmmin : Nat.min (jpegMcuY ctx * (ctx.st.maxV * 8)) ctx.st.height =
          ctx.st.height := Nat.min_eq_right hmYle
      simp only [hmmin]
      exact hpy
    have hget := hpre i hcomm
    -- convert `getD` to `getElem`
    have h1 : outM.getD i 0 = outM[i] := List.getD_eq_getElem outM 0 hiM
    have h2 : outS.getD i 0 = outS[i] := List.getD_eq_getElem outS 0 hiS
    rw [h1, h2] at hget
    exact hget

/-! ## Machine/spec correspondence -/

/-- Machine bit-reader block matching a spec `JBr`. -/
structure JpegBrMatch (ctx : JpegCtx) (s : State) (br : JBr) : Type where
  bd : Nat
  esize : Nat
  saw : Nat
  val : Nat
  sym : Nat
  tail : List UInt8
  hmem : s.mem ctx.p.brPtr = some
    (jbrBlockVO bd ctx.st.scanOffset esize br.bytePos br.bitbuf br.bitcount
      saw val sym tail)
  hbd : bd = ctx.p.bd
  hes : esize = ctx.size - ctx.st.scanOffset
  hbp : br.bytePos ≤ esize
  hbc : br.bitcount ≤ 31
  hbb : br.bitbuf < 2 ^ br.bitcount
  hval : val < 4294967296
  hsym : sym < 256
  hsaw : saw < 4294967296
  htail : tail = jpegReaderPadding

/-- The full machine-to-spec correspondence carried through the MCU loops. -/
structure JpegStateCorr (ctx : JpegCtx) (s : State) (dj : DJ)
    (outS outM : List UInt8) : Type where
  g : JpegGlobal ctx s
  hblocks : s.mem ctx.p.blockPtr = some (jpegBlockWordsBytes dj.blocks)
  hblocksLen : dj.blocks.length = ctx.st.nscan * 4 * 64
  hwrap : ∀ i, i < dj.blocks.length →
    dj.blocks.getD i 0 = jpegWrapI16 (dj.blocks.getD i 0)
  hdec : s.mem ctx.p.declkPtr = some dj.dec
  hdecLen : dj.dec.length = ctx.st.nscan * 4 * 64
  houtM : s.mem ctx.p.outPtr = some outM
  houtSlen : outS.length = ctx.st.width * ctx.st.channels * ctx.st.height
  houtMlen : outM.length = ctx.st.width * ctx.st.channels * ctx.st.height
  htmp : ∃ tmpblk : List UInt8, s.mem ctx.p.tmpPtr = some tmpblk ∧ tmpblk.length = 512
  hbr : JpegBrMatch ctx s dj.br
  hpd0 : s.locals 22 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj.pd0))
  hpd1 : s.locals 23 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj.pd1))
  hpd2 : s.locals 24 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ dj.pd2))

def JpegStateCorr.upd19 (ctx : JpegCtx) (s : State) (dj : DJ)
    (outS outM : List UInt8) (c : JpegStateCorr ctx s dj outS outM) (v : Val) :
    JpegStateCorr ctx { s with locals := s.locals.upd 19 v } dj outS outM where
  g := JpegGlobal.upd_locals ctx s c.g 19 v (Or.inr (by omega))
  hblocks := c.hblocks
  hblocksLen := c.hblocksLen
  hwrap := c.hwrap
  hdec := c.hdec
  hdecLen := c.hdecLen
  houtM := c.houtM
  houtSlen := c.houtSlen
  houtMlen := c.houtMlen
  htmp := c.htmp
  hbr := ⟨c.hbr.bd, c.hbr.esize, c.hbr.saw, c.hbr.val, c.hbr.sym,
    c.hbr.tail, c.hbr.hmem, c.hbr.hbd, c.hbr.hes, c.hbr.hbp, c.hbr.hbc,
    c.hbr.hbb, c.hbr.hval, c.hbr.hsym, c.hbr.hsaw, c.hbr.htail⟩
  hpd0 := by simpa [Locals.upd] using c.hpd0
  hpd1 := by simpa [Locals.upd] using c.hpd1
  hpd2 := by simpa [Locals.upd] using c.hpd2

def JpegStateCorr.upd20 (ctx : JpegCtx) (s : State) (dj : DJ)
    (outS outM : List UInt8) (c : JpegStateCorr ctx s dj outS outM) (v : Val) :
    JpegStateCorr ctx { s with locals := s.locals.upd 20 v } dj outS outM where
  g := JpegGlobal.upd_locals ctx s c.g 20 v (Or.inr (by omega))
  hblocks := c.hblocks
  hblocksLen := c.hblocksLen
  hwrap := c.hwrap
  hdec := c.hdec
  hdecLen := c.hdecLen
  houtM := c.houtM
  houtSlen := c.houtSlen
  houtMlen := c.houtMlen
  htmp := c.htmp
  hbr := ⟨c.hbr.bd, c.hbr.esize, c.hbr.saw, c.hbr.val, c.hbr.sym,
    c.hbr.tail, c.hbr.hmem, c.hbr.hbd, c.hbr.hes, c.hbr.hbp, c.hbr.hbc,
    c.hbr.hbb, c.hbr.hval, c.hbr.hsym, c.hbr.hsaw, c.hbr.htail⟩
  hpd0 := by simpa [Locals.upd] using c.hpd0
  hpd1 := by simpa [Locals.upd] using c.hpd1
  hpd2 := by simpa [Locals.upd] using c.hpd2

/-! ## Loop 7 / loop 8 wrapper invariants -/

structure JpegLoop7Inv (ctx : JpegCtx) (row col : Nat) (result : Except Nat (List UInt8))
    (dj : DJ) (outS outM : List UInt8) (rest : List (Nat × Nat))
    (s : State) : Type where
  corr : JpegStateCorr ctx s dj outS outM
  hl19 : s.locals 19 = some (.int ⟨64, false⟩ col)
  hl20 : s.locals 20 = some (.int ⟨64, false⟩ row)
  hrowlt : row < jpegMcuY ctx
  hcolle : col ≤ jpegMcuX ctx
  hrest : rest = jpegMcuRest ctx.st row col
  hprefix : JpegOutPrefix ctx row col outM outS
  hgo : jpegDecodeGo ctx.st (ctx.data.drop ctx.st.scanOffset)
    (ctx.size - ctx.st.scanOffset) (rest.length + 1) rest dj outS = result
  hgoDc : JpegGoDcSafe ctx.st (ctx.data.drop ctx.st.scanOffset)
    (ctx.size - ctx.st.scanOffset) (rest.length + 1) rest dj outS

structure JpegLoop8Inv (ctx : JpegCtx) (kk : Nat) (result : Except Nat (List UInt8))
    (dj : DJ) (outS outM : List UInt8) (rest : List (Nat × Nat))
    (s : State) : Type where
  corr : JpegStateCorr ctx s dj outS outM
  hl20 : s.locals 20 = some (.int ⟨64, false⟩ kk)
  hkkle : kk ≤ jpegMcuY ctx
  hrest : rest = jpegMcuRest ctx.st kk 0
  hprefix : JpegOutPrefix ctx kk 0 outM outS
  hgo : jpegDecodeGo ctx.st (ctx.data.drop ctx.st.scanOffset)
    (ctx.size - ctx.st.scanOffset) (rest.length + 1) rest dj outS = result
  hgoDc : JpegGoDcSafe ctx.st (ctx.data.drop ctx.st.scanOffset)
    (ctx.size - ctx.st.scanOffset) (rest.length + 1) rest dj outS

/-- Precondition of the per-MCU callback. -/
def JpegMcuReady (ctx : JpegCtx) (row col : Nat) (s : State) (dj : DJ)
    (outS outM : List UInt8) : Prop :=
  Nonempty (JpegStateCorr ctx s dj outS outM) ∧
  s.locals 19 = some (.int ⟨64, false⟩ col) ∧
  s.locals 20 = some (.int ⟨64, false⟩ row) ∧
  row < jpegMcuY ctx ∧ col < jpegMcuX ctx ∧
  JpegOutPrefix ctx row col outM outS ∧
  JpegCsDcSafe ctx.st (ctx.data.drop ctx.st.scanOffset)
    (ctx.size - ctx.st.scanOffset) (ctx.st.nscan + 1) 0 dj

/-- Postcondition of the per-MCU callback, including the spec transition. -/
def JpegMcuStep (ctx : JpegCtx) (row col : Nat) (sA : State) (dj : DJ)
    (outS outM : List UInt8) : Prop :=
  ∃ (sB : State) (dj1 : DJ) (outS1 outM1 : List UInt8),
    ExS Gen.prog sA loop7Then .normal sB ∧
    jpegMCU ctx.st (ctx.data.drop ctx.st.scanOffset)
      (ctx.size - ctx.st.scanOffset) dj outS row col = .ok (dj1, outS1) ∧
    Nonempty (JpegStateCorr ctx sB dj1 outS1 outM1) ∧
    sB.locals 19 = some (.int ⟨64, false⟩ col) ∧
    sB.locals 20 = some (.int ⟨64, false⟩ row) ∧
    JpegOutPrefix ctx row (col + 1) outM1 outS1

/-- Clean per-MCU callback contract: run one complete MCU (`loop7Then`) and
    return the next spec `DJ`/output. -/
def JpegMcuRun (ctx : JpegCtx) : Prop :=
  ∀ (row col : Nat) (sA : State) (dj : DJ) (outS outM : List UInt8),
    JpegMcuReady ctx row col sA dj outS outM →
    match jpegMCU ctx.st (ctx.data.drop ctx.st.scanOffset)
        (ctx.size - ctx.st.scanOffset) dj outS row col with
    | .ok _ => JpegMcuStep ctx row col sA dj outS outM
    | .error e => ∃ t, ExS Gen.prog sA loop7Then (.ret (some (.int i32 e))) t

def JpegEarlyReturn (s : State) (stmt : Stmt) (result : Except Nat (List UInt8)) : Prop :=
  ∃ e t, result = .error e ∧ ExS Gen.prog s stmt (.ret (some (.int i32 e))) t

/-! ## Loop 7 wrapper -/

private theorem jpegMcuX_le_width (ctx : JpegCtx) :
    jpegMcuX ctx ≤ ctx.st.width := by
  have hmH : 0 < ctx.st.maxH * 8 := by
    have := ctx.hLayout.maxH_pos; omega
  unfold jpegMcuX jpegStMcuX
  refine (Nat.div_le_iff_le_mul_add_pred hmH).2 ?_
  have hle : ctx.st.width ≤ ctx.st.maxH * 8 * ctx.st.width := by
    calc ctx.st.width = 1 * ctx.st.width := by ring
      _ ≤ ctx.st.maxH * 8 * ctx.st.width := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem jpegMcuX_lt_u64 (ctx : JpegCtx) :
    jpegMcuX ctx < 18446744073709551616 := by
  have h := jpegMcuX_le_width ctx
  have h32 := ctx.hInfoM.width32
  omega

private theorem jpegMcuY_le_height (ctx : JpegCtx) :
    jpegMcuY ctx ≤ ctx.st.height := by
  have hmH : 0 < ctx.st.maxV * 8 := by
    have := ctx.hLayout.maxV_pos; omega
  unfold jpegMcuY jpegStMcuY
  refine (Nat.div_le_iff_le_mul_add_pred hmH).2 ?_
  have hle : ctx.st.height ≤ ctx.st.maxV * 8 * ctx.st.height := by
    calc ctx.st.height = 1 * ctx.st.height := by ring
      _ ≤ ctx.st.maxV * 8 * ctx.st.height := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem jpegMcuY_lt_u64 (ctx : JpegCtx) :
    jpegMcuY ctx < 18446744073709551616 := by
  have h := jpegMcuY_le_height ctx
  have h32 := ctx.hInfoM.height32
  omega

private theorem jpegLoop7_cond_false (ctx : JpegCtx) (s : State) (col : Nat)
    (hl19 : s.locals 19 = some (.int ⟨64, false⟩ col))
    (hg : JpegGlobal ctx s)
    (hcol : col = jpegMcuX ctx) :
    EvE Gen.prog s (loopCondOf loop7Body) (boolVal false) := by
  dsimp [loopCondOf, loop7Body]
  refine EvE.bin (EvE.var hl19) (EvE.var hg.hl17) ?_
  rw [bin_u64_lt]
  have h' : ¬ col < ((ctx.st.width + ctx.st.maxH * 8 - 1) / (ctx.st.maxH * 8)) := by
    rw [hcol]; unfold jpegMcuX jpegStMcuX; omega
  simp [h']

private theorem jpegLoop7_cond_true (ctx : JpegCtx) (s : State) (col : Nat)
    (hl19 : s.locals 19 = some (.int ⟨64, false⟩ col))
    (hg : JpegGlobal ctx s)
    (hcol : col < jpegMcuX ctx) :
    EvE Gen.prog s (loopCondOf loop7Body) (boolVal true) := by
  dsimp [loopCondOf, loop7Body]
  refine EvE.bin (EvE.var hl19) (EvE.var hg.hl17) ?_
  rw [bin_u64_lt]
  have h' : col < ((ctx.st.width + ctx.st.maxH * 8 - 1) / (ctx.st.maxH * 8)) := by
    simpa [jpegMcuX, jpegStMcuX] using hcol
  simp [h']

/-- Exact loop-7 run with the spec state carried through. -/
theorem jpegColumn_loop_spec (ctx : JpegCtx) (row bx0 : Nat)
    (result : Except Nat (List UInt8)) (dj : DJ) (outS outM : List UInt8)
    (rest : List (Nat × Nat)) (s0 : State)
    (inv0 : JpegLoop7Inv ctx row bx0 result dj outS outM rest s0)
    (hMcuRun : JpegMcuRun ctx) :
    JpegEarlyReturn s0 Gen.ni_jpeg_decode_into_loop7 result ∨
    ∃ (djF : DJ) (outSF outMF : List UInt8) (restF : List (Nat × Nat))
      (sF : State),
      ExS Gen.prog s0 Gen.ni_jpeg_decode_into_loop7 .normal sF ∧
      Nonempty (JpegLoop7Inv ctx row (jpegMcuX ctx) result djF outSF outMF restF sF) := by
  let mcuX := jpegMcuX ctx
  let Motive : Nat → Prop := fun d =>
    ∀ (dj : DJ) (outS outM : List UInt8) (rest : List (Nat × Nat))
      (col : Nat) (s : State),
      col + d = mcuX →
      JpegLoop7Inv ctx row col result dj outS outM rest s →
      JpegEarlyReturn s Gen.ni_jpeg_decode_into_loop7 result ∨
      ∃ (djF : DJ) (outSF outMF : List UInt8) (restF : List (Nat × Nat))
        (sF : State),
        ExS Gen.prog s Gen.ni_jpeg_decode_into_loop7 .normal sF ∧
        Nonempty (JpegLoop7Inv ctx row mcuX result djF outSF outMF restF sF)
  have hmain : ∀ d, Motive d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro dj outS outM rest col s hcd inv
      have hcolle : col ≤ mcuX := by omega
      by_cases hd0 : d = 0
      · subst d
        have hcoleq : col = mcuX := by omega
        have hcond := jpegLoop7_cond_false ctx s col inv.hl19 inv.corr.g hcoleq
        have hbody : ExS Gen.prog s loop7Body .brk s := by
          rw [loop7Body_shape]
          exact ExS.ite hcond (truthy_boolVal false) ExS.brk
        have hloop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop7 .normal s := by
          rw [loop7_body_eq]
          exact ExS.loop_brk hbody
        have invEq : JpegLoop7Inv ctx row mcuX result dj outS outM rest s := by
          have hcolEq := hcoleq
          subst hcolEq
          exact inv
        exact Or.inr ⟨dj, outS, outM, rest, s, hloop, ⟨invEq⟩⟩
      · have hcol : col < mcuX := by omega
        have hcond := jpegLoop7_cond_true ctx s col inv.hl19 inv.corr.g hcol
        -- rest decomposition and spec success from `inv.hgo`
        have hrestStep : jpegMcuRest ctx.st row col =
            (row, col) :: jpegMcuRest ctx.st row (col + 1) :=
          jpegMcuRest_cons ctx.st row col inv.hrowlt hcol
        have hrestCons : rest = (row, col) :: jpegMcuRest ctx.st row (col + 1) := by
          rw [inv.hrest, hrestStep]
        let rest' := jpegMcuRest ctx.st row (col + 1)
        have hrestEq : rest = (row, col) :: rest' := hrestCons
        have hg := inv.hgoDc
        rw [hrestEq, List.length_cons, JpegGoDcSafe] at hg
        have hcsSafe : JpegCsDcSafe ctx.st (ctx.data.drop ctx.st.scanOffset)
            (ctx.size - ctx.st.scanOffset) (ctx.st.nscan + 1) 0 dj := by
          have safe : JpegMcuDcSafe ctx.st (ctx.data.drop ctx.st.scanOffset)
              (ctx.size - ctx.st.scanOffset) dj := by
            split at hg
            · exact hg
            · exact hg.1
          unfold JpegMcuDcSafe at safe
          split at safe <;> exact safe
        have run := hMcuRun row col s dj outS outM
          ⟨⟨inv.corr⟩, inv.hl19, inv.hl20, inv.hrowlt, hcol, inv.hprefix, hcsSafe⟩
        have step : JpegMcuStep ctx row col s dj outS outM ∨
            JpegEarlyReturn s Gen.ni_jpeg_decode_into_loop7 result := by
          split at run
          · exact Or.inl run
          · rename_i e he
            obtain ⟨t, ret⟩ := run
            have hgo := inv.hgo
            rw [hrestEq, List.length_cons, jpegDecodeGo_cons, he] at hgo
            refine Or.inr ⟨e,t,hgo.symm,?_⟩
            rw [loop7_body_eq, loop7Body_shape]
            exact ExS.loop_ret (ExS.ite hcond (truthy_boolVal true) ret)
        rcases step with ⟨sB, dj1, outS1, outM1, hThen, hSpec, ⟨hCorrB⟩, hl19B, hl20B, hpref1⟩ | ret
        case inr => exact Or.inl ret
        rw [hSpec] at hg
        obtain ⟨_, hsafeNext⟩ := hg
        have hgoNext : jpegDecodeGo ctx.st (ctx.data.drop ctx.st.scanOffset)
            (ctx.size - ctx.st.scanOffset) (rest'.length + 1) rest' dj1 outS1 = result := by
          have hgo := inv.hgo
          rw [hrestEq] at hgo
          simp only [List.length_cons] at hgo
          rw [jpegDecodeGo_cons, hSpec] at hgo
          exact hgo
        -- step local 19
        have hInc : ExS Gen.prog sB loop7Step .normal
            { sB with locals := sB.locals.upd 19 (.int ⟨64, false⟩ (col + 1)) } := by
          apply loop7_inc_exs sB col hl19B
          have hcol1 := hcol
          have hx := jpegMcuX_lt_u64 ctx
          omega
        let sNext := { sB with locals := sB.locals.upd 19 (.int ⟨64, false⟩ (col + 1)) }
        have hCorrNext : JpegStateCorr ctx sNext dj1 outS1 outM1 :=
          JpegStateCorr.upd19 ctx sB dj1 outS1 outM1 hCorrB
            (.int ⟨64, false⟩ (col + 1))
        have hl19Next : sNext.locals 19 = some (.int ⟨64, false⟩ (col + 1)) := by simp [sNext]
        have hl20Next : sNext.locals 20 = some (.int ⟨64, false⟩ row) := by
          simpa [sNext, Locals.upd] using hl20B
        have hprefix : JpegOutPrefix ctx row (col + 1) outM1 outS1 := hpref1
        have hInvNext : JpegLoop7Inv ctx row (col + 1) result dj1 outS1 outM1 rest' sNext :=
          { corr := hCorrNext
            hl19 := hl19Next
            hl20 := hl20Next
            hrowlt := inv.hrowlt
            hcolle := by omega
            hrest := rfl
            hprefix := hprefix
            hgo := hgoNext
            hgoDc := hsafeNext }
        have hBody : ExS Gen.prog s loop7Body .normal sB := by
          rw [loop7Body_shape]
          exact ExS.ite hcond (truthy_boolVal true) hThen
        have hdnext : col + 1 + (d - 1) = mcuX := by omega
        rcases ih (d - 1) (by omega) dj1 outS1 outM1 rest' (col + 1) sNext hdnext hInvNext with
          ⟨e, t, eq, ret⟩ | ⟨djF, outSF, outMF, restF, sF, hRec, hInvNF⟩
        · refine Or.inl ⟨e,t,eq,?_⟩
          rw [loop7_body_eq] at ret ⊢
          exact ExS.loop_next hBody (Or.inl rfl) hInc ret
        have hLoop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop7 .normal sF := by
          rw [loop7_body_eq]
          exact ExS.loop_next hBody (Or.inl rfl) hInc (by simpa [loop7_body_eq] using hRec)
        exact Or.inr ⟨djF, outSF, outMF, restF, sF, hLoop, hInvNF⟩
  have hle : bx0 ≤ mcuX := inv0.hcolle
  exact hmain (mcuX - bx0) dj outS outM rest bx0 s0 (by omega) inv0

/-! ## Loop 8 wrapper -/

private theorem jpegLoop8_cond_false (ctx : JpegCtx) (s : State) (kk : Nat)
    (hl20 : s.locals 20 = some (.int ⟨64, false⟩ kk))
    (hg : JpegGlobal ctx s)
    (hkk : kk = jpegMcuY ctx) :
    EvE Gen.prog s (loopCondOf loop8Body) (boolVal false) := by
  dsimp [loopCondOf, loop8Body]
  refine EvE.bin (EvE.var hl20) (EvE.var hg.hl18) ?_
  rw [bin_u64_lt]
  have h' : ¬ kk < ((ctx.st.height + ctx.st.maxV * 8 - 1) / (ctx.st.maxV * 8)) := by
    rw [hkk]; unfold jpegMcuY jpegStMcuY; omega
  simp [h']

private theorem jpegLoop8_cond_true (ctx : JpegCtx) (s : State) (kk : Nat)
    (hl20 : s.locals 20 = some (.int ⟨64, false⟩ kk))
    (hg : JpegGlobal ctx s)
    (hkk : kk < jpegMcuY ctx) :
    EvE Gen.prog s (loopCondOf loop8Body) (boolVal true) := by
  dsimp [loopCondOf, loop8Body]
  refine EvE.bin (EvE.var hl20) (EvE.var hg.hl18) ?_
  rw [bin_u64_lt]
  have h' : kk < ((ctx.st.height + ctx.st.maxV * 8 - 1) / (ctx.st.maxV * 8)) := by
    simpa [jpegMcuY, jpegStMcuY] using hkk
  simp [h']

/-- Exact loop-8 run with the spec state carried through. -/
def JpegDecodePost (ctx : JpegCtx) (s : State) (result : Except Nat (List UInt8)) : Prop :=
  ∃ t, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop8
    (match result with | .error e => .ret (some (.int i32 e)) | .ok _ => .normal) t ∧
    ∀ out, result = .ok out → t.mem ctx.p.outPtr = some out ∧ t.ro = false

theorem jpegDecodeLoop_spec_inv (ctx : JpegCtx) (kk0 : Nat)
    (result : Except Nat (List UInt8)) (dj : DJ) (outS outM : List UInt8)
    (rest : List (Nat × Nat)) (s0 : State)
    (inv0 : JpegLoop8Inv ctx kk0 result dj outS outM rest s0)
    (hMcuRun : JpegMcuRun ctx) :
    JpegDecodePost ctx s0 result := by
  let mcuY := jpegMcuY ctx
  let Motive : Nat → Prop := fun d =>
    ∀ (dj : DJ) (outS outM : List UInt8) (rest : List (Nat × Nat))
      (kk : Nat) (s : State),
      kk + d = mcuY →
      JpegLoop8Inv ctx kk result dj outS outM rest s →
      JpegDecodePost ctx s result
  have hmain : ∀ d, Motive d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro dj outS outM rest kk s hkd inv
      by_cases hd0 : d = 0
      · subst d
        have hkkeq : kk = mcuY := by omega
        have hcond := jpegLoop8_cond_false ctx s kk inv.hl20 inv.corr.g hkkeq
        have hbody : ExS Gen.prog s loop8Body .brk s := by
          rw [loop8Body_shape]
          exact ExS.ite hcond (truthy_boolVal false) ExS.brk
        have hloop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop8 .normal s := by
          rw [loop8_body_eq]
          exact ExS.loop_brk hbody
        -- extract final output equality
        have hrestNil : rest = [] := by
          rw [inv.hrest]
          have hkkY : kk = jpegMcuY ctx := hkkeq
          rw [hkkY]
          exact jpegMcuRest_empty ctx.st (jpegMcuY ctx) 0 (by simp [jpegMcuY])
        have hgoNil := inv.hgo
        rw [hrestNil] at hgoNil
        have houtS : Except.ok outS = result := hgoNil
        have hprefix := inv.hprefix
        have hkkY : kk = jpegMcuY ctx := hkkeq
        rw [hkkY] at hprefix
        have houtEq : outM = outS :=
          JpegOutPrefix.eq_of_full ctx outM outS inv.corr.houtMlen inv.corr.houtSlen hprefix
        refine ⟨s, by rw [← houtS]; exact hloop, ?_⟩
        intro out eq
        exact ⟨by rw [inv.corr.houtM, houtEq, Except.ok.inj (houtS.trans eq)], inv.corr.g.hro⟩
      · have hklt : kk < mcuY := by omega
        have hcond := jpegLoop8_cond_true ctx s kk inv.hl20 inv.corr.g (by simpa [mcuY] using hklt)
        -- set local 19 = 0
        have hc0u64 : evalCast u64 (.int u32 0) = .ok (.int u64 0) := by
          simp [evalCast, IntTy.modulus]
        let sA := { s with locals := s.locals.upd 19 (.int ⟨64, false⟩ 0) }
        have hSet19 : ExS Gen.prog s
            (.set 19 (.cast u64 (.const (.int u32 0)))) .normal sA := by
          apply ExS.set
          exact EvE.cast (loop5_ev_const_u32_zero s) hc0u64
        have hCorrA : JpegStateCorr ctx sA dj outS outM :=
          JpegStateCorr.upd19 ctx s dj outS outM inv.corr (.int ⟨64, false⟩ 0)
        have hl19A : sA.locals 19 = some (.int ⟨64, false⟩ 0) := by simp [sA]
        have hl20A : sA.locals 20 = some (.int ⟨64, false⟩ kk) := by
          simpa [sA, Locals.upd] using inv.hl20
        have hInv7 : JpegLoop7Inv ctx kk 0 result dj outS outM rest sA :=
          { corr := hCorrA
            hl19 := hl19A
            hl20 := hl20A
            hrowlt := by simpa [mcuY] using hklt
            hcolle := Nat.zero_le _
            hrest := by simpa [jpegMcuRest] using inv.hrest
            hprefix := by simpa [jpegMcuRest] using inv.hprefix
            hgo := inv.hgo
            hgoDc := inv.hgoDc }
        rcases jpegColumn_loop_spec ctx kk 0 result dj outS outM rest sA hInv7 hMcuRun with
          ⟨e,t,eq,ret⟩ | ⟨dj1, outS1, outM1, rest1, sF7, hLoop7, hInv7NF⟩
        · refine ⟨t, ?_, fun _ h => by cases eq.symm.trans h⟩
          rw [eq, loop8_body_eq, loop8Body_shape]
          exact ExS.loop_ret (ExS.ite hcond (truthy_boolVal true) (ExS.seq hSet19 ret))
        rcases hInv7NF with ⟨hInv7F⟩
        have hThen : ExS Gen.prog s loop8Then .normal sF7 := by
          simpa [loop8Then] using ExS.seq hSet19 hLoop7
        have hrest1 : rest1 = jpegMcuRest ctx.st (kk + 1) 0 := by
          rw [hInv7F.hrest]
          exact jpegMcuRest_row_end ctx.st kk
            (by simpa [mcuY, jpegMcuY, jpegStMcuY] using hklt)
        have hpref1 : JpegOutPrefix ctx (kk + 1) 0 outM1 outS1 :=
          JpegOutPrefix.row_end ctx kk outM1 outS1 hInv7F.hprefix
        -- step local 20
        have hInc : ExS Gen.prog sF7 loop8Step .normal
            { sF7 with locals := sF7.locals.upd 20 (.int ⟨64, false⟩ (kk + 1)) } := by
          apply loop8_inc_exs sF7 kk hInv7F.hl20
          have hk := hklt
          have hy := jpegMcuY_lt_u64 ctx
          omega
        let sNext := { sF7 with locals := sF7.locals.upd 20 (.int ⟨64, false⟩ (kk + 1)) }
        have hCorrNext : JpegStateCorr ctx sNext dj1 outS1 outM1 :=
          JpegStateCorr.upd20 ctx sF7 dj1 outS1 outM1 hInv7F.corr
            (.int ⟨64, false⟩ (kk + 1))
        have hl20Next : sNext.locals 20 = some (.int ⟨64, false⟩ (kk + 1)) := by simp [sNext]
        have hInvNext : JpegLoop8Inv ctx (kk + 1) result dj1 outS1 outM1 rest1 sNext :=
          { corr := hCorrNext
            hl20 := hl20Next
            hkkle := by omega
            hrest := hrest1
            hprefix := hpref1
            hgo := hInv7F.hgo
            hgoDc := hInv7F.hgoDc }
        have hBody : ExS Gen.prog s loop8Body .normal sF7 := by
          rw [loop8Body_shape]
          exact ExS.ite hcond (truthy_boolVal true) hThen
        have hkdnext : kk + 1 + (d - 1) = mcuY := by omega
        obtain ⟨sF, hRec, post⟩ :=
          ih (d - 1) (by omega) dj1 outS1 outM1 rest1 (kk + 1) sNext hkdnext hInvNext
        refine ⟨sF, ?_, post⟩
        rw [loop8_body_eq] at hRec ⊢
        exact ExS.loop_next hBody (Or.inl rfl) hInc hRec
  have hkk0le : kk0 ≤ mcuY := inv0.hkkle
  exact hmain (mcuY - kk0) dj outS outM rest kk0 s0 (by omega) inv0

/-! ## Concrete top theorem -/

/-- Given the per-MCU callback and a successful spec decode, loop 8 runs to
    normal completion and leaves the successful spec output in `outPtr`. -/
theorem jpegDecodeLoop_spec (ctx : JpegCtx) (outCap : Nat)
    (result : Except Nat (List UInt8)) (s0 : State)
    (hDec : jpegDecodeInto ctx.st ctx.size ctx.data outCap = result)
    (hcap : ctx.st.width * ctx.st.channels * ctx.st.height ≤ outCap)
    (hrestart : ¬ (ctx.st.haveRestart = true ∧ ctx.st.restart ≠ 0))
    (hg : JpegGlobal ctx s0)
    (hl20 : s0.locals 20 = some (.int ⟨64, false⟩ 0))
    (hblocks : s0.mem ctx.p.blockPtr = some
      (jpegBlockWordsBytes (jpegDecodeInitDJ ctx.st).blocks))
    (hdec : s0.mem ctx.p.declkPtr = some (jpegDecodeInitDJ ctx.st).dec)
    (hout : s0.mem ctx.p.outPtr = some (jpegInitOut ctx.st))
    (htmp : ∃ tmpblk : List UInt8, s0.mem ctx.p.tmpPtr = some tmpblk ∧ tmpblk.length = 512)
    (hbr : JpegBrMatch ctx s0 (jpegDecodeInitDJ ctx.st).br)
    (hpd0 : s0.locals 22 = some (.int ⟨32, true⟩ 0))
    (hpd1 : s0.locals 23 = some (.int ⟨32, true⟩ 0))
    (hpd2 : s0.locals 24 = some (.int ⟨32, true⟩ 0))
    (hDcSafe : JpegGoDcSafe ctx.st (ctx.data.drop ctx.st.scanOffset)
      (ctx.size - ctx.st.scanOffset) ((jpegMcuList ctx.st).length + 1)
      (jpegMcuList ctx.st) (jpegDecodeInitDJ ctx.st) (jpegInitOut ctx.st))
    (hMcuRun : JpegMcuRun ctx) :
    JpegDecodePost ctx s0 result := by
  let st := ctx.st
  let ent := ctx.data.drop st.scanOffset
  let esize := ctx.size - st.scanOffset
  let dj0 := jpegDecodeInitDJ st
  let out0 := jpegInitOut st
  let rest0 := jpegMcuList st
  have hgo0 : jpegDecodeGo st ent esize (rest0.length + 1) rest0 dj0 out0 = result := by
    rw [jpegDecodeInto_eq_go, ite_eq_right (Nat.ne_of_gt ctx.hLayout.stride_pos),
      ite_eq_right (Nat.not_lt_of_ge hcap), ite_eq_right hrestart] at hDec
    exact hDec
  have hcorr : JpegStateCorr ctx s0 dj0 out0 out0 :=
    { g := hg
      hblocks := hblocks
      hblocksLen := by simp [dj0, jpegDecodeInitDJ, st]
      hwrap := by
        intro i hi
        have hget : dj0.blocks.getD i 0 = 0 := by
          simp [dj0, jpegDecodeInitDJ]
        rw [hget]
        exact (jpegWrapI16_zero).symm
      hdec := hdec
      hdecLen := by simp [dj0, jpegDecodeInitDJ, st]
      houtM := hout
      houtSlen := by simp [out0, jpegInitOut, st]
      houtMlen := by simp [out0, jpegInitOut, st]
      htmp := htmp
      hbr := hbr
      hpd0 := by
        simpa [dj0, jpegDecodeInitDJ, IntTy.wrap, IntTy.modulus] using hpd0
      hpd1 := by
        simpa [dj0, jpegDecodeInitDJ, IntTy.wrap, IntTy.modulus] using hpd1
      hpd2 := by
        simpa [dj0, jpegDecodeInitDJ, IntTy.wrap, IntTy.modulus] using hpd2 }
  have hrest0 : rest0 = jpegMcuRest st 0 0 := by
    simpa [rest0, st] using jpegMcuRest_start st
  have hinv : JpegLoop8Inv ctx 0 result dj0 out0 out0 rest0 s0 :=
    { corr := hcorr
      hl20 := hl20
      hkkle := Nat.zero_le _
      hrest := hrest0
      hprefix := JpegOutPrefix.refl ctx 0 0 out0
      hgo := hgo0
      hgoDc := by simpa [st, ent, esize, rest0] using hDcSafe }
  exact jpegDecodeLoop_spec_inv ctx 0 result dj0 out0 out0 rest0 s0 hinv hMcuRun

end NANO.C.Proofs
