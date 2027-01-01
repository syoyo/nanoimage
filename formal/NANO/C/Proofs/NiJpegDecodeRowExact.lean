/-
  Row-level exact invariants for `ni_jpeg_decode_into`.

  This module lifts the block-level exact theorems of
  `NiJpegDecodeLoop7Final` to the component and row loops.  Every hypothesis
  is caller-side data (entropy witnesses, slice bounds, wrap identities and
  exact `localsAt`/`memAt` invariants); no abstract `ExS` step hypothesis
  about any target loop is assumed.

  Status: the generalized block-body composition, the component-1 and
  component-2 block mirrors, and component-index-generalized DC step
  theorems are established here.  The loop-3/row chain is NOT landed: the
  generated loop-2 body selects the DC predictor with state-dependent
  conditionals, so there is currently no exact loop-2 induction whose step
  can be discharged by the `jpegBlockBodyWith` mirrors.  Consequently
  `loop7_row_exact` and the step-hypothesis-free top theorem remain open.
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
import NANO.C.Proofs.NiJpegDecodeTop6
import NANO.C.Proofs.NiJpegDecodeDcStep
import NANO.C.Proofs.NiJpegDecodeLoop7Post
import NANO.C.Proofs.NiJpegDecodeAcExact
import NANO.C.Proofs.NiJpegDecodeBodies
import NANO.C.Proofs.NiJpegDecodeLoop7Final

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- All data needed by the DC step of one component block.  These are
    caller-side data (entropy witnesses, slice bounds, wrap identities), never
    an `ExS` hypothesis about a caller loop. -/
structure DcXData (s : State) (brPtr infoPtr blockPtr : Nat) (base predLocal comp : Nat) : Type where
  dcTbl : Nat
  tbl : Nat
  sym : Nat
  val : Nat
  ext : Nat
  pd0 : Nat
  pdsum : Nat
  q0 : Nat
  dc : Nat
  blk : List UInt8
  tail : List UInt8
  infoBlk : List UInt8
  bd : Nat
  esize : Nat
  bp : Nat
  bb : Nat
  bc : Nat
  saw : Nat
  hl2 : s.locals 2 = some (.ptr infoPtr 0)
  hl5 : s.locals 5 = some (.ptr blockPtr 0)
  hl8 : s.locals 8 = some (.ptr brPtr 0)
  hl21 : s.locals 21 = some (.int ⟨8, false⟩ comp)
  hlPred : s.locals predLocal = some (.int ⟨32, true⟩ pd0)
  hl25 : s.locals 25 = some (.int ⟨32, true⟩ pd0)
  hl30 : s.locals 30 = some (.int ⟨32, true⟩ ext)
  hl33 : s.locals 33 = some (.int ⟨32, true⟩ 0)
  hl37 : s.locals 37 = some (.int ⟨64, false⟩ base)
  hro : s.ro = false
  hsel : EvE Gen.prog s
    (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3316) (.var 21) 1))
    (.int ⟨8, false⟩ dcTbl)
  hselcast : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ dcTbl) = .ok (.int ⟨32, true⟩ tbl)
  hsymle : sym ≤ 11
  hsympos : 0 < sym
  sH : State
  hbrH : ExS Gen.prog
    ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int ⟨32, true⟩ tbl], s.mem, s.ro⟩
    Gen.ni_jpeg_decode_huffman.body (.ret (some (.int ⟨32, true⟩ 1))) sH ∧
    sH.mem brPtr = some (jbrBlockV bd esize bp bb bc saw 0 sym tail)
  sB : State
  hbrB : ExS Gen.prog
    ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sym], sH.mem, s.ro⟩
    Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB ∧
    sB.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail)
  hval : val < 4294967296
  hsym32 : sym < 4294967296
  hpd0 : pd0 < 2147483648
  hext32 : ext < 2147483648
  hpdsum : pdsum = pd0 + ext
  hpdsum32 : pdsum < 2147483648
  hpdsum16 : pdsum < 32768
  hextend : IntTy.wrap ⟨32, true⟩ (jpegExtend val sym) = ext
  hinfoB : sB.mem infoPtr = some infoBlk
  hinfoLen : 40 + 64 ≤ infoBlk.length
  hblkB : sB.mem blockPtr = some blk
  hquant : load sB.mem (.int ⟨8, false⟩) (.ptr infoPtr 39) = .ok (.int ⟨8, false⟩ q0)
  hq0 : q0 < 256
  hprod31 : pdsum * q0 < 2147483648
  hMulVal : evalBin .mul (some ⟨32, true⟩) (.int ⟨32, true⟩ pdsum) (.int ⟨32, true⟩ q0) =
    .ok (.int ⟨32, true⟩ (pdsum * q0))
  hdc32 : IntTy.wrap ⟨32, true⟩ ((pdsum : Int) * (q0 : Int)) = (pdsum * q0)
  hdc : IntTy.wrap ⟨16, true⟩ ((pdsum * q0 : Nat) : Int) = dc
  hdc16 : dc < 65536
  hblk : s.mem blockPtr = some blk
  hoff : base * 2 + 2 ≤ blk.length
  hinfoNeBlock : infoPtr ≠ blockPtr
  hbrNeBlock : brPtr ≠ blockPtr
  hinfoNeBr : infoPtr ≠ brPtr


/-- The generated block body with the component-specific DC statement made
    explicit.  `jpegBlockBody` (`NiJpegDecodeBlockCompose`) is the special case
    `dcStmt = niJpegDecodeDcStmt`, which updates the component-0 predictor
    (local 22).  Components 1 and 2 update locals 23 and 24 respectively. -/
def jpegBlockBodyWith (dcStmt : Stmt) : Stmt :=
  niJpegDecodePrologueAux
    [ .set 37 jpegBlockBaseExpr,
      .seq (.set 26 (.const (.int ⟨32, false⟩ 0))) Gen.ni_jpeg_decode_into_loop0,
      dcStmt,
      .seq (.set 26 (.const (.int ⟨32, false⟩ 1))) Gen.ni_jpeg_decode_into_loop1,
      jpegIdctCallStmt ]

theorem jpegBlockBodyWith_eq (dcStmt : Stmt) :
    jpegBlockBodyWith dcStmt =
      niJpegDecodePrologueAux
        [ .set 37 jpegBlockBaseExpr,
          .seq (.set 26 (.const (.int ⟨32, false⟩ 0))) Gen.ni_jpeg_decode_into_loop0,
          dcStmt,
          .seq (.set 26 (.const (.int ⟨32, false⟩ 1))) Gen.ni_jpeg_decode_into_loop1,
          jpegIdctCallStmt ] := rfl

/-- The DC step for the first scan component. -/
theorem ni_jpeg_decode_into_dc_step_C0_exs_gen (s : State) (brPtr infoPtr blockPtr : Nat)
    (dcTbl tbl sym val ext pd0 pdsum base q0 dc : Nat)
    (blk tail infoBlk : List UInt8) (bd esize bp bb bc saw : Nat)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.ptr blockPtr 0))
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (cc : Nat) (hl21 : s.locals 21 = some (.int ⟨8, false⟩ cc))
    (hl22 : s.locals 22 = some (.int ⟨32, true⟩ pd0))
    (hl25 : s.locals 25 = some (.int ⟨32, true⟩ pd0))
    (hl33 : s.locals 33 = some (.int ⟨32, true⟩ 0))
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base))
    (hro : s.ro = false)
    (hsel : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3316) (.var 21) 1))
      (.int ⟨8, false⟩ dcTbl))
    (hselcast : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ dcTbl) = .ok (.int ⟨32, true⟩ tbl))
    (hsymle : sym ≤ 11) (hsympos : 0 < sym)
    (sH : State)
    (hbrH : ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int ⟨32, true⟩ tbl], s.mem, s.ro⟩
      Gen.ni_jpeg_decode_huffman.body (.ret (some (.int ⟨32, true⟩ 1))) sH ∧
      sH.mem brPtr = some (jbrBlockV bd esize bp bb bc saw 0 sym tail))
    (sB : State)
    (hbrB : ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sym], sH.mem, s.ro⟩
      Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB ∧
      sB.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hval : val < 4294967296) (hsym32 : sym < 4294967296)
    (hpd0 : pd0 < 2147483648) (hext32 : ext < 2147483648)
    (hpdsum : pdsum = pd0 + ext) (hpdsum32 : pdsum < 2147483648) (hpdsum16 : pdsum < 32768)
    (hextend : IntTy.wrap ⟨32, true⟩ (jpegExtend val sym) = ext)
    (hinfoB : sB.mem infoPtr = some infoBlk) (hinfoLen : 40 + 64 ≤ infoBlk.length)
    (hblkB : sB.mem blockPtr = some blk)
    (hquant : load sB.mem (.int ⟨8, false⟩) (.ptr infoPtr 39) = .ok (.int ⟨8, false⟩ q0))
    (hq0 : q0 < 256)
    (hprod31 : pdsum * q0 < 2147483648)
    (hMulVal : evalBin .mul (some ⟨32, true⟩) (.int ⟨32, true⟩ pdsum) (.int ⟨32, true⟩ q0) =
      .ok (.int ⟨32, true⟩ (pdsum * q0)))
    (hdc32 : IntTy.wrap ⟨32, true⟩ ((pdsum : Int) * (q0 : Int)) = (pdsum * q0))
    (hdc : IntTy.wrap ⟨16, true⟩ ((pdsum * q0 : Nat) : Int) = dc) (hdc16 : dc < 65536)
    (hblk : s.mem blockPtr = some blk) (hoff : base * 2 + 2 ≤ blk.length)
    (hinfoNeBlock : infoPtr ≠ blockPtr) (hbrNeBlock : brPtr ≠ blockPtr)
    (hinfoNeBr : infoPtr ≠ brPtr) :
    ∃ s', ExS Gen.prog s niJpegDecodeDcStmtC0 .normal s' ∧
      s'.locals 22 = some (.int ⟨32, true⟩ pdsum) ∧
      s'.mem blockPtr = some (jbrPatch blk (base * 2) (encodeLE 2 dc)) := by
  -- 1. Huffman DC call
  let s1 := huffCallFinal s sH
  have hHCall : ExS Gen.prog s
      (.call (some 31) 41 [.var 8, .var 2,
        .cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3316) (.var 21) 1))])
      .normal s1 :=
    (ni_jpeg_huffman_call_exs s brPtr infoPtr dcTbl tbl hl2 hl8 hsel hselcast sH hbrH.1).1
  have hlOther1 : ∀ j, j ≠ 31 → s1.locals j = s.locals j :=
    (ni_jpeg_huffman_call_exs s brPtr infoPtr dcTbl tbl hl2 hl8 hsel hselcast sH hbrH.1).2
  have hl8_1 : s1.locals 8 = some (.ptr brPtr 0) := (hlOther1 8 (by decide)).trans hl8
  have hl2_1 : s1.locals 2 = some (.ptr infoPtr 0) := (hlOther1 2 (by decide)).trans hl2
  have hl31_1 : s1.locals 31 = some (.int ⟨32, true⟩ 1) := by simpa [s1, huffCallFinal]
  have hbr1 : s1.mem brPtr = some (jbrBlockV bd esize bp bb bc saw 0 sym tail) := by
    exact hbrH.2
  have hOk1 : EvE Gen.prog s1
      (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    refine EvE.bin (EvE.var hl31_1) (EvE.const _) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]
  have hGate1 : ExS Gen.prog s1
      (.ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
        (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip) .normal s1 :=
    ExS.ite hOk1 (truthy_boolVal false) ExS.skip
  -- 2. read the decoded symbol
  have hF40 : EvE Gen.prog s1 (.field (.var 8) 40) (.ptr brPtr 40) :=
    EvE.field (EvE.var hl8_1) (ptrAddN_ok hbr1 (by simp [jbrBlockV] <;> omega))
  have hLoadSym : EvE Gen.prog s1 (.load (.int ⟨8, false⟩) (.field (.var 8) 40))
      (.int ⟨8, false⟩ sym) :=
    EvE.load hF40 (jpeg_load_u8_at s1.mem brPtr 40 sym
      (jbrBlockV bd esize bp bb bc saw 0 sym tail) hbr1 (by simp [jbrBlockV] <;> omega)
      (jbrBlockV_slice_sym bd esize bp bb bc saw 0 sym tail) (by omega))
  let s2 := { s1 with locals := s1.locals.upd 28 (.int ⟨8, false⟩ sym) }
  have hSet28 : ExS Gen.prog s1 (.set 28 (.load (.int ⟨8, false⟩) (.field (.var 8) 40))) .normal s2 :=
    ExS.set hLoadSym
  have hl28_2 : s2.locals 28 = some (.int ⟨8, false⟩ sym) := by simpa [s2, s1, huffCallFinal]
  have hl8_2 : s2.locals 8 = some (.ptr brPtr 0) := by simpa [s2, s1]
  -- 3. category gate
  have hcSym : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sym) =
      .ok (.int ⟨32, false⟩ sym) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, hsymle, Nat.mod_eq_of_lt (by omega : sym < 4294967296)]
  have hSymGt : EvE Gen.prog s2
      (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 11)))
      (boolVal false) := by
    refine EvE.bin (EvE.cast (EvE.var hl28_2) hcSym) (EvE.const _) ?_
    rw [bin_u32_gt, decide_eq_false (by omega : ¬ sym > 11)]
  have hGate2 : ExS Gen.prog s2
      (.ite (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 11)))
        (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip) .normal s2 :=
    ExS.ite hSymGt (truthy_boolVal false) ExS.skip
  have hSymNe : EvE Gen.prog s2
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal true) := by
    refine EvE.bin (EvE.cast (EvE.var hl28_2) hcSym) (EvE.const _) ?_
    rw [bin_u32_ne, decide_eq_true (by omega : sym ≠ 0)]
  -- 4. bit-read + extend
  have hbitsBody : ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sym], s2.mem, s.ro⟩
      Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB := by
    simpa [s2, s1, huffCallFinal] using hbrB.1
  have hBCall : ExS Gen.prog s2
      (.call (some 31) 40 [.var 8, .cast ⟨32, false⟩ (.var 28)]) .normal
      (getBitsFinal s2 sB) :=
    (ni_jpeg_get_bits_call_exs s2 brPtr sym hl8_2 hl28_2 hcSym sB hbitsBody).1
  let s3 := getBitsFinal s2 sB
  have hl8_3 : s3.locals 8 = some (.ptr brPtr 0) := by simpa [s3, getBitsFinal, s2, s1]
  have hl28_3 : s3.locals 28 = some (.int ⟨8, false⟩ sym) := by simpa [s3, getBitsFinal, s2, s1, huffCallFinal]
  have hl31_3 : s3.locals 31 = some (.int ⟨32, true⟩ 1) := by simpa [s3, getBitsFinal]
  have hbr3 : s3.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail) := by
    exact hbrB.2
  have hOk3 : EvE Gen.prog s3
      (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    refine EvE.bin (EvE.var hl31_3) (EvE.const _) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]
  have hGate3 : ExS Gen.prog s3
      (.ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
        (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip) .normal s3 :=
    ExS.ite hOk3 (truthy_boolVal false) ExS.skip
  have hF36 : EvE Gen.prog s3 (.field (.var 8) 36) (.ptr brPtr 36) :=
    EvE.field (EvE.var hl8_3) (ptrAddN_ok hbr3 (by simp [jbrBlockV] <;> omega))
  have hLoadVal : EvE Gen.prog s3 (.load (.int ⟨32, false⟩) (.field (.var 8) 36))
      (.int ⟨32, false⟩ val) :=
    EvE.load hF36 (load_u32_at s3.mem brPtr 36 val
      (jbrBlockV bd esize bp bb bc saw val sym tail) hbr3 (by simp [jbrBlockV] <;> omega)
      (jbrBlockV_slice_val bd esize bp bb bc saw val sym tail) hval)
  let s4 := { s3 with locals := s3.locals.upd 29 (.int ⟨32, false⟩ val) }
  have hSet29 : ExS Gen.prog s3 (.set 29 (.load (.int ⟨32, false⟩) (.field (.var 8) 36))) .normal s4 :=
    ExS.set hLoadVal
  have hl29_4 : s4.locals 29 = some (.int ⟨32, false⟩ val) := by simpa [s4]
  have hl28_4 : s4.locals 28 = some (.int ⟨8, false⟩ sym) := by simpa [s4]
  have hExt : EvE Gen.prog s4 (.call 37 [.var 29, .cast ⟨32, false⟩ (.var 28)])
      (.int ⟨32, true⟩ ext) :=
    ni_jpeg_extend_call_ev s4 val sym ext hval hsym32 hl29_4 hl28_4 hcSym hextend
  let s5 := { s4 with locals := s4.locals.upd 30 (.int ⟨32, true⟩ ext) }
  have hSet30 : ExS Gen.prog s4 (.set 30 (.call 37 [.var 29, .cast ⟨32, false⟩ (.var 28)])) .normal s5 :=
    ExS.set hExt
  -- 5. predictor update (c = 0)
  have hl22_5 : s5.locals 22 = some (.int ⟨32, true⟩ pd0) := by simpa [s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal]
  have hl30_5 : s5.locals 30 = some (.int ⟨32, true⟩ ext) := by simpa [s5]
  have hAddPd : EvE Gen.prog s5
      (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 22)) (.cast ⟨32, true⟩ (.var 30))))
      (.int ⟨32, true⟩ pdsum) := by
    have hadd : evalBin .add (some ⟨32, true⟩)
        (.int ⟨32, true⟩ pd0) (.int ⟨32, true⟩ ext) =
        .ok (.int ⟨32, true⟩ (pdsum)) := by
      have hin : IntTy.inRange ⟨32, true⟩ ((pd0 : Int) + (ext : Int)) = true := by
        have hsumInt : (pd0 : Int) + (ext : Int) = (pdsum : Int) := by omega
        rw [hsumInt]
        simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.signed, IntTy.width]
        omega
      have hw : IntTy.wrap ⟨32, true⟩ ((pd0 : Int) + (ext : Int)) = pdsum := by
        rw [show (pd0 : Int) + (ext : Int) = (pd0 + ext : Nat) by norm_num, ← hpdsum]
        exact wrap_i32_ofNat hpdsum32
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, arith, hin, hw,
        toInt_i32_small hpd0, toInt_i32_small hext32]
    refine EvE.cast (EvE.bin
      (EvE.cast (EvE.var hl22_5) (ev_cast_i32_id pd0 hpd0))
      (EvE.cast (EvE.var hl30_5) (ev_cast_i32_id ext hext32)) hadd) ?_
    exact ev_cast_i32_id pdsum hpdsum32
  let s6 := { s5 with locals := s5.locals.upd 22 (.int ⟨32, true⟩ pdsum) }
  have hSet22 : ExS Gen.prog s5
      (.set 22 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 22)) (.cast ⟨32, true⟩ (.var 30))))) .normal s6 :=
    ExS.set hAddPd
  -- 6. set pdc = pd0 (c = 0), then quantizer read and DC store
  let s7 := { s6 with locals := s6.locals.upd 25 (.int ⟨32, true⟩ pdsum) }
  have hSet25 : ExS Gen.prog s6 (.set 25 (.var 22)) .normal s7 :=
    ExS.set (EvE.var (by simp [s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal]))
  have hinfo7 : s7.mem infoPtr = some infoBlk := by
    simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal, Mem.upd, hinfoNeBlock, hinfoNeBr] using hinfoB
  have hq7 : load s7.mem (.int ⟨8, false⟩) (.ptr infoPtr 39) =
      .ok (.int ⟨8, false⟩ q0) := by
    simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal, Mem.upd,
      hinfoNeBlock, hinfoNeBr] using hquant
  have hf39 : EvE Gen.prog s7 (.field (.var 2) 39) (.ptr infoPtr 39) :=
    EvE.field (EvE.var (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hl2))
      (ptrAddN_ok hinfo7 (Nat.le_trans (by norm_num : 39 ≤ 104) (by omega : 104 ≤ infoBlk.length)))
  have hpadd1 : ptrAdd s7.mem (.ptr infoPtr 39) (IntTy.toInt ⟨32, true⟩ 0 * (64 : Int)) =
      .ok (.ptr infoPtr 39) := by
    simp [ptrAdd, hinfo7, IntTy.toInt] <;> omega
  have hidx1 : EvE Gen.prog s7 (.index (.field (.var 2) 39) (.var 33) 64)
      (.ptr infoPtr 39) :=
    EvE.index (t := ⟨32, true⟩) (i := 0) hf39
      (EvE.var (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hl33)) hpadd1
  have hpadd2 : ptrAdd s7.mem (.ptr infoPtr 39) (IntTy.toInt ⟨32, true⟩ 0 * (1 : Int)) =
      .ok (.ptr infoPtr 39) := by
    simp [ptrAdd, hinfo7, IntTy.toInt] <;> omega
  have hidx2 : EvE Gen.prog s7
      (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1)
      (.ptr infoPtr 39) := EvE.index (t := ⟨32, true⟩) (i := 0) hidx1 (EvE.const _) hpadd2
  have hQ : EvE Gen.prog s7
      (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1))
      (.int ⟨8, false⟩ q0) := EvE.load hidx2 hq7
  have hcQ : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ q0) = .ok (.int ⟨32, true⟩ q0) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, hq0, Nat.mod_eq_of_lt (by omega : q0 < 4294967296)]
  have hMul : evalBin .mul (some ⟨32, true⟩)
      (.int ⟨32, true⟩ pdsum) (.int ⟨32, true⟩ q0) =
      .ok (.int ⟨32, true⟩ (pdsum * q0)) := hMulVal
  have hCastDc : evalCast ⟨16, true⟩ (.int ⟨32, true⟩ (pdsum * q0)) =
      .ok (.int ⟨16, true⟩ dc) := by
    have ht : IntTy.toInt ⟨32, true⟩ (pdsum * q0) = (pdsum * q0 : Int) :=
      toInt_i32_small hprod31
    rw [evalCast]
    simp [ht]
    rw [show (pdsum : Int) * (q0 : Int) = ((pdsum * q0 : Nat) : Int) by norm_num]
    exact hdc
  have hvDc : EvE Gen.prog s7
      (.cast ⟨16, true⟩ (.bin .mul (some ⟨32, true⟩) (.var 25)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1)))))
      (.int ⟨16, true⟩ dc) := by
    refine EvE.cast (EvE.bin (EvE.var (by simp [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] : s7.locals 25 = some (.int ⟨32, true⟩ pdsum)))
      (EvE.cast hQ hcQ) hMul) hCastDc
  have hAddr : EvE Gen.prog s7 (.index (.var 5) (.var 37) 2)
      (.ptr blockPtr (base * 2)) := by
    have hb7 : s7.mem blockPtr = some blk := by
      simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal, Mem.upd, hbrNeBlock] using hblkB
    refine EvE.index (EvE.var (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hl5))
      (EvE.var (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hl37)) ?_
    simp [ptrAddN, hb7]
    omega
  let s8 := { s7 with mem := s7.mem.upd blockPtr (jbrPatch blk (base * 2) (encodeLE 2 dc)) }
  have hStore : ExS Gen.prog s7
      (.store (.int ⟨16, true⟩) (.index (.var 5) (.var 37) 2)
        (.cast ⟨16, true⟩ (.bin .mul (some ⟨32, true⟩) (.var 25)
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
            (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1))))))
      .normal s8 := by
    apply ExS.store hAddr hvDc (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hro)
    rw [jpeg_store_i16_at s7.mem blockPtr (base * 2) dc blk
      (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal, Mem.upd, hbrNeBlock] using hblkB)
      hoff hdc16]
  -- 7. chain the statements, flat right-nested to match `niJpegDecodeDcStmtC0`
  have t4 : ExS Gen.prog s2
      (.ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 0)))
        dcInnerStmtC0 .skip) .normal s6 := by
    exact ExS.ite (p := Gen.prog) (s := s2)
      (c := (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 0))))
      (a := dcInnerStmtC0) (b := .skip) (vc := boolVal true) (bc := true) (r := .normal) (s' := s6)
      hSymNe (truthy_boolVal true)
      (by simpa [dcInnerStmtC0] using
        (ExS.seq hBCall (ExS.seq hGate3 (ExS.seq hSet29 (ExS.seq hSet30 hSet22)))))
  have hg := dc_range_gate (s := s7) (n := pdsum) (by simp [s7, Locals.upd])
    (toInt_i32_small hpdsum32)
  rw [if_neg (by omega : ¬ ((pdsum : Int) < -32768 ∨ (pdsum : Int) > 32767))] at hg
  have u1 := ExS.seq hSet25 (ExS.seq hg hStore)
  have u2 := ExS.seq t4 u1
  have u3 := ExS.seq hGate2 u2
  have u4 := ExS.seq hSet28 u3
  have u5 := ExS.seq hGate1 u4
  have tFinal := ExS.seq hHCall u5
  refine ⟨s8, ?_, ?_, ?_⟩
  · simpa [niJpegDecodeDcStmtC0, dcStmtListC0, niJpegDecodePrologueAux, s8, s7,
      huffCallFinal, getBitsFinal, s2, s3, s4, s5, s6] using tFinal
  · simp [s8, s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal]
  · simp [s8, Mem.upd]

/-- The DC step for the first scan component. -/
theorem ni_jpeg_decode_into_dc_step_C1_exs_gen (s : State) (brPtr infoPtr blockPtr : Nat)
    (dcTbl tbl sym val ext pd0 pdsum base q0 dc : Nat)
    (blk tail infoBlk : List UInt8) (bd esize bp bb bc saw : Nat)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.ptr blockPtr 0))
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (cc : Nat) (hl21 : s.locals 21 = some (.int ⟨8, false⟩ cc))
    (hl22 : s.locals 23 = some (.int ⟨32, true⟩ pd0))
    (hl25 : s.locals 25 = some (.int ⟨32, true⟩ pd0))
    (hl33 : s.locals 33 = some (.int ⟨32, true⟩ 0))
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base))
    (hro : s.ro = false)
    (hsel : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3316) (.var 21) 1))
      (.int ⟨8, false⟩ dcTbl))
    (hselcast : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ dcTbl) = .ok (.int ⟨32, true⟩ tbl))
    (hsymle : sym ≤ 11) (hsympos : 0 < sym)
    (sH : State)
    (hbrH : ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int ⟨32, true⟩ tbl], s.mem, s.ro⟩
      Gen.ni_jpeg_decode_huffman.body (.ret (some (.int ⟨32, true⟩ 1))) sH ∧
      sH.mem brPtr = some (jbrBlockV bd esize bp bb bc saw 0 sym tail))
    (sB : State)
    (hbrB : ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sym], sH.mem, s.ro⟩
      Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB ∧
      sB.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hval : val < 4294967296) (hsym32 : sym < 4294967296)
    (hpd0 : pd0 < 2147483648) (hext32 : ext < 2147483648)
    (hpdsum : pdsum = pd0 + ext) (hpdsum32 : pdsum < 2147483648) (hpdsum16 : pdsum < 32768)
    (hextend : IntTy.wrap ⟨32, true⟩ (jpegExtend val sym) = ext)
    (hinfoB : sB.mem infoPtr = some infoBlk) (hinfoLen : 40 + 64 ≤ infoBlk.length)
    (hblkB : sB.mem blockPtr = some blk)
    (hquant : load sB.mem (.int ⟨8, false⟩) (.ptr infoPtr 39) = .ok (.int ⟨8, false⟩ q0))
    (hq0 : q0 < 256)
    (hprod31 : pdsum * q0 < 2147483648)
    (hMulVal : evalBin .mul (some ⟨32, true⟩) (.int ⟨32, true⟩ pdsum) (.int ⟨32, true⟩ q0) =
      .ok (.int ⟨32, true⟩ (pdsum * q0)))
    (hdc32 : IntTy.wrap ⟨32, true⟩ ((pdsum : Int) * (q0 : Int)) = (pdsum * q0))
    (hdc : IntTy.wrap ⟨16, true⟩ ((pdsum * q0 : Nat) : Int) = dc) (hdc16 : dc < 65536)
    (hblk : s.mem blockPtr = some blk) (hoff : base * 2 + 2 ≤ blk.length)
    (hinfoNeBlock : infoPtr ≠ blockPtr) (hbrNeBlock : brPtr ≠ blockPtr)
    (hinfoNeBr : infoPtr ≠ brPtr) :
    ∃ s', ExS Gen.prog s niJpegDecodeDcStmtC1 .normal s' ∧
      s'.locals 23 = some (.int ⟨32, true⟩ pdsum) ∧
      s'.mem blockPtr = some (jbrPatch blk (base * 2) (encodeLE 2 dc)) := by
  -- 1. Huffman DC call
  let s1 := huffCallFinal s sH
  have hHCall : ExS Gen.prog s
      (.call (some 31) 41 [.var 8, .var 2,
        .cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3316) (.var 21) 1))])
      .normal s1 :=
    (ni_jpeg_huffman_call_exs s brPtr infoPtr dcTbl tbl hl2 hl8 hsel hselcast sH hbrH.1).1
  have hlOther1 : ∀ j, j ≠ 31 → s1.locals j = s.locals j :=
    (ni_jpeg_huffman_call_exs s brPtr infoPtr dcTbl tbl hl2 hl8 hsel hselcast sH hbrH.1).2
  have hl8_1 : s1.locals 8 = some (.ptr brPtr 0) := (hlOther1 8 (by decide)).trans hl8
  have hl2_1 : s1.locals 2 = some (.ptr infoPtr 0) := (hlOther1 2 (by decide)).trans hl2
  have hl31_1 : s1.locals 31 = some (.int ⟨32, true⟩ 1) := by simpa [s1, huffCallFinal]
  have hbr1 : s1.mem brPtr = some (jbrBlockV bd esize bp bb bc saw 0 sym tail) := by
    exact hbrH.2
  have hOk1 : EvE Gen.prog s1
      (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    refine EvE.bin (EvE.var hl31_1) (EvE.const _) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]
  have hGate1 : ExS Gen.prog s1
      (.ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
        (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip) .normal s1 :=
    ExS.ite hOk1 (truthy_boolVal false) ExS.skip
  -- 2. read the decoded symbol
  have hF40 : EvE Gen.prog s1 (.field (.var 8) 40) (.ptr brPtr 40) :=
    EvE.field (EvE.var hl8_1) (ptrAddN_ok hbr1 (by simp [jbrBlockV] <;> omega))
  have hLoadSym : EvE Gen.prog s1 (.load (.int ⟨8, false⟩) (.field (.var 8) 40))
      (.int ⟨8, false⟩ sym) :=
    EvE.load hF40 (jpeg_load_u8_at s1.mem brPtr 40 sym
      (jbrBlockV bd esize bp bb bc saw 0 sym tail) hbr1 (by simp [jbrBlockV] <;> omega)
      (jbrBlockV_slice_sym bd esize bp bb bc saw 0 sym tail) (by omega))
  let s2 := { s1 with locals := s1.locals.upd 28 (.int ⟨8, false⟩ sym) }
  have hSet28 : ExS Gen.prog s1 (.set 28 (.load (.int ⟨8, false⟩) (.field (.var 8) 40))) .normal s2 :=
    ExS.set hLoadSym
  have hl28_2 : s2.locals 28 = some (.int ⟨8, false⟩ sym) := by simpa [s2, s1, huffCallFinal]
  have hl8_2 : s2.locals 8 = some (.ptr brPtr 0) := by simpa [s2, s1]
  -- 3. category gate
  have hcSym : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sym) =
      .ok (.int ⟨32, false⟩ sym) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, hsymle, Nat.mod_eq_of_lt (by omega : sym < 4294967296)]
  have hSymGt : EvE Gen.prog s2
      (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 11)))
      (boolVal false) := by
    refine EvE.bin (EvE.cast (EvE.var hl28_2) hcSym) (EvE.const _) ?_
    rw [bin_u32_gt, decide_eq_false (by omega : ¬ sym > 11)]
  have hGate2 : ExS Gen.prog s2
      (.ite (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 11)))
        (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip) .normal s2 :=
    ExS.ite hSymGt (truthy_boolVal false) ExS.skip
  have hSymNe : EvE Gen.prog s2
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal true) := by
    refine EvE.bin (EvE.cast (EvE.var hl28_2) hcSym) (EvE.const _) ?_
    rw [bin_u32_ne, decide_eq_true (by omega : sym ≠ 0)]
  -- 4. bit-read + extend
  have hbitsBody : ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sym], s2.mem, s.ro⟩
      Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB := by
    simpa [s2, s1, huffCallFinal] using hbrB.1
  have hBCall : ExS Gen.prog s2
      (.call (some 31) 40 [.var 8, .cast ⟨32, false⟩ (.var 28)]) .normal
      (getBitsFinal s2 sB) :=
    (ni_jpeg_get_bits_call_exs s2 brPtr sym hl8_2 hl28_2 hcSym sB hbitsBody).1
  let s3 := getBitsFinal s2 sB
  have hl8_3 : s3.locals 8 = some (.ptr brPtr 0) := by simpa [s3, getBitsFinal, s2, s1]
  have hl28_3 : s3.locals 28 = some (.int ⟨8, false⟩ sym) := by simpa [s3, getBitsFinal, s2, s1, huffCallFinal]
  have hl31_3 : s3.locals 31 = some (.int ⟨32, true⟩ 1) := by simpa [s3, getBitsFinal]
  have hbr3 : s3.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail) := by
    exact hbrB.2
  have hOk3 : EvE Gen.prog s3
      (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    refine EvE.bin (EvE.var hl31_3) (EvE.const _) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]
  have hGate3 : ExS Gen.prog s3
      (.ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
        (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip) .normal s3 :=
    ExS.ite hOk3 (truthy_boolVal false) ExS.skip
  have hF36 : EvE Gen.prog s3 (.field (.var 8) 36) (.ptr brPtr 36) :=
    EvE.field (EvE.var hl8_3) (ptrAddN_ok hbr3 (by simp [jbrBlockV] <;> omega))
  have hLoadVal : EvE Gen.prog s3 (.load (.int ⟨32, false⟩) (.field (.var 8) 36))
      (.int ⟨32, false⟩ val) :=
    EvE.load hF36 (load_u32_at s3.mem brPtr 36 val
      (jbrBlockV bd esize bp bb bc saw val sym tail) hbr3 (by simp [jbrBlockV] <;> omega)
      (jbrBlockV_slice_val bd esize bp bb bc saw val sym tail) hval)
  let s4 := { s3 with locals := s3.locals.upd 29 (.int ⟨32, false⟩ val) }
  have hSet29 : ExS Gen.prog s3 (.set 29 (.load (.int ⟨32, false⟩) (.field (.var 8) 36))) .normal s4 :=
    ExS.set hLoadVal
  have hl29_4 : s4.locals 29 = some (.int ⟨32, false⟩ val) := by simpa [s4]
  have hl28_4 : s4.locals 28 = some (.int ⟨8, false⟩ sym) := by simpa [s4]
  have hExt : EvE Gen.prog s4 (.call 37 [.var 29, .cast ⟨32, false⟩ (.var 28)])
      (.int ⟨32, true⟩ ext) :=
    ni_jpeg_extend_call_ev s4 val sym ext hval hsym32 hl29_4 hl28_4 hcSym hextend
  let s5 := { s4 with locals := s4.locals.upd 30 (.int ⟨32, true⟩ ext) }
  have hSet30 : ExS Gen.prog s4 (.set 30 (.call 37 [.var 29, .cast ⟨32, false⟩ (.var 28)])) .normal s5 :=
    ExS.set hExt
  -- 5. predictor update (c = 0)
  have hl22_5 : s5.locals 23 = some (.int ⟨32, true⟩ pd0) := by simpa [s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal]
  have hl30_5 : s5.locals 30 = some (.int ⟨32, true⟩ ext) := by simpa [s5]
  have hAddPd : EvE Gen.prog s5
      (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 23)) (.cast ⟨32, true⟩ (.var 30))))
      (.int ⟨32, true⟩ pdsum) := by
    have hadd : evalBin .add (some ⟨32, true⟩)
        (.int ⟨32, true⟩ pd0) (.int ⟨32, true⟩ ext) =
        .ok (.int ⟨32, true⟩ (pdsum)) := by
      have hin : IntTy.inRange ⟨32, true⟩ ((pd0 : Int) + (ext : Int)) = true := by
        have hsumInt : (pd0 : Int) + (ext : Int) = (pdsum : Int) := by omega
        rw [hsumInt]
        simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.signed, IntTy.width]
        omega
      have hw : IntTy.wrap ⟨32, true⟩ ((pd0 : Int) + (ext : Int)) = pdsum := by
        rw [show (pd0 : Int) + (ext : Int) = (pd0 + ext : Nat) by norm_num, ← hpdsum]
        exact wrap_i32_ofNat hpdsum32
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, arith, hin, hw,
        toInt_i32_small hpd0, toInt_i32_small hext32]
    refine EvE.cast (EvE.bin
      (EvE.cast (EvE.var hl22_5) (ev_cast_i32_id pd0 hpd0))
      (EvE.cast (EvE.var hl30_5) (ev_cast_i32_id ext hext32)) hadd) ?_
    exact ev_cast_i32_id pdsum hpdsum32
  let s6 := { s5 with locals := s5.locals.upd 23 (.int ⟨32, true⟩ pdsum) }
  have hSet22 : ExS Gen.prog s5
      (.set 23 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 23)) (.cast ⟨32, true⟩ (.var 30))))) .normal s6 :=
    ExS.set hAddPd
  -- 6. set pdc = pd0 (c = 0), then quantizer read and DC store
  let s7 := { s6 with locals := s6.locals.upd 25 (.int ⟨32, true⟩ pdsum) }
  have hSet25 : ExS Gen.prog s6 (.set 25 (.var 23)) .normal s7 :=
    ExS.set (EvE.var (by simp [s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal]))
  have hinfo7 : s7.mem infoPtr = some infoBlk := by
    simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal, Mem.upd, hinfoNeBlock, hinfoNeBr] using hinfoB
  have hq7 : load s7.mem (.int ⟨8, false⟩) (.ptr infoPtr 39) =
      .ok (.int ⟨8, false⟩ q0) := by
    simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal, Mem.upd,
      hinfoNeBlock, hinfoNeBr] using hquant
  have hf39 : EvE Gen.prog s7 (.field (.var 2) 39) (.ptr infoPtr 39) :=
    EvE.field (EvE.var (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hl2))
      (ptrAddN_ok hinfo7 (Nat.le_trans (by norm_num : 39 ≤ 104) (by omega : 104 ≤ infoBlk.length)))
  have hpadd1 : ptrAdd s7.mem (.ptr infoPtr 39) (IntTy.toInt ⟨32, true⟩ 0 * (64 : Int)) =
      .ok (.ptr infoPtr 39) := by
    simp [ptrAdd, hinfo7, IntTy.toInt] <;> omega
  have hidx1 : EvE Gen.prog s7 (.index (.field (.var 2) 39) (.var 33) 64)
      (.ptr infoPtr 39) :=
    EvE.index (t := ⟨32, true⟩) (i := 0) hf39
      (EvE.var (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hl33)) hpadd1
  have hpadd2 : ptrAdd s7.mem (.ptr infoPtr 39) (IntTy.toInt ⟨32, true⟩ 0 * (1 : Int)) =
      .ok (.ptr infoPtr 39) := by
    simp [ptrAdd, hinfo7, IntTy.toInt] <;> omega
  have hidx2 : EvE Gen.prog s7
      (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1)
      (.ptr infoPtr 39) := EvE.index (t := ⟨32, true⟩) (i := 0) hidx1 (EvE.const _) hpadd2
  have hQ : EvE Gen.prog s7
      (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1))
      (.int ⟨8, false⟩ q0) := EvE.load hidx2 hq7
  have hcQ : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ q0) = .ok (.int ⟨32, true⟩ q0) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, hq0, Nat.mod_eq_of_lt (by omega : q0 < 4294967296)]
  have hMul : evalBin .mul (some ⟨32, true⟩)
      (.int ⟨32, true⟩ pdsum) (.int ⟨32, true⟩ q0) =
      .ok (.int ⟨32, true⟩ (pdsum * q0)) := hMulVal
  have hCastDc : evalCast ⟨16, true⟩ (.int ⟨32, true⟩ (pdsum * q0)) =
      .ok (.int ⟨16, true⟩ dc) := by
    have ht : IntTy.toInt ⟨32, true⟩ (pdsum * q0) = (pdsum * q0 : Int) :=
      toInt_i32_small hprod31
    rw [evalCast]
    simp [ht]
    rw [show (pdsum : Int) * (q0 : Int) = ((pdsum * q0 : Nat) : Int) by norm_num]
    exact hdc
  have hvDc : EvE Gen.prog s7
      (.cast ⟨16, true⟩ (.bin .mul (some ⟨32, true⟩) (.var 25)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1)))))
      (.int ⟨16, true⟩ dc) := by
    refine EvE.cast (EvE.bin (EvE.var (by simp [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] : s7.locals 25 = some (.int ⟨32, true⟩ pdsum)))
      (EvE.cast hQ hcQ) hMul) hCastDc
  have hAddr : EvE Gen.prog s7 (.index (.var 5) (.var 37) 2)
      (.ptr blockPtr (base * 2)) := by
    have hb7 : s7.mem blockPtr = some blk := by
      simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal, Mem.upd, hbrNeBlock] using hblkB
    refine EvE.index (EvE.var (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hl5))
      (EvE.var (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hl37)) ?_
    simp [ptrAddN, hb7]
    omega
  let s8 := { s7 with mem := s7.mem.upd blockPtr (jbrPatch blk (base * 2) (encodeLE 2 dc)) }
  have hStore : ExS Gen.prog s7
      (.store (.int ⟨16, true⟩) (.index (.var 5) (.var 37) 2)
        (.cast ⟨16, true⟩ (.bin .mul (some ⟨32, true⟩) (.var 25)
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
            (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1))))))
      .normal s8 := by
    apply ExS.store hAddr hvDc (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hro)
    rw [jpeg_store_i16_at s7.mem blockPtr (base * 2) dc blk
      (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal, Mem.upd, hbrNeBlock] using hblkB)
      hoff hdc16]
  -- 7. chain the statements, flat right-nested to match `niJpegDecodeDcStmtC1`
  have t4 : ExS Gen.prog s2
      (.ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 0)))
        dcInnerStmtC1 .skip) .normal s6 := by
    exact ExS.ite (p := Gen.prog) (s := s2)
      (c := (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 0))))
      (a := dcInnerStmtC1) (b := .skip) (vc := boolVal true) (bc := true) (r := .normal) (s' := s6)
      hSymNe (truthy_boolVal true)
      (by simpa [dcInnerStmtC1] using
        (ExS.seq hBCall (ExS.seq hGate3 (ExS.seq hSet29 (ExS.seq hSet30 hSet22)))))
  have hg := dc_range_gate (s := s7) (n := pdsum) (by simp [s7, Locals.upd])
    (toInt_i32_small hpdsum32)
  rw [if_neg (by omega : ¬ ((pdsum : Int) < -32768 ∨ (pdsum : Int) > 32767))] at hg
  have u1 := ExS.seq hSet25 (ExS.seq hg hStore)
  have u2 := ExS.seq t4 u1
  have u3 := ExS.seq hGate2 u2
  have u4 := ExS.seq hSet28 u3
  have u5 := ExS.seq hGate1 u4
  have tFinal := ExS.seq hHCall u5
  refine ⟨s8, ?_, ?_, ?_⟩
  · simpa [niJpegDecodeDcStmtC1, dcStmtListC1, niJpegDecodePrologueAux, s8, s7,
      huffCallFinal, getBitsFinal, s2, s3, s4, s5, s6] using tFinal
  · simp [s8, s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal]
  · simp [s8, Mem.upd]

/-- The DC step for the first scan component. -/
theorem ni_jpeg_decode_into_dc_step_C2_exs_gen (s : State) (brPtr infoPtr blockPtr : Nat)
    (dcTbl tbl sym val ext pd0 pdsum base q0 dc : Nat)
    (blk tail infoBlk : List UInt8) (bd esize bp bb bc saw : Nat)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.ptr blockPtr 0))
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (cc : Nat) (hl21 : s.locals 21 = some (.int ⟨8, false⟩ cc))
    (hl22 : s.locals 24 = some (.int ⟨32, true⟩ pd0))
    (hl25 : s.locals 25 = some (.int ⟨32, true⟩ pd0))
    (hl33 : s.locals 33 = some (.int ⟨32, true⟩ 0))
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base))
    (hro : s.ro = false)
    (hsel : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3316) (.var 21) 1))
      (.int ⟨8, false⟩ dcTbl))
    (hselcast : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ dcTbl) = .ok (.int ⟨32, true⟩ tbl))
    (hsymle : sym ≤ 11) (hsympos : 0 < sym)
    (sH : State)
    (hbrH : ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int ⟨32, true⟩ tbl], s.mem, s.ro⟩
      Gen.ni_jpeg_decode_huffman.body (.ret (some (.int ⟨32, true⟩ 1))) sH ∧
      sH.mem brPtr = some (jbrBlockV bd esize bp bb bc saw 0 sym tail))
    (sB : State)
    (hbrB : ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sym], sH.mem, s.ro⟩
      Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB ∧
      sB.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hval : val < 4294967296) (hsym32 : sym < 4294967296)
    (hpd0 : pd0 < 2147483648) (hext32 : ext < 2147483648)
    (hpdsum : pdsum = pd0 + ext) (hpdsum32 : pdsum < 2147483648) (hpdsum16 : pdsum < 32768)
    (hextend : IntTy.wrap ⟨32, true⟩ (jpegExtend val sym) = ext)
    (hinfoB : sB.mem infoPtr = some infoBlk) (hinfoLen : 40 + 64 ≤ infoBlk.length)
    (hblkB : sB.mem blockPtr = some blk)
    (hquant : load sB.mem (.int ⟨8, false⟩) (.ptr infoPtr 39) = .ok (.int ⟨8, false⟩ q0))
    (hq0 : q0 < 256)
    (hprod31 : pdsum * q0 < 2147483648)
    (hMulVal : evalBin .mul (some ⟨32, true⟩) (.int ⟨32, true⟩ pdsum) (.int ⟨32, true⟩ q0) =
      .ok (.int ⟨32, true⟩ (pdsum * q0)))
    (hdc32 : IntTy.wrap ⟨32, true⟩ ((pdsum : Int) * (q0 : Int)) = (pdsum * q0))
    (hdc : IntTy.wrap ⟨16, true⟩ ((pdsum * q0 : Nat) : Int) = dc) (hdc16 : dc < 65536)
    (hblk : s.mem blockPtr = some blk) (hoff : base * 2 + 2 ≤ blk.length)
    (hinfoNeBlock : infoPtr ≠ blockPtr) (hbrNeBlock : brPtr ≠ blockPtr)
    (hinfoNeBr : infoPtr ≠ brPtr) :
    ∃ s', ExS Gen.prog s niJpegDecodeDcStmtC2 .normal s' ∧
      s'.locals 24 = some (.int ⟨32, true⟩ pdsum) ∧
      s'.mem blockPtr = some (jbrPatch blk (base * 2) (encodeLE 2 dc)) := by
  -- 1. Huffman DC call
  let s1 := huffCallFinal s sH
  have hHCall : ExS Gen.prog s
      (.call (some 31) 41 [.var 8, .var 2,
        .cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3316) (.var 21) 1))])
      .normal s1 :=
    (ni_jpeg_huffman_call_exs s brPtr infoPtr dcTbl tbl hl2 hl8 hsel hselcast sH hbrH.1).1
  have hlOther1 : ∀ j, j ≠ 31 → s1.locals j = s.locals j :=
    (ni_jpeg_huffman_call_exs s brPtr infoPtr dcTbl tbl hl2 hl8 hsel hselcast sH hbrH.1).2
  have hl8_1 : s1.locals 8 = some (.ptr brPtr 0) := (hlOther1 8 (by decide)).trans hl8
  have hl2_1 : s1.locals 2 = some (.ptr infoPtr 0) := (hlOther1 2 (by decide)).trans hl2
  have hl31_1 : s1.locals 31 = some (.int ⟨32, true⟩ 1) := by simpa [s1, huffCallFinal]
  have hbr1 : s1.mem brPtr = some (jbrBlockV bd esize bp bb bc saw 0 sym tail) := by
    exact hbrH.2
  have hOk1 : EvE Gen.prog s1
      (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    refine EvE.bin (EvE.var hl31_1) (EvE.const _) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]
  have hGate1 : ExS Gen.prog s1
      (.ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
        (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip) .normal s1 :=
    ExS.ite hOk1 (truthy_boolVal false) ExS.skip
  -- 2. read the decoded symbol
  have hF40 : EvE Gen.prog s1 (.field (.var 8) 40) (.ptr brPtr 40) :=
    EvE.field (EvE.var hl8_1) (ptrAddN_ok hbr1 (by simp [jbrBlockV] <;> omega))
  have hLoadSym : EvE Gen.prog s1 (.load (.int ⟨8, false⟩) (.field (.var 8) 40))
      (.int ⟨8, false⟩ sym) :=
    EvE.load hF40 (jpeg_load_u8_at s1.mem brPtr 40 sym
      (jbrBlockV bd esize bp bb bc saw 0 sym tail) hbr1 (by simp [jbrBlockV] <;> omega)
      (jbrBlockV_slice_sym bd esize bp bb bc saw 0 sym tail) (by omega))
  let s2 := { s1 with locals := s1.locals.upd 28 (.int ⟨8, false⟩ sym) }
  have hSet28 : ExS Gen.prog s1 (.set 28 (.load (.int ⟨8, false⟩) (.field (.var 8) 40))) .normal s2 :=
    ExS.set hLoadSym
  have hl28_2 : s2.locals 28 = some (.int ⟨8, false⟩ sym) := by simpa [s2, s1, huffCallFinal]
  have hl8_2 : s2.locals 8 = some (.ptr brPtr 0) := by simpa [s2, s1]
  -- 3. category gate
  have hcSym : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sym) =
      .ok (.int ⟨32, false⟩ sym) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, hsymle, Nat.mod_eq_of_lt (by omega : sym < 4294967296)]
  have hSymGt : EvE Gen.prog s2
      (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 11)))
      (boolVal false) := by
    refine EvE.bin (EvE.cast (EvE.var hl28_2) hcSym) (EvE.const _) ?_
    rw [bin_u32_gt, decide_eq_false (by omega : ¬ sym > 11)]
  have hGate2 : ExS Gen.prog s2
      (.ite (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 11)))
        (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip) .normal s2 :=
    ExS.ite hSymGt (truthy_boolVal false) ExS.skip
  have hSymNe : EvE Gen.prog s2
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal true) := by
    refine EvE.bin (EvE.cast (EvE.var hl28_2) hcSym) (EvE.const _) ?_
    rw [bin_u32_ne, decide_eq_true (by omega : sym ≠ 0)]
  -- 4. bit-read + extend
  have hbitsBody : ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sym], s2.mem, s.ro⟩
      Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB := by
    simpa [s2, s1, huffCallFinal] using hbrB.1
  have hBCall : ExS Gen.prog s2
      (.call (some 31) 40 [.var 8, .cast ⟨32, false⟩ (.var 28)]) .normal
      (getBitsFinal s2 sB) :=
    (ni_jpeg_get_bits_call_exs s2 brPtr sym hl8_2 hl28_2 hcSym sB hbitsBody).1
  let s3 := getBitsFinal s2 sB
  have hl8_3 : s3.locals 8 = some (.ptr brPtr 0) := by simpa [s3, getBitsFinal, s2, s1]
  have hl28_3 : s3.locals 28 = some (.int ⟨8, false⟩ sym) := by simpa [s3, getBitsFinal, s2, s1, huffCallFinal]
  have hl31_3 : s3.locals 31 = some (.int ⟨32, true⟩ 1) := by simpa [s3, getBitsFinal]
  have hbr3 : s3.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail) := by
    exact hbrB.2
  have hOk3 : EvE Gen.prog s3
      (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    refine EvE.bin (EvE.var hl31_3) (EvE.const _) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]
  have hGate3 : ExS Gen.prog s3
      (.ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
        (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip) .normal s3 :=
    ExS.ite hOk3 (truthy_boolVal false) ExS.skip
  have hF36 : EvE Gen.prog s3 (.field (.var 8) 36) (.ptr brPtr 36) :=
    EvE.field (EvE.var hl8_3) (ptrAddN_ok hbr3 (by simp [jbrBlockV] <;> omega))
  have hLoadVal : EvE Gen.prog s3 (.load (.int ⟨32, false⟩) (.field (.var 8) 36))
      (.int ⟨32, false⟩ val) :=
    EvE.load hF36 (load_u32_at s3.mem brPtr 36 val
      (jbrBlockV bd esize bp bb bc saw val sym tail) hbr3 (by simp [jbrBlockV] <;> omega)
      (jbrBlockV_slice_val bd esize bp bb bc saw val sym tail) hval)
  let s4 := { s3 with locals := s3.locals.upd 29 (.int ⟨32, false⟩ val) }
  have hSet29 : ExS Gen.prog s3 (.set 29 (.load (.int ⟨32, false⟩) (.field (.var 8) 36))) .normal s4 :=
    ExS.set hLoadVal
  have hl29_4 : s4.locals 29 = some (.int ⟨32, false⟩ val) := by simpa [s4]
  have hl28_4 : s4.locals 28 = some (.int ⟨8, false⟩ sym) := by simpa [s4]
  have hExt : EvE Gen.prog s4 (.call 37 [.var 29, .cast ⟨32, false⟩ (.var 28)])
      (.int ⟨32, true⟩ ext) :=
    ni_jpeg_extend_call_ev s4 val sym ext hval hsym32 hl29_4 hl28_4 hcSym hextend
  let s5 := { s4 with locals := s4.locals.upd 30 (.int ⟨32, true⟩ ext) }
  have hSet30 : ExS Gen.prog s4 (.set 30 (.call 37 [.var 29, .cast ⟨32, false⟩ (.var 28)])) .normal s5 :=
    ExS.set hExt
  -- 5. predictor update (c = 0)
  have hl22_5 : s5.locals 24 = some (.int ⟨32, true⟩ pd0) := by simpa [s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal]
  have hl30_5 : s5.locals 30 = some (.int ⟨32, true⟩ ext) := by simpa [s5]
  have hAddPd : EvE Gen.prog s5
      (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 24)) (.cast ⟨32, true⟩ (.var 30))))
      (.int ⟨32, true⟩ pdsum) := by
    have hadd : evalBin .add (some ⟨32, true⟩)
        (.int ⟨32, true⟩ pd0) (.int ⟨32, true⟩ ext) =
        .ok (.int ⟨32, true⟩ (pdsum)) := by
      have hin : IntTy.inRange ⟨32, true⟩ ((pd0 : Int) + (ext : Int)) = true := by
        have hsumInt : (pd0 : Int) + (ext : Int) = (pdsum : Int) := by omega
        rw [hsumInt]
        simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.signed, IntTy.width]
        omega
      have hw : IntTy.wrap ⟨32, true⟩ ((pd0 : Int) + (ext : Int)) = pdsum := by
        rw [show (pd0 : Int) + (ext : Int) = (pd0 + ext : Nat) by norm_num, ← hpdsum]
        exact wrap_i32_ofNat hpdsum32
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, arith, hin, hw,
        toInt_i32_small hpd0, toInt_i32_small hext32]
    refine EvE.cast (EvE.bin
      (EvE.cast (EvE.var hl22_5) (ev_cast_i32_id pd0 hpd0))
      (EvE.cast (EvE.var hl30_5) (ev_cast_i32_id ext hext32)) hadd) ?_
    exact ev_cast_i32_id pdsum hpdsum32
  let s6 := { s5 with locals := s5.locals.upd 24 (.int ⟨32, true⟩ pdsum) }
  have hSet22 : ExS Gen.prog s5
      (.set 24 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 24)) (.cast ⟨32, true⟩ (.var 30))))) .normal s6 :=
    ExS.set hAddPd
  -- 6. set pdc = pd0 (c = 0), then quantizer read and DC store
  let s7 := { s6 with locals := s6.locals.upd 25 (.int ⟨32, true⟩ pdsum) }
  have hSet25 : ExS Gen.prog s6 (.set 25 (.var 24)) .normal s7 :=
    ExS.set (EvE.var (by simp [s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal]))
  have hinfo7 : s7.mem infoPtr = some infoBlk := by
    simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal, Mem.upd, hinfoNeBlock, hinfoNeBr] using hinfoB
  have hq7 : load s7.mem (.int ⟨8, false⟩) (.ptr infoPtr 39) =
      .ok (.int ⟨8, false⟩ q0) := by
    simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal, Mem.upd,
      hinfoNeBlock, hinfoNeBr] using hquant
  have hf39 : EvE Gen.prog s7 (.field (.var 2) 39) (.ptr infoPtr 39) :=
    EvE.field (EvE.var (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hl2))
      (ptrAddN_ok hinfo7 (Nat.le_trans (by norm_num : 39 ≤ 104) (by omega : 104 ≤ infoBlk.length)))
  have hpadd1 : ptrAdd s7.mem (.ptr infoPtr 39) (IntTy.toInt ⟨32, true⟩ 0 * (64 : Int)) =
      .ok (.ptr infoPtr 39) := by
    simp [ptrAdd, hinfo7, IntTy.toInt] <;> omega
  have hidx1 : EvE Gen.prog s7 (.index (.field (.var 2) 39) (.var 33) 64)
      (.ptr infoPtr 39) :=
    EvE.index (t := ⟨32, true⟩) (i := 0) hf39
      (EvE.var (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hl33)) hpadd1
  have hpadd2 : ptrAdd s7.mem (.ptr infoPtr 39) (IntTy.toInt ⟨32, true⟩ 0 * (1 : Int)) =
      .ok (.ptr infoPtr 39) := by
    simp [ptrAdd, hinfo7, IntTy.toInt] <;> omega
  have hidx2 : EvE Gen.prog s7
      (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1)
      (.ptr infoPtr 39) := EvE.index (t := ⟨32, true⟩) (i := 0) hidx1 (EvE.const _) hpadd2
  have hQ : EvE Gen.prog s7
      (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1))
      (.int ⟨8, false⟩ q0) := EvE.load hidx2 hq7
  have hcQ : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ q0) = .ok (.int ⟨32, true⟩ q0) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, hq0, Nat.mod_eq_of_lt (by omega : q0 < 4294967296)]
  have hMul : evalBin .mul (some ⟨32, true⟩)
      (.int ⟨32, true⟩ pdsum) (.int ⟨32, true⟩ q0) =
      .ok (.int ⟨32, true⟩ (pdsum * q0)) := hMulVal
  have hCastDc : evalCast ⟨16, true⟩ (.int ⟨32, true⟩ (pdsum * q0)) =
      .ok (.int ⟨16, true⟩ dc) := by
    have ht : IntTy.toInt ⟨32, true⟩ (pdsum * q0) = (pdsum * q0 : Int) :=
      toInt_i32_small hprod31
    rw [evalCast]
    simp [ht]
    rw [show (pdsum : Int) * (q0 : Int) = ((pdsum * q0 : Nat) : Int) by norm_num]
    exact hdc
  have hvDc : EvE Gen.prog s7
      (.cast ⟨16, true⟩ (.bin .mul (some ⟨32, true⟩) (.var 25)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1)))))
      (.int ⟨16, true⟩ dc) := by
    refine EvE.cast (EvE.bin (EvE.var (by simp [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] : s7.locals 25 = some (.int ⟨32, true⟩ pdsum)))
      (EvE.cast hQ hcQ) hMul) hCastDc
  have hAddr : EvE Gen.prog s7 (.index (.var 5) (.var 37) 2)
      (.ptr blockPtr (base * 2)) := by
    have hb7 : s7.mem blockPtr = some blk := by
      simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal, Mem.upd, hbrNeBlock] using hblkB
    refine EvE.index (EvE.var (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hl5))
      (EvE.var (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hl37)) ?_
    simp [ptrAddN, hb7]
    omega
  let s8 := { s7 with mem := s7.mem.upd blockPtr (jbrPatch blk (base * 2) (encodeLE 2 dc)) }
  have hStore : ExS Gen.prog s7
      (.store (.int ⟨16, true⟩) (.index (.var 5) (.var 37) 2)
        (.cast ⟨16, true⟩ (.bin .mul (some ⟨32, true⟩) (.var 25)
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
            (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1))))))
      .normal s8 := by
    apply ExS.store hAddr hvDc (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal] using hro)
    rw [jpeg_store_i16_at s7.mem blockPtr (base * 2) dc blk
      (by simpa [s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal, Mem.upd, hbrNeBlock] using hblkB)
      hoff hdc16]
  -- 7. chain the statements, flat right-nested to match `niJpegDecodeDcStmtC2`
  have t4 : ExS Gen.prog s2
      (.ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 0)))
        dcInnerStmtC2 .skip) .normal s6 := by
    exact ExS.ite (p := Gen.prog) (s := s2)
      (c := (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 0))))
      (a := dcInnerStmtC2) (b := .skip) (vc := boolVal true) (bc := true) (r := .normal) (s' := s6)
      hSymNe (truthy_boolVal true)
      (by simpa [dcInnerStmtC2] using
        (ExS.seq hBCall (ExS.seq hGate3 (ExS.seq hSet29 (ExS.seq hSet30 hSet22)))))
  have hg := dc_range_gate (s := s7) (n := pdsum) (by simp [s7, Locals.upd])
    (toInt_i32_small hpdsum32)
  rw [if_neg (by omega : ¬ ((pdsum : Int) < -32768 ∨ (pdsum : Int) > 32767))] at hg
  have u1 := ExS.seq hSet25 (ExS.seq hg hStore)
  have u2 := ExS.seq t4 u1
  have u3 := ExS.seq hGate2 u2
  have u4 := ExS.seq hSet28 u3
  have u5 := ExS.seq hGate1 u4
  have tFinal := ExS.seq hHCall u5
  refine ⟨s8, ?_, ?_, ?_⟩
  · simpa [niJpegDecodeDcStmtC2, dcStmtListC2, niJpegDecodePrologueAux, s8, s7,
      huffCallFinal, getBitsFinal, s2, s3, s4, s5, s6] using tFinal
  · simp [s8, s7, s6, s5, s4, s3, getBitsFinal, s2, s1, huffCallFinal]
  · simp [s8, Mem.upd]

/-- The exact `ExS` of one `jpegBlockBodyWith dcStmt`: the base-address store and the
    zero stage are computed here; the DC and AC stage runs are exact
    hypotheses (both are discharged by the separately proved
    `ni_jpeg_decode_into_dc_step_exs` / `jpeg_ac_stage_exs`), and the trailing
    IDCT call is discharged from an exact callee-body run.  The returned
    post-state is the concrete `mcuBlockFinal` state. -/
theorem mcu_comp_body_exact_with
    (dcStmt : Stmt)
    (s sDc sAc sIdct : State)
    (infoPtr blockPtr declkPtr tmpPtr : Nat)
    (c bi base : Nat)
    (blk declkBlk declkBlkAc tmpblk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.ptr blockPtr 0))
    (hl6 : s.locals 6 = some (.ptr declkPtr 0))
    (hl7 : s.locals 7 = some (.ptr tmpPtr 0))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    (hl27 : s.locals 27 = some (.int ⟨8, false⟩ bi))
    (hc256 : c < 256) (hbi256 : bi < 256)
    (hbase : base = (c * 4 + bi) * 64)
    (hc4lt : c * 4 < 18446744073709551616)
    (hbaselt : c * 4 + bi < 18446744073709551616)
    (hbase64 : base + 64 < 18446744073709551616)
    (hro : s.ro = false)
    (hmB : s.mem blockPtr = some blk)
    (hlenB : (base + 64) * 2 ≤ blk.length)
    (hmD : s.mem declkPtr = some declkBlk)
    (hmT : s.mem tmpPtr = some tmpblk)
    (htmplen : tmpblk.length = 512)
    (hBneD : blockPtr ≠ declkPtr) (hBneT : blockPtr ≠ tmpPtr)
    (hDneT : declkPtr ≠ tmpPtr)
    -- exact DC stage, starting at the concrete post-zero state
    (hDc : ExS Gen.prog (mcuPostZero s base blockPtr blk)
      dcStmt .normal sDc)
    -- exact AC stage, starting at the concrete post-DC state
    (hAc : ExS Gen.prog sDc
      (.seq (.set 26 (.const (.int ⟨32, false⟩ 1))) Gen.ni_jpeg_decode_into_loop1)
      .normal sAc)
    -- memory shape needed by the IDCT call, at the post-AC state
    (hmBac : sAc.mem blockPtr = some declkBlkAc)
    (hmDac : sAc.mem declkPtr = some declkBlk)
    (hmTac : sAc.mem tmpPtr = some tmpblk)
    (hl5Ac : sAc.locals 5 = some (.ptr blockPtr 0))
    (hl6Ac : sAc.locals 6 = some (.ptr declkPtr 0))
    (hl7Ac : sAc.locals 7 = some (.ptr tmpPtr 0))
    (hl37Ac : sAc.locals 37 = some (.int ⟨64, false⟩ base))
    (hBlenAc : (base + 64) * 2 ≤ declkBlkAc.length)
    (hDlenAc : base + 64 ≤ declkBlk.length)
    (hroAc : sAc.ro = false)
    -- exact callee-body run of `ni_jpeg_idct_block`
    (hIdctBody : ExS Gen.prog
      ⟨frameLocals [0, 1, 2]
        [.ptr blockPtr (base * 2), .ptr declkPtr base, .ptr tmpPtr 0], sAc.mem, sAc.ro⟩
      Gen.ni_jpeg_idct_block.body .normal sIdct) :
    ExS Gen.prog s (jpegBlockBodyWith dcStmt) .normal (mcuBlockFinal sAc sIdct) ∧
      (mcuBlockFinal sAc sIdct).locals = sAc.locals ∧
      (mcuBlockFinal sAc sIdct).ro = sAc.ro := by
  let s1 : State := { s with locals := s.locals.upd 37 (.int ⟨64, false⟩ base) }
  let sZero : State := mcuPostZero s base blockPtr blk
  have hSet37 : ExS Gen.prog s (.set 37 jpegBlockBaseExpr) .normal s1 := by
    apply ExS.set
    dsimp [jpegBlockBaseExpr]
    have hc64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 21)) (.int ⟨64, false⟩ c) :=
      EvE.cast (EvE.var hl21) (bodies_cast_u8_u64 c hc256)
    have hfour : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))
        (.int ⟨64, false⟩ 4) :=
      EvE.cast (EvE.const (p := Gen.prog) (s := s) (v := .int ⟨32, false⟩ 4))
        bodies_cast_u32_u64_c4
    have hmulc : EvE Gen.prog s
        (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
        (.int ⟨64, false⟩ (c * 4)) :=
      EvE.bin hc64 hfour (bin_u64_mul c 4 hc4lt)
    have hbi64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 27)) (.int ⟨64, false⟩ bi) :=
      EvE.cast (EvE.var hl27) (bodies_cast_u8_u64 bi hbi256)
    have hsum : EvE Gen.prog s
        (.bin .add (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
          (.cast ⟨64, false⟩ (.var 27)))
        (.int ⟨64, false⟩ (c * 4 + bi)) :=
      EvE.bin hmulc hbi64 (bin_u64_add (c * 4) bi hbaselt)
    have hs64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 64)))
        (.int ⟨64, false⟩ 64) :=
      EvE.cast (EvE.const (p := Gen.prog) (s := s) (v := .int ⟨32, false⟩ 64))
        bodies_cast_u32_u64_c64
    have hmul64 := EvE.bin hsum hs64 (bin_u64_mul (c * 4 + bi) 64 (by rw [← hbase]; omega))
    simpa [hbase] using hmul64
  have hZero : ExS Gen.prog s1
      (.seq (.set 26 (.const (.int ⟨32, false⟩ 0))) Gen.ni_jpeg_decode_into_loop0)
      .normal sZero := by
    simpa [s1, sZero, mcuPostZero] using
      (jpeg_zero_stage_exs s1 blockPtr base blk
        (by simpa [s1] using hl5) (by rfl : s1.locals 37 = some (.int ⟨64, false⟩ base))
        (by simpa [s1] using hro) (by simpa [s1] using hmB)
        (by simpa [s1] using hlenB) hbase64)
  have hDc' : ExS Gen.prog sZero dcStmt .normal sDc := by
    simpa [s1, sZero, mcuPostZero] using hDc
  have hIdct : ExS Gen.prog sAc jpegIdctCallStmt .normal (mcuBlockFinal sAc sIdct) := by
    simpa [mcuBlockFinal] using
      (jpeg_idct_call_exs sAc blockPtr declkPtr tmpPtr base declkBlkAc declkBlk tmpblk
        hl5Ac hl6Ac hl7Ac hl37Ac hroAc hmBac hmDac hmTac
        hBlenAc hDlenAc (by omega : 512 ≤ tmpblk.length) sIdct hIdctBody)
  refine ⟨?_, ?_, ?_⟩
  · simpa [jpegBlockBodyWith, niJpegDecodePrologueAux, mcuBlockFinal] using
      (ExS.seq (p := Gen.prog)
        (a := (.set 37 jpegBlockBaseExpr))
        (b := .seq (.seq (.set 26 (.const (.int ⟨32, false⟩ 0)))
          Gen.ni_jpeg_decode_into_loop0)
          (.seq dcStmt
            (.seq (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
              Gen.ni_jpeg_decode_into_loop1) jpegIdctCallStmt)))
        (s1 := s1) (s2 := mcuBlockFinal sAc sIdct)
        hSet37 (ExS.seq (p := Gen.prog)
          (a := (.seq (.set 26 (.const (.int ⟨32, false⟩ 0)))
            Gen.ni_jpeg_decode_into_loop0))
          (b := .seq dcStmt
            (.seq (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
              Gen.ni_jpeg_decode_into_loop1) jpegIdctCallStmt))
          (s1 := sZero) (s2 := mcuBlockFinal sAc sIdct)
          hZero (ExS.seq (p := Gen.prog)
            (a := dcStmt)
            (b := .seq (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
              Gen.ni_jpeg_decode_into_loop1) jpegIdctCallStmt)
            (s1 := sDc) (s2 := mcuBlockFinal sAc sIdct)
            hDc' (ExS.seq (p := Gen.prog)
              (a := (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
                Gen.ni_jpeg_decode_into_loop1))
              (b := jpegIdctCallStmt)
              (s1 := sAc) (s2 := mcuBlockFinal sAc sIdct) hAc hIdct))))
  · rfl
  · rfl

/-- One complete component-1 block run with no stage-step hypotheses. -/
theorem mcu_comp_body_C1_exact
    (s : State) (infoPtr blockPtr declkPtr tmpPtr brPtr : Nat)
    (c bi base : Nat) (blk blkAc declkBlk tmpblk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.ptr blockPtr 0))
    (hl6 : s.locals 6 = some (.ptr declkPtr 0))
    (hl7 : s.locals 7 = some (.ptr tmpPtr 0))
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    (hl27 : s.locals 27 = some (.int ⟨8, false⟩ bi))
    (hc256 : c < 256) (hbi256 : bi < 256)
    (hbase : base = (c * 4 + bi) * 64)
    (hc4lt : c * 4 < 18446744073709551616)
    (hbaselt : c * 4 + bi < 18446744073709551616)
    (hbase64 : base + 64 < 18446744073709551616)
    (hro : s.ro = false)
    (hmB : s.mem blockPtr = some blk)
    (hlenB : (base + 64) * 2 ≤ blk.length)
    (hmD : s.mem declkPtr = some declkBlk)
    (hmT : s.mem tmpPtr = some tmpblk)
    (htmplen : tmpblk.length = 512)
    (hBneD : blockPtr ≠ declkPtr) (hBneT : blockPtr ≠ tmpPtr)
    (hDneT : declkPtr ≠ tmpPtr)
    (d : DcXData (mcuPostZero s base blockPtr blk) brPtr infoPtr blockPtr base 23 c)
    (hAcInvOf : ∀ sDc : State,
      ExS Gen.prog (mcuPostZero s base blockPtr blk) niJpegDecodeDcStmtC1 .normal sDc →
      AcLoopInv blockPtr infoPtr brPtr base 1
        { sDc with locals := sDc.locals.upd 26 (.int ⟨32, false⟩ 1) })
    (hAcData : ∀ (s' : State) (kk : Nat), kk < 64 →
      AcLoopInv blockPtr infoPtr brPtr base kk s' →
      ∃ a : AcStepData s' kk,
        a.brPtr = brPtr ∧ a.blockPtr = blockPtr ∧ a.infoPtr = infoPtr ∧ a.base = base)
    (hAcFinal : ∀ (s' : State), AcLoopInvP blockPtr infoPtr brPtr base 64 s' →
      s'.mem declkPtr = some declkBlk ∧ s'.mem tmpPtr = some tmpblk ∧
      s'.locals 6 = some (.ptr declkPtr 0) ∧ s'.locals 7 = some (.ptr tmpPtr 0) ∧
      s'.mem blockPtr = some blkAc ∧ (base + 64) * 2 ≤ blkAc.length)
    (hDlenAc : base + 64 ≤ declkBlk.length)
    (hIdctData : ∀ (s' : State), AcLoopInvP blockPtr infoPtr brPtr base 64 s' →
      ∃ sIdct : State,
        ExS Gen.prog
          ⟨frameLocals [0, 1, 2]
            [.ptr blockPtr (base * 2), .ptr declkPtr base, .ptr tmpPtr 0], s'.mem, s'.ro⟩
          Gen.ni_jpeg_idct_block.body .normal sIdct) :
    ∃ sDc sAc sIdct : State,
      ExS Gen.prog s (jpegBlockBodyWith niJpegDecodeDcStmtC1) .normal (mcuBlockFinal sAc sIdct) ∧
      AcLoopInvP blockPtr infoPtr brPtr base 64 sAc := by
  let sZero : State := mcuPostZero s base blockPtr blk
  obtain ⟨sDc', hDcEx, _, _⟩ :=
    ni_jpeg_decode_into_dc_step_C1_exs_gen (mcuPostZero s base blockPtr blk)
      brPtr infoPtr blockPtr
      d.dcTbl d.tbl d.sym d.val d.ext d.pd0 d.pdsum base d.q0 d.dc
      d.blk d.tail d.infoBlk d.bd d.esize d.bp d.bb d.bc d.saw
      d.hl2 d.hl5 d.hl8 c d.hl21 d.hlPred d.hl25 d.hl33
      (by rfl : (mcuPostZero s base blockPtr blk).locals 37 = some (.int ⟨64, false⟩ base))
      d.hro d.hsel
      d.hselcast d.hsymle d.hsympos d.sH d.hbrH d.sB d.hbrB
      d.hval d.hsym32 d.hpd0 d.hext32 d.hpdsum d.hpdsum32 d.hpdsum16 d.hextend
      d.hinfoB d.hinfoLen d.hblkB d.hquant
      d.hq0 d.hprod31 d.hMulVal d.hdc32 d.hdc d.hdc16
      d.hblk d.hoff
      d.hinfoNeBlock d.hbrNeBlock d.hinfoNeBr
  let sDc : State := sDc'
  have hDc : ExS Gen.prog sZero niJpegDecodeDcStmtC1 .normal sDc := by
    simpa [sDc, sZero, niJpegDecodeDcStmtC1, niJpegDecodeDcStmtC1, dcStmtListC1, dcStmtList, dcInnerStmtC1, dcInnerStmt] using hDcEx
  obtain ⟨sAc, hAcEx, hAcInvP⟩ :=
    jpeg_ac_stage_exact sDc blockPtr infoPtr brPtr base
      (hAcInvOf sDc hDc) d.hbrNeBlock hAcData
  obtain ⟨sIdct, hIdctBody⟩ := hIdctData sAc hAcInvP
  rcases hAcInvP with ⟨hAcInv⟩
  obtain ⟨hmDac, hmTac, hl6Ac, hl7Ac, hmBac, hBlenAc⟩ :=
    hAcFinal sAc (Nonempty.intro hAcInv)
  have hl5Ac : sAc.locals 5 = some (.ptr blockPtr 0) := hAcInv.hl5
  have hl37Ac : sAc.locals 37 = some (.int ⟨64, false⟩ base) := hAcInv.hl37
  have hroAc : sAc.ro = false := hAcInv.hro
  have hBlock : ExS Gen.prog s (jpegBlockBodyWith niJpegDecodeDcStmtC1) .normal (mcuBlockFinal sAc sIdct) := by
    have hres := mcu_comp_body_exact_with niJpegDecodeDcStmtC1 s sDc sAc sIdct infoPtr blockPtr declkPtr tmpPtr
      c bi base blk declkBlk blkAc tmpblk
      hl2 hl5 hl6 hl7 hl21 hl27 hc256 hbi256 hbase hc4lt hbaselt hbase64 hro
      hmB hlenB hmD hmT htmplen hBneD hBneT hDneT hDc hAcEx
      hmBac hmDac hmTac hl5Ac hl6Ac hl7Ac hl37Ac hBlenAc hDlenAc hroAc hIdctBody
    exact hres.1
  exact ⟨sDc, sAc, sIdct, hBlock, Nonempty.intro hAcInv⟩

/-- One complete component-2 block run with no stage-step hypotheses. -/
theorem mcu_comp_body_C2_exact
    (s : State) (infoPtr blockPtr declkPtr tmpPtr brPtr : Nat)
    (c bi base : Nat) (blk blkAc declkBlk tmpblk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.ptr blockPtr 0))
    (hl6 : s.locals 6 = some (.ptr declkPtr 0))
    (hl7 : s.locals 7 = some (.ptr tmpPtr 0))
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    (hl27 : s.locals 27 = some (.int ⟨8, false⟩ bi))
    (hc256 : c < 256) (hbi256 : bi < 256)
    (hbase : base = (c * 4 + bi) * 64)
    (hc4lt : c * 4 < 18446744073709551616)
    (hbaselt : c * 4 + bi < 18446744073709551616)
    (hbase64 : base + 64 < 18446744073709551616)
    (hro : s.ro = false)
    (hmB : s.mem blockPtr = some blk)
    (hlenB : (base + 64) * 2 ≤ blk.length)
    (hmD : s.mem declkPtr = some declkBlk)
    (hmT : s.mem tmpPtr = some tmpblk)
    (htmplen : tmpblk.length = 512)
    (hBneD : blockPtr ≠ declkPtr) (hBneT : blockPtr ≠ tmpPtr)
    (hDneT : declkPtr ≠ tmpPtr)
    (d : DcXData (mcuPostZero s base blockPtr blk) brPtr infoPtr blockPtr base 24 c)
    (hAcInvOf : ∀ sDc : State,
      ExS Gen.prog (mcuPostZero s base blockPtr blk) niJpegDecodeDcStmtC2 .normal sDc →
      AcLoopInv blockPtr infoPtr brPtr base 1
        { sDc with locals := sDc.locals.upd 26 (.int ⟨32, false⟩ 1) })
    (hAcData : ∀ (s' : State) (kk : Nat), kk < 64 →
      AcLoopInv blockPtr infoPtr brPtr base kk s' →
      ∃ a : AcStepData s' kk,
        a.brPtr = brPtr ∧ a.blockPtr = blockPtr ∧ a.infoPtr = infoPtr ∧ a.base = base)
    (hAcFinal : ∀ (s' : State), AcLoopInvP blockPtr infoPtr brPtr base 64 s' →
      s'.mem declkPtr = some declkBlk ∧ s'.mem tmpPtr = some tmpblk ∧
      s'.locals 6 = some (.ptr declkPtr 0) ∧ s'.locals 7 = some (.ptr tmpPtr 0) ∧
      s'.mem blockPtr = some blkAc ∧ (base + 64) * 2 ≤ blkAc.length)
    (hDlenAc : base + 64 ≤ declkBlk.length)
    (hIdctData : ∀ (s' : State), AcLoopInvP blockPtr infoPtr brPtr base 64 s' →
      ∃ sIdct : State,
        ExS Gen.prog
          ⟨frameLocals [0, 1, 2]
            [.ptr blockPtr (base * 2), .ptr declkPtr base, .ptr tmpPtr 0], s'.mem, s'.ro⟩
          Gen.ni_jpeg_idct_block.body .normal sIdct) :
    ∃ sDc sAc sIdct : State,
      ExS Gen.prog s (jpegBlockBodyWith niJpegDecodeDcStmtC2) .normal (mcuBlockFinal sAc sIdct) ∧
      AcLoopInvP blockPtr infoPtr brPtr base 64 sAc := by
  let sZero : State := mcuPostZero s base blockPtr blk
  obtain ⟨sDc', hDcEx, _, _⟩ :=
    ni_jpeg_decode_into_dc_step_C2_exs_gen (mcuPostZero s base blockPtr blk)
      brPtr infoPtr blockPtr
      d.dcTbl d.tbl d.sym d.val d.ext d.pd0 d.pdsum base d.q0 d.dc
      d.blk d.tail d.infoBlk d.bd d.esize d.bp d.bb d.bc d.saw
      d.hl2 d.hl5 d.hl8 c d.hl21 d.hlPred d.hl25 d.hl33
      (by rfl : (mcuPostZero s base blockPtr blk).locals 37 = some (.int ⟨64, false⟩ base))
      d.hro d.hsel
      d.hselcast d.hsymle d.hsympos d.sH d.hbrH d.sB d.hbrB
      d.hval d.hsym32 d.hpd0 d.hext32 d.hpdsum d.hpdsum32 d.hpdsum16 d.hextend
      d.hinfoB d.hinfoLen d.hblkB d.hquant
      d.hq0 d.hprod31 d.hMulVal d.hdc32 d.hdc d.hdc16
      d.hblk d.hoff
      d.hinfoNeBlock d.hbrNeBlock d.hinfoNeBr
  let sDc : State := sDc'
  have hDc : ExS Gen.prog sZero niJpegDecodeDcStmtC2 .normal sDc := by
    simpa [sDc, sZero, niJpegDecodeDcStmtC2, niJpegDecodeDcStmtC2, dcStmtListC2, dcStmtList, dcInnerStmtC2, dcInnerStmt] using hDcEx
  obtain ⟨sAc, hAcEx, hAcInvP⟩ :=
    jpeg_ac_stage_exact sDc blockPtr infoPtr brPtr base
      (hAcInvOf sDc hDc) d.hbrNeBlock hAcData
  obtain ⟨sIdct, hIdctBody⟩ := hIdctData sAc hAcInvP
  rcases hAcInvP with ⟨hAcInv⟩
  obtain ⟨hmDac, hmTac, hl6Ac, hl7Ac, hmBac, hBlenAc⟩ :=
    hAcFinal sAc (Nonempty.intro hAcInv)
  have hl5Ac : sAc.locals 5 = some (.ptr blockPtr 0) := hAcInv.hl5
  have hl37Ac : sAc.locals 37 = some (.int ⟨64, false⟩ base) := hAcInv.hl37
  have hroAc : sAc.ro = false := hAcInv.hro
  have hBlock : ExS Gen.prog s (jpegBlockBodyWith niJpegDecodeDcStmtC2) .normal (mcuBlockFinal sAc sIdct) := by
    have hres := mcu_comp_body_exact_with niJpegDecodeDcStmtC2 s sDc sAc sIdct infoPtr blockPtr declkPtr tmpPtr
      c bi base blk declkBlk blkAc tmpblk
      hl2 hl5 hl6 hl7 hl21 hl27 hc256 hbi256 hbase hc4lt hbaselt hbase64 hro
      hmB hlenB hmD hmT htmplen hBneD hBneT hDneT hDc hAcEx
      hmBac hmDac hmTac hl5Ac hl6Ac hl7Ac hl37Ac hBlenAc hDlenAc hroAc hIdctBody
    exact hres.1
  exact ⟨sDc, sAc, sIdct, hBlock, Nonempty.intro hAcInv⟩

end NANO.C.Proofs

#print axioms NANO.C.Proofs.ni_jpeg_decode_into_dc_step_C0_exs_gen
#print axioms NANO.C.Proofs.ni_jpeg_decode_into_dc_step_C1_exs_gen
#print axioms NANO.C.Proofs.ni_jpeg_decode_into_dc_step_C2_exs_gen
#print axioms NANO.C.Proofs.mcu_comp_body_exact_with
#print axioms NANO.C.Proofs.mcu_comp_body_C1_exact
#print axioms NANO.C.Proofs.mcu_comp_body_C2_exact
