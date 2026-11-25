/-
  Structural composition of one block of `ni_jpeg_decode_into` (loop 2).

  The arithmetic/entropy proofs for the individual stages live in the other
  `NiJpegDecode*.lean` files.  This file pins down the exact generated
  statement and proves that the four stages chain into it.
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
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeBlock
import NANO.C.Proofs.NiJpegDecodeDc
import NANO.C.Proofs.NiJpegDecodeDcStep
import NANO.C.Proofs.NiJpegDecodeAc
import NANO.C.Proofs.NiJpegDecodeAcFull
import NANO.C.Proofs.NiJpegDecodeAcLoop

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- The base address expression `((c * 4 + bi) * 64)` of loop 2. -/
def jpegBlockBaseExpr : Expr :=
  .bin .mul (some ⟨64, false⟩)
    (.bin .add (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
      (.cast ⟨64, false⟩ (.var 27)))
    (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 64)))

/-- The IDCT call at the end of a block. -/
def jpegIdctCallStmt : Stmt :=
  Stmt.call none 36 [.index (.var 5) (.var 37) 2,
    .index (.var 6) (.var 37) 1, .var 7]

/-- The body of loop 2 for one block. -/
def jpegBlockBody : Stmt :=
  niJpegDecodePrologueAux
    [ .set 37 jpegBlockBaseExpr,
      .seq (.set 26 (.const (.int ⟨32, false⟩ 0))) Gen.ni_jpeg_decode_into_loop0,
      niJpegDecodeDcStmt,
      .seq (.set 26 (.const (.int ⟨32, false⟩ 1))) Gen.ni_jpeg_decode_into_loop1,
      jpegIdctCallStmt ]

/-- Chain the four stages of one block. -/
theorem ni_jpeg_decode_block_body_exs (s s1 s2 s3 s4 s5 : State)
    (hSet37 : ExS Gen.prog s (.set 37 jpegBlockBaseExpr) .normal s1)
    (hZero : ExS Gen.prog s1
      (.seq (.set 26 (.const (.int ⟨32, false⟩ 0))) Gen.ni_jpeg_decode_into_loop0)
      .normal s2)
    (hDc : ExS Gen.prog s2 niJpegDecodeDcStmt .normal s3)
    (hAc : ExS Gen.prog s3
      (.seq (.set 26 (.const (.int ⟨32, false⟩ 1))) Gen.ni_jpeg_decode_into_loop1)
      .normal s4)
    (hIdct : ExS Gen.prog s4 jpegIdctCallStmt .normal s5) :
    ExS Gen.prog s jpegBlockBody .normal s5 := by
  simpa [jpegBlockBody, niJpegDecodePrologueAux] using
    (ExS.seq hSet37 (ExS.seq hZero (ExS.seq hDc (ExS.seq hAc hIdct))))

/-- The zero-initialization stage of a block. -/
theorem jpeg_zero_stage_exs (s : State) (bp base : Nat) (blk : List UInt8)
    (hl5 : s.locals 5 = some (.ptr bp 0))
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base))
    (hro : s.ro = false)
    (hm : s.mem bp = some blk) (hlen : (base + 64) * 2 ≤ blk.length)
    (hbp64 : base + 64 < 18446744073709551616) :
    ExS Gen.prog s
      (.seq (.set 26 (.const (.int ⟨32, false⟩ 0))) Gen.ni_jpeg_decode_into_loop0)
      .normal (zblkFinal { s with locals := s.locals.upd 26 (.int ⟨32, false⟩ 0) }
        bp base 0 blk) := by
  let s1 : State := { s with locals := s.locals.upd 26 (.int ⟨32, false⟩ 0) }
  have hSet : ExS Gen.prog s (.set 26 (.const (.int ⟨32, false⟩ 0))) .normal s1 :=
    ExS.set (EvE.const _)
  have hLoop : ExS Gen.prog s1 Gen.ni_jpeg_decode_into_loop0 .normal
      (zblkFinal s1 bp base 0 blk) :=
    ni_jpeg_zero_block_exs s1 bp base 0 blk hl5 (by rfl) hl37 hro hm hlen (by omega) hbp64
  simpa [s1] using ExS.seq hSet hLoop

/-- The IDCT call stage of a block, using an exact callee ExS hypothesis. -/
theorem jpeg_idct_call_exs (s : State) (bp dp tp base : Nat)
    (blk declk tmpblk : List UInt8)
    (hl5 : s.locals 5 = some (.ptr bp 0))
    (hl6 : s.locals 6 = some (.ptr dp 0))
    (hl7 : s.locals 7 = some (.ptr tp 0))
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base))
    (hro : s.ro = false)
    (hmB : s.mem bp = some blk) (hmD : s.mem dp = some declk) (hmT : s.mem tp = some tmpblk)
    (hBlen : (base + 64) * 2 ≤ blk.length) (hDlen : base + 64 ≤ declk.length)
    (hTlen : 512 ≤ tmpblk.length)
    (hbodyS : State)
    (hframe : ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bp (base * 2), .ptr dp base, .ptr tp 0], s.mem, s.ro⟩
      Gen.ni_jpeg_idct_block.body .normal hbodyS) :
    ExS Gen.prog s jpegIdctCallStmt .normal { s with mem := hbodyS.mem } := by
  have hbPtr : EvE Gen.prog s (.index (.var 5) (.var 37) 2) (.ptr bp (base * 2)) := by
    refine EvE.index (EvE.var hl5) (EvE.var hl37) ?_
    simp [ptrAddN, hmB, show (base * 2) ≤ blk.length by omega]
  have hdPtr : EvE Gen.prog s (.index (.var 6) (.var 37) 1) (.ptr dp base) := by
    refine EvE.index (EvE.var hl6) (EvE.var hl37) ?_
    simp [ptrAddN, hmD, show base ≤ declk.length by omega]
  have htPtr : EvE Gen.prog s (.var 7) (.ptr tp 0) := EvE.var hl7
  exact ExS.call (EvArgs.cons hbPtr (EvArgs.cons hdPtr (EvArgs.cons htPtr EvArgs.nil)))
    (show Gen.prog 36 = some Gen.ni_jpeg_idct_block from rfl)
    (show Gen.ni_jpeg_idct_block.params.length = 3 from rfl) hframe (Or.inl rfl)

/-- The AC stage of a block: set `k = 1` then run the AC loop. -/
theorem jpeg_ac_stage_exs (s : State)
    (step : ∀ (s' : State) (kk : Nat), kk < 64 →
      s'.locals 26 = some (.int ⟨32, false⟩ kk) →
      ∃ s'' : State, ∃ o : Outcome, ∃ kk' : Nat,
        ExS Gen.prog s' acLoopBody o s'' ∧
        ((o = .normal ∨ o = .cont) →
          kk < kk' ∧ kk' ≤ 64 ∧ s''.locals 26 = some (.int ⟨32, false⟩ kk')) ∧
        (o = .brk → True) ∧ (∀ v, o = .ret v → True)) :
    ∃ s' o, ExS Gen.prog s
      (.seq (.set 26 (.const (.int ⟨32, false⟩ 1))) Gen.ni_jpeg_decode_into_loop1)
      o s' ∧ (o = .brk → True) ∧ (∀ v, o = .ret v → True) := by
  let s1 : State := { s with locals := s.locals.upd 26 (.int ⟨32, false⟩ 1) }
  have hSet : ExS Gen.prog s (.set 26 (.const (.int ⟨32, false⟩ 1))) .normal s1 :=
    ExS.set (EvE.const _)
  obtain ⟨s', o, hLoop, hbrk, hret⟩ :=
    ni_jpeg_ac_loop_exs s1 1 (by rfl : s1.locals 26 = some (.int ⟨32, false⟩ 1)) (by omega) step
  refine ⟨s', o, ?_, hbrk, hret⟩
  exact ExS.seq hSet hLoop

end NANO.C.Proofs
