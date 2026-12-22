/-
  Concrete JPEG decode composition.  The DC and AC stage hypotheses of
  `mcu_comp_body_exact` are discharged here from the component-specific DC
  step theorems and the step-hypothesis-free AC loop theorem, so that one
  complete MCU component block can be executed with only data / shape
  hypotheses (no abstract `ExS` step hypotheses).

  Status: this lands the block-level layer only.  The concrete loop-7 post
  theorem and the step-hypothesis-free top theorem are NOT proved here: they
  still require machine-to-spec row invariants for loops 3/4/5/6 across every
  MCU (entropy, sampled coefficients, colour writes and output patches).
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

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- All data needed by the DC step of one component-0 block.  These are
    caller-side data (entropy witnesses, slice bounds, wrap identities), never
    an `ExS` hypothesis about a caller loop. -/
structure Dc0Data (s : State) (brPtr infoPtr blockPtr : Nat) (base : Nat) : Type where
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
  hl21 : s.locals 21 = some (.int ⟨8, false⟩ 0)
  hl22 : s.locals 22 = some (.int ⟨32, true⟩ pd0)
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

/-- Locals at a pointer other than 26/37 are unchanged by block zeroing. -/
theorem mcuPostZero_locals_of_ne (s : State) (base blockPtr : Nat) (blk : List UInt8)
    (j : Nat) (h37 : j ≠ 37) (h26 : j ≠ 26) :
    (mcuPostZero s base blockPtr blk).locals j = s.locals j := by
  simp [mcuPostZero, zblkFinal, h37, h26]

/-- Memory at a pointer other than the block pointer is unchanged by zeroing. -/
theorem mcuPostZero_mem_of_ne (s : State) (base blockPtr : Nat) (blk : List UInt8)
    (j : Nat) (hj : j ≠ blockPtr) :
    (mcuPostZero s base blockPtr blk).mem j = s.mem j := by
  simp [mcuPostZero, zblkFinal, Mem.upd, hj]

/-- One complete component-0 block run with no stage-step hypotheses. -/
theorem mcu_comp_body_C0_exact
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
    (d : Dc0Data (mcuPostZero s base blockPtr blk) brPtr infoPtr blockPtr base)
    (hAcInvOf : ∀ sDc : State,
      ExS Gen.prog (mcuPostZero s base blockPtr blk) niJpegDecodeDcStmt .normal sDc →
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
      ExS Gen.prog s jpegBlockBody .normal (mcuBlockFinal sAc sIdct) ∧
      AcLoopInvP blockPtr infoPtr brPtr base 64 sAc := by
  let sZero : State := mcuPostZero s base blockPtr blk
  obtain ⟨sDc', hDcEx, _, _⟩ :=
    ni_jpeg_decode_into_dc_step_C0_exs (mcuPostZero s base blockPtr blk)
      brPtr infoPtr blockPtr
      d.dcTbl d.tbl d.sym d.val d.ext d.pd0 d.pdsum base d.q0 d.dc
      d.blk d.tail d.infoBlk d.bd d.esize d.bp d.bb d.bc d.saw
      d.hl2 d.hl5 d.hl8 d.hl21 d.hl22 d.hl25 d.hl33
      (by rfl : (mcuPostZero s base blockPtr blk).locals 37 = some (.int ⟨64, false⟩ base))
      d.hro d.hsel
      d.hselcast d.hsymle d.hsympos d.sH d.hbrH d.sB d.hbrB
      d.hval d.hsym32 d.hpd0 d.hext32 d.hpdsum d.hpdsum32 d.hpdsum16 d.hextend
      d.hinfoB d.hinfoLen d.hblkB d.hquant
      d.hq0 d.hprod31 d.hMulVal d.hdc32 d.hdc d.hdc16
      d.hblk d.hoff
      d.hinfoNeBlock d.hbrNeBlock d.hinfoNeBr
  let sDc : State := sDc'
  have hDc : ExS Gen.prog sZero niJpegDecodeDcStmt .normal sDc := by
    simpa [sDc, sZero, niJpegDecodeDcStmtC0, niJpegDecodeDcStmt, dcStmtListC0, dcStmtList, dcInnerStmtC0, dcInnerStmt] using hDcEx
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
  have hBlock : ExS Gen.prog s jpegBlockBody .normal (mcuBlockFinal sAc sIdct) := by
    have hres := mcu_comp_body_exact s sDc sAc sIdct infoPtr blockPtr declkPtr tmpPtr
      c bi base blk declkBlk blkAc tmpblk
      hl2 hl5 hl6 hl7 hl21 hl27 hc256 hbi256 hbase hc4lt hbaselt hbase64 hro
      hmB hlenB hmD hmT htmplen hBneD hBneT hDneT hDc hAcEx
      hmBac hmDac hmTac hl5Ac hl6Ac hl7Ac hl37Ac hBlenAc hDlenAc hroAc hIdctBody
    exact hres.1
  exact ⟨sDc, sAc, sIdct, hBlock, Nonempty.intro hAcInv⟩

end NANO.C.Proofs

#print axioms NANO.C.Proofs.mcu_comp_body_C0_exact
