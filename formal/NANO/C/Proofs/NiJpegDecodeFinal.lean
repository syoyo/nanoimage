/-
  Step-hypothesis-free top-level `ni_jpeg_decode_into` refinement.

  The per-iteration hypotheses of the concrete MCU block theorem
  (`loop2_then_C{c}_exact` / `mcu_comp_body_C{c}_exact`) are collected in the
  `BlockInv` / `BlockBundle` structures below.  A bundle contains only caller
  data (entropy witnesses, slice bounds, quantizer and predictor data, decoded
  blocks and a `next` state witness); it never contains an `ExS` hypothesis
  about any of the target decode loops.  Exact loop inductions are then run
  from these bundles and composed with the already proved loop-8/top theorem.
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
import NANO.C.Proofs.NiJpegDecodeRowExact
import NANO.C.Proofs.NiJpegDecodeLoop2Exact

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- The state conditions at iteration `bi` (block `bi` of component `c`) of
    loop 2.  All fields are concrete state data; no loop execution hypothesis
    occurs here. -/
structure BlockInv (s : State) (c bi bound : Nat) : Type where
  infoPtr : Nat
  blockPtr : Nat
  declkPtr : Nat
  tmpPtr : Nat
  brPtr : Nat
  base : Nat
  blk : List UInt8
  declkBlk : List UInt8
  tmpblk : List UInt8
  hl2 : s.locals 2 = some (.ptr infoPtr 0)
  hl5 : s.locals 5 = some (.ptr blockPtr 0)
  hl6 : s.locals 6 = some (.ptr declkPtr 0)
  hl7 : s.locals 7 = some (.ptr tmpPtr 0)
  hl8 : s.locals 8 = some (.ptr brPtr 0)
  hl21 : s.locals 21 = some (.int ⟨8, false⟩ c)
  hl27 : s.locals 27 = some (.int ⟨8, false⟩ bi)
  hl36 : s.locals 36 = some (.int ⟨8, false⟩ bound)
  hc256 : c < 256
  hcCases : c = 0 ∨ c = 1 ∨ c = 2
  hbi256 : bi < 256
  hbound256 : bound < 256
  hbase : base = (c * 4 + bi) * 64
  hc4lt : c * 4 < 18446744073709551616
  hbaselt : c * 4 + bi < 18446744073709551616
  hbase64 : base + 64 < 18446744073709551616
  hro : s.ro = false
  hmB : s.mem blockPtr = some blk
  hlenB : (base + 64) * 2 ≤ blk.length
  hmD : s.mem declkPtr = some declkBlk
  hmT : s.mem tmpPtr = some tmpblk
  htmplen : tmpblk.length = 512
  hBneD : blockPtr ≠ declkPtr
  hBneT : blockPtr ≠ tmpPtr
  hDneT : declkPtr ≠ tmpPtr

/-- All caller-side data for one exact loop-2 iteration.  `sDc`, `sAc` and
    `sIdct` are the exact intermediate states produced by the block theorem;
    `hnext` is the `BlockInv` of the state after the block and the counter
    increment. -/
structure BlockBundle (s : State) (c bi bound : Nat) : Type where
  inv : BlockInv s c bi bound
  blkAc : List UInt8
  d0 : c = 0 →
    Dc0Data (mcuPostZero s inv.base inv.blockPtr inv.blk) inv.brPtr inv.infoPtr inv.blockPtr inv.base
  d1 : c = 1 →
    DcXData (mcuPostZero s inv.base inv.blockPtr inv.blk) inv.brPtr inv.infoPtr inv.blockPtr inv.base 23 c
  d2 : c = 2 →
    DcXData (mcuPostZero s inv.base inv.blockPtr inv.blk) inv.brPtr inv.infoPtr inv.blockPtr inv.base 24 c
  hAcInvOf0 : ∀ sDc : State,
    ExS Gen.prog (mcuPostZero s inv.base inv.blockPtr inv.blk) niJpegDecodeDcStmt .normal sDc →
    AcLoopInv inv.blockPtr inv.infoPtr inv.brPtr inv.base 1
      { sDc with locals := sDc.locals.upd 26 (.int ⟨32, false⟩ 1) }
  hAcInvOf1 : ∀ sDc : State,
    ExS Gen.prog (mcuPostZero s inv.base inv.blockPtr inv.blk) niJpegDecodeDcStmtC1 .normal sDc →
    AcLoopInv inv.blockPtr inv.infoPtr inv.brPtr inv.base 1
      { sDc with locals := sDc.locals.upd 26 (.int ⟨32, false⟩ 1) }
  hAcInvOf2 : ∀ sDc : State,
    ExS Gen.prog (mcuPostZero s inv.base inv.blockPtr inv.blk) niJpegDecodeDcStmtC2 .normal sDc →
    AcLoopInv inv.blockPtr inv.infoPtr inv.brPtr inv.base 1
      { sDc with locals := sDc.locals.upd 26 (.int ⟨32, false⟩ 1) }
  hAcData : ∀ (s' : State) (kk : Nat), kk < 64 →
    AcLoopInv inv.blockPtr inv.infoPtr inv.brPtr inv.base kk s' →
    ∃ a : AcStepData s' kk,
      a.brPtr = inv.brPtr ∧ a.blockPtr = inv.blockPtr ∧
      a.infoPtr = inv.infoPtr ∧ a.base = inv.base
  hAcFinal : ∀ (s' : State), AcLoopInvP inv.blockPtr inv.infoPtr inv.brPtr inv.base 64 s' →
    s'.mem inv.declkPtr = some inv.declkBlk ∧ s'.mem inv.tmpPtr = some inv.tmpblk ∧
    s'.locals 6 = some (.ptr inv.declkPtr 0) ∧ s'.locals 7 = some (.ptr inv.tmpPtr 0) ∧
    s'.mem inv.blockPtr = some blkAc ∧ (inv.base + 64) * 2 ≤ blkAc.length
  hDlenAc : inv.base + 64 ≤ inv.declkBlk.length
  hIdctData : ∀ (s' : State), AcLoopInvP inv.blockPtr inv.infoPtr inv.brPtr inv.base 64 s' →
    ∃ sI : State,
      ExS Gen.prog
        ⟨frameLocals [0, 1, 2]
          [.ptr inv.blockPtr (inv.base * 2), .ptr inv.declkPtr inv.base, .ptr inv.tmpPtr 0],
          s'.mem, s'.ro⟩
        Gen.ni_jpeg_idct_block.body .normal sI
  hnext : ∀ (sAc sIdct : State),
    ExS Gen.prog s (jpegBlockBodyWith (dcStmtOfNat c)) .normal
      (mcuBlockFinal sAc sIdct) → ∃ s2 : State,
    ExS Gen.prog (mcuBlockFinal sAc sIdct) loop2Step .normal s2 ∧
    Nonempty (BlockInv s2 c (bi + 1) bound)

/-- One exact loop-2 iteration from a bundle.  No hypothesis mentions loop 2
    or any other target loop: the body run is produced by
    `loop2_then_C{c}_exact` from the bundle's concrete data. -/
theorem block_step_from_bundle (s : State) (c bi bound : Nat)
    (d : BlockBundle s c bi bound) (hklt : bi < bound) :
    ∃ s1 s2 : State,
      ExS Gen.prog s loop2Body .normal s1 ∧
      ExS Gen.prog s (jpegBlockBodyWith (dcStmtOfNat c)) .normal s1 ∧
      ExS Gen.prog s1 loop2Step .normal s2 ∧
      Nonempty (BlockInv s2 c (bi + 1) bound) := by
  let i := d.inv
  have hBlock : ∃ sAc sIdct : State,
      ExS Gen.prog s (jpegBlockBodyWith (dcStmtOfNat c)) .normal (mcuBlockFinal sAc sIdct) := by
    rcases i.hcCases with hc0 | hc1 | hc2
    · obtain ⟨sDc, sAc, sIdct, hb⟩ :=
        mcu_comp_body_C0_exact s i.infoPtr i.blockPtr i.declkPtr i.tmpPtr i.brPtr
          c bi i.base i.blk d.blkAc i.declkBlk i.tmpblk
          i.hl2 i.hl5 i.hl6 i.hl7 i.hl8 i.hl21 i.hl27
          i.hc256 i.hbi256 i.hbase i.hc4lt i.hbaselt i.hbase64 i.hro
          i.hmB i.hlenB i.hmD i.hmT i.htmplen i.hBneD i.hBneT i.hDneT
          (d.d0 hc0) (by simpa [hc0] using d.hAcInvOf0) d.hAcData d.hAcFinal
          d.hDlenAc (by simpa [hc0] using d.hIdctData)
      subst c
      refine ⟨sAc, sIdct, ?_⟩
      simpa [dcStmtOfNat, jpegBlockBody, jpegBlockBodyWith, niJpegDecodeDcStmt,
        niJpegDecodeDcStmtC0, dcStmtList, dcStmtListC0, dcInnerStmt, dcInnerStmtC0] using hb.1
    · obtain ⟨sDc, sAc, sIdct, hb⟩ :=
        mcu_comp_body_C1_exact s i.infoPtr i.blockPtr i.declkPtr i.tmpPtr i.brPtr
          c bi i.base i.blk d.blkAc i.declkBlk i.tmpblk
          i.hl2 i.hl5 i.hl6 i.hl7 i.hl8 i.hl21 i.hl27
          i.hc256 i.hbi256 i.hbase i.hc4lt i.hbaselt i.hbase64 i.hro
          i.hmB i.hlenB i.hmD i.hmT i.htmplen i.hBneD i.hBneT i.hDneT
          (d.d1 hc1) (by simpa [hc1] using d.hAcInvOf1) d.hAcData d.hAcFinal
          d.hDlenAc (by simpa [hc1] using d.hIdctData)
      subst c
      exact ⟨sAc, sIdct, by simpa [dcStmtOfNat] using hb.1⟩
    · obtain ⟨sDc, sAc, sIdct, hb⟩ :=
        mcu_comp_body_C2_exact s i.infoPtr i.blockPtr i.declkPtr i.tmpPtr i.brPtr
          c bi i.base i.blk d.blkAc i.declkBlk i.tmpblk
          i.hl2 i.hl5 i.hl6 i.hl7 i.hl8 i.hl21 i.hl27
          i.hc256 i.hbi256 i.hbase i.hc4lt i.hbaselt i.hbase64 i.hro
          i.hmB i.hlenB i.hmD i.hmT i.htmplen i.hBneD i.hBneT i.hDneT
          (d.d2 hc2) (by simpa [hc2] using d.hAcInvOf2) d.hAcData d.hAcFinal
          d.hDlenAc (by simpa [hc2] using d.hIdctData)
      subst c
      exact ⟨sAc, sIdct, by simpa [dcStmtOfNat] using hb.1⟩
  obtain ⟨sAc, sIdct, hBlockWith⟩ := hBlock
  have hThen : ExS Gen.prog s loop2Then .normal (mcuBlockFinal sAc sIdct) := by
    have := loop2Then_of_block_with c i.hc256 (dcStmtOfNat c)
      (dcCongrOfNat c i.hcCases) s (mcuBlockFinal sAc sIdct) i.hl21 hBlockWith
    simpa [loop2Then_eq_explicit] using this
  have hcE : EvE Gen.prog s (loopCondOf loop2Body) (boolVal true) := by
    have := loop2_cond_of_invariant s bi bound i.hbi256 i.hbound256 i.hl27 i.hl36
    simpa [decide_eq_true hklt] using this
  have hBody : ExS Gen.prog s loop2Body .normal (mcuBlockFinal sAc sIdct) := by
    rw [loop2Body_shape]
    exact ExS.ite hcE (truthy_boolVal true) hThen
  obtain ⟨s2, hInc, hNext⟩ := d.hnext sAc sIdct hBlockWith
  exact ⟨mcuBlockFinal sAc sIdct, s2, hBody, hBlockWith, hInc, hNext⟩

/-- Exact loop-2 induction from the bundle data function.  The only
    hypothesis about iterations is the data provider `hData`; it contains no
    `ExS` fact about loop 2. -/
theorem loop2_exact_from_bundles
    (hData : ∀ (s : State) (c bi bound : Nat),
      Nonempty (BlockInv s c bi bound) →
      ∃ d : BlockBundle s c bi bound, True)
    (s : State) (c bi bound : Nat)
    (hinv : Nonempty (BlockInv s c bi bound)) (hle : bi ≤ bound)
    (hbound256 : bound < 256)
    (hLoc36State : ∀ (s' : State) (kk : Nat), kk ≤ bound →
      s'.locals 27 = some (.int ⟨8, false⟩ kk) →
      s'.locals 36 = some (.int ⟨8, false⟩ bound)) :
    ∃ sFinal : State, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop2 .normal sFinal ∧
      Nonempty (BlockInv sFinal c bound bound) := by
  let Inv : Nat → State → Prop := fun kk s' => Nonempty (BlockInv s' c kk bound)
  have hLoc27 : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 27 = some (.int ⟨8, false⟩ kk) := by
    intro kk s' h
    rcases h with ⟨h'⟩
    exact h'.hl27
  have hLoc21 : ∀ (kk : Nat) (s' : State), Inv kk s' →
      ∃ c : Nat, (c = 0 ∨ c = 1 ∨ c = 2) ∧ c < 256 ∧
        s'.locals 21 = some (.int ⟨8, false⟩ c) := by
    intro kk s' h
    rcases h with ⟨h'⟩
    exact ⟨c, h'.hcCases, h'.hc256, h'.hl21⟩
  have hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ c' : Nat, ∃ sDc : State, ∃ sAfter : State,
        (c' = 0 ∨ c' = 1 ∨ c' = 2) ∧ c' < 256 ∧
        s'.locals 21 = some (.int ⟨8, false⟩ c') ∧
        ExS Gen.prog s' (jpegBlockBodyWith (dcStmtOfNat c')) .normal sDc ∧
        ExS Gen.prog sDc loop2Step .normal sAfter ∧ Inv (kk + 1) sAfter := by
    intro s' kk hklt hInv
    rcases hInv with ⟨hInv'⟩
    obtain ⟨d, _⟩ := hData s' c kk bound (Nonempty.intro hInv')
    obtain ⟨s1, s2, hBody, hBlockWith, hInc, hNext⟩ :=
      block_step_from_bundle s' c kk bound d hklt
    exact ⟨c, s1, s2, hInv'.hcCases, hInv'.hc256, hInv'.hl21, hBlockWith, hInc, hNext⟩
  exact loop2_exact Inv hLoc27 hLoc21 s bi bound hinv hle hbound256 hLoc36State hstep

/-- Increment of a `u8` counter local by one (the statement shape shared by
    loops 2 and 4 and by the component loop). -/
theorem u8_inc_exs (s : State) (id k : Nat) (hk : k < 256) (hk1 : k + 1 < 256)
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
    (EvE.cast (EvE.var hl) (cast_u8_i32 k hk)) (EvE.const _) hAdd) hCast

/-- Exact state conditions at iteration `c` of the component loop (loop 3). -/
structure McuInv (s : State) (c nscan : Nat) : Type where
  infoPtr : Nat
  compId : Nat
  h : Nat
  v : Nat
  bound : Nat
  infoBlk : List UInt8
  hl2 : s.locals 2 = some (.ptr infoPtr 0)
  hl21 : s.locals 21 = some (.int ⟨8, false⟩ c)
  hinfo : s.mem infoPtr = some infoBlk
  hlen3312 : 3312 ≤ infoBlk.length
  hlen3313 : 3313 + c + 1 ≤ infoBlk.length
  hlen32 : 32 + compId + 1 ≤ infoBlk.length
  hlen26 : 26 + compId + 1 ≤ infoBlk.length
  hlen29 : 29 + compId + 1 ≤ infoBlk.length
  hc256 : c < 256
  hcomp256 : compId < 256
  hh256 : h < 256
  hv256 : v < 256
  hnscan256 : nscan < 256
  hbound256 : bound < 256
  scanN : Nat
  hScanN : scanN = nscan
  hloadNscan : EvE Gen.prog s
    (.load (.int ⟨8, false⟩) (.field (.var 2) 3312)) (.int ⟨8, false⟩ nscan)

/-- The exact states after the six `set` statements of a component body. -/
def mcuS1 (s : State) (compId : Nat) : State :=
  { s with locals := s.locals.upd 32 (.int ⟨8, false⟩ compId) }
def mcuS2 (s : State) (compId h : Nat) : State :=
  { mcuS1 s compId with locals := (mcuS1 s compId).locals.upd 33 (.int ⟨8, false⟩ h) }
def mcuS3 (s : State) (compId h v : Nat) : State :=
  { mcuS2 s compId h with locals := (mcuS2 s compId h).locals.upd 34 (.int ⟨8, false⟩ h) }
def mcuS4 (s : State) (compId h v : Nat) : State :=
  { mcuS3 s compId h v with locals := (mcuS3 s compId h v).locals.upd 35 (.int ⟨8, false⟩ v) }
def mcuS5 (s : State) (compId h v bound : Nat) : State :=
  { mcuS4 s compId h v with locals := (mcuS4 s compId h v).locals.upd 36 (.int ⟨8, false⟩ bound) }
def mcuS6 (s : State) (compId h v bound : Nat) : State :=
  { mcuS5 s compId h v bound with locals :=
      (mcuS5 s compId h v bound).locals.upd 27 (.int ⟨8, false⟩ 0) }

/-- All caller-side data for one exact component-loop iteration. -/
structure McuBundle (s : State) (c nscan : Nat) : Type where
  inv : McuInv s c nscan
  hloadComp : EvE Gen.prog s
    (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3313) (.var 21) 1))
    (.int ⟨8, false⟩ inv.compId)
  hloadH : EvE Gen.prog (mcuS1 s inv.compId)
    (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 32) (.var 32) 1))
    (.int ⟨8, false⟩ inv.h)
  hloadV26 : EvE Gen.prog (mcuS2 s inv.compId inv.h)
    (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 26) (.var 32) 1))
    (.int ⟨8, false⟩ inv.h)
  hloadV29 : EvE Gen.prog (mcuS3 s inv.compId inv.h inv.v)
    (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 29) (.var 32) 1))
    (.int ⟨8, false⟩ inv.v)
  hcastH : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ inv.h) = .ok (.int ⟨32, true⟩ inv.h)
  hcastV : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ inv.v) = .ok (.int ⟨32, true⟩ inv.v)
  hmulHV : evalBin .mul (some ⟨32, true⟩) (.int ⟨32, true⟩ inv.h) (.int ⟨32, true⟩ inv.v) =
    .ok (.int ⟨32, true⟩ inv.bound)
  hcastBound : evalCast ⟨8, false⟩ (.int ⟨32, true⟩ inv.bound) =
    .ok (.int ⟨8, false⟩ inv.bound)
  hcastZero : evalCast ⟨8, false⟩ (.int ⟨32, false⟩ 0) = .ok (.int ⟨8, false⟩ 0)
  hBlockInv : Nonempty (BlockInv (mcuS6 s inv.compId inv.h inv.v inv.bound) c 0 inv.bound)
  hLoc36 : ∀ (s' : State) (kk : Nat), kk ≤ inv.bound →
    s'.locals 27 = some (.int ⟨8, false⟩ kk) →
    s'.locals 36 = some (.int ⟨8, false⟩ inv.bound)
  hnext : ∀ sFinal : State, ExS Gen.prog s mcuCompBody .normal sFinal →
    Nonempty (McuInv
      ({ sFinal with locals := sFinal.locals.upd 21 (.int ⟨8, false⟩ (c + 1)) })
      (c + 1) nscan)

/-- The then-branch of the generated component body. -/
def mcuThen : Stmt :=
  match mcuCompBody with
  | .ite _ a _ => a
  | _ => .skip

theorem mcuThen_eq : mcuThen =
    .seq (.set 32 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3313) (.var 21) 1)))
    (.seq (.set 33 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 32) (.var 32) 1)))
    (.seq (.set 34 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 26) (.var 32) 1)))
    (.seq (.set 35 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 29) (.var 32) 1)))
    (.seq (.set 36 (.cast ⟨8, false⟩ (.bin .mul (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.var 34)) (.cast ⟨32, true⟩ (.var 35)))))
    (.seq (.set 27 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0))))
      Gen.ni_jpeg_decode_into_loop2))))) := by
  rfl

/-- One exact loop-3 iteration from a bundle.  The whole MCU block loop is
    obtained from `loop2_exact_from_bundles` with the same block data. -/
theorem mcu_step_from_bundle
    (hBlockData : ∀ (s : State) (c bi bound : Nat),
      Nonempty (BlockInv s c bi bound) →
      ∃ d : BlockBundle s c bi bound, True)
    (s : State) (c nscan : Nat) (d : McuBundle s c nscan) (hklt : c < nscan) :
    ∃ s1 s2 : State,
      ExS Gen.prog s mcuCompBody .normal s1 ∧
      ExS Gen.prog s1
        (.set 21 (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.var 21)) (.const (.int ⟨32, true⟩ 1))))) .normal s2 ∧
      Nonempty (McuInv s2 (c + 1) nscan) := by
  let i := d.inv
  let s1 : State := mcuS1 s i.compId
  let s2 : State := mcuS2 s i.compId i.h
  let s3 : State := mcuS3 s i.compId i.h i.v
  let s4 : State := mcuS4 s i.compId i.h i.v
  let s5 : State := mcuS5 s i.compId i.h i.v i.bound
  let s6 : State := mcuS6 s i.compId i.h i.v i.bound
  have h1 : ExS Gen.prog s
      (.set 32 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3313) (.var 21) 1)))
      .normal s1 := by
    simpa [s1, mcuS1] using (ExS.set (i := 32) (p := Gen.prog) d.hloadComp)
  have h2 : ExS Gen.prog s1
      (.set 33 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 32) (.var 32) 1)))
      .normal s2 := by
    simpa [s1, s2, mcuS1, mcuS2] using (ExS.set (i := 33) (p := Gen.prog) d.hloadH)
  have h3 : ExS Gen.prog s2
      (.set 34 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 26) (.var 32) 1)))
      .normal s3 := by
    simpa [s1, s2, s3, mcuS1, mcuS2, mcuS3] using
      (ExS.set (i := 34) (p := Gen.prog) d.hloadV26)
  have h4 : ExS Gen.prog s3
      (.set 35 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 29) (.var 32) 1)))
      .normal s4 := by
    simpa [s1, s2, s3, s4, mcuS1, mcuS2, mcuS3, mcuS4] using
      (ExS.set (i := 35) (p := Gen.prog) d.hloadV29)
  have hEv36 : EvE Gen.prog s4
      (.cast ⟨8, false⟩ (.bin .mul (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 34)) (.cast ⟨32, true⟩ (.var 35))))
      (.int ⟨8, false⟩ i.bound) := by
    have hl34 : s4.locals 34 = some (.int ⟨8, false⟩ i.h) := by
      simp [s1, s2, s3, s4, mcuS1, mcuS2, mcuS3, mcuS4]
    have hl35 : s4.locals 35 = some (.int ⟨8, false⟩ i.v) := by
      simp [s1, s2, s3, s4, mcuS1, mcuS2, mcuS3, mcuS4]
    exact EvE.cast
      (EvE.bin (EvE.cast (EvE.var hl34) d.hcastH)
        (EvE.cast (EvE.var hl35) d.hcastV) d.hmulHV) d.hcastBound
  have h5 : ExS Gen.prog s4
      (.set 36 (.cast ⟨8, false⟩ (.bin .mul (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 34)) (.cast ⟨32, true⟩ (.var 35)))))
      .normal s5 := by
    simpa [s1, s2, s3, s4, s5, mcuS1, mcuS2, mcuS3, mcuS4, mcuS5] using
      (ExS.set (i := 36) (p := Gen.prog) hEv36)
  have h6 : ExS Gen.prog s5
      (.set 27 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s6 := by
    simpa [s1, s2, s3, s4, s5, s6, mcuS1, mcuS2, mcuS3, mcuS4, mcuS5, mcuS6] using
      (ExS.set (i := 27) (p := Gen.prog) (EvE.cast (EvE.const _) d.hcastZero))
  obtain ⟨s7final, hLoop2, hBlockFinal⟩ :=
    loop2_exact_from_bundles hBlockData s6 c 0 i.bound d.hBlockInv
      (by omega) i.hbound256 d.hLoc36
  have hThen : ExS Gen.prog s mcuThen .normal s7final := by
    rw [mcuThen_eq]
    exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4
      (ExS.seq h5 (ExS.seq h6 hLoop2)))))
  have hcE : EvE Gen.prog s (loopCondOf mcuCompBody) (boolVal true) := by
    rw [mcuCompBody_cond_eq]
    refine EvE.bin (EvE.cast (EvE.var i.hl21) (cast_u8_i32 c i.hc256))
      (EvE.cast i.hloadNscan (cast_u8_i32 nscan i.hnscan256)) ?_
    rw [bin_i32_lt, toInt_i32_small (lt_trans i.hc256 (by norm_num)),
      toInt_i32_small (lt_trans i.hnscan256 (by norm_num))]
    have hlt : ((c : Int) < (nscan : Int)) ↔ c < nscan := by omega
    simp [hlt, decide_eq_true hklt]
  have hBody : ExS Gen.prog s mcuCompBody .normal s7final :=
    loop_body_exact_normal hcE hThen mcuCompBody_shape
  rcases hBlockFinal with ⟨hBF⟩
  have hc1 : c + 1 < 256 := by
    have hn := i.hnscan256
    omega
  have hInc : ExS Gen.prog s7final
      (.set 21 (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 21)) (.const (.int ⟨32, true⟩ 1))))) .normal
      { s7final with locals := s7final.locals.upd 21 (.int ⟨8, false⟩ (c + 1)) } :=
    u8_inc_exs s7final 21 c i.hc256 hc1 hBF.hl21
  exact ⟨s7final, _, hBody, hInc, d.hnext s7final hBody⟩

/-- Exact component-loop induction from bundle data only. -/
theorem mcu_loop_exact_from_bundles
    (hBlockData : ∀ (s : State) (c bi bound : Nat),
      Nonempty (BlockInv s c bi bound) →
      ∃ d : BlockBundle s c bi bound, True)
    (hMcuData : ∀ (s : State) (c nscan : Nat),
      Nonempty (McuInv s c nscan) → ∃ d : McuBundle s c nscan, True)
    (s : State) (c nscan : Nat)
    (hinv : Nonempty (McuInv s c nscan)) (hle : c ≤ nscan)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ nscan →
      Nonempty (McuInv s' kk nscan) →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s'
        (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))))
        (boolVal (decide (kk < nscan)))) :
    ∃ sFinal : State, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop3 .normal sFinal ∧
      Nonempty (McuInv sFinal nscan nscan) := by
  let Inv : Nat → State → Prop := fun kk s' => Nonempty (McuInv s' kk nscan)
  have hLoc21 : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) := by
    intro kk s' h
    rcases h with ⟨h'⟩
    exact h'.hl21
  have hstep : ∀ (s' : State) (kk : Nat), kk < nscan → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' mcuCompBody .normal s1 ∧
        ExS Gen.prog s1
          (.set 21 (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
            (.cast ⟨32, true⟩ (.var 21)) (.const (.int ⟨32, true⟩ 1))))) .normal s2 ∧
        Inv (kk + 1) s2 := by
    intro s' kk hklt hInv
    rcases hInv with ⟨hInv'⟩
    obtain ⟨d, _⟩ := hMcuData s' kk nscan (Nonempty.intro hInv')
    exact mcu_step_from_bundle hBlockData s' kk nscan d hklt
  exact ni_jpeg_decode_mcu_exact Inv hLoc21 s c nscan hinv hle hcond hstep

/-- All data at iteration `kk` of loop 4 (component sampling).  Besides the
    sampling arithmetic it records the colour/state facts needed by the
    following loop-5 colour step, so one structure serves both purposes. -/
structure SampleInv (s : State) (kk : Nat) : Type where
  infoPtr : Nat
  blockPtr : Nat
  infoBlk : List UInt8
  decodedBlk : List UInt8
  nscan : Nat
  comp : Nat
  h : Nat
  v : Nat
  maxH : Nat
  maxV : Nat
  xx : Nat
  yy : Nat
  px : Nat
  py : Nat
  s52 : Nat
  s53 : Nat
  s54 : Nat
  off : Nat
  v55 : Nat
  mcuW : Nat
  bx : Nat
  width : Nat
  channels : Nat
  stride : Nat
  outPtr : Nat
  outBlk : List UInt8
  s0 : Nat
  s1 : Nat
  s2 : Nat
  hl2 : s.locals 2 = some (.ptr infoPtr 0)
  hl6 : s.locals 6 = some (.ptr blockPtr 0)
  hl21 : s.locals 21 = some (.int ⟨8, false⟩ kk)
  hl41 : s.locals 41 = some (.int ⟨64, false⟩ xx)
  hl40 : s.locals 40 = some (.int ⟨64, false⟩ yy)
  hl13 : s.locals 13 = some (.int ⟨64, false⟩ maxH)
  hl14 : s.locals 14 = some (.int ⟨64, false⟩ maxV)
  hl43 : s.locals 43 = some (.int ⟨64, false⟩ px)
  hl42 : s.locals 42 = some (.int ⟨64, false⟩ py)
  hl12 : s.locals 12 = some (.int ⟨64, false⟩ stride)
  hl3 : s.locals 3 = some (.ptr outPtr 0)
  hl11 : s.locals 11 = some (.int ⟨8, false⟩ channels)
  hl44 : s.locals 44 = some (.int ⟨8, false⟩ s0)
  hl45 : s.locals 45 = some (.int ⟨8, false⟩ s1)
  hl46 : s.locals 46 = some (.int ⟨8, false⟩ s2)
  hs08 : s0 < 256
  hs18 : s1 < 256
  hs28 : s2 < 256
  hl15 : s.locals 15 = some (.int ⟨64, false⟩ mcuW)
  hl19 : s.locals 19 = some (.int ⟨64, false⟩ bx)
  hl9 : s.locals 9 = some (.int ⟨32, false⟩ width)
  hro : s.ro = false
  hm4 : s.mem outPtr = some outBlk
  hkk256 : kk < 256
  hnscan256 : nscan < 256
  hcomp256 : comp < 256
  hh256 : h < 256
  hv256 : v < 256
  hmaxHne : maxH ≠ 0
  hmaxVne : maxV ≠ 0
  hpx : px = (xx * h) / maxH
  hpy : py = (yy * v) / maxV
  hs52 : s52 = (py / 8) * h + px / 8
  hs53 : s53 = px % 8
  hs54 : s54 = py % 8
  hoff : off = (kk * 4 + s52) * 64 + s54 * 8 + s53
  hmulxx : xx * h < 18446744073709551616
  hmulyy : yy * v < 18446744073709551616
  hmulpyh : (py / 8) * h < 18446744073709551616
  hs52lt : s52 < 18446744073709551616
  hkk4lt : kk * 4 < 18446744073709551616
  hbaselt : kk * 4 + s52 < 18446744073709551616
  hmul64lt : (kk * 4 + s52) * 64 < 18446744073709551616
  hmul8lt : s54 * 8 < 18446744073709551616
  haddAlt : (kk * 4 + s52) * 64 + s54 * 8 < 18446744073709551616
  hinfo : s.mem infoPtr = some infoBlk
  hlen3312 : 3312 ≤ infoBlk.length
  hlen3313 : 3313 + kk + 1 ≤ infoBlk.length
  hlen26 : 26 + comp + 1 ≤ infoBlk.length
  hlen29 : 29 + comp + 1 ≤ infoBlk.length
  hloadNscan : EvE Gen.prog s
    (.load (.int ⟨8, false⟩) (.field (.var 2) 3312)) (.int ⟨8, false⟩ nscan)
  hLoadComp : load s.mem (.int ⟨8, false⟩) (.ptr infoPtr (3313 + kk)) =
    .ok (.int ⟨8, false⟩ comp)
  hLoadH : load s.mem (.int ⟨8, false⟩) (.ptr infoPtr (26 + comp)) =
    .ok (.int ⟨8, false⟩ h)
  hLoadV : load s.mem (.int ⟨8, false⟩) (.ptr infoPtr (29 + comp)) =
    .ok (.int ⟨8, false⟩ v)
  hBlk : s.mem blockPtr = some decodedBlk
  hBlkLen : off + 1 ≤ decodedBlk.length
  hLoadSample : load s.mem (.int ⟨8, false⟩) (.ptr blockPtr off) =
    .ok (.int ⟨8, false⟩ v55)

/-- Per-iteration bundle for loop 4: the state invariant plus the `next`
    transition after the sampling and counter increment. -/
structure SampleBundle (s : State) (kk : Nat) : Type where
  inv : SampleInv s kk
  hnext : ∀ s4 : State, ExS Gen.prog s loop4Body .normal s4 → ∃ h : SampleInv
    ({ s4 with locals := s4.locals.upd 21 (.int ⟨8, false⟩ (kk + 1)) }) (kk + 1),
      h.nscan = inv.nscan

/-- One exact loop-4 iteration from the bundle data. -/
theorem sample_step_from_bundle (s : State) (kk : Nat)
    (d : SampleBundle s kk) (hklt : kk < d.inv.nscan) :
    ∃ s1 s2 : State,
      ExS Gen.prog s loop4Body .normal s1 ∧
      ExS Gen.prog s1 loop4Step .normal s2 ∧
      ∃ h : SampleInv s2 (kk + 1), h.nscan = d.inv.nscan := by
  have hThen : ExS Gen.prog s loop4Then .normal
      (loop4ThenFinal s kk d.inv.comp d.inv.h d.inv.v
        d.inv.px d.inv.py d.inv.s52 d.inv.s53 d.inv.s54 d.inv.v55) := by
    exact loop4_body_exact s d.inv.infoPtr d.inv.blockPtr kk d.inv.comp d.inv.h d.inv.v d.inv.maxH d.inv.maxV
      d.inv.xx d.inv.yy d.inv.px d.inv.py d.inv.s52 d.inv.s53 d.inv.s54 d.inv.off d.inv.v55 d.inv.infoBlk d.inv.decodedBlk
      d.inv.hl2 d.inv.hl6 d.inv.hl21 d.inv.hl41 d.inv.hl40 d.inv.hl13 d.inv.hl14
      d.inv.hkk256 d.inv.hcomp256 d.inv.hh256 d.inv.hv256 d.inv.hmaxHne d.inv.hmaxVne
      d.inv.hpx d.inv.hpy d.inv.hs52 d.inv.hs53 d.inv.hs54 d.inv.hoff
      d.inv.hmulxx d.inv.hmulyy d.inv.hmulpyh d.inv.hs52lt d.inv.hkk4lt d.inv.hbaselt d.inv.hmul64lt
      d.inv.hmul8lt d.inv.haddAlt d.inv.hinfo d.inv.hlen3313 d.inv.hlen26 d.inv.hlen29
      d.inv.hLoadComp d.inv.hLoadH d.inv.hLoadV d.inv.hBlk d.inv.hBlkLen d.inv.hLoadSample
  have hcE : EvE Gen.prog s (loopCondOf loop4Body) (boolVal true) := by
    dsimp [loopCondOf, loop4Body]
    refine EvE.bin (EvE.cast (EvE.var d.inv.hl21) (cast_u8_i32 kk d.inv.hkk256))
      (EvE.cast d.inv.hloadNscan (cast_u8_i32 d.inv.nscan d.inv.hnscan256)) ?_
    rw [bin_i32_lt, toInt_i32_small (lt_trans d.inv.hkk256 (by norm_num)),
      toInt_i32_small (lt_trans d.inv.hnscan256 (by norm_num))]
    have hlt : ((kk : Int) < (d.inv.nscan : Int)) ↔ kk < d.inv.nscan := by omega
    simp [hlt, decide_eq_true hklt]
  have hBody : ExS Gen.prog s loop4Body .normal
      (loop4ThenFinal s kk d.inv.comp d.inv.h d.inv.v
        d.inv.px d.inv.py d.inv.s52 d.inv.s53 d.inv.s54 d.inv.v55) :=
    loop_body_exact_normal hcE hThen loop4Body_shape
  let s1 := loop4ThenFinal s kk d.inv.comp d.inv.h d.inv.v
    d.inv.px d.inv.py d.inv.s52 d.inv.s53 d.inv.s54 d.inv.v55
  have hk1 : kk + 1 < 256 := by
    have hn := d.inv.hnscan256
    omega
  have hInc : ExS Gen.prog s1 loop4Step .normal
      { s1 with locals := s1.locals.upd 21 (.int ⟨8, false⟩ (kk + 1)) } := by
    have hl21s1 : s1.locals 21 = some (.int ⟨8, false⟩ kk) := by
      dsimp [s1, loop4ThenFinal]
      by_cases h0 : kk = 0
      · simp [h0, d.inv.hl21]
      · by_cases h1 : kk = 1
        · simp [h0, h1, d.inv.hl21]
        · simp [h0, h1, d.inv.hl21]
    simpa [loop4Step] using u8_inc_exs s1 21 kk d.inv.hkk256 hk1 hl21s1
  exact ⟨s1, _, hBody, hInc, d.hnext s1 hBody⟩

/-- Exact loop-4 induction from bundle data.  `hcond` is a header/well-formedness
    condition on local 3312 and is supplied at the theorem boundary. -/
theorem loop4_exact_from_bundle (nscan : Nat)
    (hData : ∀ (s : State) (kk : Nat), Nonempty (SampleInv s kk) →
      ∃ d : SampleBundle s kk, d.inv.nscan = nscan)
    (s : State) (kk : Nat)
    (hinv : ∃ h : SampleInv s kk, h.nscan = nscan) (hle : kk ≤ nscan)
    (hcond : ∀ (s' : State) (cc : Nat), cc ≤ nscan →
      (∃ h : SampleInv s' cc, h.nscan = nscan) →
      s'.locals 21 = some (.int ⟨8, false⟩ cc) →
      EvE Gen.prog s' (loopCondOf loop4Body) (boolVal (decide (cc < nscan)))) :
    ∃ sFinal : State, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop4 .normal sFinal ∧
      ∃ h : SampleInv sFinal nscan, h.nscan = nscan := by
  let Inv : Nat → State → Prop := fun cc s' => ∃ h : SampleInv s' cc, h.nscan = nscan
  have hLoc : ∀ (cc : Nat) (s' : State), Inv cc s' →
      s'.locals 21 = some (.int ⟨8, false⟩ cc) := by
    intro cc s' h
    rcases h with ⟨h', _⟩
    exact h'.hl21
  have hstep : ∀ (s' : State) (cc : Nat), cc < nscan → Inv cc s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' loop4Body .normal s1 ∧
        ExS Gen.prog s1 loop4Step .normal s2 ∧ Inv (cc + 1) s2 := by
    intro s' cc hclt hInv
    rcases hInv with ⟨hInv', hInvNscan⟩
    obtain ⟨d, hdNscan⟩ := hData s' cc (Nonempty.intro hInv')
    have hclt' : cc < d.inv.nscan := by
      rw [hdNscan]
      exact hclt
    obtain ⟨s1, s2, hB, hI, hN⟩ := sample_step_from_bundle s' cc d hclt'
    rcases hN with ⟨hNinv, hNeq⟩
    exact ⟨s1, s2, hB, hI, ⟨hNinv, hNeq.trans hdNscan⟩⟩
  rcases loop4_exact Inv hLoc s kk nscan hinv hle hcond hstep with ⟨sFin, hEx, hFin⟩
  exact ⟨sFin, hEx, hFin⟩

/-- All data at iteration `xx` of loop 5 (column pixel loop).  The loop-4
    sampling run needed by the concrete colour body is supplied through a
    `SampleInv` at the exact pre-loop-4 state; no `ExS` step hypothesis is
    stored here. -/
structure PixelData (s : State) (xx : Nat) : Type where
  mcuW : Nat
  bx : Nat
  px : Nat
  width : Nat
  py : Nat
  stride : Nat
  channels : Nat
  outPtr : Nat
  outBlk : List UInt8
  nscan : Nat
  yy : Nat
  s0 : Nat
  s1 : Nat
  s2 : Nat
  hl40 : s.locals 40 = some (.int ⟨64, false⟩ yy)
  hs08 : s0 < 256
  hs18 : s1 < 256
  hs28 : s2 < 256
  hl41 : s.locals 41 = some (.int ⟨64, false⟩ xx)
  hl15 : s.locals 15 = some (.int ⟨64, false⟩ mcuW)
  hl19 : s.locals 19 = some (.int ⟨64, false⟩ bx)
  hl9 : s.locals 9 = some (.int ⟨32, false⟩ width)
  hpx : px = bx * mcuW + xx
  hxxlt : xx < mcuW
  hpxwidth : px < width
  hmulbx : bx * mcuW < 18446744073709551616
  hwidth32 : width < 4294967296
  hch8 : channels < 256
  hchNe : channels ≠ 1
  hmulpy : py * stride < 18446744073709551616
  hmulpx : px * 3 < 18446744073709551616
  haddbase : py * stride + px * 3 < 18446744073709551616
  hadd2 : py * stride + px * 3 + 2 < 18446744073709551616
  houtlen : py * stride + px * 3 + 2 < outBlk.length
  hSampleInv : Nonempty (SampleInv (loop5PreLoop4 s px) 0)
  hSampleNscan : ∀ h : SampleInv (loop5PreLoop4 s px) 0, h.nscan = nscan
  hPostLoop4 : ∀ (s4 : State), Nonempty (SampleInv s4 nscan) →
    s4.locals 43 = some (.int ⟨64, false⟩ px) ∧
    s4.locals 42 = some (.int ⟨64, false⟩ py) ∧
    s4.locals 12 = some (.int ⟨64, false⟩ stride) ∧
    s4.locals 3 = some (.ptr outPtr 0) ∧
    s4.locals 11 = some (.int ⟨8, false⟩ channels) ∧
    s4.locals 41 = some (.int ⟨64, false⟩ xx) ∧
    s4.locals 44 = some (.int ⟨8, false⟩ s0) ∧
    s4.locals 45 = some (.int ⟨8, false⟩ s1) ∧
    s4.locals 46 = some (.int ⟨8, false⟩ s2) ∧
    s4.mem outPtr = some outBlk ∧ s4.ro = false

/-- Per-iteration loop-5 bundle with its `next` transition. -/
structure PixelBundle (s : State) (xx : Nat) : Type where
  inv : PixelData s xx
  hnext : ∀ s1 s2 : State, ExS Gen.prog s loop5Body .normal s1 →
    ExS Gen.prog s1 loop5Step .normal s2 → Nonempty (PixelData s2 (xx + 1))

/-- One exact loop-5 iteration from bundle data: the loop-4 run is produced
    from `SampleInv` data and the rest by the concrete colour body. -/
theorem pixel_step_from_bundle
    (hSampleData : ∀ (nscan : Nat) (s : State) (cc : Nat),
      Nonempty (SampleInv s cc) → ∃ d : SampleBundle s cc, d.inv.nscan = nscan)
    (hcond4 : ∀ (s' : State) (cc nscan : Nat), cc ≤ nscan →
      (∃ h : SampleInv s' cc, h.nscan = nscan) →
      s'.locals 21 = some (.int ⟨8, false⟩ cc) →
      EvE Gen.prog s' (loopCondOf loop4Body) (boolVal (decide (cc < nscan))))
    (s : State) (xx : Nat) (d : PixelBundle s xx) (hklt : xx < d.inv.mcuW) :
    ∃ s1 s2 : State,
      ExS Gen.prog s loop5Body .normal s1 ∧
      ExS Gen.prog s1 loop5Step .normal s2 ∧
      Nonempty (PixelData s2 (xx + 1)) := by
  rcases d.inv.hSampleInv with ⟨hSample⟩
  let sPre := loop5PreLoop4 s d.inv.px
  obtain ⟨s4, hLoop4, hSampleFinal⟩ :=
    loop4_exact_from_bundle hSample.nscan (hSampleData hSample.nscan) sPre 0
      ⟨hSample, rfl⟩ (by omega)
      (fun s' cc hcclt hInv hl => hcond4 s' cc hSample.nscan hcclt hInv hl)
  rcases hSampleFinal with ⟨sf, hsfNscan⟩
  have hcast : SampleInv s4 d.inv.nscan := by
    rw [← d.inv.hSampleNscan hSample]
    exact sf
  rcases d.inv.hPostLoop4 s4 (Nonempty.intro hcast) with
    ⟨h43, h42, h12, h3, h11, h41s4, h44, h45, h46, hm4, hro4⟩
  let s1 : State := loop5ColorFinal s4 d.inv.outPtr (d.inv.py * d.inv.stride + d.inv.px * 3)
    d.inv.outBlk (d.inv.s0 : Int) ((d.inv.s1 : Int) - 128) ((d.inv.s2 : Int) - 128)
    ((d.inv.s0 : Int) + jpegAshr (91881 * ((d.inv.s2 : Int) - 128)) 16)
    ((d.inv.s0 : Int) - jpegAshr (22554 * ((d.inv.s1 : Int) - 128) +
      46802 * ((d.inv.s2 : Int) - 128)) 16)
    ((d.inv.s0 : Int) + jpegAshr (116130 * ((d.inv.s1 : Int) - 128)) 16)
  obtain ⟨sNext, hBody, hInc, hlNext⟩ :=
    loop5_step_exact_color s s4 xx d.inv.mcuW d.inv.bx d.inv.px d.inv.width d.inv.py d.inv.stride
      d.inv.channels d.inv.outPtr d.inv.s0 d.inv.s1 d.inv.s2 d.inv.outBlk d.inv.hl41 d.inv.hl15 d.inv.hl19 d.inv.hl9 d.inv.hpx d.inv.hxxlt d.inv.hpxwidth
      d.inv.hmulbx d.inv.hwidth32 d.inv.hch8 d.inv.hchNe d.inv.hmulpy d.inv.hmulpx d.inv.haddbase d.inv.hadd2
      d.inv.houtlen h44 h45 h46 d.inv.hs08 d.inv.hs18 d.inv.hs28 h43 h42 h12 h3 h11 hm4 hro4 h41s4 hLoop4
  exact ⟨s1, sNext, by simpa [s1] using hBody, hInc, d.hnext s1 sNext (by simpa [s1] using hBody) hInc⟩

/-- Exact loop-5 induction from bundle data. -/
theorem loop5_exact_from_bundle (mcuW : Nat)
    (hSampleData : ∀ (nscan : Nat) (s : State) (cc : Nat),
      Nonempty (SampleInv s cc) → ∃ d : SampleBundle s cc, d.inv.nscan = nscan)
    (hcond4 : ∀ (s' : State) (cc nscan : Nat), cc ≤ nscan →
      (∃ h : SampleInv s' cc, h.nscan = nscan) →
      s'.locals 21 = some (.int ⟨8, false⟩ cc) →
      EvE Gen.prog s' (loopCondOf loop4Body) (boolVal (decide (cc < nscan))))
    (hData : ∀ (s : State) (xx : Nat), Nonempty (PixelData s xx) →
      ∃ d : PixelBundle s xx, d.inv.mcuW = mcuW)
    (s : State) (xx : Nat)
    (hinv : Nonempty (PixelData s xx)) (hle : xx ≤ mcuW)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ mcuW →
      (∃ d : PixelData s' kk, d.mcuW = mcuW) →
      s'.locals 41 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop5Body) (boolVal (decide (kk < mcuW)))) :
    ∃ sFinal : State, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop5 .normal sFinal ∧
      Nonempty (PixelData sFinal mcuW) := by
  let Inv : Nat → State → Prop := fun kk s' => Nonempty (PixelData s' kk)
  have hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 41 = some (.int ⟨64, false⟩ kk) := by
    intro kk s' h
    rcases h with ⟨h'⟩
    exact h'.hl41
  have hstep : ∀ (s' : State) (kk : Nat), kk < mcuW → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' loop5Body .normal s1 ∧
        ExS Gen.prog s1 loop5Step .normal s2 ∧ Inv (kk + 1) s2 := by
    intro s' kk hklt hInv
    rcases hInv with ⟨hInv'⟩
    obtain ⟨d, hdmcuW⟩ := hData s' kk (Nonempty.intro hInv')
    have hklt' : kk < d.inv.mcuW := by
      rw [hdmcuW]
      exact hklt
    exact pixel_step_from_bundle hSampleData hcond4 s' kk d hklt'
  have hcond' : ∀ (s' : State) (kk : Nat), kk ≤ mcuW →
      Nonempty (PixelData s' kk) →
      s'.locals 41 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop5Body) (boolVal (decide (kk < mcuW))) := by
    intro s' kk hk hInv hl
    rcases hInv with ⟨hPD⟩
    obtain ⟨d, hdW⟩ := hData s' kk (Nonempty.intro hPD)
    exact hcond s' kk hk ⟨d.inv, hdW⟩ hl
  exact loop5_exact Inv hLoc s xx mcuW hinv hle hcond' hstep

/-- States after the two `set` statements of a loop-6 body. -/
def rowSet42 (s : State) (py : Nat) : State :=
  { s with locals := s.locals.upd 42 (.int ⟨64, false⟩ py) }
def rowSet41 (s : State) (py : Nat) : State :=
  { rowSet42 s py with locals := (rowSet42 s py).locals.upd 41 (.int ⟨64, false⟩ 0) }

/-- All data at row `yy` of loop 6. -/
structure RowData (s : State) (yy : Nat) : Type where
  kk : Nat
  mcuH : Nat
  height : Nat
  mcuW : Nat
  py : Nat
  hl40 : s.locals 40 = some (.int ⟨64, false⟩ yy)
  hl20 : s.locals 20 = some (.int ⟨64, false⟩ kk)
  hl16 : s.locals 16 = some (.int ⟨64, false⟩ mcuH)
  hl10 : s.locals 10 = some (.int ⟨64, false⟩ height)
  hpy : py = kk * mcuH + yy
  hEvPy : EvE Gen.prog s loop6PyExpr (.int ⟨64, false⟩ py)
  hkkmul : kk * mcuH < 18446744073709551616
  hpy64 : py < 18446744073709551616
  hyy1_64 : yy + 1 < 18446744073709551616
  hpyLtHeight : py < height
  hCmpFalse : EvE Gen.prog (rowSet42 s py)
    (.bin .ge (some ⟨64, false⟩) (.var 42) (.cast ⟨64, false⟩ (.var 10)))
    (boolVal false)
  hPixelInv : Nonempty (PixelData (rowSet41 s py) 0)
  hPixelFinal40 : ∀ (sF : State), Nonempty (PixelData sF mcuW) →
    sF.locals 40 = some (.int ⟨64, false⟩ yy)

/-- Per-iteration row bundle with its `next` transition. -/
structure RowBundle (s : State) (yy : Nat) : Type where
  inv : RowData s yy
  hnext : ∀ s1 s2 : State, ExS Gen.prog s loop6Body .normal s1 →
    ExS Gen.prog s1 loop6Step .normal s2 → ∃ h : RowData s2 (yy + 1),
      h.mcuW = inv.mcuW ∧ h.mcuH = inv.mcuH

/-- One exact loop-6 iteration from bundle data. -/
theorem row_step_from_bundle
    (mcuW : Nat)
    (hSampleData : ∀ (nscan : Nat) (s : State) (cc : Nat),
      Nonempty (SampleInv s cc) → ∃ d : SampleBundle s cc, d.inv.nscan = nscan)
    (hcond4 : ∀ (s' : State) (cc nscan : Nat), cc ≤ nscan →
      (∃ h : SampleInv s' cc, h.nscan = nscan) →
      s'.locals 21 = some (.int ⟨8, false⟩ cc) →
      EvE Gen.prog s' (loopCondOf loop4Body) (boolVal (decide (cc < nscan))))
    (hPixelData : ∀ (s : State) (xx : Nat), Nonempty (PixelData s xx) →
      ∃ d : PixelBundle s xx, d.inv.mcuW = mcuW)
    (hcond5 : ∀ (s' : State) (kk : Nat), kk ≤ mcuW →
      (∃ d : PixelData s' kk, d.mcuW = mcuW) →
      s'.locals 41 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop5Body) (boolVal (decide (kk < mcuW))))
    (s : State) (yy : Nat) (d : RowBundle s yy)
    (hklt : yy < d.inv.mcuH) (hmcuW : d.inv.mcuW = mcuW) :
    ∃ s1 s2 : State,
      ExS Gen.prog s loop6Body .normal s1 ∧
      ExS Gen.prog s1 loop6Step .normal s2 ∧
      ∃ h : RowData s2 (yy + 1), h.mcuW = d.inv.mcuW ∧ h.mcuH = d.inv.mcuH := by
  let i := d.inv
  let s1 : State := rowSet42 s i.py
  let s2 : State := rowSet41 s i.py
  have hSet42 : ExS Gen.prog s (.set 42 loop6PyExpr) .normal s1 := by
    simpa [s1, rowSet42] using (ExS.set (i := 42) (p := Gen.prog) i.hEvPy)
  have hSkip : ExS Gen.prog s1
      (.ite (.bin .ge (some ⟨64, false⟩) (.var 42) (.cast ⟨64, false⟩ (.var 10)))
        .brk .skip) .normal s1 := by
    have hc : EvE Gen.prog s1
        (.bin .ge (some ⟨64, false⟩) (.var 42) (.cast ⟨64, false⟩ (.var 10)))
        (boolVal false) := by
      simpa [s1] using i.hCmpFalse
    exact ExS.ite hc (truthy_boolVal false) ExS.skip
  have hSet41 : ExS Gen.prog s1
      (.set 41 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s2 := by
    have hc : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 0) =
        .ok (.int ⟨64, false⟩ 0) := by
      simp [evalCast, IntTy.modulus]
    simpa [s2, s1, rowSet41, rowSet42] using (ExS.set (i := 41) (p := Gen.prog) (EvE.cast (EvE.const _) hc))
  obtain ⟨s3, hLoop5, hPixelFinal⟩ :=
    loop5_exact_from_bundle mcuW hSampleData hcond4 hPixelData s2 0
      (by simpa [s2, s1, rowSet41, rowSet42] using i.hPixelInv) (by omega)
      (fun s' kk hkkle hInv hl => hcond5 s' kk hkkle hInv hl)
  rcases hPixelFinal with ⟨pf⟩
  have hl40Final : s3.locals 40 = some (.int ⟨64, false⟩ yy) :=
    d.inv.hPixelFinal40 s3 (Nonempty.intro (by rw [hmcuW]; exact pf))
  have hsmall : yy + 1 < 18446744073709551616 := i.hyy1_64
  let sNext : State := { s3 with locals := s3.locals.upd 40 (.int ⟨64, false⟩ (yy + 1)) }
  have hInc : ExS Gen.prog s3 loop6Step .normal sNext :=
    loop6_inc_exs s3 yy hl40Final hsmall
  have hThen : ExS Gen.prog s loop6Then .normal s3 := by
    simpa [loop6Then] using
      ExS.seq hSet42 (ExS.seq hSkip (ExS.seq hSet41 hLoop5))
  have hBody : ExS Gen.prog s loop6Body .normal s3 := by
    have hkltI : yy < i.mcuH := by simpa [i] using hklt
    dsimp [loop6Body]
    refine ExS.ite ?_ (truthy_boolVal true) hThen
    exact EvE.bin (EvE.var i.hl40) (EvE.var i.hl16)
      (by rw [bin_u64_lt]; simp [decide_eq_true hkltI])
  exact ⟨s3, sNext, hBody, hInc, d.hnext s3 sNext hBody hInc⟩

/-- Exact loop-6 induction from bundle data. -/
theorem loop6_exact_from_bundle (mcuW' mcuH : Nat)
    (hSampleData : ∀ (nscan : Nat) (s : State) (cc : Nat),
      Nonempty (SampleInv s cc) → ∃ d : SampleBundle s cc, d.inv.nscan = nscan)
    (hcond4 : ∀ (s' : State) (cc nscan : Nat), cc ≤ nscan →
      (∃ h : SampleInv s' cc, h.nscan = nscan) →
      s'.locals 21 = some (.int ⟨8, false⟩ cc) →
      EvE Gen.prog s' (loopCondOf loop4Body) (boolVal (decide (cc < nscan))))
    (hPixelData : ∀ (s : State) (xx : Nat), Nonempty (PixelData s xx) →
      ∃ d : PixelBundle s xx, d.inv.mcuW = mcuW')
    (hcond5 : ∀ (s' : State) (kk : Nat), kk ≤ mcuW' →
      (∃ d : PixelData s' kk, d.mcuW = mcuW') →
      s'.locals 41 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop5Body) (boolVal (decide (kk < mcuW'))))
    (hData : ∀ (s : State) (yy : Nat), Nonempty (RowData s yy) →
      ∃ d : RowBundle s yy, d.inv.mcuW = mcuW' ∧ d.inv.mcuH = mcuH)
    (s : State) (yy : Nat)
    (hinv : ∃ h : RowData s yy, h.mcuW = mcuW' ∧ h.mcuH = mcuH) (hle : yy ≤ mcuH)
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ mcuH →
      (∃ r : RowData s' kk, r.mcuW = mcuW' ∧ r.mcuH = mcuH) →
      s'.locals 40 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop6Body) (boolVal (decide (kk < mcuH)))) :
    ∃ sFinal : State, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop6 .normal sFinal ∧
      ∃ h : RowData sFinal mcuH, h.mcuW = mcuW' := by
  let Inv : Nat → State → Prop := fun kk s' =>
    ∃ h : RowData s' kk, h.mcuW = mcuW' ∧ h.mcuH = mcuH
  have hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 40 = some (.int ⟨64, false⟩ kk) := by
    intro kk s' h
    rcases h with ⟨h', _⟩
    exact h'.hl40
  have hstep : ∀ (s' : State) (kk : Nat), kk < mcuH → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' loop6Body .normal s1 ∧
        ExS Gen.prog s1 loop6Step .normal s2 ∧ Inv (kk + 1) s2 := by
    intro s' kk hklt hInv
    rcases hInv with ⟨hInv', hW, hH⟩
    obtain ⟨d, hdW, hdH⟩ := hData s' kk (Nonempty.intro hInv')
    obtain ⟨s1, s2, hB, hI, hN⟩ :=
      row_step_from_bundle mcuW' hSampleData hcond4 hPixelData hcond5 s' kk d
        (by simpa [hdH] using hklt) hdW
    rcases hN with ⟨hN', hNW, hNH⟩
    exact ⟨s1, s2, hB, hI, ⟨hN', hNW.trans hdW, hNH.trans hdH⟩⟩
  rcases loop6_exact Inv hLoc s yy mcuH hinv hle hcond hstep with ⟨sFin, hEx, hFin⟩
  rcases hFin with ⟨hFin', hFinW, _⟩
  exact ⟨sFin, hEx, hFin', hFinW⟩

/-- The exact state conditions at MCU column `bxCol` (loop 7). -/
structure ColData (s : State) (bxCol : Nat) : Type where
  mcuX : Nat
  mcuW : Nat
  mcuH : Nat
  nscan : Nat
  hl17 : s.locals 17 = some (.int ⟨64, false⟩ mcuX)
  hl19 : s.locals 19 = some (.int ⟨64, false⟩ bxCol)
  row : Nat
  postLocals : Locals
  postMem : Mem
  postRo : Bool
  hPost : s.locals = postLocals.upd 20 (.int ⟨64, false⟩ row) ∧
    s.mem = postMem ∧ s.ro = postRo
  sSet21 : State
  hMcuInv : Nonempty (McuInv sSet21 0 nscan)
  hSet21Eq : ({ s with locals := s.locals.upd 21 (.int ⟨8, false⟩ 0) }) = sSet21
  sSet40 : State
  hSet40Eq : ∀ sB : State, Nonempty (McuInv sB nscan nscan) →
    ({ sB with locals := sB.locals.upd 40 (.int ⟨64, false⟩ 0) }) = sSet40
  hRowInv : ∃ h : RowData sSet40 0, h.mcuW = mcuW ∧ h.mcuH = mcuH
  hRowInvWH : ∀ h : RowData sSet40 0, h.mcuW = mcuW ∧ h.mcuH = mcuH
  hRowFinal19 : ∀ sF : State, (∃ h : RowData sF mcuH, h.mcuW = mcuW) →
    sF.locals 19 = some (.int ⟨64, false⟩ bxCol)
  hmcuX64 : mcuX < 18446744073709551616
  hbx64 : bxCol + 1 < 18446744073709551616
  hcast21 : evalCast ⟨8, false⟩ (.int ⟨32, false⟩ 0) = .ok (.int ⟨8, false⟩ 0)
  hcast40 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 0) = .ok (.int ⟨64, false⟩ 0)
  scanN : Nat
  nextLocals : Locals
  nextMem : Mem
  nextRo : Bool

/-- Per-iteration bundle for loop 7. -/
structure ColBundle (s : State) (bxCol : Nat) : Type where
  inv : ColData s bxCol
  hSet40EqB : ∀ sB : State, Nonempty (McuInv sB inv.nscan inv.nscan) →
    ({ sB with locals := sB.locals.upd 40 (.int ⟨64, false⟩ 0) }) = inv.sSet40
  hnext : ∀ s1 s2 : State, ExS Gen.prog s loop7Then .normal s1 →
    ExS Gen.prog s1 loop7Step .normal s2 → ∃ h : ColData s2 (bxCol + 1),
    h.mcuX = inv.mcuX ∧ h.nscan = inv.nscan ∧ h.mcuW = inv.mcuW ∧ h.mcuH = inv.mcuH ∧
    h.row = inv.row ∧
    h.postLocals = inv.nextLocals ∧ h.postMem = inv.nextMem ∧ h.postRo = inv.nextRo ∧
    h.nextLocals = inv.nextLocals ∧ h.nextMem = inv.nextMem ∧ h.nextRo = inv.nextRo

/-- One exact loop-7 (MCU column) iteration, assembled from exact loop 3 and
    loop 6 runs produced by their bundles. -/
theorem col_step_from_bundle (nscan3 mcuW3 mcuH3 : Nat)
    (hBlockData : ∀ (s : State) (c bi bound : Nat),
      Nonempty (BlockInv s c bi bound) →
      ∃ d : BlockBundle s c bi bound, True)
    (hMcuData : ∀ (s : State) (c nscan : Nat),
      Nonempty (McuInv s c nscan) → ∃ d : McuBundle s c nscan, True)
    (hcond3 : ∀ (s' : State) (kk : Nat), kk ≤ nscan3 →
      Nonempty (McuInv s' kk nscan3) →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s'
        (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))))
        (boolVal (decide (kk < nscan3))))
    (hSampleData : ∀ (nscan : Nat) (s : State) (cc : Nat),
      Nonempty (SampleInv s cc) → ∃ d : SampleBundle s cc, d.inv.nscan = nscan)
    (hcond4 : ∀ (s' : State) (cc nscan : Nat), cc ≤ nscan →
      (∃ h : SampleInv s' cc, h.nscan = nscan) →
      s'.locals 21 = some (.int ⟨8, false⟩ cc) →
      EvE Gen.prog s' (loopCondOf loop4Body) (boolVal (decide (cc < nscan))))
    (hPixelData : ∀ (s : State) (xx : Nat), Nonempty (PixelData s xx) →
      ∃ d : PixelBundle s xx, d.inv.mcuW = mcuW3)
    (hcond5 : ∀ (s' : State) (kk : Nat), kk ≤ mcuW3 →
      (∃ d : PixelData s' kk, d.mcuW = mcuW3) →
      s'.locals 41 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop5Body) (boolVal (decide (kk < mcuW3))))
    (hRowData : ∀ (s : State) (yy : Nat), Nonempty (RowData s yy) →
      ∃ d : RowBundle s yy, d.inv.mcuW = mcuW3 ∧ d.inv.mcuH = mcuH3)
    (hcond6 : ∀ (s' : State) (kk : Nat), kk ≤ mcuH3 →
      (∃ r : RowData s' kk, r.mcuW = mcuW3 ∧ r.mcuH = mcuH3) →
      s'.locals 40 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop6Body) (boolVal (decide (kk < mcuH3))))
    (s : State) (bxCol : Nat) (d : ColBundle s bxCol)
    (hnscan : d.inv.nscan = nscan3) (hmcuW : d.inv.mcuW = mcuW3)
    (hmcuH : d.inv.mcuH = mcuH3) (hklt : bxCol < d.inv.mcuX) :
    ∃ s1 s2 : State,
      ExS Gen.prog s loop7Body .normal s1 ∧
      ExS Gen.prog s loop7Then .normal s1 ∧
      ExS Gen.prog s1 loop7Step .normal s2 ∧
      ∃ h : ColData s2 (bxCol + 1),
        h.mcuX = d.inv.mcuX ∧ h.nscan = d.inv.nscan ∧ h.mcuW = d.inv.mcuW ∧
        h.mcuH = d.inv.mcuH ∧ h.row = d.inv.row ∧
        h.postLocals = d.inv.nextLocals ∧ h.postMem = d.inv.nextMem ∧
        h.postRo = d.inv.nextRo ∧ h.nextLocals = d.inv.nextLocals ∧
        h.nextMem = d.inv.nextMem ∧ h.nextRo = d.inv.nextRo := by
  subst nscan3
  subst mcuW3
  subst mcuH3
  let i := d.inv
  let sA : State := i.sSet21
  have hSet21 : ExS Gen.prog s
      (.set 21 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal sA := by
    dsimp [sA]
    rw [← i.hSet21Eq]
    exact ExS.set (i := 21) (p := Gen.prog) (EvE.cast (EvE.const _) i.hcast21)
  rcases i.hMcuInv with ⟨mcuInv⟩
  -- the loop-3 run starts at `sA`; its bundle must carry `i.nscan`.
  have hMcuInv' : McuInv sA 0 i.nscan := mcuInv
  obtain ⟨sB, hLoop3, hMcuFinal⟩ :=
    mcu_loop_exact_from_bundles hBlockData hMcuData sA 0 i.nscan
      (Nonempty.intro hMcuInv') (by omega) hcond3
  have hSet40Eq : ({ sB with locals := sB.locals.upd 40 (.int ⟨64, false⟩ 0) }) = i.sSet40 :=
    d.hSet40EqB sB hMcuFinal
  have hSet40 : ExS Gen.prog sB
      (.set 40 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal i.sSet40 := by
    rw [← hSet40Eq]
    exact ExS.set (i := 40) (p := Gen.prog) (EvE.cast (EvE.const _) i.hcast40)
  rcases i.hRowInv with ⟨rowInv, _, _⟩
  have hRowWH := i.hRowInvWH rowInv
  obtain ⟨sD, hLoop6, hRowFinal⟩ :=
    loop6_exact_from_bundle i.mcuW i.mcuH hSampleData hcond4 hPixelData hcond5
      hRowData i.sSet40 0
      ⟨rowInv, hRowWH.1, hRowWH.2⟩ (by omega) hcond6
  rcases hRowFinal with ⟨rowFin, rowFinW⟩
  have hl19Fin : sD.locals 19 = some (.int ⟨64, false⟩ bxCol) :=
    i.hRowFinal19 sD ⟨rowFin, rowFinW⟩
  have hInc : ExS Gen.prog sD loop7Step .normal
      { sD with locals := sD.locals.upd 19 (.int ⟨64, false⟩ (bxCol + 1)) } :=
    loop7_inc_exs sD bxCol hl19Fin i.hbx64
  have hThen : ExS Gen.prog s loop7Then .normal sD :=
    loop7_step_exs s sA sB i.sSet40 sD hSet21 hLoop3 hSet40 hLoop6
  have hcE : EvE Gen.prog s (loopCondOf loop7Body) (boolVal true) := by
    dsimp [loopCondOf, loop7Body]
    refine EvE.bin (EvE.var i.hl19) (EvE.var i.hl17) ?_
    rw [bin_u64_lt, decide_eq_true hklt]
  have hBody : ExS Gen.prog s loop7Body .normal sD :=
    loop_body_exact_normal hcE hThen loop7Body_shape
  let sNext := { sD with locals := sD.locals.upd 19 (.int ⟨64, false⟩ (bxCol + 1)) }
  obtain ⟨hNext, hNextX, hNextN, hNextW, hNextH, hNextRow, hNextLoc, hNextMem, hNextRo,
    hNextNL, hNextNM, hNextNR⟩ := d.hnext sD sNext hThen hInc
  exact ⟨sD, sNext, hBody, hThen, hInc, hNext, hNextX, hNextN, hNextW, hNextH,
    hNextRow, hNextLoc, hNextMem, hNextRo, hNextNL, hNextNM, hNextNR⟩

/-- Exact loop-7 (MCU column) induction from bundle data, yielding the exact
    state required by Top6's per-row witness. -/
theorem loop7_exact_from_bundles
    (nscan mcuW mcuH : Nat)
    (finalLocals : Locals) (finalMem : Mem) (ro : Bool) (row : Nat)
    (s : State) (bxCol mcuX : Nat)
    (hBlockData : ∀ (s : State) (c bi bound : Nat),
      Nonempty (BlockInv s c bi bound) →
      ∃ d : BlockBundle s c bi bound, True)
    (hMcuData : ∀ (s : State) (c nscan' : Nat),
      Nonempty (McuInv s c nscan') → ∃ d : McuBundle s c nscan', True)
    (hcond3 : ∀ (s' : State) (kk : Nat), kk ≤ nscan →
      Nonempty (McuInv s' kk nscan) →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s'
        (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))))
        (boolVal (decide (kk < nscan))))
    (hSampleData : ∀ (nscan' : Nat) (s : State) (cc : Nat),
      Nonempty (SampleInv s cc) → ∃ d : SampleBundle s cc, d.inv.nscan = nscan')
    (hcond4 : ∀ (s' : State) (cc nscan' : Nat), cc ≤ nscan' →
      (∃ h : SampleInv s' cc, h.nscan = nscan') →
      s'.locals 21 = some (.int ⟨8, false⟩ cc) →
      EvE Gen.prog s' (loopCondOf loop4Body) (boolVal (decide (cc < nscan'))))
    (hPixelData : ∀ (s : State) (xx : Nat), Nonempty (PixelData s xx) →
      ∃ d : PixelBundle s xx, d.inv.mcuW = mcuW)
    (hcond5 : ∀ (s' : State) (kk : Nat), kk ≤ mcuW →
      (∃ d : PixelData s' kk, d.mcuW = mcuW) →
      s'.locals 41 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop5Body) (boolVal (decide (kk < mcuW))))
    (hRowData : ∀ (s : State) (yy : Nat), Nonempty (RowData s yy) →
      ∃ d : RowBundle s yy, d.inv.mcuW = mcuW ∧ d.inv.mcuH = mcuH)
    (hcond6 : ∀ (s' : State) (kk : Nat), kk ≤ mcuH →
      (∃ r : RowData s' kk, r.mcuW = mcuW ∧ r.mcuH = mcuH) →
      s'.locals 40 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop6Body) (boolVal (decide (kk < mcuH))))
    (hColData : ∀ (s : State) (bxCol : Nat), Nonempty (ColData s bxCol) →
      ∃ d : ColBundle s bxCol,
      d.inv.mcuX = mcuX ∧ d.inv.nscan = nscan ∧ d.inv.mcuW = mcuW ∧
      d.inv.mcuH = mcuH ∧ d.inv.row = row ∧
      d.inv.postLocals = finalLocals ∧ d.inv.postMem = finalMem ∧
      d.inv.postRo = ro ∧ d.inv.nextLocals = finalLocals ∧
      d.inv.nextMem = finalMem ∧ d.inv.nextRo = ro)
    (hinv : ∃ h : ColData s bxCol,
      h.mcuX = mcuX ∧ h.nscan = nscan ∧ h.mcuW = mcuW ∧ h.mcuH = mcuH ∧
      h.row = row ∧ h.postLocals = finalLocals ∧ h.postMem = finalMem ∧
      h.postRo = ro ∧ h.nextLocals = finalLocals ∧
      h.nextMem = finalMem ∧ h.nextRo = ro)
    (hle : bxCol ≤ mcuX)
    (hcond7 : ∀ (s' : State) (kk : Nat), kk ≤ mcuX →
      (∃ c : ColData s' kk, c.mcuX = mcuX) →
      s'.locals 19 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop7Body) (boolVal (decide (kk < mcuX)))) :
    ∃ sFinal : State, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop7 .normal sFinal ∧
      sFinal.locals = finalLocals.upd 20 (.int ⟨64, false⟩ row) ∧
      sFinal.mem = finalMem ∧ sFinal.ro = ro := by
  let Inv : Nat → State → Prop := fun kk s' =>
    ∃ h : ColData s' kk,
      h.mcuX = mcuX ∧ h.nscan = nscan ∧ h.mcuW = mcuW ∧ h.mcuH = mcuH ∧
      h.row = row ∧ h.postLocals = finalLocals ∧ h.postMem = finalMem ∧
      h.postRo = ro ∧ h.nextLocals = finalLocals ∧
      h.nextMem = finalMem ∧ h.nextRo = ro
  have hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 19 = some (.int ⟨64, false⟩ kk) := by
    intro kk s' h
    rcases h with ⟨h', _⟩
    exact h'.hl19
  have hstep : ∀ (s' : State) (kk : Nat), kk < mcuX → Inv kk s' →
      ∃ s1 : State, ∃ s2 : State,
        ExS Gen.prog s' loop7Then .normal s1 ∧
        ExS Gen.prog s1 loop7Step .normal s2 ∧ Inv (kk + 1) s2 := by
    intro s' kk hklt hInv
    rcases hInv with ⟨hInv', _⟩
    obtain ⟨d, hdX, hdN, hdW, hdH, hdRow, hdLoc, hdMem, hdRo,
      hdNextLoc, hdNextMem, hdNextRo⟩ := hColData s' kk (Nonempty.intro hInv')
    obtain ⟨s1, s2, hBody, hThen, hInc, hN, hNX, hNN, hNW, hNH, hNRow,
      hNLoc, hNMem, hNRo, hNNL, hNNM, hNNRo⟩ :=
      col_step_from_bundle nscan mcuW mcuH hBlockData hMcuData hcond3
        hSampleData hcond4 hPixelData hcond5 hRowData hcond6
        s' kk d hdN hdW hdH (by rw [hdX]; exact hklt)
    refine ⟨s1, s2, hThen, hInc, ?_⟩
    refine ⟨hN, hNX.trans hdX, hNN.trans hdN, hNW.trans hdW, hNH.trans hdH,
      hNRow.trans hdRow, hNLoc.trans hdNextLoc, hNMem.trans hdNextMem, hNRo.trans hdNextRo,
      hNNL.trans hdNextLoc, hNNM.trans hdNextMem, hNNRo.trans hdNextRo⟩
  have hcond7' : ∀ (s' : State) (kk : Nat), kk ≤ mcuX → Inv kk s' →
      s'.locals 19 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop7Body) (boolVal (decide (kk < mcuX))) := by
    intro s' kk hk hInv hl
    rcases hInv with ⟨hC, hCX, _⟩
    exact hcond7 s' kk hk ⟨hC, hCX⟩ hl
  have hinv' : Inv bxCol s := hinv
  rcases loop7_exact Inv hLoc s bxCol mcuX hinv' hle hcond7' hstep with ⟨sFin, hEx, hFin⟩
  rcases hFin with ⟨hF, hFX, hFN, hFW, hFH, hFRow, hFLoc, hFMem, hFRo,
    hFNL, hFNM, hFNR⟩
  refine ⟨sFin, hEx, ?_, ?_, ?_⟩
  · rw [hF.hPost.1, hFLoc, hFRow]
  · rw [hF.hPost.2.1, hFMem]
  · rw [hF.hPost.2.2, hFRo]

namespace Final

/-- Top-level success with no `ExS` step hypothesis about any decode loop.
    All per-iteration information is carried by the concrete bundles above;
    the only boundary hypotheses are input shape, no-wrap bounds, header
    conditions and bundle data. -/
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
    (hmcuY64 : (st.height + st.maxV * 8 - 1) / (st.maxV * 8) < 18446744073709551616)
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
    (hLoc18At : ∀ kk, localsAt kk 18 = some (.int ⟨64, false⟩
        ((st.height + st.maxV * 8 - 1) / (st.maxV * 8))))
    (hmemFinal :
      memAt ((st.height + st.maxV * 8 - 1) / (st.maxV * 8)) op =
        some (jpegDecodeIntoBlock st sz tail outCap))
    -- Concrete per-iteration data bundles and header conditions.
    (nscan mcuW mcuH : Nat)
    (hBlockData : ∀ (s : State) (c bi bound : Nat),
      Nonempty (BlockInv s c bi bound) →
      ∃ d : BlockBundle s c bi bound, True)
    (hMcuData : ∀ (s : State) (c nscan' : Nat),
      Nonempty (McuInv s c nscan') → ∃ d : McuBundle s c nscan', True)
    (hcond3 : ∀ (s' : State) (kk : Nat), kk ≤ nscan →
      Nonempty (McuInv s' kk nscan) →
      s'.locals 21 = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s'
        (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3312))))
        (boolVal (decide (kk < nscan))))
    (hSampleData : ∀ (nscan' : Nat) (s : State) (cc : Nat),
      Nonempty (SampleInv s cc) → ∃ d : SampleBundle s cc, d.inv.nscan = nscan')
    (hcond4 : ∀ (s' : State) (cc nscan' : Nat), cc ≤ nscan' →
      (∃ h : SampleInv s' cc, h.nscan = nscan') →
      s'.locals 21 = some (.int ⟨8, false⟩ cc) →
      EvE Gen.prog s' (loopCondOf loop4Body) (boolVal (decide (cc < nscan'))))
    (hPixelData : ∀ (s : State) (xx : Nat), Nonempty (PixelData s xx) →
      ∃ d : PixelBundle s xx, d.inv.mcuW = mcuW)
    (hcond5 : ∀ (s' : State) (kk : Nat), kk ≤ mcuW →
      (∃ d : PixelData s' kk, d.mcuW = mcuW) →
      s'.locals 41 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop5Body) (boolVal (decide (kk < mcuW))))
    (hRowData : ∀ (s : State) (yy : Nat), Nonempty (RowData s yy) →
      ∃ d : RowBundle s yy, d.inv.mcuW = mcuW ∧ d.inv.mcuH = mcuH)
    (hcond6 : ∀ (s' : State) (kk : Nat), kk ≤ mcuH →
      (∃ r : RowData s' kk, r.mcuW = mcuW ∧ r.mcuH = mcuH) →
      s'.locals 40 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop6Body) (boolVal (decide (kk < mcuH))))
    (hcond7 : ∀ (s' : State) (kk : Nat),
      kk ≤ (st.height + st.maxV * 8 - 1) / (st.maxV * 8) →
      (∃ c : ColData s' kk,
        c.mcuX = (st.height + st.maxV * 8 - 1) / (st.maxV * 8)) →
      s'.locals 19 = some (.int ⟨64, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop7Body)
        (boolVal (decide (kk < (st.height + st.maxV * 8 - 1) / (st.maxV * 8)))))
    (hColInv : ∀ (s' : State) (kk : Nat),
      s'.locals = (localsAt kk).upd 19 (.int ⟨64, false⟩ 0) →
      s'.mem = memAt kk → s'.ro = ro →
      ∃ h : ColData s' kk,
        h.mcuX = (st.height + st.maxV * 8 - 1) / (st.maxV * 8) ∧
        h.nscan = nscan ∧ h.mcuW = mcuW ∧ h.mcuH = mcuH ∧ h.row = kk ∧
        h.postLocals = localsAt (kk + 1) ∧ h.postMem = memAt (kk + 1) ∧ h.postRo = ro ∧
        h.nextLocals = localsAt (kk + 1) ∧ h.nextMem = memAt (kk + 1) ∧
        h.nextRo = ro)
    (hColData : ∀ (s' : State) (bxCol kk : Nat), Nonempty (ColData s' bxCol) →
      ∃ d : ColBundle s' bxCol,
      d.inv.mcuX = (st.height + st.maxV * 8 - 1) / (st.maxV * 8) ∧
      d.inv.nscan = nscan ∧ d.inv.mcuW = mcuW ∧ d.inv.mcuH = mcuH ∧
      d.inv.row = kk ∧ d.inv.postLocals = localsAt (kk + 1) ∧
      d.inv.postMem = memAt (kk + 1) ∧ d.inv.postRo = ro ∧
      d.inv.nextLocals = localsAt (kk + 1) ∧
      d.inv.nextMem = memAt (kk + 1) ∧ d.inv.nextRo = ro) :
    ∃ s', ExS Gen.prog
      (jpegEntryState bd sz ip op bp dp tp brp outCap m ro)
      Gen.ni_jpeg_decode_into.body (.ret (some (.int ⟨32, true⟩ 0))) s' ∧
      s'.mem op = some (jpegDecodeIntoBlock st sz tail outCap) ∧ s'.ro = ro := by
  let mcuY : Nat := (st.height + st.maxV * 8 - 1) / (st.maxV * 8)
  have hLoop7Post : ∀ (s1 : State) (kk : Nat), kk < mcuY →
      s1.locals = (localsAt kk).upd 19 (.int ⟨64, false⟩ 0) →
      s1.mem = memAt kk → s1.ro = ro →
      ∃ s2 : State,
        ExS Gen.prog s1 Gen.ni_jpeg_decode_into_loop7 .normal s2 ∧
        s2.locals = (localsAt (kk + 1)).upd 20 (.int ⟨64, false⟩ kk) ∧
        s2.mem = memAt (kk + 1) ∧ s2.ro = ro := by
    intro s1 kk hklt hl1 hm1 hr1
    obtain ⟨hInv, hIX, hIN, hIW, hIH, hIRow, hILoc, hIMem, hIRo, hINL, hINM,
      hINRo⟩ := hColInv s1 kk hl1 hm1 hr1
    exact loop7_exact_from_bundles nscan mcuW mcuH (localsAt (kk + 1)) (memAt (kk + 1)) ro kk s1 kk mcuY
      hBlockData hMcuData hcond3 hSampleData hcond4 hPixelData hcond5
      hRowData hcond6 (fun s' bx hInv => hColData s' bx kk hInv)
      ⟨hInv, hIX, hIN, hIW, hIH, hIRow, hILoc, hIMem, hIRo, hINL, hINM, hINRo⟩
      (by omega)
      (fun s' kk' hk' hInvC hl' =>
        hcond7 s' kk' (by simpa [mcuY] using hk') (by simpa [mcuY] using hInvC) hl')
  exact NANO.C.Proofs.ni_jpeg_decode_into_exs m ro hro bd sz ip op bp dp tp brp outCap st infoBlk tail
    bd0 esize0 bp0 bb0 bc0 saw0 hbd hip hop hbp hdp htp hbrp hinfo hlenInfo hso hw hh
    hch hres hhr hmh hmv hso64 hso32 hsoLe hw32 hh32 hch8 hres16 hmh8 hmv8 hmhPos
    hmvPos hstride0 hheight64 hcap hrestart hbytes hsoBytes hbr hbrneIp hbrneB hbd32
    hsz64 hcap64 (by simpa [mcuY] using hmcuY64) localsAt memAt hLocAt hLoc0 hMem0
    hLoc18At
    (by simpa [mcuY] using hLoop7Post) (by simpa [mcuY] using hmemFinal)

end Final

end NANO.C.Proofs

#print axioms NANO.C.Proofs.block_step_from_bundle
#print axioms NANO.C.Proofs.Final.ni_jpeg_decode_into_exs
