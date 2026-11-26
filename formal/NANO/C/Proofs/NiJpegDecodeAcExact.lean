/-
  Exact normal-outcome, exact-post-state induction for the 64-iteration AC
  coefficient loop (`Gen.ni_jpeg_decode_into_loop1`).

  The concrete AC step `NiJpegDecodeAcFull.ni_jpeg_decode_ac_step_exs` supplies
  every normal-coefficient iteration; the remaining caller-side facts are
  explicit in `AcStepData`.  No abstract hypothesis about the loop body appears
  in `ni_jpeg_decode_ac_loop_exact`: its step is proved from those facts.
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
import NANO.C.Proofs.NiJpegDecodeAc
import NANO.C.Proofs.NiJpegDecodeAcFull
import NANO.C.Proofs.NiJpegDecodeAcLoop
import NANO.C.Proofs.NiJpegDecodeExactLoops

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Reassociating the AC loop body -/

def acLoopThen : Stmt :=
  match acLoopBody with
  | .ite _ a _ => a
  | _ => .skip

def seqListR : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: t => .seq s (seqListR t)

theorem acLoopBody_shape : acLoopBody = .ite (loopCondOf acLoopBody) acLoopThen .brk := by
  rfl

theorem execStmt_skip_seq_iff {p : Prog} (m : Nat) (s : State) (X : Stmt)
    (o : Outcome) (s' : State) :
    execStmt p (m + 1) s (.seq .skip X) = Res.ok (o, s') ↔
      execStmt p m s X = Res.ok (o, s') := by
  cases m with
  | zero => simp [execStmt]
  | succ j => simp [execStmt]

theorem exs_skip_seq_iff {p : Prog} {s : State} {X : Stmt} {r : Outcome} {s' : State} :
    ExS p s (.seq .skip X) r s' ↔ ExS p s X r s' := by
  constructor
  · intro h
    obtain ⟨K, hK⟩ := h
    refine ⟨K + 1, ?_⟩
    intro n hn
    exact (execStmt_skip_seq_iff n s X r s').1 (hK (n + 1) (by omega))
  · intro h
    obtain ⟨K, hK⟩ := h
    refine ⟨K + 1, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (execStmt_skip_seq_iff m s X r s').2 (hK m (by omega))

theorem exs_seq_congr {p : Prog} {s : State} {a b b' : Stmt} {r : Outcome} {s' : State}
    (h : ExS p s (.seq a b) r s')
    (hiff : ∀ (t : State), ExS p t b r s' ↔ ExS p t b' r s') :
    ExS p s (.seq a b') r s' := by
  obtain ⟨K, hK⟩ := h
  cases ha : execStmt p K s a with
  | ub =>
      have hh := hK (K + 1) (by omega)
      simp [execStmt, ha] at hh
  | timeout =>
      have hh := hK (K + 1) (by omega)
      simp [execStmt, ha] at hh
  | ok ot =>
      rcases ot with ⟨o, t⟩
      cases o with
      | normal =>
          have hbt : execStmt p K t b = Res.ok (r, s') := by
            simpa [execStmt, ha] using hK (K + 1) (by omega)
          obtain ⟨Kt, hKt⟩ :=
            (hiff t).1 ⟨K, fun n hn => execStmt_mono p K t b r s' hbt n hn⟩
          refine ⟨max K Kt + 1, ?_⟩
          intro n hn
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have ha' : execStmt p m s a = Res.ok (Outcome.normal, t) :=
            execStmt_mono p K s a Outcome.normal t ha m (by omega)
          have hb' : execStmt p m t b' = Res.ok (r, s') := hKt m (by omega)
          simpa [execStmt, ha', hb']
      | brk =>
          have hh : Res.ok (Outcome.brk, t) = Res.ok (r, s') := by
            simpa [execStmt, ha] using hK (K + 1) (by omega)
          refine ⟨K + 1, ?_⟩
          intro n hn
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have ha' : execStmt p m s a = Res.ok (Outcome.brk, t) :=
            execStmt_mono p K s a Outcome.brk t ha m (by omega)
          rw [← hh]
          simpa [execStmt, ha']
      | cont =>
          have hh : Res.ok (Outcome.cont, t) = Res.ok (r, s') := by
            simpa [execStmt, ha] using hK (K + 1) (by omega)
          refine ⟨K + 1, ?_⟩
          intro n hn
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have ha' : execStmt p m s a = Res.ok (Outcome.cont, t) :=
            execStmt_mono p K s a Outcome.cont t ha m (by omega)
          rw [← hh]
          simpa [execStmt, ha']
      | ret v =>
          have hh : Res.ok (Outcome.ret v, t) = Res.ok (r, s') := by
            simpa [execStmt, ha] using hK (K + 1) (by omega)
          refine ⟨K + 1, ?_⟩
          intro n hn
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have ha' : execStmt p m s a = Res.ok (Outcome.ret v, t) :=
            execStmt_mono p K s a (Outcome.ret v) t ha m (by omega)
          rw [← hh]
          simpa [execStmt, ha']

theorem exs_seq_congr_iff {p : Prog} {s : State} {a b b' : Stmt} {r : Outcome} {s' : State}
    (hiff : ∀ (t : State), ExS p t b r s' ↔ ExS p t b' r s') :
    ExS p s (.seq a b) r s' ↔ ExS p s (.seq a b') r s' := by
  constructor
  · intro h
    exact exs_seq_congr h hiff
  · intro h
    exact exs_seq_congr h (fun t => (hiff t).symm)

theorem exs_seq_prologueAux_append {p : Prog} :
    ∀ (L : List Stmt) (s : State) (X : Stmt) (r : Outcome) (s' : State),
    ExS p s (.seq (niJpegDecodePrologueAux L) X) r s' ↔
      ExS p s (seqListR (L ++ [X])) r s' := by
  intro L
  induction L with
  | nil =>
      intro s X r s'
      dsimp [niJpegDecodePrologueAux, seqListR]
      exact exs_skip_seq_iff
  | cons a t ih =>
      cases t with
      | nil =>
          intro s X r s'
          rfl
      | cons b t' =>
          intro s X r s'
          dsimp [niJpegDecodePrologueAux, seqListR]
          rw [ExS.seq_assoc_iff]
          exact exs_seq_congr_iff (fun s1 => ih s1 X r s')

theorem acThen_exs_of_iter {s s' : State}
    (h : ExS Gen.prog s niJpegDecodeAcIter .normal s') :
    ExS Gen.prog s acLoopThen .normal s' := by
  rw [show acLoopThen = seqListR (acIterStmts ++ [acStoreStmt, acIncStmt]) from rfl]
  rw [show niJpegDecodeAcIter =
    seqListR [niJpegDecodeAcEntropy, acStoreStmt.seq acIncStmt] from rfl] at h
  dsimp [seqListR] at h
  rw [show niJpegDecodeAcEntropy = niJpegDecodePrologueAux acIterStmts from rfl] at h
  exact (exs_seq_prologueAux_append acIterStmts s (acStoreStmt.seq acIncStmt) .normal s').1 h

/-! ### Exact loop invariant and concrete per-iteration data -/

/-- Exact AC-loop state at counter `k`: the loop-relevant locals, the block,
    bit-reader and quantizer memory blocks. -/
structure AcLoopInv (blockPtr infoPtr brPtr base k : Nat) (s : State) : Type where
  hl2 : s.locals 2 = some (.ptr infoPtr 0)
  hl5 : s.locals 5 = some (.ptr blockPtr 0)
  hl8 : s.locals 8 = some (.ptr brPtr 0)
  hl21 : s.locals 21 = some (.int ⟨8, false⟩ 0)
  hl26 : s.locals 26 = some (.int ⟨32, false⟩ k)
  hl33 : s.locals 33 = some (.int ⟨32, true⟩ 0)
  hl37 : s.locals 37 = some (.int ⟨64, false⟩ base)
  hro : s.ro = false
  ext : Nat
  hl30 : s.locals 30 = some (.int ⟨32, true⟩ ext)
  blk : List UInt8
  hblk : s.mem blockPtr = some blk
  bd : Nat
  esize : Nat
  bp : Nat
  bb : Nat
  bc : Nat
  saw : Nat
  val : Nat
  sym : Nat
  tail : List UInt8
  hbr : s.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail)
  infoBlk : List UInt8
  hinfo : s.mem infoPtr = some infoBlk

/-- Prop-valued wrapper, so the exact invariant can appear in `ExS` conclusions. -/
def AcLoopInvP (blockPtr infoPtr brPtr base k : Nat) (s : State) : Prop :=
  Nonempty (AcLoopInv blockPtr infoPtr brPtr base k s)

/-- All caller-side facts for one normal AC step at counter `k`. -/
structure AcStepData (s : State) (k : Nat) : Type where
  brPtr : Nat
  infoPtr : Nat
  blockPtr : Nat
  tbl : Nat
  acTbl : Nat
  sym : Nat
  run : Nat
  sz : Nat
  k1 : Nat
  z : Nat
  val : Nat
  ext : Nat
  q : Nat
  dc : Nat
  base : Nat
  blk : List UInt8
  infoBlk : List UInt8
  tail : List UInt8
  bd : Nat
  esize : Nat
  bp : Nat
  bb : Nat
  bc : Nat
  saw : Nat
  sH : State
  sB : State
  hl2 : s.locals 2 = some (.ptr infoPtr 0)
  hl5 : s.locals 5 = some (.ptr blockPtr 0)
  hl8 : s.locals 8 = some (.ptr brPtr 0)
  hl21 : s.locals 21 = some (.int ⟨8, false⟩ 0)
  hl26 : s.locals 26 = some (.int ⟨32, false⟩ k)
  hl33 : s.locals 33 = some (.int ⟨32, true⟩ 0)
  hl37 : s.locals 37 = some (.int ⟨64, false⟩ base)
  hro : s.ro = false
  hsel : EvE Gen.prog s
    (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3319) (.var 21) 1))
    (.int ⟨8, false⟩ acTbl)
  hacTbl32 : acTbl < 4294967296
  hselAdd : evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ 4) (.int ⟨32, false⟩ acTbl) =
    .ok (.int ⟨32, false⟩ (4 + acTbl))
  hselCast : evalCast ⟨32, true⟩ (.int ⟨32, false⟩ (4 + acTbl)) = .ok (.int ⟨32, true⟩ tbl)
  hsymGe1 : 1 ≤ sym
  hsymLt240 : sym < 240
  hsym32 : sym < 4294967296
  hbrH : ExS Gen.prog
    ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int ⟨32, true⟩ tbl], s.mem, s.ro⟩
    Gen.ni_jpeg_decode_huffman.body (.ret (some (.int ⟨32, true⟩ 1))) sH ∧
    sH.mem brPtr = some (jbrBlockV bd esize bp bb bc saw 0 sym tail)
  hrun : sym / 16 = run
  hsz : sym % 16 = sz
  hShr : evalBin .shr (some ⟨32, true⟩) (.int ⟨32, true⟩ sym) (.int ⟨32, false⟩ 4) =
    .ok (.int ⟨32, true⟩ run)
  hCastRun : evalCast ⟨8, false⟩ (.int ⟨32, true⟩ run) = .ok (.int ⟨8, false⟩ run)
  hBand : evalBin .band (some ⟨32, false⟩) (.int ⟨32, false⟩ sym) (.int ⟨32, false⟩ 15) =
    .ok (.int ⟨32, false⟩ sz)
  hCastSz : evalCast ⟨8, false⟩ (.int ⟨32, false⟩ sz) = .ok (.int ⟨8, false⟩ sz)
  hk1 : k1 = k + run
  hk1lt : k1 < 64
  hszpos : 0 < sz
  hszle : sz ≤ 10
  hbrB : ExS Gen.prog
    ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sz], sH.mem, s.ro⟩
    Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB ∧
    sB.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail)
  hval : val < 4294967296
  hsz32 : sz < 4294967296
  hextend : IntTy.wrap ⟨32, true⟩ (jpegExtend val sz) = ext
  hext32 : ext < 2147483648
  hb8 : (acEntropyFinal s sH sB sym run sz k1 val ext).mem blockPtr = some blk
  hinfo8 : (acEntropyFinal s sH sB sym run sz k1 val ext).mem infoPtr = some infoBlk
  hinfoLen : 40 + 64 + k1 ≤ infoBlk.length
  hz31 : z < 2147483648
  hbasez64 : base + z < 18446744073709551616
  hoff : (base + z) * 2 + 2 ≤ blk.length
  hprod31 : ext * q < 2147483648
  hMulVal : evalBin .mul (some ⟨32, true⟩) (.int ⟨32, true⟩ ext) (.int ⟨32, true⟩ q) =
    .ok (.int ⟨32, true⟩ (ext * q))
  hcQ : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ q) = .ok (.int ⟨32, true⟩ q)
  hcastDc : evalCast ⟨16, true⟩ (.int ⟨32, true⟩ (ext * q)) = .ok (.int ⟨16, true⟩ dc)
  hdc16 : dc < 65536
  hvq : EvE Gen.prog (acEntropyFinal s sH sB sym run sz k1 val ext)
    (.load (.int ⟨8, false⟩) (.index (.index (.field (.var 2) 39) (.var 33) 64) (.var 26) 1))
    (.int ⟨8, false⟩ q)
  hz : EvE Gen.prog (acEntropyFinal s sH sB sym run sz k1 val ext)
    (.call 42 [.cast ⟨32, true⟩ (.var 26)]) (.int ⟨32, true⟩ z)
  hinfoNeBlock : infoPtr ≠ blockPtr

/-- One normal AC iteration of the generated loop body, assembled from the
    proved AC step theorem.  The post state is exact. -/
theorem ac_step_from_data (s : State) (k : Nat) (d : AcStepData s k) (hklt : k < 64)
    (hbrNeBlock : d.brPtr ≠ d.blockPtr) :
    ∃ s2 : State,
      ExS Gen.prog s acLoopBody .normal s2 ∧
      k < d.k1 + 1 ∧ d.k1 + 1 ≤ 64 ∧
      AcLoopInvP d.blockPtr d.infoPtr d.brPtr d.base (d.k1 + 1) s2 := by
  have hStep := ni_jpeg_decode_ac_step_exs s d.brPtr d.infoPtr d.blockPtr
    d.tbl d.acTbl d.sym d.run d.sz k d.k1 d.z d.val d.ext d.q d.dc d.base
    d.blk d.infoBlk d.tail d.bd d.esize d.bp d.bb d.bc d.saw
    d.hl2 d.hl5 d.hl8 d.hl21 d.hl26 d.hl33 d.hl37 d.hro
    d.hsel d.hacTbl32 d.hselAdd d.hselCast d.hsymGe1 d.hsymLt240 d.hsym32
    d.sH d.hbrH d.hrun d.hsz d.hShr d.hCastRun d.hBand d.hCastSz
    d.hk1 d.hk1lt d.hszpos d.hszle d.sB d.hbrB d.hval d.hsz32 d.hextend d.hext32
    d.hb8 d.hinfo8 d.hinfoLen d.hz31 d.hbasez64 d.hoff
    d.hprod31 d.hMulVal d.hcQ d.hcastDc d.hdc16 d.hvq d.hz d.hinfoNeBlock
  let s9 := acStoreFinal (acEntropyFinal s d.sH d.sB d.sym d.run d.sz d.k1 d.val d.ext)
    d.blockPtr d.base d.z d.dc d.blk
  let s2 : State := { s9 with locals := s9.locals.upd 26 (.int ⟨32, false⟩ (d.k1 + 1)) }
  have hThen : ExS Gen.prog s acLoopThen .normal s2 := by
    simpa [s2, s9] using acThen_exs_of_iter hStep.1
  have hcond : EvE Gen.prog s (loopCondOf acLoopBody) (boolVal true) := by
    dsimp [loopCondOf, acLoopBody, Gen.ni_jpeg_decode_into_loop1]
    refine EvE.bin (EvE.var d.hl26) (EvE.const _) ?_
    rw [bin_u32_lt, decide_eq_true hklt]
  have hBody : ExS Gen.prog s acLoopBody .normal s2 := by
    rw [acLoopBody_shape]
    exact ExS.ite hcond (truthy_boolVal true) hThen
  refine ⟨s2, hBody, ?_, ?_, ⟨?_⟩⟩
  · have hk1e := d.hk1
    have hk1l := d.hk1lt
    omega
  · have hk1l := d.hk1lt
    omega
  · refine ⟨?_, ?_, ?_, d.hl21, ?_, d.hl33, d.hl37, d.hro,
      d.ext, ?_, jbrPatch d.blk ((d.base + d.z) * 2) (encodeLE 2 d.dc), ?_,
      d.bd, d.esize, d.bp, d.bb, d.bc, d.saw, d.val, d.sym,
      d.tail, ?_, d.infoBlk, ?_⟩
    · simpa [s2, s9, acStoreFinal, acEntropyFinal, getBitsFinal, huffCallFinal] using d.hl2
    · simpa [s2, s9, acStoreFinal, acEntropyFinal, getBitsFinal, huffCallFinal] using d.hl5
    · simpa [s2, s9, acStoreFinal, acEntropyFinal, getBitsFinal, huffCallFinal] using d.hl8
    · simpa [s2, s9, acStoreFinal] using hStep.2.1
    · simp [s2, s9, acStoreFinal, acEntropyFinal]
    · simpa [s2, s9, acStoreFinal] using hStep.2.2
    · simp [s2, s9, acStoreFinal, acEntropyFinal, getBitsFinal, huffCallFinal,
        Mem.upd, hbrNeBlock, d.hbrB.2]
    · simp [s2, s9, acStoreFinal, d.hinfo8, Mem.upd, d.hinfoNeBlock]

/-! ### Exact fuel induction for the AC loop -/

theorem ni_jpeg_ac_loop_exact_fuel (s : State) (k d : Nat) (Inv : Nat → State → Prop)
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k))
    (hk : k + d = 64) (hinv : Inv k s)
    (hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 26 = some (.int ⟨32, false⟩ kk))
    (hcond : ∀ (s' : State) (kk : Nat), kk ≤ 64 →
      s'.locals 26 = some (.int ⟨32, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf acLoopBody) (boolVal (decide (kk < 64))))
    (hstep : ∀ (s' : State) (kk : Nat), kk < 64 → Inv kk s' →
      ∃ s'' : State, ∃ kk' : Nat, kk < kk' ∧ kk' ≤ 64 ∧
        ExS Gen.prog s' acLoopBody .normal s'' ∧ Inv kk' s'') :
    ∃ sFinal : State, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1 .normal sFinal ∧
      Inv 64 sFinal := by
  induction d using Nat.strong_induction_on generalizing s k with
  | h d ih =>
      by_cases hd0 : d = 0
      · subst d
        have hk64 : k = 64 := by omega
        subst k
        have hc := hcond s 64 (by omega) (hLoc 64 s hinv)
        have hc' : EvE Gen.prog s (loopCondOf acLoopBody) (boolVal false) := by
          simpa using hc
        have hbrk : ExS Gen.prog s acLoopBody .brk s := by
          rw [acLoopBody_shape]
          exact ExS.ite hc' (truthy_boolVal false) ExS.brk
        refine ⟨s, ?_, hinv⟩
        dsimp [Gen.ni_jpeg_decode_into_loop1]
        change ExS Gen.prog s (acLoopBody.loop .skip) .normal s
        exact ExS.loop_brk hbrk
      · have hklt : k < 64 := by omega
        obtain ⟨s', kk', hkk, hkk64, hBody, hinv'⟩ := hstep s k hklt hinv
        have hfuel : 64 - kk' < d := by omega
        have hkle : kk' + (64 - kk') = 64 := by omega
        obtain ⟨sFin, hRec, hFinInv⟩ :=
          ih (64 - kk') hfuel s' kk' (hLoc kk' s' hinv') hkle hinv'
        refine ⟨sFin, ?_, hFinInv⟩
        dsimp [Gen.ni_jpeg_decode_into_loop1]
        change ExS Gen.prog s (acLoopBody.loop .skip) .normal sFin
        change ExS Gen.prog s' (acLoopBody.loop .skip) .normal sFin at hRec
        exact ExS.loop_next hBody (Or.inl rfl) (by simpa using ExS.skip) hRec

/-- Exact normal-outcome, exact-post-state induction over the 64-iteration AC
    coefficient loop, with no abstract per-iteration step hypothesis. -/
theorem ni_jpeg_decode_ac_loop_exact (s : State) (blockPtr infoPtr brPtr base k : Nat)
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k)) (hk : k ≤ 64)
    (hinv : AcLoopInvP blockPtr infoPtr brPtr base k s)
    (hbrNeBlock : brPtr ≠ blockPtr)
    (hData : ∀ (s' : State) (kk : Nat), kk < 64 →
      AcLoopInv blockPtr infoPtr brPtr base kk s' →
      ∃ d : AcStepData s' kk,
        d.brPtr = brPtr ∧ d.blockPtr = blockPtr ∧ d.infoPtr = infoPtr ∧ d.base = base) :
    ∃ sFinal : State,
      ExS Gen.prog s Gen.ni_jpeg_decode_into_loop1 .normal sFinal ∧
      AcLoopInvP blockPtr infoPtr brPtr base 64 sFinal := by
  let Inv : Nat → State → Prop := fun kk s' => AcLoopInvP blockPtr infoPtr brPtr base kk s'
  have hLoc : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 26 = some (.int ⟨32, false⟩ kk) := by
    intro kk s' h
    rcases h with ⟨h⟩
    exact h.hl26
  have hcond : ∀ (s' : State) (kk : Nat), kk ≤ 64 →
      s'.locals 26 = some (.int ⟨32, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf acLoopBody) (boolVal (decide (kk < 64))) := by
    intro s' kk hkkle hlkk
    dsimp [loopCondOf, acLoopBody, Gen.ni_jpeg_decode_into_loop1]
    refine EvE.bin (EvE.var hlkk) (EvE.const _) ?_
    rw [bin_u32_lt]
  have hstep : ∀ (s' : State) (kk : Nat), kk < 64 → Inv kk s' →
      ∃ s'' : State, ∃ kk' : Nat, kk < kk' ∧ kk' ≤ 64 ∧
        ExS Gen.prog s' acLoopBody .normal s'' ∧ Inv kk' s'' := by
    intro s' kk hklt hInvP
    rcases hInvP with ⟨hInv⟩
    obtain ⟨d, hbrEq, hblkEq, hinfoEq, hbaseEq⟩ := hData s' kk hklt hInv
    have hbrNe : d.brPtr ≠ d.blockPtr := by
      simpa [hbrEq, hblkEq] using hbrNeBlock
    obtain ⟨s2, hBody, hkk, hkk64, hInv2⟩ :=
      ac_step_from_data s' kk d hklt hbrNe
    refine ⟨s2, d.k1 + 1, hkk, hkk64, hBody, ?_⟩
    simpa [hbrEq, hblkEq, hinfoEq, hbaseEq] using hInv2
  exact ni_jpeg_ac_loop_exact_fuel s k (64 - k) Inv hl26 (by omega) hinv hLoc hcond hstep

/-- AC stage of one block (`set k = 1` then loop 1), with no abstract AC step
    hypothesis.  This replaces `NiJpegDecodeBlockCompose.jpeg_ac_stage_exs`'s
    `step` argument by the concrete entropy data in `hData`. -/
theorem jpeg_ac_stage_exact (s : State) (blockPtr infoPtr brPtr base : Nat)
    (hinv : AcLoopInv blockPtr infoPtr brPtr base 1
      { s with locals := s.locals.upd 26 (.int ⟨32, false⟩ 1) })
    (hbrNeBlock : brPtr ≠ blockPtr)
    (hData : ∀ (s' : State) (kk : Nat), kk < 64 →
      AcLoopInv blockPtr infoPtr brPtr base kk s' →
      ∃ d : AcStepData s' kk,
        d.brPtr = brPtr ∧ d.blockPtr = blockPtr ∧ d.infoPtr = infoPtr ∧ d.base = base) :
    ∃ sFinal : State,
      ExS Gen.prog s
        (.seq (.set 26 (.const (.int ⟨32, false⟩ 1))) Gen.ni_jpeg_decode_into_loop1)
        .normal sFinal ∧
      AcLoopInvP blockPtr infoPtr brPtr base 64 sFinal := by
  let s1 : State := { s with locals := s.locals.upd 26 (.int ⟨32, false⟩ 1) }
  have hSet : ExS Gen.prog s
      (.set 26 (.const (.int ⟨32, false⟩ 1))) .normal s1 :=
    ExS.set (EvE.const _)
  have hl26s1 : s1.locals 26 = some (.int ⟨32, false⟩ 1) := by rfl
  obtain ⟨sFinal, hLoop, hInvFinal⟩ :=
    ni_jpeg_decode_ac_loop_exact s1 blockPtr infoPtr brPtr base 1
      hl26s1 (by omega) (Nonempty.intro hinv) hbrNeBlock hData
  exact ⟨sFinal, ExS.seq hSet hLoop, hInvFinal⟩

#print axioms NANO.C.Proofs.ni_jpeg_decode_ac_loop_exact
#print axioms NANO.C.Proofs.jpeg_ac_stage_exact

end NANO.C.Proofs
