import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderDqt
import NANO.C.Proofs.NiJpegHeaderSofFull
import NANO.C.Proofs.NiJpegHeaderSofTop3
import NANO.C.Proofs.NiJpegHeaderDhtSegment
import NANO.C.Proofs.NiJpegHeaderDhtTop3
import NANO.C.Proofs.NiJpegHeaderSosFull
import NANO.C.Proofs.NiJpegHeaderSosTop2
import NANO.C.Proofs.NiJpegHeaderSosTop3
import NANO.C.Proofs.NiJpegHeaderWalk3
import NANO.C.Proofs.NiJpegHeaderWalkFull
import NANO.C.Proofs.NiJpegHeaderWalkSegments
import NANO.C.Proofs.NiJpegHeaderWalkRelaxed
import NANO.C.Proofs.NiJpegHeaderFinal
import NANO.C.Proofs.NiJpegHeaderSuccess
import NANO.C.Mono

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 10000000

namespace NANO.C.Proofs.SuccessFull
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.Full NANO.C.Proofs.Success

/-! ### Generalised state agreement

The generated `loop1` writes locals 4, 6, 7 and 8 before reading them on every
path that uses them.  Consequently an entry state only has to agree with the
canonical entry on locals 0, 1, 2 and 3 (and on `ro`/memory). -/

def StateAgree (bd ip size off : Nat) (s : State) : Prop :=
  s.locals 0 = some (.ptr bd 0) ∧
  s.locals 1 = some (.int u64 size) ∧
  s.locals 2 = some (.ptr ip 0) ∧
  s.locals 3 = some (.int u64 off) ∧
  s.ro = false

def StateAgreeP (bd ip size off mk : Nat) (s : State) : Prop :=
  s.locals 0 = some (.ptr bd 0) ∧
  s.locals 1 = some (.int u64 size) ∧
  s.locals 2 = some (.ptr ip 0) ∧
  s.locals 3 = some (.int u64 (off + 1)) ∧
  s.locals 4 = some (.int ⟨8, false⟩ mk) ∧
  s.ro = false

def nextOffOf (off segLen : Nat) : Nat := off + 3 + (segLen - 2)

/-! ### Prologue from an arbitrary agreeing entry state -/

theorem prologue_parts_from (m : Mem) (bd ip size off : Nat) (d : List UInt8) (ro : Bool)
    (sStart : State) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (hs0 : StateAgree bd ip size off sStart) (hmStart : sStart.mem = m)
    (hl2Start : sStart.locals 2 = some (.ptr ip 0))
    (mk : Nat) (hlt : off + 1 < size) (hmark : byteAt d off = mk) (hmk255 : mk ≠ 255) :
    ∃ sFF sM sP : State,
      ExS Gen.prog sStart Gen.ni_jpeg_header_walk_loop0 .normal sFF ∧
      sFF.locals = sStart.locals ∧ sFF.mem = m ∧ sFF.ro = false ∧
      ExS Gen.prog sFF NANO.C.Proofs.wGe .normal sFF ∧
      ExS Gen.prog sFF NANO.C.Proofs.wSetMarker .normal sM ∧
      sM = ⟨sFF.locals.upd 4 (.int ⟨8, false⟩ mk), m, false⟩ ∧
      ExS Gen.prog sM NANO.C.Proofs.wInc1 .normal sP ∧
      sP.locals = (sStart.locals.upd 4 (.int ⟨8, false⟩ mk)).upd 3 (.int u64 (off + 1)) ∧
      sP.mem = m ∧ sP.ro = false ∧
      StateAgreeP bd ip size off mk sP ∧
      EvE Gen.prog sStart NANO.C.Proofs.wGuardExpr (boolVal true) := by
  classical
  rcases hs0 with ⟨hl0, hl1, hl2S, hl3, hroS⟩
  have hguard : EvE Gen.prog sStart NANO.C.Proofs.wGuardExpr (boolVal true) :=
    NANO.C.Proofs.w_guard_ev sStart size off hl3 hl1 hoff3 true (decide_eq_true hlt)
  have hnotFF : ¬(off < size ∧ byteAt d off = 0xFF) := by
    intro h; exact hmk255 (by simpa [hmark] using h.2)
  obtain ⟨sFF, hFF, hmFFeq, hroFF, hFFl⟩ :=
    NANO.C.Proofs.walk_ff_loop_exs m bd ip size d off (size + 1) ro hro hm hsl hlen (by omega)
      sStart.locals hl0 hl1 hl3
  have hsStartEq : sStart = ⟨sStart.locals, m, false⟩ := by
    rcases sStart with ⟨lc, mm, rr⟩
    simp only at hmStart hroS
    subst mm
    subst rr
    rfl
  have hFF' : ExS Gen.prog sStart Gen.ni_jpeg_header_walk_loop0 .normal sFF := by
    have hFF0 := hFF
    rw [hro] at hFF0
    rw [hsStartEq]
    exact hFF0
  have hmFF : sFF.mem bd = some d := by rw [hmFFeq]; exact hm
  have hFFself : sFF.locals = sStart.locals := by
    rw [hFFl]
    rw [NANO.C.Proofs.jpegSkipFF_of_not d size off (size + 1) hnotFF]
    exact NANO.C.Proofs.locals_upd_self sStart.locals 3 (.int u64 off) hl3
  have hl3FF : sFF.locals 3 = some (.int u64 off) := by rw [hFFself]; exact hl3
  have hl1FF : sFF.locals 1 = some (.int u64 size) := by rw [hFFself]; exact hl1
  have hl0FF : sFF.locals 0 = some (.ptr bd 0) := by rw [hFFself]; exact hl0
  have hgeE : EvE Gen.prog sFF NANO.C.Proofs.wGeExpr (boolVal false) :=
    NANO.C.Proofs.w_ge_ev sFF size off hl3FF hl1FF false
      (decide_eq_false (by omega : ¬size ≤ off))
  have hGe : ExS Gen.prog sFF NANO.C.Proofs.wGe .normal sFF :=
    ExS.ite hgeE (truthy_boolVal false) ExS.skip
  have hp : EvE Gen.prog sFF (.index (.var 0) (.var 3) 1) (.ptr bd off) := by
    refine EvE.index (EvE.var hl0FF) (EvE.var hl3FF) ?_
    simpa [ptrAddN] using
      (ptrAddN_ok (m := sFF.mem) (b := bd) (o := 0) (k := off) hmFF (by omega))
  have hb : EvE Gen.prog sFF
      (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)) (.int ⟨8, false⟩ mk) := by
    have h := EvE.load hp (load_u8_at sFF.mem bd off d hmFF (by omega))
    simpa [hmark] using h
  let sM : State := ⟨sFF.locals.upd 4 (.int ⟨8, false⟩ mk), m, false⟩
  have hSet4 : ExS Gen.prog sFF NANO.C.Proofs.wSetMarker .normal sM := by
    dsimp [sM, NANO.C.Proofs.wSetMarker]
    simpa [sM, NANO.C.Proofs.wSetMarker, hmFFeq, hroFF] using (ExS.set hb)
  have hl3M : sM.locals 3 = some (.int u64 off) := by simp [sM, hFFself, hl3]
  have hinc1E : EvE Gen.prog sM NANO.C.Proofs.wInc1Expr (.int u64 (off + 1)) :=
    NANO.C.Proofs.w_inc1_ev sM off hl3M hoff3
  let sP : State := ⟨sM.locals.upd 3 (.int u64 (off + 1)), m, false⟩
  have hInc1 : ExS Gen.prog sM NANO.C.Proofs.wInc1 .normal sP := by
    dsimp [NANO.C.Proofs.wInc1, NANO.C.Proofs.wInc1Expr] at hinc1E ⊢
    simpa [sP, sM] using (ExS.set hinc1E)
  have hlocalsP : sP.locals = (sStart.locals.upd 4 (.int ⟨8, false⟩ mk)).upd 3 (.int u64 (off + 1)) := by
    simp [sP, sM, hFFself]
  have hmemP : sP.mem = m := by simp [sP, sM]
  have hroP : sP.ro = false := by simp [sP, sM]
  have hagreeP : StateAgreeP bd ip size off mk sP := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hroP⟩
    · rw [hlocalsP]; simp [hl0]
    · rw [hlocalsP]; simp [hl1]
    · rw [hlocalsP]; simp [hl2Start]
    · rw [hlocalsP]; simp
    · rw [hlocalsP]; simp
  exact ⟨sFF, sM, sP, hFF', hFFself, hmFFeq, hroFF, hGe, hSet4, rfl,
    hInc1, hlocalsP, hmemP, hroP, hagreeP, hguard⟩

private theorem res_bind_ok {α β} (x : Res α) (f : α → Res β) {r : β}
    (h : x.bind f = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x <;> simp_all

theorem wDri_explicit (s : State) (bd ip dstart restart : Nat) (d blk : List UInt8)
    (hm : s.mem bd = some d) (hip : s.mem ip = some blk) (hro : s.ro = false)
    (hl0 : s.locals 0 = some (.ptr bd 0)) (hl2 : s.locals 2 = some (.ptr ip 0))
    (hl3 : s.locals 3 = some (.int u64 dstart)) (hl7 : s.locals 7 = some (.int u64 2))
    (hread : dstart + 2 ≤ d.length) (hlen : d.length < U64MAX)
    (ho2 : dstart + 3 < U64MAX)
    (hblklen : blk.length = 3328) (hr16 : restart < 65536)
    (hval : rd16be d dstart = restart) :
    ∃ s', ExS Gen.prog s Full.wDri .normal s' ∧ s'.locals = s.locals ∧ s'.ro = s.ro ∧
      s'.mem = s.mem.upd ip (jbrPatch (jbrPatch blk 16 (encodeLE 2 restart)) 3322 (encodeLE 1 1)) := by
  let blk1 := jbrPatch blk 16 (encodeLE 2 restart)
  let s1 : State := { s with mem := s.mem.upd ip blk1 }
  have hlen1 : blk1.length = 3328 := by
    simp [blk1, jbrPatch, hblklen, encodeLE_length]
  have hne : EvE Gen.prog s
      (.bin .ne (some u64) (.var 7) (.cast u64 (.const (.int u32 2)))) (boolVal false) :=
    Full.w_sdl_ne_ev s 2 hl7 false (by norm_num)
  have hgate : ExS Gen.prog s
      (.ite (.bin .ne (some u64) (.var 7) (.cast u64 (.const (.int u32 2))))
        (.ret (some (.const (.int i32 30)))) .skip) .normal s :=
    ExS.ite hne (truthy_boolVal false) ExS.skip
  have hf16 : EvE Gen.prog s (.field (.var 2) 16) (.ptr ip 16) :=
    EvE.field (EvE.var hl2) (by simp [ptrAddN, hip, ite_eq_left_iff]; omega)
  have hcallE : EvE Gen.prog s (.call 3 [(.index (.var 0) (.var 3) 1)])
      (.int ⟨16, false⟩ restart) := by
    have h := Full.w_setseglen_ev s bd dstart d hm hread hlen ho2 hl0 hl3
    simpa [hval] using h
  have hstore1 : ExS Gen.prog s
      (.store (.int ⟨16, false⟩) (.field (.var 2) 16)
        (.call 3 [(.index (.var 0) (.var 3) 1)])) .normal s1 := by
    dsimp [s1, blk1]
    exact ExS.store hf16 hcallE hro (by simpa using jhStoreU16 hip (by rw [hblklen]; omega) hr16)
  have hip1 : s1.mem ip = some blk1 := by simp [s1, hip]
  have hro1 : s1.ro = false := hro
  have hf3322 : EvE Gen.prog s1 (.field (.var 2) 3322) (.ptr ip 3322) :=
    EvE.field (EvE.var hl2) (by simp [ptrAddN, hip1, ite_eq_left_iff]; omega)
  have hconst1 : EvE Gen.prog s1 (.cast ⟨8, false⟩ (.const (.int i32 1))) (.int ⟨8, false⟩ 1) :=
    EvE.cast (EvE.const _) (by norm_num [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt])
  have hstore2 : ExS Gen.prog s1
      (.store (.int ⟨8, false⟩) (.field (.var 2) 3322)
        (.cast ⟨8, false⟩ (.const (.int i32 1)))) .normal
      { s1 with mem := s1.mem.upd ip (jbrPatch blk1 3322 (encodeLE 1 1)) } := by
    exact ExS.store hf3322 hconst1 hro1
      (by simpa using jhStoreU8 hip1 (by rw [hlen1]; omega) (by omega : (1:Nat) < 256))
  refine ⟨{ s1 with mem := s1.mem.upd ip (jbrPatch blk1 3322 (encodeLE 1 1)) }, ?_, ?_, ?_, ?_⟩
  · dsimp [Full.wDri]
    exact ExS.seq hgate (ExS.seq hstore1 hstore2)
  · simp [s1]
  · simp [s1]
  · simp [s1, blk1]

/-! ### Generalised segment walk traces

A non-terminal segment step stores the gates, the spec verdict and a generator
for the tail `ExS` which works from *any* prologue state agreeing on the live
locals.  This removes the old requirement that the post-segment locals be
exactly `targetLocals`. -/

structure WalkSegG (bd ip size : Nat) (d : List UInt8) (ro : Bool) (m : Mem)
    (off mk segLen : Nat) (st st' : JpegSt) : Type where
  blkF : List UInt8
  hlt : off + 1 < size
  hmark : byteAt d off = mk
  hmk255 : mk ≠ 255
  hmk217 : mk ≠ 217
  hmk218 : mk ≠ 218
  hoff3 : off + 3 < U64MAX
  hnotTrunc : ¬ off + 3 > size
  hSegLen : rd16be d (off + 1) = segLen
  hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size)
  hseg2 : 2 ≤ segLen
  hseg16 : segLen < 65536
  hoff4 : off + 4 < U64MAX
  hoffseg : off + 3 + segLen < U64MAX
  run : ∀ sP : State, StateAgreeP bd ip size off mk sP → sP.mem = m →
      ∃ sEnd,
        ExS Gen.prog sP Full.walkTailStmt .normal sEnd ∧
        StateAgree bd ip size (nextOffOf off segLen) sEnd ∧
        sEnd.mem = m.upd ip blkF ∧ sEnd.mem bd = some d
  hspec : jpegSeg d size mk (off + 1) st = .ok (st', nextOffOf off segLen)

structure WalkSosG (bd ip size : Nat) (d : List UInt8) (ro : Bool) (m : Mem)
    (fuel off mk : Nat) (st stF : JpegSt) : Type where
  blkF : List UInt8
  hlt : off + 1 < size
  hmark : byteAt d off = mk
  hmk255 : mk ≠ 255
  hmk217 : mk ≠ 217
  hmk218 : mk = 218
  hoff3 : off + 3 < U64MAX
  hfuel : 0 < fuel
  run : ∀ sP : State, StateAgreeP bd ip size off mk sP → sP.mem = m →
      ∃ sEnd,
        ExS Gen.prog sP Full.walkTailStmt (.ret (some (.int i32 0))) sEnd ∧
        StateAgree bd ip size (off + 1) sEnd ∧
        sEnd.mem = m.upd ip blkF ∧ sEnd.mem bd = some d
  hspec : jpegSOS d size (off + 1) st = .ok stF
  hloop : jpegHeaderLoop fuel d size off st = .ok stF

inductive WalkTraceSuccessG (bd ip size : Nat) (d : List UInt8) (ro : Bool) :
    Mem → Nat → Nat → JpegSt → JpegSt → Prop where
  | seg : ∀ (m : Mem) (fuel off mk segLen : Nat) (st st' stF : JpegSt)
      (hs : WalkSegG bd ip size d ro m off mk segLen st st'),
      0 < fuel →
      jpegHeaderLoop fuel d size off st =
        jpegHeaderLoop (fuel - 1) d size (nextOffOf off segLen) st' →
      WalkTraceSuccessG bd ip size d ro (m.upd ip hs.blkF) (fuel - 1) (nextOffOf off segLen) st' stF →
      WalkTraceSuccessG bd ip size d ro m fuel off st stF
  | sos : ∀ (m : Mem) (fuel off mk : Nat) (st stF : JpegSt)
      (hs : WalkSosG bd ip size d ro m fuel off mk st stF),
      WalkTraceSuccessG bd ip size d ro m fuel off st stF

/-! ### Segment tail from an arbitrary agreeing prologue state -/

theorem walkTail_of_dispatch_from (m : Mem) (bd ip size off mk segLen : Nat)
    (d : List UInt8) (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (hsl : size ≤ d.length) (hlen : d.length < U64MAX)
    (hlt : off + 1 < size) (hmark : byteAt d off = mk)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hseg2 : 2 ≤ segLen) (hseg16 : segLen < 65536)
    (hoff3 : off + 3 < U64MAX) (hoff4 : off + 4 < U64MAX)
    (hoffseg : off + 3 + segLen < U64MAX)
    (hmk32 : mk < 4294967296) (hmk255 : mk ≠ 255) (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218)
    (sP : State) (hagreeP : StateAgreeP bd ip size off mk sP) (hmemP : sP.mem = m)
    (sCall : State)
    (hl0Call : sCall.locals 0 = some (.ptr bd 0))
    (hl1Call : sCall.locals 1 = some (.int u64 size))
    (hl2Call : sCall.locals 2 = some (.ptr ip 0))
    (hl3Call : sCall.locals 3 = some (.int u64 (off + 3)))
    (hl7Call : sCall.locals 7 = some (.int u64 (segLen - 2)))
    (hroCall : sCall.ro = false)
    (hdisp : ExS Gen.prog
      ⟨sP.locals.upd 6 (.int ⟨16, false⟩ segLen) |>.upd 3 (.int u64 (off + 3))
        |>.upd 7 (.int u64 (segLen - 2)), sP.mem, false⟩
      Full.dispatchChain .normal sCall) :
    ∃ sEnd : State,
      ExS Gen.prog sP Full.walkTailStmt .normal sEnd ∧
      StateAgree bd ip size (nextOffOf off segLen) sEnd ∧
      sEnd.mem = sCall.mem ∧ sEnd.ro = false := by
  rcases hagreeP with ⟨hl0P, hl1P, hl2P, hl3P, hl4P, hroP⟩
  let sSeg : State := ⟨sP.locals.upd 6 (.int ⟨16, false⟩ segLen), sP.mem, false⟩
  let sDst : State := ⟨sSeg.locals.upd 3 (.int u64 (off + 3)), sP.mem, false⟩
  let sSdl : State := ⟨sDst.locals.upd 7 (.int u64 (segLen - 2)), sP.mem, false⟩
  have hmemP' : sP.mem bd = some d := by rw [hmemP]; exact hm
  have hoff3le : off + 3 ≤ d.length := by omega
  have hread : off + 1 + 2 ≤ d.length := by simpa [Nat.add_assoc] using hoff3le
  have hEoi : ExS Gen.prog sP NANO.C.Proofs.wEoi .normal sP :=
    Full.eoi_skip sP mk hl4P hmk32 hmk217
  have hSos : ExS Gen.prog sP Full.wSosITE .normal sP :=
    Full.sos_skip sP mk hl4P hmk32 hmk218
  have hTr : ExS Gen.prog sP NANO.C.Proofs.wTrunc .normal sP :=
    Full.trunc_skip sP size (off + 1) hl3P hl1P
      (by simpa [Nat.add_assoc] using hoff3) (by simpa [Nat.add_assoc] using hnotTrunc)
  have hsetE : EvE Gen.prog sP (.call 3 [(.index (.var 0) (.var 3) 1)])
      (.int ⟨16, false⟩ segLen) := by
    have h := Full.w_setseglen_ev sP bd (off + 1) d hmemP' hread hlen hoff4 hl0P hl3P
    simpa [hSegLen] using h
  have hset6 : ExS Gen.prog sP NANO.C.Proofs.wSetSegLen .normal sSeg := by
    dsimp [NANO.C.Proofs.wSetSegLen, sSeg]
    simpa [hmemP, hroP] using (ExS.set hsetE)
  have hinc2E : EvE Gen.prog sSeg NANO.C.Proofs.wInc2Expr (.int u64 (off + 1 + 2)) :=
    NANO.C.Proofs.w_inc2_ev sSeg (off + 1)
      (by simpa [sSeg] using hl3P) hoff4
  have hinc2 : ExS Gen.prog sSeg NANO.C.Proofs.wInc2 .normal sDst := by
    simpa [NANO.C.Proofs.wInc2, NANO.C.Proofs.wInc2Expr, sDst, sSeg, Nat.add_assoc]
      using (ExS.set hinc2E)
  have hbadSkip : ExS Gen.prog sDst NANO.C.Proofs.wBadLen .normal sDst :=
    Full.badlen_skip_u16 sDst size segLen (off + 1) (by rfl)
      (by simpa [sDst, sSeg] using hl1P) (by rfl)
      (by simpa [Nat.add_assoc] using hoffseg) hseg16
      (by simpa [Nat.add_assoc] using hnotBad)
  have hsdlE : EvE Gen.prog sDst
      (.bin .sub (some u64) (.cast u64 (.var 6)) (.cast u64 (.const (.int u32 2))))
      (.int u64 (segLen - 2)) := Full.w_setsdl_ev sDst segLen (by rfl) hseg2 hseg16
  have hsetsdl : ExS Gen.prog sDst NANO.C.Proofs.wSetSdl .normal sSdl := by
    dsimp [NANO.C.Proofs.wSetSdl, sSdl]
    exact ExS.set hsdlE
  let sEnd : State := ⟨sCall.locals.upd 3 (.int u64 (nextOffOf off segLen)), sCall.mem, false⟩
  have haddE : EvE Gen.prog sCall
      (.cast u64 (.bin .add (some u64) (.cast u64 (.var 3)) (.cast u64 (.var 7))))
      (.int u64 (nextOffOf off segLen)) := by
    have hc3 : EvE Gen.prog sCall (.cast u64 (.var 3)) (.int u64 (off + 3)) :=
      EvE.cast (EvE.var hl3Call) (by simp [evalCast, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : off + 3 < U64MAX)])
    have hc7 : EvE Gen.prog sCall (.cast u64 (.var 7)) (.int u64 (segLen - 2)) :=
      EvE.cast (EvE.var hl7Call) (by simp [evalCast, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : segLen - 2 < U64MAX)])
    have hboundSeg : (off + 3) + (segLen - 2) < U64MAX := by omega
    have hb := EvE.bin hc3 hc7 (bin_u64_add (off + 3) (segLen - 2) hboundSeg)
    exact EvE.cast hb (by simp [evalCast, IntTy.modulus, nextOffOf, Nat.mod_eq_of_lt hboundSeg])
  have hadd : ExS Gen.prog sCall NANO.C.Proofs.wAddSdl .normal sEnd := by
    dsimp [NANO.C.Proofs.wAddSdl, sEnd]
    simpa [hroCall] using (ExS.set (i := 3) haddE)
  have htail : ExS Gen.prog sP Full.walkTailStmt .normal sEnd := by
    rw [Full.walkTailStmt_eq]
    have hdisp' : ExS Gen.prog sSdl Full.dispatchChain .normal sCall := by
      simpa [sSdl, sDst, sSeg] using hdisp
    exact ExS.seq hEoi (ExS.seq hSos (ExS.seq hTr
      (ExS.seq hset6 (ExS.seq hinc2 (ExS.seq hbadSkip
        (ExS.seq hsetsdl (ExS.seq hdisp' hadd)))))))
  refine ⟨sEnd, htail, ?_, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · simpa [sEnd] using hl0Call
  · simpa [sEnd] using hl1Call
  · simpa [sEnd] using hl2Call
  · simp [sEnd]

/-! ### Generalized walk lift -/

theorem walk_success_exs_from (m : Mem) (bd ip size off : Nat) (d : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (st stF : JpegSt) (fuel : Nat)
    (H : WalkTraceSuccessG bd ip size d ro m fuel off st stF) :
    ∀ (sStart : State), StateAgree bd ip size off sStart → sStart.mem = m →
      sStart.locals 2 = some (.ptr ip 0) →
    ∃ s' blkF, ExS Gen.prog sStart Gen.ni_jpeg_header_walk_loop1 (.ret (some (.int i32 0))) s' ∧
      s'.mem = m.upd ip blkF ∧ s'.ro = false ∧
      jpegHeaderLoop fuel d size off st = .ok stF := by
  induction H with
  | seg m fuel off mk segLen st st' stF hs hf hloopEq ih ihRes =>
      intro sStart hsStart hmStart hl2Start
      obtain ⟨sFF, sM, sP, hFF, hFFl, hFFm, hFFro, hGe, hSet4, hMeq, hInc1,
        hlocalsP, hmemP, hroP, hagreeP, hguard⟩ :=
        prologue_parts_from m bd ip size off d ro sStart hro hm hsl hlen hs.hoff3
          hsStart hmStart hl2Start mk hs.hlt hs.hmark hs.hmk255
      obtain ⟨sEnd, htail, hagreeEnd, hmemEnd, hmemDEnd⟩ :=
        hs.run sP hagreeP hmemP
      have htail' : ExS Gen.prog sP Full.walkTailStmt .normal sEnd := by
        simpa [Full.walkTailStmt, Gen.ni_jpeg_header_walk_loop1] using htail
      have hbody : ExS Gen.prog sStart Full.walkBranchStmt .normal sEnd :=
        ExS.seq hFF (ExS.seq hGe (ExS.seq hSet4 (ExS.seq hInc1 htail')))
      have hfull : ExS Gen.prog sStart NANO.C.Proofs.walkOuterBody .normal sEnd := by
        dsimp [NANO.C.Proofs.walkOuterBody]
        exact ExS.ite hguard (truthy_boolVal true) hbody
      obtain ⟨sF, blkFF, hloopF, hmemF, hroF, hspecF⟩ :=
        ihRes (by rw [← hmemEnd]; exact hmemDEnd) sEnd hagreeEnd hmemEnd hagreeEnd.2.2.1
      have hmemF' : sF.mem = m.upd ip blkFF := by
        rw [hmemF]
        ext j
        by_cases hj : j = ip
        · subst j; simp [Mem.upd]
        · simp [Mem.upd, hj]
      have hloop : ExS Gen.prog sStart Gen.ni_jpeg_header_walk_loop1 (.ret (some (.int i32 0))) sF := by
        dsimp [Gen.ni_jpeg_header_walk_loop1]
        exact ExS.loop_next
          (by simpa [NANO.C.Proofs.walkOuterBody, Gen.ni_jpeg_header_walk_loop1] using hfull)
          (Or.inl rfl) ExS.skip
          (by simpa [Gen.ni_jpeg_header_walk_loop1] using hloopF)
      refine ⟨sF, blkFF, hloop, hmemF', hroF, ?_⟩
      · rw [hloopEq]
        exact hspecF
  | sos m fuel off mk st stF hs =>
      intro sStart hsStart hmStart hl2Start
      obtain ⟨sFF, sM, sP, hFF, hFFl, hFFm, hFFro, hGe, hSet4, hMeq, hInc1,
        hlocalsP, hmemP, hroP, hagreeP, hguard⟩ :=
        prologue_parts_from m bd ip size off d ro sStart hro hm hsl hlen hs.hoff3
          hsStart hmStart hl2Start mk hs.hlt hs.hmark hs.hmk255
      obtain ⟨sEnd, htail, hagreeEnd, hmemEnd, hmemDEnd⟩ :=
        hs.run sP hagreeP hmemP
      have htail' : ExS Gen.prog sP Full.walkTailStmt (.ret (some (.int i32 0))) sEnd := by
        simpa [Full.walkTailStmt, Gen.ni_jpeg_header_walk_loop1] using htail
      have hbody : ExS Gen.prog sStart Full.walkBranchStmt (.ret (some (.int i32 0))) sEnd :=
        ExS.seq hFF (ExS.seq hGe (ExS.seq hSet4 (ExS.seq hInc1 htail')))
      have hfull : ExS Gen.prog sStart NANO.C.Proofs.walkOuterBody (.ret (some (.int i32 0))) sEnd := by
        dsimp [NANO.C.Proofs.walkOuterBody]
        exact ExS.ite hguard (truthy_boolVal true) hbody
      have hloop : ExS Gen.prog sStart Gen.ni_jpeg_header_walk_loop1 (.ret (some (.int i32 0))) sEnd := by
        dsimp [Gen.ni_jpeg_header_walk_loop1]
        exact ExS.loop_ret (by
          simpa [NANO.C.Proofs.walkOuterBody, Gen.ni_jpeg_header_walk_loop1] using hfull)
      refine ⟨sEnd, hs.blkF, hloop, hmemEnd, hagreeEnd.2.2.2.2, hs.hloop⟩

theorem walk_body_success_exs_from (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (st stF : JpegSt) (fuel : Nat)
    (H : WalkTraceSuccessG bd ip size d ro m fuel 2 st stF) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 0))) s' ∧
      s'.mem = m.upd ip blkF ∧ s'.ro = false ∧
      jpegHeaderLoop fuel d size 2 st = .ok stF := by
  let s0 : State := ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
  let s1 : State := ⟨s0.locals.upd 3 (.int u64 2), m, false⟩
  have hs1 : StateAgree bd ip size 2 s1 := by
    simp [StateAgree, s1, s0, frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sL, blkF, hloop, hmem, hroL, hspec⟩ :=
    walk_success_exs_from m bd ip size 2 d ro hro hm hsl hlen st stF fuel
      H s1 hs1 (by simp [s1]) (by simp [s1, s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
  refine ⟨sL, blkF, ?_, hmem, hroL, hspec⟩
  dsimp [Gen.ni_jpeg_header_walk]
  exact ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
    (ExS.seq_ret (by simpa [s1] using hloop))

/-! ### DRI segment step -/

def dri_segment_ok (m : Mem) (bd ip size off segLen restart : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (hsl : size ≤ d.length) (hlen : d.length < U64MAX)
    (hinfo : m ip = some blk) (hblklen : blk.length = 3328)
    (hbdne : bd ≠ ip) (hr16 : restart < 65536)
    (hltoff : off + 1 < size) (hmark : byteAt d off = 221)
    (hnotTrunc : ¬ off + 3 > size)
    (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hseg2 : 2 ≤ segLen) (hseg16 : segLen < 65536)
    (hoff3 : off + 3 < U64MAX) (hoff4 : off + 4 < U64MAX)
    (hoffseg : off + 3 + segLen < U64MAX)
    (hval : rd16be d (off + 3) = restart) (hsdl2 : segLen - 2 = 2)
    (st : JpegSt) :
    WalkSegG bd ip size d ro m off 221 segLen st
      ({ st with restart := restart, haveRestart := true } : JpegSt) := by
  have hmk32 : (221 : Nat) < 4294967296 := by omega
  have hread : off + 3 ≤ d.length := by omega
  refine ⟨jbrPatch (jbrPatch blk 16 (encodeLE 2 restart)) 3322 (encodeLE 1 1),
    hltoff, hmark, by omega, by omega, by omega, hoff3, hnotTrunc, hSegLen, hnotBad,
    hseg2, hseg16, hoff4, hoffseg, ?_, ?_⟩
  · intro sP hagreeP hmemP
    have hagreePcopy := hagreeP
    rcases hagreeP with ⟨hl0P, hl1P, hl2P, hl3P, hl4P, hroP⟩
    let sSdl : State := ⟨((sP.locals.upd 6 (.int ⟨16, false⟩ segLen)).upd 3 (.int u64 (off + 3))).upd 7 (.int u64 2), sP.mem, false⟩
    have hmemSdl : sSdl.mem = m := by simp [sSdl, hmemP]
    have hl7Sdl : sSdl.locals 7 = some (.int u64 2) := by simp [sSdl]
    have hsdlEq : segLen - 2 = 2 := hsdl2
    obtain ⟨sCall, hDri, hlocalsCall, hroCallDri, hmemCall⟩ :=
      wDri_explicit sSdl bd ip (off + 3) restart d blk
        (by simpa [sSdl, hmemP] using hm) (by simpa [sSdl, hmemP] using hinfo) (by simp [sSdl])
        (by simpa [sSdl] using hl0P) (by simpa [sSdl] using hl2P)
        (by simp [sSdl]) hl7Sdl (by omega) hlen (by omega) hblklen hr16
        (by simpa [hsdl2] using hval)
    have hmarkerT : EvE Gen.prog sSdl NANO.C.Proofs.wDriExpr (boolVal true) := by
      have h := NANO.C.Proofs.w_marker_ev sSdl 221 (by simp [sSdl, hl4P]) 221 hmk32
        (decide (221 = 221)) rfl
      simpa [NANO.C.Proofs.wDriExpr] using h
    have hdqtF : EvE Gen.prog sSdl NANO.C.Proofs.wDqtExpr (boolVal false) :=
      NANO.C.Proofs.w_marker_ev sSdl 221 (by simp [sSdl, hl4P]) 219 hmk32 false (by norm_num)
    have hsofF : EvE Gen.prog sSdl NANO.C.Proofs.wSofExpr (boolVal false) :=
      NANO.C.Proofs.w_marker_ev sSdl 221 (by simp [sSdl, hl4P]) 192 hmk32 false (by norm_num)
    have hdhtF : EvE Gen.prog sSdl NANO.C.Proofs.wDhtExpr (boolVal false) :=
      NANO.C.Proofs.w_marker_ev sSdl 221 (by simp [sSdl, hl4P]) 196 hmk32 false (by norm_num)
    have hdisp : ExS Gen.prog sSdl Full.dispatchChain .normal sCall := by
      dsimp [Full.dispatchChain]
      exact ExS.ite hdqtF (truthy_boolVal false)
        (ExS.ite hsofF (truthy_boolVal false)
          (ExS.ite hdhtF (truthy_boolVal false)
            (ExS.ite hmarkerT (truthy_boolVal true) hDri)))
    obtain ⟨sEnd, htail, hagreeEnd, hmemEnd, hmemDEnd⟩ :=
      walkTail_of_dispatch_from m bd ip size off 221 segLen d ro hro hm hsl hlen
        hltoff hmark hnotTrunc hSegLen hnotBad hseg2 hseg16 hoff3 hoff4 hoffseg
        hmk32 (by omega) (by omega) (by omega) sP hagreePcopy hmemP
        sCall
        (by rw [hlocalsCall]; simpa [sSdl] using hl0P)
        (by rw [hlocalsCall]; simpa [sSdl] using hl1P)
        (by rw [hlocalsCall]; simpa [sSdl] using hl2P)
        (by rw [hlocalsCall]; simp [sSdl])
        (by rw [hlocalsCall]; simp [sSdl, hsdl2])
        (by rw [hroCallDri])
        (by simpa [hsdl2] using hdisp)
    refine ⟨sEnd, ?_, ?_, ?_, ?_⟩
    · simpa [jbrPatch] using htail
    · exact hagreeEnd
    · rw [hmemEnd, hmemCall, hmemSdl]
    · rw [hmemEnd, hmemCall, hmemSdl]
      simp [Mem.upd, hbdne, hm]
  · unfold jpegSeg
    rw [if_neg (by omega : ¬ off + 1 + 2 > size)]
    rw [hSegLen]
    rw [if_neg hnotBad]
    rw [if_neg (by omega : (221 : Nat) ≠ 219)]
    rw [if_neg (by omega : (221 : Nat) ≠ 192)]
    rw [if_neg (by omega : (221 : Nat) ≠ 196)]
    rw [if_pos rfl]
    rw [if_neg (by simp [hsdl2])]
    simp only [Res.bind_ok]
    rw [hval]
    simp [hsdl2]
    rw [show off + 1 + 2 + 2 = off + 3 + 2 by omega]
    simp [nextOffOf, hsdl2]
    rfl

/-! ### SOF segment step -/

def sof_segment_ok (m : Mem) (bd ip size off segLen : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (hsl : size ≤ d.length) (hlen : d.length < U64MAX)
    (hinfo : m ip = some blk) (hbdne : bd ≠ ip) (hblklen : blk.length = 3328)
    (hltoff : off + 1 < size) (hmark : byteAt d off = 192)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hseg2 : 2 ≤ segLen) (hseg16 : segLen < 65536)
    (hoff3 : off + 3 < U64MAX) (hoff4 : off + 4 < U64MAX)
    (hoffseg : off + 3 + segLen < U64MAX)
    (prec wid hgt ncomp chan : Nat) (id raw q : Nat → Nat)
    (hsdl6 : 6 ≤ segLen - 2)
    (hID : (d.drop (off + 3)).take 1 = [prec.toUInt8]) (hprec8 : prec < 256)
    (hhgt : rd16be d (off + 3 + 1) = hgt) (hhgt16 : hgt < 65536)
    (hwid : rd16be d (off + 3 + 3) = wid) (hwid16 : wid < 65536)
    (hnc : (d.drop (off + 3 + 5)).take 1 = [ncomp.toUInt8]) (hncomp8 : ncomp < 256)
    (hoff6 : off + 3 + 6 ≤ d.length)
    (hprecEq : prec = 8) (hwidNe : wid ≠ 0) (hhgtNe : hgt ≠ 0)
    (hncompVal : ncomp = 1 ∨ ncomp = 3)
    (hsdl23 : 6 + 3 * ncomp ≤ segLen - 2)
    (hcompLen : off + 3 + 6 + 3 * ncomp ≤ d.length)
    (hid8 : ∀ j, j < ncomp → id j < 256) (hraw8 : ∀ j, j < ncomp → raw j < 256)
    (hq8 : ∀ j, j < ncomp → q j < 256)
    (hId : ∀ j, j < ncomp → (d.drop (off + 3 + 6 + j * 3)).take 1 = [(id j).toUInt8])
    (hRaw : ∀ j, j < ncomp → (d.drop (off + 3 + 7 + j * 3)).take 1 = [(raw j).toUInt8])
    (hQ : ∀ j, j < ncomp → (d.drop (off + 3 + 8 + j * 3)).take 1 = [(q j).toUInt8])
    (hgood : ∀ j, j < ncomp → sfGood raw q j)
    (hchan : (blk.drop 18).take 1 = [chan.toUInt8]) (hchan8 : chan < 256)
    (st st' : JpegSt)
    (hspecSeg : jpegSeg d size 192 (off + 1) st = .ok (st', nextOffOf off segLen)) :
    WalkSegG bd ip size d ro m off 192 segLen st st' := by
  let sdl := segLen - 2
  let blkF := sof2FinalBlock
    (sfCompsFrom (sof2PrologueBlock blk prec hgt wid ncomp) ncomp id
      (fun j => raw j / 16) (fun j => raw j % 16) q)
    (sfMaxAcc 1 (fun j => raw j / 16) ncomp)
    (sfMaxAcc 1 (fun j => raw j % 16) ncomp) ncomp chan
  refine ⟨blkF, hltoff, hmark, by omega, by omega, by omega, hoff3, hnotTrunc,
    hSegLen, hnotBad, hseg2, hseg16, hoff4, hoffseg, ?_, hspecSeg⟩
  intro sP hagreeP hmemP
  have hagreePcopy := hagreeP
  rcases hagreeP with ⟨hl0P, hl1P, hl2P, hl3P, hl4P, hroP⟩
  let sSdl : State := ⟨((sP.locals.upd 6 (.int ⟨16, false⟩ segLen)).upd 3 (.int u64 (off + 3))).upd 7 (.int u64 sdl), sP.mem, false⟩
  obtain ⟨sF, hbody, hmemF, hroF, hl0F, hl1F, hl2F, hl3F⟩ :=
    ni_jpeg_header_sof_full_exs m bd ip (off + 3) sdl d blk false prec wid hgt ncomp chan id raw q rfl hm hinfo hbdne
      hlen hblklen hsdl6 hID hprec8 hhgt hhgt16 hwid hwid16 hnc hncomp8 hoff6
      hprecEq hwidNe hhgtNe hncompVal hsdl23 hcompLen hid8 hraw8 hq8 hId hRaw hQ hgood hchan hchan8
  let sCall : State := ⟨sSdl.locals.upd 8 (.int i32 0), sF.mem, false⟩
  have hargs : EvArgs Gen.prog sSdl [(.var 0), (.var 2), (.var 3), (.var 7)]
      [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 sdl] := by
    refine EvArgs.cons (EvE.var (by simp [sSdl, hl0P]))
      (EvArgs.cons (EvE.var (by simp [sSdl, hl2P]))
        (EvArgs.cons (EvE.var (by simp [sSdl]))
          (EvArgs.cons (EvE.var (by simp [sSdl, sdl])) EvArgs.nil)))
  have hb0 : ExS Gen.prog
      ⟨frameLocals Gen.ni_jpeg_header_sof.params
        [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 sdl], m, false⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 0))) sF := by
    change ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 sdl], m, false⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 0))) sF
    simpa [sSdl] using (by simpa [sdl] using hbody)
  have hcall0 : ExS Gen.prog sSdl
      (.call (some 8) 50 [(.var 0), (.var 2), (.var 3), (.var 7)]) .normal sCall := by
    have hc := ExS.call_dst (d := 8) (s' := sF) (v := .int i32 0) hargs
      (show Gen.prog 50 = some Gen.ni_jpeg_header_sof from rfl)
      (show Gen.ni_jpeg_header_sof.params.length = 4 from rfl)
      (by simpa [sSdl, hmemP] using hb0)
    simpa [sCall, sSdl, hmemP] using hc
  have hrcFalse : EvE Gen.prog sCall
      (.bin .ne (some i32) (.var 8) (.const (.int i32 0))) (boolVal false) := by
    have h := Full.w_rc_ne_ev sCall 0 (by simp [sCall]) (by omega) false (by norm_num)
    simpa using h
  have hcall : ExS Gen.prog sSdl Full.wSofCall .normal sCall := by
    dsimp [Full.wSofCall]
    exact ExS.seq hcall0 (ExS.ite hrcFalse (truthy_boolVal false) ExS.skip)
  have hmk32 : (192 : Nat) < 4294967296 := by omega
  have hdqtF : EvE Gen.prog sSdl NANO.C.Proofs.wDqtExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl 192 (by simp [sSdl, hl4P]) 219 hmk32 false (by norm_num)
  have hsofT : EvE Gen.prog sSdl NANO.C.Proofs.wSofExpr (boolVal true) := by
    have h := NANO.C.Proofs.w_marker_ev sSdl 192 (by simp [sSdl, hl4P]) 192 hmk32
      (decide (192 = 192)) rfl
    simpa [NANO.C.Proofs.wSofExpr] using h
  have hdisp : ExS Gen.prog sSdl Full.dispatchChain .normal sCall := by
    dsimp [Full.dispatchChain]
    exact ExS.ite hdqtF (truthy_boolVal false) (ExS.ite hsofT (truthy_boolVal true) hcall)
  obtain ⟨sEnd, htail, hagreeEnd, hmemEnd, _hroEnd⟩ :=
    walkTail_of_dispatch_from m bd ip size off 192 segLen d ro hro hm hsl hlen
      hltoff hmark hnotTrunc hSegLen hnotBad hseg2 hseg16 hoff3 hoff4 hoffseg
      hmk32 (by omega) (by omega) (by omega) sP hagreePcopy hmemP
      sCall
      (by simp [sCall, sSdl, hl0P])
      (by simp [sCall, sSdl, hl1P])
      (by simp [sCall, sSdl, hl2P])
      (by simp [sCall, sSdl])
      (by simp [sCall, sSdl, sdl])
      (by simp [sCall])
      hdisp
  refine ⟨sEnd, ?_, hagreeEnd, ?_, ?_⟩
  · simpa [blkF] using htail
  · rw [hmemEnd]
    simp [sCall, hmemF, sSdl, hmemP, blkF]
  · rw [hmemEnd]
    simp [sCall, hmemF, sSdl, hmemP, hbdne, hm, blkF]

/-! ### DHT segment step -/

def dht_segment_ok (m : Mem) (bd ip size off segLen : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (hsl : size ≤ d.length) (hlen : d.length < U64MAX)
    (hinfo : m ip = some blk) (hbdne : bd ≠ ip) (hblklen : blk.length = 3328)
    (hltoff : off + 1 < size) (hmark : byteAt d off = 196)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hseg2 : 2 ≤ segLen) (hseg16 : segLen < 65536)
    (hoff3 : off + 3 < U64MAX) (hoff4 : off + 4 < U64MAX)
    (hoffseg : off + 3 + segLen < U64MAX)
    (segs : List DhtSegInfo) (hsegs : dhtSegsGood d (off + 3) (segLen - 2) 0 segs)
    (st st' : JpegSt)
    (hspecSeg : jpegSeg d size 196 (off + 1) st = .ok (st', nextOffOf off segLen)) :
    WalkSegG bd ip size d ro m off 196 segLen st st' := by
  let sdl := segLen - 2
  let blkF := dhtSpecApply blk (d.drop (off + 3)) (dhtSegsApply [] segs)
  refine ⟨blkF, hltoff, hmark, by omega, by omega, by omega, hoff3, hnotTrunc,
    hSegLen, hnotBad, hseg2, hseg16, hoff4, hoffseg, ?_, hspecSeg⟩
  intro sP hagreeP hmemP
  have hinstDht : off + 3 + sdl ≤ d.length := by dsimp [sdl]; omega
  have hsdlDht : sdl < U64MAX := by dsimp [sdl]; omega
  have hoffsdlDht : off + 3 + sdl < U64MAX := by dsimp [sdl]; omega
  obtain ⟨sF, oF, blkF', hbody, hmIpF, hroF, hmemOther, hoF, hblkEq⟩ :=
    ni_jpeg_header_dht_exs m bd ip (off + 3) sdl d blk hm hlen
      hinstDht hsdlDht hoffsdlDht hinfo hblklen hbdne false rfl segs hsegs
  have ho0 : oF = .ret (some (.int i32 0)) := hoF
  have hblkFEq : blkF' = blkF := by rw [hblkEq]
  have hagreePcopy := hagreeP
  rcases hagreeP with ⟨hl0P, hl1P, hl2P, hl3P, hl4P, hroP⟩
  let sSdl : State := ⟨((sP.locals.upd 6 (.int ⟨16, false⟩ segLen)).upd 3 (.int u64 (off + 3))).upd 7 (.int u64 sdl), sP.mem, false⟩
  let sCall : State := ⟨sSdl.locals.upd 8 (.int i32 0), sF.mem, false⟩
  have hbody' : ExS Gen.prog
      ⟨frameLocals Gen.ni_jpeg_header_dht.params
        [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 sdl], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 0))) sF := by
    change ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 sdl], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 0))) sF
    simpa [ho0, sdl] using hbody
  have hargs : EvArgs Gen.prog sSdl [(.var 0), (.var 2), (.var 3), (.var 7)]
      [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 sdl] := by
    refine EvArgs.cons (EvE.var (by simp [sSdl, hl0P]))
      (EvArgs.cons (EvE.var (by simp [sSdl, hl2P]))
        (EvArgs.cons (EvE.var (by simp [sSdl]))
          (EvArgs.cons (EvE.var (by simp [sSdl, sdl])) EvArgs.nil)))
  have hcall0 : ExS Gen.prog sSdl
      (.call (some 8) 51 [(.var 0), (.var 2), (.var 3), (.var 7)]) .normal sCall := by
    have hc := ExS.call_dst (d := 8) (s' := sF) (v := .int i32 0) hargs
      (show Gen.prog 51 = some Gen.ni_jpeg_header_dht from rfl)
      (show Gen.ni_jpeg_header_dht.params.length = 4 from rfl)
      (by simpa [sSdl, hmemP] using hbody')
    simpa [sCall, sSdl, hmemP] using hc
  have hrcFalse : EvE Gen.prog sCall
      (.bin .ne (some i32) (.var 8) (.const (.int i32 0))) (boolVal false) := by
    have h := Full.w_rc_ne_ev sCall 0 (by simp [sCall]) (by omega) false (by norm_num)
    simpa using h
  have hcall : ExS Gen.prog sSdl Full.wDhtCall .normal sCall := by
    dsimp [Full.wDhtCall]
    exact ExS.seq hcall0 (ExS.ite hrcFalse (truthy_boolVal false) ExS.skip)
  have hmk32 : (196 : Nat) < 4294967296 := by omega
  have hdqtF : EvE Gen.prog sSdl NANO.C.Proofs.wDqtExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl 196 (by simp [sSdl, hl4P]) 219 hmk32 false (by norm_num)
  have hsofF : EvE Gen.prog sSdl NANO.C.Proofs.wSofExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl 196 (by simp [sSdl, hl4P]) 192 hmk32 false (by norm_num)
  have hdhtT : EvE Gen.prog sSdl NANO.C.Proofs.wDhtExpr (boolVal true) := by
    have h := NANO.C.Proofs.w_marker_ev sSdl 196 (by simp [sSdl, hl4P]) 196 hmk32
      (decide (196 = 196)) rfl
    simpa [NANO.C.Proofs.wDhtExpr] using h
  have hdisp : ExS Gen.prog sSdl Full.dispatchChain .normal sCall := by
    dsimp [Full.dispatchChain]
    exact ExS.ite hdqtF (truthy_boolVal false)
      (ExS.ite hsofF (truthy_boolVal false) (ExS.ite hdhtT (truthy_boolVal true) hcall))
  obtain ⟨sEnd, htail, hagreeEnd, hmemEnd, _hroEnd⟩ :=
    walkTail_of_dispatch_from m bd ip size off 196 segLen d ro hro hm hsl hlen
      hltoff hmark hnotTrunc hSegLen hnotBad hseg2 hseg16 hoff3 hoff4 hoffseg
      hmk32 (by omega) (by omega) (by omega) sP hagreePcopy hmemP
      sCall
      (by simp [sCall, sSdl, hl0P])
      (by simp [sCall, sSdl, hl1P])
      (by simp [sCall, sSdl, hl2P])
      (by simp [sCall, sSdl])
      (by simp [sCall, sSdl, sdl])
      (by simp [sCall])
      hdisp
  refine ⟨sEnd, htail, hagreeEnd, ?_, ?_⟩
  · rw [hmemEnd]
    change sF.mem = m.upd ip blkF
    rw [hblkFEq] at hmIpF
    ext j
    by_cases hj : j = ip
    · subst j
      rw [hmIpF]
      simp [Mem.upd]
    · simp [Mem.upd, hj, hmemOther j hj]
  · rw [hmemEnd]
    rw [hmemOther bd hbdne]
    exact hm

/-! ### DQT segment step -/

noncomputable def dqt_segment_ok (m : Mem) (bd ip size off segLen : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (hsl : size ≤ d.length) (hlen : d.length < U64MAX)
    (hinfo : m ip = some blk) (hbdne : bd ≠ ip) (hblklen : blk.length = 3328)
    (hltoff : off + 1 < size) (hmark : byteAt d off = 219)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hseg2 : 2 ≤ segLen) (hseg16 : segLen < 65536)
    (hoff3 : off + 3 < U64MAX) (hoff4 : off + 4 < U64MAX)
    (hoffseg : off + 3 + segLen < U64MAX)
    (st' : JpegSt)
    (hspecSeg : jpegSeg d size 219 (off + 1) ({} : JpegSt) = .ok (st', nextOffOf off segLen))
    (hDqtOk : ∃ stD, jpegDQT d (segLen - 2) (off + 3) ({} : JpegSt) = .ok stD) :
    WalkSegG bd ip size d ro m off 219 segLen ({} : JpegSt) st' := by
  classical
  let sdl := segLen - 2
  have hsdl64 : sdl + 65 < U64MAX := by dsimp [U64MAX, sdl] at hseg16 ⊢; omega
  have hinstDqt : off + 3 + sdl ≤ d.length := by dsimp [sdl]; omega
  let hcal := ni_jpeg_header_dqt_exs_long m bd ip (off + 3) sdl 3328 d blk
    (by omega) hm hlen hsdl64 hinstDqt hinfo hblklen hbdne false rfl
  let sF : State := Classical.choose hcal
  let hcal1 := Classical.choose_spec hcal
  let oF : Outcome := Classical.choose hcal1
  let hcal2 := Classical.choose_spec hcal1
  let blkF : List UInt8 := Classical.choose hcal2
  let hprops := Classical.choose_spec hcal2
  refine ⟨blkF, hltoff, hmark, by omega, by omega, by omega, hoff3, hnotTrunc,
    hSegLen, hnotBad, hseg2, hseg16, hoff4, hoffseg, ?_, hspecSeg⟩
  intro sP hagreeP hmemP
  have hagreePcopy := hagreeP
  rcases hagreeP with ⟨hl0P, hl1P, hl2P, hl3P, hl4P, hroP⟩
  rcases hprops with ⟨hbody0, hmIpF, hroF, hmemOther, hresF⟩
  have ho0 : oF = .ret (some (.int i32 0)) := by
    rcases hresF with ⟨h0, _⟩ | ⟨e, he, hDqtErr⟩
    · exact h0
    · rcases hDqtOk with ⟨stD, hstD⟩
      have hDqtErr' : jpegDQT d (segLen - 2) (off + 3) ({} : JpegSt) = .error e := by
        simpa [sdl] using hDqtErr
      rw [hstD] at hDqtErr'
      simp at hDqtErr' 
  have hbody : ExS Gen.prog
      ⟨frameLocals Gen.ni_jpeg_header_dqt.params
        [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 sdl], m, false⟩
      Gen.ni_jpeg_header_dqt.body (.ret (some (.int i32 0))) sF := by
    have hparams : Gen.ni_jpeg_header_dqt.params = [0, 1, 2, 3] := rfl
    rw [hparams]
    have hbody0' : ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int dqU64 (off + 3), .int dqU64 (segLen - 2)], m, false⟩
        Gen.ni_jpeg_header_dqt.body oF sF := by
      simpa [oF, sF, sdl] using hbody0
    simpa [ho0] using hbody0'
  let sSdl : State := ⟨((sP.locals.upd 6 (.int ⟨16, false⟩ segLen)).upd 3 (.int u64 (off + 3))).upd 7 (.int u64 sdl), sP.mem, false⟩
  let sCall : State := ⟨sSdl.locals.upd 8 (.int i32 0), sF.mem, false⟩
  have hargs : EvArgs Gen.prog sSdl [(.var 0), (.var 2), (.var 3), (.var 7)]
      [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 sdl] := by
    refine EvArgs.cons (EvE.var (by simp [sSdl, hl0P]))
      (EvArgs.cons (EvE.var (by simp [sSdl, hl2P]))
        (EvArgs.cons (EvE.var (by simp [sSdl]))
          (EvArgs.cons (EvE.var (by simp [sSdl, sdl])) EvArgs.nil)))
  have hcall0 : ExS Gen.prog sSdl
      (.call (some 8) 49 [(.var 0), (.var 2), (.var 3), (.var 7)]) .normal sCall := by
    have hc := ExS.call_dst (d := 8) (s' := sF) (v := .int i32 0) hargs
      (show Gen.prog 49 = some Gen.ni_jpeg_header_dqt from rfl)
      (show Gen.ni_jpeg_header_dqt.params.length = 4 from rfl)
      (by simpa [sSdl, hmemP] using hbody)
    simpa [sCall, sSdl, hmemP] using hc
  have hrcFalse : EvE Gen.prog sCall
      (.bin .ne (some i32) (.var 8) (.const (.int i32 0))) (boolVal false) := by
    have h := Full.w_rc_ne_ev sCall 0 (by simp [sCall]) (by omega) false (by norm_num)
    simpa using h
  have hcall : ExS Gen.prog sSdl Full.wDqtCall .normal sCall := by
    dsimp [Full.wDqtCall]
    exact ExS.seq hcall0 (ExS.ite hrcFalse (truthy_boolVal false) ExS.skip)
  have hmk32 : (219 : Nat) < 4294967296 := by omega
  have hdqtT : EvE Gen.prog sSdl NANO.C.Proofs.wDqtExpr (boolVal true) := by
    have h := NANO.C.Proofs.w_marker_ev sSdl 219 (by simp [sSdl, hl4P]) 219 hmk32
      (decide (219 = 219)) rfl
    simpa [NANO.C.Proofs.wDqtExpr] using h
  have hdisp : ExS Gen.prog sSdl Full.dispatchChain .normal sCall := by
    dsimp [Full.dispatchChain]
    exact ExS.ite hdqtT (truthy_boolVal true) hcall
  obtain ⟨sEnd, htail, hagreeEnd, hmemEnd, _hroEnd⟩ :=
    walkTail_of_dispatch_from m bd ip size off 219 segLen d ro hro hm hsl hlen
      hltoff hmark hnotTrunc hSegLen hnotBad hseg2 hseg16 hoff3 hoff4 hoffseg
      hmk32 (by omega) (by omega) (by omega) sP hagreePcopy hmemP
      sCall
      (by simp [sCall, sSdl, hl0P])
      (by simp [sCall, sSdl, hl1P])
      (by simp [sCall, sSdl, hl2P])
      (by simp [sCall, sSdl])
      (by simp [sCall, sSdl, sdl])
      (by simp [sCall])
      hdisp
  refine ⟨sEnd, htail, hagreeEnd, ?_, ?_⟩
  · rw [hmemEnd]
    change sF.mem = m.upd ip blkF
    have h1 : sF.mem ip = some blkF := by simpa [sF, blkF] using hmIpF
    have h2 : ∀ j, j ≠ ip → sF.mem j = m j := by simpa [sF] using hmemOther
    funext j
    by_cases hj : j = ip
    · subst j
      simp [Mem.upd, h1]
    · simp [Mem.upd, hj, h2 j hj]
  · rw [hmemEnd]
    rw [hmemOther bd hbdne]
    exact hm

/-! ### Final header lift from a relaxed success trace -/

theorem ni_jpeg_header_exs_ok_of_trace (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hdr : JpegHdr)
    (hspec : jpegHeader size d = .ok hdr)
    (hsize4 : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (stF : JpegSt) (fuel : Nat)
    (H : WalkTraceSuccessG bd ip size d ro m fuel 2 ({} : JpegSt) stF) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 0))) s' ∧
      s'.mem = m.upd ip blkF ∧ jpegHeader size d = .ok hdr := by
  classical
  obtain ⟨sL, blkF, hwalk, hmem, hroL, hspecLoop⟩ :=
    walk_body_success_exs_from m bd ip size d ro hro hm hsl hlen
      ({} : JpegSt) stF fuel H
  let s0 : State := ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
  have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s0.locals 1 = some (.int u64 size) := rfl
  have hl2 : s0.locals 2 = some (.ptr ip 0) := rfl
  have hdne : d ≠ [] := by cases d with
    | nil => simp at hsl; omega
    | cons x xs => simp
  have h1lt : 1 < d.length := by omega
  have hld0 : EvE Gen.prog s0
      (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1)))
      (.int u32 255) := by
    have hp : EvE Gen.prog s0 (.index (.var 0) (.const (.int i32 0)) 1) (.ptr bd 0) := by
      refine EvE.index (EvE.var hl0) (EvE.const _) ?_
      simp [s0, ptrAdd, IntTy.toInt, hm, hdne]
    have hb : EvE Gen.prog s0
        (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))
        (.int ⟨8, false⟩ 255) := by
      have hb' := EvE.load hp (load_u8_at s0.mem bd 0 d hm (by omega))
      simpa [hd0] using hb'
    exact EvE.cast hb (by simp [evalCast, IntTy.modulus,
      show 255 < 4294967296 by omega])
  have hld1 : EvE Gen.prog s0
      (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1)))
      (.int u32 216) := by
    have hp : EvE Gen.prog s0 (.index (.var 0) (.const (.int i32 1)) 1) (.ptr bd 1) := by
      refine EvE.index (EvE.var hl0) (EvE.const _) ?_
      simp [s0, ptrAdd, IntTy.toInt, hm, h1lt, hdne, show 1 + 1 ≤ d.length by omega]
    have hb : EvE Gen.prog s0
        (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))
        (.int ⟨8, false⟩ 216) := by
      have hb' := EvE.load hp (load_u8_at s0.mem bd 1 d hm h1lt)
      simpa [hd1] using hb'
    exact EvE.cast hb (by simp [evalCast, IntTy.modulus,
      show 216 < 4294967296 by omega])
  have hne0 : EvE Gen.prog s0
      (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1)))
        (.const (.int u32 255))) (boolVal false) :=
    EvE.bin hld0 (EvE.const _) (by rw [bin_u32_ne]; simp)
  have hne1 : EvE Gen.prog s0
      (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1)))
        (.const (.int u32 216))) (boolVal false) :=
    EvE.bin hld1 (EvE.const _) (by rw [bin_u32_ne]; simp)
  have hszF : EvE Gen.prog s0
      (.bin .lt (some u64) (.var 1) (.cast u64 (.const (.int u32 4)))) (boolVal false) := by
    have hc : EvE Gen.prog s0 (.cast u64 (.const (.int u32 4))) (.int u64 4) :=
      EvE.cast (EvE.const _) (u32_u64_cast 4 (by omega))
    have h := EvE.bin (EvE.var hl1) hc (by rw [bin_u64_lt])
    rw [show decide (size < 4) = false from decide_eq_false (by omega)] at h
    exact h
  have hNull0 : EvE Gen.prog s0 (.bin .eq none (.var 0) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl0) (EvE.const _) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  have hNull2 : EvE Gen.prog s0 (.bin .eq none (.var 2) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl2) (EvE.const _) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  have hNotNull : EvE Gen.prog s0
      (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
      (boolVal false) := EvE.lor_false hNull0 (truthy_boolVal false) hNull2 (truthy_boolVal false)
  have hnoNull : ExS Gen.prog s0
      (.ite (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
        (.ret (some (.const (.int i32 1)))) .skip) .normal s0 :=
    ExS.ite hNotNull (truthy_boolVal false) ExS.skip
  have hgate : EvE Gen.prog s0
      (.lor (.lor (.bin .lt (some u64) (.var 1) (.cast u64 (.const (.int u32 4))))
                  (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))) (.const (.int u32 255))))
              (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))) (.const (.int u32 216))))
      (boolVal false) :=
    EvE.lor_false (EvE.lor_false hszF (truthy_boolVal false) hne0 (truthy_boolVal false))
      (truthy_boolVal false) hne1 (truthy_boolVal false)
  have hcall : ExS Gen.prog s0 (.call (some 3) 53 [(.var 0), (.var 1), (.var 2)]) .normal
      ⟨s0.locals.upd 3 (.int i32 0), sL.mem, false⟩ := by
    exact ExS.call_dst (s' := sL) (v := .int i32 0)
      (EvArgs.cons (EvE.var hl0) (EvArgs.cons (EvE.var hl1) (EvArgs.cons (EvE.var hl2) EvArgs.nil)))
      (show Gen.prog 53 = some Gen.ni_jpeg_header_walk from rfl)
      (show Gen.ni_jpeg_header_walk.params.length = 3 from rfl)
      (by simpa [s0, Gen.ni_jpeg_header_walk] using hwalk)
  refine ⟨⟨s0.locals.upd 3 (.int i32 0), sL.mem, false⟩, blkF, ?_, hmem, ?_⟩
  · dsimp [Gen.ni_jpeg_header]
    exact ExS.seq hnoNull (ExS.seq
      (ExS.ite hgate (truthy_boolVal false) ExS.skip)
      (ExS.seq hcall (ExS.ret (EvE.var rfl))))
  · exact hspec

theorem ni_jpeg_header_exs_ok (m : Mem) (bd ip size off segLen nscan sofN : Nat)
    (d blk : List UInt8) (compId sel sofIdx qIdx : Nat → Nat) (sofIds : List Nat)
    (width height channels restart : Nat) (haveRestart : Bool) (ro : Bool)
    (hro : ro = false)
    (hm : m bd = some d) (hsl : size ≤ d.length)
    (hdlen : d.length < U64MAX) (hsize64 : size < U64MAX) (hoff64 : off < U64MAX)
    (hseg : rd16be d (off + 1) = segLen) (hseg64 : (off + 1) + segLen < U64MAX)
    (hinfo : m ip = some blk) (hlen : blk.length = 3328)
    (hwslice : (blk.drop 8).take 4 = encodeLE 4 width) (hw32 : width < 4294967296)
    (hhslice : (blk.drop 12).take 4 = encodeLE 4 height) (hh32 : height < 4294967296)
    (hchslice : (blk.drop 18).take 1 = [channels.toUInt8]) (hch8 : channels < 256)
    (hnsslice : (d.drop ((off + 1) + 2)).take 1 = [nscan.toUInt8]) (hns8 : nscan < 256)
    (hnsCh : nscan = channels) (hbdne : bd ≠ ip)
    (hcnt : (blk.drop 22).take 1 = [sofN.toUInt8]) (hsofN8 : sofN < 256)
    (hids : ∀ j, j < sofN → (blk.drop (23 + j)).take 1 = [(sofIds.getD j 0).toUInt8])
    (hids8 : ∀ j, sofIds.getD j 0 < 256)
    (hFindAt : ∀ j, j < nscan → sofIds.getD (sofIdx j) 0 = compId j)
    (hFindBefore : ∀ j t, j < nscan → t < sofIdx j → sofIds.getD t 0 ≠ compId j)
    (hSofIdx : ∀ j, j < nscan → sofIdx j < sofN)
    (hSofIdx255 : ∀ j, j < nscan → sofIdx j ≠ 255)
    (htd3 : ∀ j, j < nscan → sel j / 16 ≤ 3)
    (hta3 : ∀ j, j < nscan → sel j % 16 ≤ 3)
    (hHuffD : ∀ j, j < nscan → (blk.drop (295 + sel j / 16)).take 1 = [(1 : Nat).toUInt8])
    (hHuffA : ∀ j, j < nscan → (blk.drop (295 + 4 + sel j % 16)).take 1 = [(1 : Nat).toUInt8])
    (hQIdx : ∀ j, j < nscan → (blk.drop (32 + sofIdx j)).take 1 = [(qIdx j).toUInt8])
    (hqIdx8 : ∀ j, j < nscan → qIdx j < 256)
    (hQuant : ∀ j, j < nscan → (blk.drop (35 + qIdx j)).take 1 = [(1 : Nat).toUInt8])
    (hrSlice : (blk.drop 16).take 2 = encodeLE 2 restart) (hr16 : restart < 65536)
    (hhrSlice : (blk.drop 3322).take 1 = [((if haveRestart then 1 else 0 : Nat)).toUInt8])
  (hcase :
    (off + 1) + 2 ≤ size ∧ (off + 1) + 2 + segLen < U64MAX ∧
    (6 ≤ segLen ∧ (off + 1) + segLen ≤ size) ∧ width ≠ 0 ∧ height ≠ 0 ∧
    (channels = 1 ∨ channels = 3) ∧ nscan ≤ 7 ∧ nscan ≤ 3 ∧
    (1 + nscan * 2 + 3 ≤ segLen - 2) ∧
    (∀ j, j < nscan → (d.drop ((off + 1) + 2 + 1 + j * 2)).take 1 = [(compId j).toUInt8]) ∧
    (∀ j, j < nscan → (d.drop ((off + 1) + 2 + 2 + j * 2)).take 1 = [(sel j).toUInt8]) ∧
    (∀ j, j < nscan → compId j < 256) ∧ (∀ j, j < nscan → sel j < 256) ∧
    (∀ j, j < nscan → (off + 1) + 2 + 1 + j * 2 < U64MAX) ∧
    (∀ j, j < nscan → (off + 1) + 2 + 2 + j * 2 < U64MAX) ∧
    (∀ j, j < nscan → (off + 1) + 2 + 3 + j * 2 ≤ d.length) ∧
    ((off + 1) + 2 + 1 + nscan * 2 + 2 < U64MAX) ∧
    (d.drop ((off + 1) + 2 + 1 + nscan * 2)).take 1 = [(0 : Nat).toUInt8] ∧
    (d.drop ((off + 1) + 2 + 2 + nscan * 2)).take 1 = [(63 : Nat).toUInt8] ∧
    (d.drop ((off + 1) + 2 + 3 + nscan * 2)).take 1 = [(0 : Nat).toUInt8] ∧
    (off + 1) + 2 + 4 + nscan * 2 ≤ d.length ∧
    (haveRestart = false ∨ restart = 0) ∧
    (off + 1) + 2 + (segLen - 2) < U64MAX ∧ 2 ≤ segLen)
    (st stF : JpegSt) (fuel : Nat) (hfuel : 0 < fuel)
    (hlt : off + 1 < size) (hmark : byteAt d off = 218)
    (hnotFF : ¬ byteAt d off = 255 ∧ ¬ byteAt d off = 217)
    (hoff3 : off + 3 < U64MAX)
    (hspecSos : jpegSOS d size (off + 1) st = .ok stF)
    (hspecLoop : jpegHeaderLoop fuel d size off st = .ok stF)
    (hdr : JpegHdr) (hspec : jpegHeader size d = .ok hdr)
    (hsize4 : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (hoff_eq : off = 2) :

    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 0))) s' ∧
      s'.mem = m.upd ip blkF ∧ jpegHeader size d = .ok hdr := by
  classical
  exact Success.ni_jpeg_header_sos_success_exs m bd ip size off segLen nscan sofN d blk compId sel sofIdx qIdx sofIds width height channels restart haveRestart ro hro hm hsl hdlen hsize64 hoff64 hseg hseg64 hinfo hlen hwslice hw32 hhslice hh32 hchslice hch8 hnsslice hns8 hnsCh hbdne hcnt hsofN8 hids hids8 hFindAt hFindBefore hSofIdx hSofIdx255 htd3 hta3 hHuffD hHuffA hQIdx hqIdx8 hQuant hrSlice hr16 hhrSlice hcase st stF fuel hfuel hlt hmark hnotFF hoff3 hspecSos hspecLoop hdr hspec hsize4 hd0 hd1 hoff_eq

end NANO.C.Proofs.SuccessFull

#print axioms NANO.C.Proofs.SuccessFull.ni_jpeg_header_exs_ok_of_trace
#print axioms NANO.C.Proofs.SuccessFull.ni_jpeg_header_exs_ok
#print axioms NANO.C.Proofs.SuccessFull.sof_segment_ok
#print axioms NANO.C.Proofs.SuccessFull.dht_segment_ok
#print axioms NANO.C.Proofs.SuccessFull.dqt_segment_ok
