/-
  Relaxed marker-walk traces: the callee of a SOF/DHT segment may update the
  info block, so the post-memory is `m.upd ip blkF` instead of `m`.  This
  removes the `sEnd.mem = m` restriction that blocked the post-store gates
  (SOF 22/6/23 and DHT 27/28).  A relaxed trace records the final info block
  and a `SofPost` / `DhtPost` relation tying it to the segment spec state.
  The top lift only assumes unrelated blocks are preserved and the info block
  equals the spec state; no `WalkTrace` hypothesis and no callee witness
  remain in the specialized theorems at the end of this file.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Mono
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderDqt
import NANO.C.Proofs.NiJpegHeaderSof
import NANO.C.Proofs.NiJpegHeaderSofLoop2
import NANO.C.Proofs.NiJpegHeaderSofTop2
import NANO.C.Proofs.NiJpegHeaderSofTop3
import NANO.C.Proofs.NiJpegHeaderDht
import NANO.C.Proofs.NiJpegHeaderDhtLoop
import NANO.C.Proofs.NiJpegHeaderDhtValues
import NANO.C.Proofs.NiJpegHeaderDhtMinMax
import NANO.C.Proofs.NiJpegHeaderDhtFull
import NANO.C.Proofs.NiJpegHeaderDhtSegment
import NANO.C.Proofs.NiJpegHeaderDhtTop3
import NANO.C.Proofs.NiJpegHeaderSos
import NANO.C.Proofs.NiJpegHeaderSosFull
import NANO.C.Proofs.NiJpegHeaderSosLoop
import NANO.C.Proofs.NiJpegHeaderSosTop2
import NANO.C.Proofs.NiJpegHeaderSosTop3
import NANO.C.Proofs.NiJpegHeaderWalk
import NANO.C.Proofs.NiJpegHeaderWalk2
import NANO.C.Proofs.NiJpegHeaderWalk3
import NANO.C.Proofs.NiJpegHeaderWalkFull
import NANO.C.Proofs.NiJpegHeaderWalkSegments
import NANO.C.Proofs.NiJpegHeaderWalkErrors

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.deprecated false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs.Full
open NANO NANO.C

/-! ### Segment post relations -/

/-- The info block after the SOF prologue stores: the four fields written by
    `sof2Prologue` into the original block `blk`. -/
def SofPost (blk blkF : List UInt8) (prec hgt wid ncomp : Nat) : Prop :=
  blkF = NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp

/-- The info block after the DHT bits-copy loop: the 16 code-length bytes
    written by `ni_jpeg_header_dht_loop0` into the original block `blk`. -/
def DhtPost (blk blkF : List UInt8) (d : List UInt8) (idx base : Nat) : Prop :=
  blkF = NANO.C.Proofs.dhtBitsWrite blk d idx base

/-! ### Relaxed per-iteration trace -/

/-- A relaxed trace of one `loop1` iteration.  The only difference from
    `WalkTrace` is that the callee's final memory is `m.upd ip blkF` (instead
    of `m`); `ofTrace` lifts the non-writing branches. -/
inductive WalkTraceRelaxed (bd ip size : Nat) (d : List UInt8) (ro : Bool)
    (m : Mem) (fuel off : Nat) (st : JpegSt) (code : Nat) where
  | ofTrace : WalkTrace bd ip size d ro m fuel off st code →
      WalkTraceRelaxed bd ip size d ro m fuel off st code
  | step : ∀ (kind mk : Nat) (sEnd : State) (o : Outcome) (blkF : List UInt8),
      off + 1 < size → byteAt d off = mk → mk ≠ 255 → 0 < fuel →
      (kind = 32 → size ≤ off) → (kind = 32 → mk = 217) →
      ExS Gen.prog (stateAfterPrologue bd ip size off m ro mk) walkTailStmt o sEnd →
      sEnd.mem = m.upd ip blkF → sEnd.ro = false →
      ((o = .normal ∧ code = 32 ∧ kind = 32) ∨ o = .ret (some (.int i32 code))) →
      jpegHeaderLoop fuel d size off st = .error code →
      WalkTraceRelaxed bd ip size d ro m fuel off st code

private theorem mem_of_upd_eq_self (m : Mem) (ip : Nat) (blkF : List UInt8)
    (hinfo : m ip = some blkF) : m.upd ip blkF = m := by
  ext j
  by_cases hj : j = ip
  · subst j
    simp [Mem.upd, hinfo]
  · simp [Mem.upd, hj]

/-! ### Relaxed loop lift -/

theorem walk_loop_exs_relaxed (m : Mem) (bd ip size off : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (blk0 : List UInt8) (hinfo : m ip = some blk0)
    (st : JpegSt) (fuel code : Nat)
    (H : WalkTraceRelaxed bd ip size d ro m fuel off st code) :
    ∃ s' o blkF, ExS Gen.prog (is0 bd ip size off m ro)
      Gen.ni_jpeg_header_walk_loop1 o s' ∧
      s'.mem = m.upd ip blkF ∧ s'.ro = false ∧
      ((o = .normal ∧ code = 32) ∨ o = .ret (some (.int i32 code))) ∧
      jpegHeaderLoop fuel d size off st = .error code := by
  cases H with
  | ofTrace HT =>
      obtain ⟨s', o, hloop, hm', hroF, ho, hspec⟩ :=
        walk_loop_exs m bd ip size off d ro hro hm hsl hlen hoff3 st fuel code HT
      refine ⟨s', o, blk0, hloop, ?_, hroF, ho, hspec⟩
      rw [hm']
      exact (mem_of_upd_eq_self m ip blk0 hinfo).symm
  | step kind mk sEnd o blkF hlt hmark hmk255 hf
      hkindge hkindeoi htail hmem hroT ho hspec =>
    by_cases hk32 : kind = 32
    · have htriv : size ≤ off ∨ byteAt d off = 217 := by
        by_cases hge : size ≤ off
        · exact Or.inl hge
        · exact Or.inr (by have := hkindeoi hk32; simpa [hmark] using this)
      rcases htriv with hge | heoi
      · obtain ⟨s', oo, hloop, hm', hroF, hoo, hspec'⟩ :=
          NANO.C.Proofs.walk_loop_exs m bd ip size off d ro hro hm hsl hlen hoff3 st fuel 32
            (NANO.C.Proofs.WalkTrace.off_ge m fuel off st hge)
        have hcode32 : code = 32 := by
          have heq : (.error 32 : Except Nat JpegSt) = .error code := by rw [← hspec', hspec]
          simpa using heq.symm
        subst code
        refine ⟨s', oo, blk0, hloop, ?_, hroF, hoo, hspec'⟩
        rw [hm']
        exact (mem_of_upd_eq_self m ip blk0 hinfo).symm
      · obtain ⟨s', oo, hloop, hm', hroF, hoo, hspec'⟩ :=
          NANO.C.Proofs.walk_loop_exs m bd ip size off d ro hro hm hsl hlen hoff3 st fuel 32
            (NANO.C.Proofs.WalkTrace.eoi m fuel off st hlt heoi)
        have hcode32 : code = 32 := by
          have heq : (.error 32 : Except Nat JpegSt) = .error code := by rw [← hspec', hspec]
          simpa using heq.symm
        subst code
        refine ⟨s', oo, blk0, hloop, ?_, hroF, hoo, hspec'⟩
        rw [hm']
        exact (mem_of_upd_eq_self m ip blk0 hinfo).symm
    · obtain ⟨sFF, sMloc, hFF, hFFl, hFFm, hFFro, hGe, hSet4, hMeq, hInc1, hguard⟩ :=
        prologue_parts m bd ip size off d ro hro hm hsl hlen hoff3 mk hlt hmark hmk255
      have htail' : ExS Gen.prog (stateAfterPrologue bd ip size off m ro mk) walkTailStmt o sEnd := by
        simpa [walkTailStmt, Gen.ni_jpeg_header_walk_loop1] using htail
      have hbody : ExS Gen.prog (is0 bd ip size off m ro) walkBranchStmt o sEnd :=
        ExS.seq hFF (ExS.seq hGe (ExS.seq hSet4 (ExS.seq hInc1 htail')))
      have hfull : ExS Gen.prog (is0 bd ip size off m ro) walkOuterBody o sEnd := by
        dsimp [NANO.C.Proofs.walkOuterBody]
        exact ExS.ite hguard (truthy_boolVal true) hbody
      rcases ho with hoL | hoR
      · rcases hoL with ⟨hoN, hc32, hk⟩
        exfalso
        exact hk32 hk
      · subst o
        have hloop : ExS Gen.prog (is0 bd ip size off m ro) Gen.ni_jpeg_header_walk_loop1
            (.ret (some (.int i32 code))) sEnd := by
          dsimp [Gen.ni_jpeg_header_walk_loop1]
          exact ExS.loop_ret (by
            simpa [NANO.C.Proofs.walkOuterBody, Gen.ni_jpeg_header_walk_loop1] using hfull)
        exact ⟨sEnd, .ret (some (.int i32 code)), blkF, hloop, hmem, hroT, Or.inr rfl, hspec⟩

/-! ### Relaxed top lift -/

theorem ni_jpeg_header_exs_of_walk_relaxed (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (blk0 : List UInt8) (hinfo : m ip = some blk0)
    (code : Nat)
    (H : WalkTraceRelaxed bd ip size d ro m (size + 1) 2 ({} : JpegSt) code)
    (hspec : jpegHeader size d = .error code)
    (hsize : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 code))) s' ∧
      s'.mem = m.upd ip blkF ∧ jpegHeader size d = .error code := by
  have hoff3 : 2 + 3 < U64MAX := by norm_num [U64MAX]
  obtain ⟨sL, o, blkF, hloop, hmF, hroF, ho, hspecL⟩ :=
    walk_loop_exs_relaxed m bd ip size 2 d ro hro hm hsl hlen hoff3 blk0 hinfo
      ({} : JpegSt) (size + 1) code H
  have hwalk : ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 code))) sL := by
    dsimp [Gen.ni_jpeg_header_walk]
    rcases ho with ho | ho
    · rcases ho with ⟨hoN, hc32⟩
      subst o
      rw [hc32]
      exact ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
        (ExS.seq (by simpa [is0, hro] using hloop) (ExS.ret (EvE.const _)))
    · subst o
      exact ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
        (ExS.seq_ret (by simpa [is0, hro] using hloop))
  let s0 : State := ⟨frameLocals [0, 1, 2]
    [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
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
    have hb : EvE Gen.prog s0 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))
        (.int u8 255) := by
      have hb' := EvE.load hp (load_u8_at m bd 0 d hm (by omega))
      simpa [hd0] using hb'
    exact EvE.cast hb (by simp [evalCast, IntTy.modulus,
      show 255 < 4294967296 by omega])
  have hld1 : EvE Gen.prog s0
      (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1)))
      (.int u32 216) := by
    have hp : EvE Gen.prog s0 (.index (.var 0) (.const (.int i32 1)) 1) (.ptr bd 1) := by
      refine EvE.index (EvE.var hl0) (EvE.const _) ?_
      simp [s0, ptrAdd, IntTy.toInt, hm, h1lt, hdne, show 1 + 1 ≤ d.length by omega]
    have hb : EvE Gen.prog s0 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))
        (.int u8 216) := by
      have hb' := EvE.load hp (load_u8_at m bd 1 d hm h1lt)
      simpa [hd1] using hb'
    exact EvE.cast hb (by simp [evalCast, IntTy.modulus,
      show 216 < 4294967296 by omega])
  have hne0 : EvE Gen.prog s0
      (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))) (.const (.int u32 255)))
      (boolVal false) := EvE.bin hld0 (EvE.const _) (by rw [bin_u32_ne]; simp)
  have hne1 : EvE Gen.prog s0
      (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))) (.const (.int u32 216)))
      (boolVal false) := EvE.bin hld1 (EvE.const _) (by rw [bin_u32_ne]; simp)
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
      ⟨s0.locals.upd 3 (.int i32 code), sL.mem, ro⟩ := by
    exact ExS.call_dst (s' := sL) (v := .int i32 code)
      (EvArgs.cons (EvE.var hl0) (EvArgs.cons (EvE.var hl1) (EvArgs.cons (EvE.var hl2) EvArgs.nil)))
      (show Gen.prog 53 = some Gen.ni_jpeg_header_walk from rfl)
      (show Gen.ni_jpeg_header_walk.params.length = 3 from rfl)
      (by simpa [s0, hro, Gen.ni_jpeg_header_walk] using hwalk)
  refine ⟨⟨s0.locals.upd 3 (.int i32 code), sL.mem, ro⟩, blkF, ?_, ?_, hspec⟩
  · dsimp [Gen.ni_jpeg_header]
    exact ExS.seq hnoNull (ExS.seq
      (ExS.ite hgate (truthy_boolVal false) ExS.skip)
      (ExS.seq hcall (ExS.ret (EvE.var rfl))))
  · simpa using hmF

noncomputable def walkTrace_sof_relaxed (m : Mem) (bd ip size off mk segLen e : Nat) (d : List UInt8) (ro : Bool)
    (blkF : List UInt8)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (hoff4 : off + 4 < U64MAX) (hoffseg : off + 3 + segLen < U64MAX)
    (fuel : Nat) (hfuel : 0 < fuel) (st : JpegSt)
    (hlt : off + 1 < size) (hmark : byteAt d off = mk)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hmkval : mk = 192)
    (he0 : e ≠ 0) (he31 : e < 2147483648) (he32 : e ≠ 32)
    (hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 e))) sF ∧
      sF.mem = m.upd ip blkF ∧ sF.ro = false)
    (hspecSeg : jpegSeg d size mk (off + 1) st = .error e) :
    WalkTraceRelaxed bd ip size d ro m fuel off st e := by
  let sP : State := stateAfterPrologue bd ip size off m ro mk
  let sSeg : State := ⟨sP.locals.upd 6 (.int u16 segLen), m, false⟩
  let sDst : State := ⟨sSeg.locals.upd 3 (.int u64 (off + 3)), m, false⟩
  let sSdl : State := ⟨sDst.locals.upd 7 (.int u64 (segLen - 2)), m, false⟩
  dsimp [U64MAX] at hlen hoff3
  have hmk32 : mk < 4294967296 := by
    rw [← hmark]
    have := byteAt_lt d off
    omega
  have hmk255 : mk ≠ 255 := by omega
  have hmk217 : mk ≠ 217 := by omega
  have hmk218 : mk ≠ 218 := by omega
  have hseg16 : segLen < 65536 := by
    rw [← hSegLen]
    exact rd16be_lt d (off + 1)
  have hseg2 : 2 ≤ segLen := by omega
  have hoff3le : off + 3 ≤ d.length := by omega
  have hread : off + 1 + 2 ≤ d.length := by simpa [Nat.add_assoc] using hoff3le
  have hmemP : sP.mem bd = some d := by simpa [sP, stateAfterPrologue, is0] using hm
  have hl0P : sP.locals 0 = some (.ptr bd 0) := by rfl
  have hl1P : sP.locals 1 = some (.int u64 size) := by rfl
  have hl3P : sP.locals 3 = some (.int u64 (off + 1)) := by rfl
  have hEoi : ExS Gen.prog sP NANO.C.Proofs.wEoi .normal sP :=
    eoi_skip sP mk (by rfl) hmk32 hmk217
  have hSos : ExS Gen.prog sP wSosITE .normal sP :=
    sos_skip sP mk (by rfl) hmk32 hmk218
  have hTr : ExS Gen.prog sP NANO.C.Proofs.wTrunc .normal sP :=
    trunc_skip sP size (off + 1) (by rfl) (by rfl)
      (by simpa [Nat.add_assoc] using hoff3)
      (by simpa [Nat.add_assoc] using hnotTrunc)
  have hsetE : EvE Gen.prog sP (.call 3 [(.index (.var 0) (.var 3) 1)])
      (.int u16 segLen) := by
    have h := w_setseglen_ev sP bd (off + 1) d hmemP hread hlen hoff4 hl0P hl3P
    simpa [hSegLen] using h
  have hset6 : ExS Gen.prog sP NANO.C.Proofs.wSetSegLen .normal sSeg := by
    dsimp [NANO.C.Proofs.wSetSegLen, sSeg]
    exact ExS.set hsetE
  have hinc2E : EvE Gen.prog sSeg NANO.C.Proofs.wInc2Expr (.int u64 (off + 1 + 2)) :=
    NANO.C.Proofs.w_inc2_ev sSeg (off + 1) (by rfl) hoff4
  have hinc2 : ExS Gen.prog sSeg NANO.C.Proofs.wInc2 .normal sDst := by
    simpa [NANO.C.Proofs.wInc2, NANO.C.Proofs.wInc2Expr, sDst, sSeg, sP,
      stateAfterPrologue, is0, Nat.add_assoc] using (ExS.set hinc2E)
  have hbadSkip : ExS Gen.prog sDst NANO.C.Proofs.wBadLen .normal sDst :=
    badlen_skip_u16 sDst size segLen (off + 1) (by rfl)
      (by simpa [sDst, sSeg] using hl1P) (by rfl)
      (by simpa [Nat.add_assoc] using hoffseg) hseg16
      (by simpa [Nat.add_assoc] using hnotBad)
  have hsdlE : EvE Gen.prog sDst
      (.bin .sub (some u64) (.cast u64 (.var 6)) (.cast u64 (.const (.int u32 2))))
      (.int u64 (segLen - 2)) := w_setsdl_ev sDst segLen (by rfl) hseg2 hseg16
  have hsetsdl : ExS Gen.prog sDst NANO.C.Proofs.wSetSdl .normal sSdl := by
    dsimp [NANO.C.Proofs.wSetSdl, sSdl]
    exact ExS.set hsdlE
  let sF : State := Classical.choose hcallee
  have hp := Classical.choose_spec hcallee
  rcases hp with ⟨hbody, hmemF, hroF⟩
  let sCall : State := ⟨sSdl.locals.upd 8 (.int i32 e), sF.mem, false⟩
  have hargs : EvArgs Gen.prog sSdl [(.var 0), (.var 2), (.var 3), (.var 7)]
      [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)] := by
    refine EvArgs.cons (EvE.var (by rfl : sSdl.locals 0 = some (.ptr bd 0)))
      (EvArgs.cons (EvE.var (by rfl : sSdl.locals 2 = some (.ptr ip 0)))
        (EvArgs.cons (EvE.var (by rfl : sSdl.locals 3 = some (.int u64 (off + 3))))
          (EvArgs.cons (EvE.var (by rfl : sSdl.locals 7 = some (.int u64 (segLen - 2)))) EvArgs.nil)))
  have hcall0 : ExS Gen.prog sSdl
      (.call (some 8) 50 [(.var 0), (.var 2), (.var 3), (.var 7)]) .normal sCall := by
    have hb : ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
        Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 e))) sF := by
      change ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
        Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 e))) sF
      simpa [sSdl, sDst, sSeg, sP, stateAfterPrologue, is0] using hbody
    have hc := ExS.call_dst (d := 8) (s' := sF) (v := .int i32 e) hargs
      (show Gen.prog 50 = some Gen.ni_jpeg_header_sof from rfl)
      (show Gen.ni_jpeg_header_sof.params.length = 4 from rfl) hb
    simpa [sCall, sSdl, sDst, sSeg, sP, stateAfterPrologue] using hc
  have hrc : EvE Gen.prog sCall
      (.bin .ne (some i32) (.var 8) (.const (.int i32 0))) (boolVal true) :=
    w_rc_ne_ev sCall e (by rfl) he31 true (decide_eq_true he0)
  have hcallRet : ExS Gen.prog sSdl (.seq (.call (some 8) 50 [(.var 0), (.var 2), (.var 3), (.var 7)])
      (.ite (.bin .ne (some i32) (.var 8) (.const (.int i32 0)))
        (.ret (some (.var 8))) .skip))
      (.ret (some (.int i32 e))) sCall :=
    ExS.seq hcall0 (ExS.ite hrc (truthy_boolVal true) (ExS.ret (EvE.var (by rfl))))
  have hmarkerT : EvE Gen.prog sSdl NANO.C.Proofs.wSofExpr (boolVal true) := by
    have h := NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 192 hmk32
      (decide (mk = 192)) rfl
    simpa [NANO.C.Proofs.wSofExpr, hmkval] using h
  have hOther1 : EvE Gen.prog sSdl NANO.C.Proofs.wDqtExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 219 hmk32 false (by rw [hmkval]; norm_num)
  have hOther2 : EvE Gen.prog sSdl NANO.C.Proofs.wDhtExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 196 hmk32 false (by rw [hmkval]; norm_num)
  have hOther3 : EvE Gen.prog sSdl NANO.C.Proofs.wDriExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 221 hmk32 false (by rw [hmkval]; norm_num)
  have hdispatch : ExS Gen.prog sSdl dispatchChain (.ret (some (.int i32 e))) sCall := by
    dsimp [dispatchChain]
    exact ExS.ite hOther1 (truthy_boolVal false)
      (ExS.ite hmarkerT (truthy_boolVal true) hcallRet)
  have htail : ExS Gen.prog sP walkTailStmt (.ret (some (.int i32 e))) sCall := by
    rw [walkTailStmt_eq]
    exact ExS.seq hEoi (ExS.seq hSos (ExS.seq hTr
      (ExS.seq hset6 (ExS.seq hinc2 (ExS.seq hbadSkip
        (ExS.seq hsetsdl (ExS.seq_ret hdispatch)))))))
  refine WalkTraceRelaxed.step e mk sCall (.ret (some (.int i32 e))) blkF
    hlt hmark hmk255 hfuel ?_ ?_ htail ?_ ?_ ?_ ?_
  · intro hke; exact (he32 hke).elim
  · intro hke; exact (he32 hke).elim
  · simpa [sCall] using hmemF
  · rfl
  · exact Or.inr rfl
  · obtain ⟨n, hfeq, hloop⟩ :=
      jpegHeaderLoop_eq_jpegSeg fuel d size off mk st hfuel hlt hmark hmk255 hmk217 hmk218
    rw [hfeq] at hloop ⊢
    rw [hloop]
    rw [hspecSeg]


noncomputable def walkTrace_dht_relaxed (m : Mem) (bd ip size off mk segLen e : Nat) (d : List UInt8) (ro : Bool)
    (blkF : List UInt8)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (hoff4 : off + 4 < U64MAX) (hoffseg : off + 3 + segLen < U64MAX)
    (fuel : Nat) (hfuel : 0 < fuel) (st : JpegSt)
    (hlt : off + 1 < size) (hmark : byteAt d off = mk)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hmkval : mk = 196)
    (he0 : e ≠ 0) (he31 : e < 2147483648) (he32 : e ≠ 32)
    (hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 e))) sF ∧
      sF.mem = m.upd ip blkF ∧ sF.ro = false)
    (hspecSeg : jpegSeg d size mk (off + 1) st = .error e) :
    WalkTraceRelaxed bd ip size d ro m fuel off st e := by
  let sP : State := stateAfterPrologue bd ip size off m ro mk
  let sSeg : State := ⟨sP.locals.upd 6 (.int u16 segLen), m, false⟩
  let sDst : State := ⟨sSeg.locals.upd 3 (.int u64 (off + 3)), m, false⟩
  let sSdl : State := ⟨sDst.locals.upd 7 (.int u64 (segLen - 2)), m, false⟩
  dsimp [U64MAX] at hlen hoff3
  have hmk32 : mk < 4294967296 := by
    rw [← hmark]
    have := byteAt_lt d off
    omega
  have hmk255 : mk ≠ 255 := by omega
  have hmk217 : mk ≠ 217 := by omega
  have hmk218 : mk ≠ 218 := by omega
  have hseg16 : segLen < 65536 := by
    rw [← hSegLen]
    exact rd16be_lt d (off + 1)
  have hseg2 : 2 ≤ segLen := by omega
  have hoff3le : off + 3 ≤ d.length := by omega
  have hread : off + 1 + 2 ≤ d.length := by simpa [Nat.add_assoc] using hoff3le
  have hmemP : sP.mem bd = some d := by simpa [sP, stateAfterPrologue, is0] using hm
  have hl0P : sP.locals 0 = some (.ptr bd 0) := by rfl
  have hl1P : sP.locals 1 = some (.int u64 size) := by rfl
  have hl3P : sP.locals 3 = some (.int u64 (off + 1)) := by rfl
  have hEoi : ExS Gen.prog sP NANO.C.Proofs.wEoi .normal sP :=
    eoi_skip sP mk (by rfl) hmk32 hmk217
  have hSos : ExS Gen.prog sP wSosITE .normal sP :=
    sos_skip sP mk (by rfl) hmk32 hmk218
  have hTr : ExS Gen.prog sP NANO.C.Proofs.wTrunc .normal sP :=
    trunc_skip sP size (off + 1) (by rfl) (by rfl)
      (by simpa [Nat.add_assoc] using hoff3)
      (by simpa [Nat.add_assoc] using hnotTrunc)
  have hsetE : EvE Gen.prog sP (.call 3 [(.index (.var 0) (.var 3) 1)])
      (.int u16 segLen) := by
    have h := w_setseglen_ev sP bd (off + 1) d hmemP hread hlen hoff4 hl0P hl3P
    simpa [hSegLen] using h
  have hset6 : ExS Gen.prog sP NANO.C.Proofs.wSetSegLen .normal sSeg := by
    dsimp [NANO.C.Proofs.wSetSegLen, sSeg]
    exact ExS.set hsetE
  have hinc2E : EvE Gen.prog sSeg NANO.C.Proofs.wInc2Expr (.int u64 (off + 1 + 2)) :=
    NANO.C.Proofs.w_inc2_ev sSeg (off + 1) (by rfl) hoff4
  have hinc2 : ExS Gen.prog sSeg NANO.C.Proofs.wInc2 .normal sDst := by
    simpa [NANO.C.Proofs.wInc2, NANO.C.Proofs.wInc2Expr, sDst, sSeg, sP,
      stateAfterPrologue, is0, Nat.add_assoc] using (ExS.set hinc2E)
  have hbadSkip : ExS Gen.prog sDst NANO.C.Proofs.wBadLen .normal sDst :=
    badlen_skip_u16 sDst size segLen (off + 1) (by rfl)
      (by simpa [sDst, sSeg] using hl1P) (by rfl)
      (by simpa [Nat.add_assoc] using hoffseg) hseg16
      (by simpa [Nat.add_assoc] using hnotBad)
  have hsdlE : EvE Gen.prog sDst
      (.bin .sub (some u64) (.cast u64 (.var 6)) (.cast u64 (.const (.int u32 2))))
      (.int u64 (segLen - 2)) := w_setsdl_ev sDst segLen (by rfl) hseg2 hseg16
  have hsetsdl : ExS Gen.prog sDst NANO.C.Proofs.wSetSdl .normal sSdl := by
    dsimp [NANO.C.Proofs.wSetSdl, sSdl]
    exact ExS.set hsdlE
  let sF : State := Classical.choose hcallee
  have hp := Classical.choose_spec hcallee
  rcases hp with ⟨hbody, hmemF, hroF⟩
  let sCall : State := ⟨sSdl.locals.upd 8 (.int i32 e), sF.mem, false⟩
  have hargs : EvArgs Gen.prog sSdl [(.var 0), (.var 2), (.var 3), (.var 7)]
      [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)] := by
    refine EvArgs.cons (EvE.var (by rfl : sSdl.locals 0 = some (.ptr bd 0)))
      (EvArgs.cons (EvE.var (by rfl : sSdl.locals 2 = some (.ptr ip 0)))
        (EvArgs.cons (EvE.var (by rfl : sSdl.locals 3 = some (.int u64 (off + 3))))
          (EvArgs.cons (EvE.var (by rfl : sSdl.locals 7 = some (.int u64 (segLen - 2)))) EvArgs.nil)))
  have hcall0 : ExS Gen.prog sSdl
      (.call (some 8) 51 [(.var 0), (.var 2), (.var 3), (.var 7)]) .normal sCall := by
    have hb : ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
        Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 e))) sF := by
      change ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
        Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 e))) sF
      simpa [sSdl, sDst, sSeg, sP, stateAfterPrologue, is0] using hbody
    have hc := ExS.call_dst (d := 8) (s' := sF) (v := .int i32 e) hargs
      (show Gen.prog 51 = some Gen.ni_jpeg_header_dht from rfl)
      (show Gen.ni_jpeg_header_dht.params.length = 4 from rfl) hb
    simpa [sCall, sSdl, sDst, sSeg, sP, stateAfterPrologue] using hc
  have hrc : EvE Gen.prog sCall
      (.bin .ne (some i32) (.var 8) (.const (.int i32 0))) (boolVal true) :=
    w_rc_ne_ev sCall e (by rfl) he31 true (decide_eq_true he0)
  have hcallRet : ExS Gen.prog sSdl (.seq (.call (some 8) 51 [(.var 0), (.var 2), (.var 3), (.var 7)])
      (.ite (.bin .ne (some i32) (.var 8) (.const (.int i32 0)))
        (.ret (some (.var 8))) .skip))
      (.ret (some (.int i32 e))) sCall :=
    ExS.seq hcall0 (ExS.ite hrc (truthy_boolVal true) (ExS.ret (EvE.var (by rfl))))
  have hmarkerT : EvE Gen.prog sSdl NANO.C.Proofs.wDhtExpr (boolVal true) := by
    have h := NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 196 hmk32
      (decide (mk = 196)) rfl
    simpa [NANO.C.Proofs.wDhtExpr, hmkval] using h
  have hOther1 : EvE Gen.prog sSdl NANO.C.Proofs.wDqtExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 219 hmk32 false (by rw [hmkval]; norm_num)
  have hOther2 : EvE Gen.prog sSdl NANO.C.Proofs.wSofExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 192 hmk32 false (by rw [hmkval]; norm_num)
  have hOther3 : EvE Gen.prog sSdl NANO.C.Proofs.wDriExpr (boolVal false) :=
    NANO.C.Proofs.w_marker_ev sSdl mk (by rfl) 221 hmk32 false (by rw [hmkval]; norm_num)
  have hdispatch : ExS Gen.prog sSdl dispatchChain (.ret (some (.int i32 e))) sCall := by
    dsimp [dispatchChain]
    exact ExS.ite hOther1 (truthy_boolVal false)
      (ExS.ite hOther2 (truthy_boolVal false)
        (ExS.ite hmarkerT (truthy_boolVal true) hcallRet))
  have htail : ExS Gen.prog sP walkTailStmt (.ret (some (.int i32 e))) sCall := by
    rw [walkTailStmt_eq]
    exact ExS.seq hEoi (ExS.seq hSos (ExS.seq hTr
      (ExS.seq hset6 (ExS.seq hinc2 (ExS.seq hbadSkip
        (ExS.seq hsetsdl (ExS.seq_ret hdispatch)))))))
  refine WalkTraceRelaxed.step e mk sCall (.ret (some (.int i32 e))) blkF
    hlt hmark hmk255 hfuel ?_ ?_ htail ?_ ?_ ?_ ?_
  · intro hke; exact (he32 hke).elim
  · intro hke; exact (he32 hke).elim
  · simpa [sCall] using hmemF
  · rfl
  · exact Or.inr rfl
  · obtain ⟨n, hfeq, hloop⟩ :=
      jpegHeaderLoop_eq_jpegSeg fuel d size off mk st hfuel hlt hmark hmk255 hmk217 hmk218
    rw [hfeq] at hloop ⊢
    rw [hloop]
    rw [hspecSeg]

private theorem sof_gate22_true_ev (s : State) (ip prec wid hgt sdl : Nat)
    (blk : List UInt8) (hl1 : s.locals 1 = some (.ptr ip 0))
    (hinfo : s.mem ip = some blk) (hlen : 35 ≤ blk.length)
    (hp : (blk.drop 19).take 1 = [prec.toUInt8])
    (hw : (blk.drop 8).take 4 = encodeLE 4 wid)
    (hh : (blk.drop 12).take 4 = encodeLE 4 hgt)
    (hprec : prec < 256) (hwidB : wid < 4294967296) (hhgtB : hgt < 4294967296)
    (hcond : prec ≠ 8 ∨ (prec = 8 ∧ wid = 0) ∨ (prec = 8 ∧ wid ≠ 0 ∧ hgt = 0)) :
    EvE Gen.prog s
      (.lor (.lor (.bin .ne (some NANO.C.Proofs.sfU32)
              (.cast NANO.C.Proofs.sfU32
                (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 19)))
              (.const (.int NANO.C.Proofs.sfU32 8)))
            (.bin .eq (some NANO.C.Proofs.sfU32)
              (.load (.int NANO.C.Proofs.sfU32) (.field (.var 1) 8))
              (.const (.int NANO.C.Proofs.sfU32 0))))
        (.bin .eq (some NANO.C.Proofs.sfU32)
          (.load (.int NANO.C.Proofs.sfU32) (.field (.var 1) 12))
          (.const (.int NANO.C.Proofs.sfU32 0)))) (boolVal true) := by
  have hpE : EvE Gen.prog s (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 19))
      (.int NANO.C.Proofs.sfU8 prec) :=
    EvE.load (NANO.C.Proofs.sf_field s ip 19 blk hl1 hinfo (by omega))
      (jhLoadU8 hinfo hp (by omega) hprec)
  have hwE : EvE Gen.prog s (.load (.int NANO.C.Proofs.sfU32) (.field (.var 1) 8))
      (.int NANO.C.Proofs.sfU32 wid) :=
    EvE.load (NANO.C.Proofs.sf_field s ip 8 blk hl1 hinfo (by omega))
      (jhLoadU32 hinfo hw (by omega) hwidB)
  have hhE : EvE Gen.prog s (.load (.int NANO.C.Proofs.sfU32) (.field (.var 1) 12))
      (.int NANO.C.Proofs.sfU32 hgt) :=
    EvE.load (NANO.C.Proofs.sf_field s ip 12 blk hl1 hinfo (by omega))
      (jhLoadU32 hinfo hh (by omega) hhgtB)
  have hcP : EvE Gen.prog s
      (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 19)))
      (.int NANO.C.Proofs.sfU32 prec) := EvE.cast hpE (by
        simp [evalCast, IntTy.modulus,
          Nat.mod_eq_of_lt (by omega : prec < 4294967296)])
  have hneP (h : prec ≠ 8) : EvE Gen.prog s
      (.bin .ne (some NANO.C.Proofs.sfU32)
        (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 19)))
        (.const (.int NANO.C.Proofs.sfU32 8))) (boolVal true) :=
    EvE.bin hcP (EvE.const _) (by rw [bin_u32_ne]; simp [h])
  have hnePF (h : ¬ prec ≠ 8) : EvE Gen.prog s
      (.bin .ne (some NANO.C.Proofs.sfU32)
        (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 19)))
        (.const (.int NANO.C.Proofs.sfU32 8))) (boolVal false) :=
    EvE.bin hcP (EvE.const _) (by rw [bin_u32_ne]; simp [h])
  have hzW (h : wid = 0) : EvE Gen.prog s
      (.bin .eq (some NANO.C.Proofs.sfU32)
        (.load (.int NANO.C.Proofs.sfU32) (.field (.var 1) 8))
        (.const (.int NANO.C.Proofs.sfU32 0))) (boolVal true) :=
    EvE.bin hwE (EvE.const _) (by rw [bin_u32_eq]; simp [h])
  have hzWF (h : wid ≠ 0) : EvE Gen.prog s
      (.bin .eq (some NANO.C.Proofs.sfU32)
        (.load (.int NANO.C.Proofs.sfU32) (.field (.var 1) 8))
        (.const (.int NANO.C.Proofs.sfU32 0))) (boolVal false) :=
    EvE.bin hwE (EvE.const _) (by rw [bin_u32_eq]; simp [h])
  have hzH (h : hgt = 0) : EvE Gen.prog s
      (.bin .eq (some NANO.C.Proofs.sfU32)
        (.load (.int NANO.C.Proofs.sfU32) (.field (.var 1) 12))
        (.const (.int NANO.C.Proofs.sfU32 0))) (boolVal true) :=
    EvE.bin hhE (EvE.const _) (by rw [bin_u32_eq]; simp [h])
  rcases hcond with hpNe | hz
  · exact EvE.lor_true (EvE.lor_true (hneP hpNe) (truthy_boolVal true)) (truthy_boolVal true)
  · rcases hz with hz | hz
    · exact EvE.lor_true (EvE.lor_false (hnePF (by omega)) (truthy_boolVal false)
        (hzW hz.2) (truthy_boolVal true)) (truthy_boolVal true)
    · exact EvE.lor_false
        (EvE.lor_false (hnePF (by omega)) (truthy_boolVal false)
          (hzWF hz.2.1) (truthy_boolVal false))
        (truthy_boolVal false) (hzH hz.2.2) (truthy_boolVal true)

private theorem sof_gate6_true_ev (s : State) (ip ncomp : Nat) (blk : List UInt8)
    (hl1 : s.locals 1 = some (.ptr ip 0)) (hinfo : s.mem ip = some blk)
    (hlen : 23 ≤ blk.length)
    (hn : (blk.drop 22).take 1 = [ncomp.toUInt8]) (hncompB : ncomp < 256)
    (hbad : ncomp ≠ 1 ∧ ncomp ≠ 3) :
    EvE Gen.prog s
      (.land (.bin .ne (some NANO.C.Proofs.sfU32)
          (.cast NANO.C.Proofs.sfU32
            (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)))
          (.const (.int NANO.C.Proofs.sfU32 1)))
        (.bin .ne (some NANO.C.Proofs.sfU32)
          (.cast NANO.C.Proofs.sfU32
            (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)))
          (.const (.int NANO.C.Proofs.sfU32 3)))) (boolVal true) := by
  have hnE : EvE Gen.prog s (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22))
      (.int NANO.C.Proofs.sfU8 ncomp) :=
    EvE.load (NANO.C.Proofs.sf_field s ip 22 blk hl1 hinfo (by omega))
      (jhLoadU8 hinfo hn (by omega) hncompB)
  have hc : EvE Gen.prog s
      (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)))
      (.int NANO.C.Proofs.sfU32 ncomp) := EvE.cast hnE (by
        simp [evalCast, IntTy.modulus,
          Nat.mod_eq_of_lt (by omega : ncomp < 4294967296)])
  have hne1 : EvE Gen.prog s
      (.bin .ne (some NANO.C.Proofs.sfU32)
        (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)))
        (.const (.int NANO.C.Proofs.sfU32 1))) (boolVal true) :=
    EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [hbad.1])
  have hne3 : EvE Gen.prog s
      (.bin .ne (some NANO.C.Proofs.sfU32)
        (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)))
        (.const (.int NANO.C.Proofs.sfU32 3))) (boolVal true) :=
    EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [hbad.2])
  exact EvE.land_true hne1 (truthy_boolVal true) hne3 (truthy_boolVal true)

private theorem sof_gate23_true_ev (s : State) (ip sdl ncomp : Nat) (blk : List UInt8)
    (hl1 : s.locals 1 = some (.ptr ip 0)) (hl3 : s.locals 3 = some (.int u64 sdl))
    (hinfo : s.mem ip = some blk) (hlen : 23 ≤ blk.length)
    (hn : (blk.drop 22).take 1 = [ncomp.toUInt8]) (hncompB : ncomp < 256)
    (hbad : sdl < 6 + 3 * ncomp) :
    EvE Gen.prog s
      (.bin .lt (some NANO.C.Proofs.sfU64) (.var 3)
        (.cast NANO.C.Proofs.sfU64 (.bin .add (some NANO.C.Proofs.sfU32)
          (.const (.int NANO.C.Proofs.sfU32 6))
          (.bin .mul (some NANO.C.Proofs.sfU32)
            (.const (.int NANO.C.Proofs.sfU32 3))
            (.cast NANO.C.Proofs.sfU32
              (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22))))))) (boolVal true) := by
  have hnE : EvE Gen.prog s (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22))
      (.int NANO.C.Proofs.sfU8 ncomp) :=
    EvE.load (NANO.C.Proofs.sf_field s ip 22 blk hl1 hinfo (by omega))
      (jhLoadU8 hinfo hn (by omega) hncompB)
  have hc : EvE Gen.prog s
      (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)))
      (.int NANO.C.Proofs.sfU32 ncomp) := EvE.cast hnE (by
        simp [evalCast, IntTy.modulus,
          Nat.mod_eq_of_lt (by omega : ncomp < 4294967296)])
  have hmul : EvE Gen.prog s
      (.bin .mul (some NANO.C.Proofs.sfU32) (.const (.int NANO.C.Proofs.sfU32 3))
        (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22))))
      (.int NANO.C.Proofs.sfU32 (3 * ncomp)) :=
    EvE.bin (EvE.const _) hc (by
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : 3 * ncomp < 4294967296)])
  have hadd : EvE Gen.prog s
      (.bin .add (some NANO.C.Proofs.sfU32) (.const (.int NANO.C.Proofs.sfU32 6))
        (.bin .mul (some NANO.C.Proofs.sfU32) (.const (.int NANO.C.Proofs.sfU32 3))
          (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)))))
      (.int NANO.C.Proofs.sfU32 (6 + 3 * ncomp)) :=
    EvE.bin (EvE.const _) hmul (by
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : 6 + 3 * ncomp < 4294967296)])
  have hcast : EvE Gen.prog s
      (.cast NANO.C.Proofs.sfU64 (.bin .add (some NANO.C.Proofs.sfU32)
        (.const (.int NANO.C.Proofs.sfU32 6))
        (.bin .mul (some NANO.C.Proofs.sfU32) (.const (.int NANO.C.Proofs.sfU32 3))
          (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22))))))
      (.int NANO.C.Proofs.sfU64 (6 + 3 * ncomp)) :=
    EvE.cast hadd (u32_u64_cast (6 + 3 * ncomp) (by omega))
  exact EvE.bin (EvE.var hl3) hcast (by rw [bin_u64_lt]; simp [hbad])

/-! ### SOF concrete relaxed callees -/

def sofStore19 : Stmt :=
  .store (.int NANO.C.Proofs.sfU8) (.field (.var 1) 19)
    (.load (.int NANO.C.Proofs.sfU8) (.index (.var 0) (.var 2) 1))
def sofStore12 : Stmt :=
  .store (.int NANO.C.Proofs.sfU32) (.field (.var 1) 12)
    (.cast NANO.C.Proofs.sfU32 (.call 3 [(.index (.var 0)
      (.bin .add (some u64) (.var 2) (.cast u64 (.const (.int u32 1)))) 1)]))
def sofStore8 : Stmt :=
  .store (.int NANO.C.Proofs.sfU32) (.field (.var 1) 8)
    (.cast NANO.C.Proofs.sfU32 (.call 3 [(.index (.var 0)
      (.bin .add (some u64) (.var 2) (.cast u64 (.const (.int u32 3)))) 1)]))
def sofStore22 : Stmt :=
  .store (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)
    (.load (.int NANO.C.Proofs.sfU8) (.index (.var 0)
      (.bin .add (some u64) (.var 2) (.cast u64 (.const (.int u32 5)))) 1))

private theorem sof_prefix (m : Mem) (bd ip off sdl prec hgt wid ncomp : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false)
    (hm : m bd = some d) (hinfo : m ip = some blk) (hbdne : bd ≠ ip)
    (hdlen : d.length < U64MAX) (hblklen : blk.length = 3328) (hsdl6 : 6 ≤ sdl)
    (hDprec : (d.drop off).take 1 = [prec.toUInt8]) (hprec8 : prec < 256)
    (hHgt : rd16be d (off + 1) = hgt) (hhgt16 : hgt < 65536)
    (hWid : rd16be d (off + 3) = wid) (hwid16 : wid < 65536)
    (hNcomp : (d.drop (off + 5)).take 1 = [ncomp.toUInt8]) (hncomp8 : ncomp < 256)
    (hoff6 : off + 6 ≤ d.length) :
    ∃ s1 s2 s3 s4 s5 s6 : State,
      ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, ro⟩
        NANO.C.Proofs.sof3Set5 .normal s1 ∧
      ExS Gen.prog s1 NANO.C.Proofs.sof3Set6 .normal s2 ∧
      ExS Gen.prog s2 NANO.C.Proofs.sof3Gate21 .normal s2 ∧
      ExS Gen.prog s2 sofStore19 .normal s3 ∧
      ExS Gen.prog s3 sofStore12 .normal s4 ∧
      ExS Gen.prog s4 sofStore8 .normal s5 ∧
      ExS Gen.prog s5 sofStore22 .normal s6 ∧
      s6.mem = m.upd ip (NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp) ∧
      s6.ro = false ∧ s6.locals 1 = some (.ptr ip 0) ∧ s6.locals 3 = some (.int u64 sdl) := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, ro⟩
  have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s0.locals 1 = some (.ptr ip 0) := rfl
  have hl2 : s0.locals 2 = some (.int u64 off) := rfl
  let s1a : State := { s0 with locals := s0.locals.upd 5 (.int NANO.C.Proofs.sfU8 1) }
  have hs5 : ExS Gen.prog s0 NANO.C.Proofs.sof3Set5 .normal s1a := by
    dsimp [NANO.C.Proofs.sof3Set5, s1a]
    exact ExS.set (EvE.cast (EvE.const _) NANO.C.Proofs.sf_cast_one_u8)
  let s2a : State := { s1a with locals := s1a.locals.upd 6 (.int NANO.C.Proofs.sfU8 1) }
  have hs6 : ExS Gen.prog s1a NANO.C.Proofs.sof3Set6 .normal s2a := by
    dsimp [NANO.C.Proofs.sof3Set6, s2a]
    exact ExS.set (EvE.cast (EvE.const _) NANO.C.Proofs.sf_cast_one_u8)
  have hl1_2a : s2a.locals 1 = some (.ptr ip 0) := by rfl
  have hl3_2a : s2a.locals 3 = some (.int u64 sdl) := by rfl
  have hc6 : EvE Gen.prog s2a (.cast u64 (.const (.int u32 6))) (.int u64 6) :=
    EvE.cast (EvE.const _) (u32_u64_cast 6 (by omega))
  have hgate21 : EvE Gen.prog s2a
      (.bin .lt (some u64) (.var 3) (.cast u64 (.const (.int u32 6)))) (boolVal false) :=
    EvE.bin (EvE.var hl3_2a) hc6
      (by rw [bin_u64_lt]; simp [show ¬ sdl < 6 from by omega])
  have hs21 : ExS Gen.prog s2a NANO.C.Proofs.sof3Gate21 .normal s2a := by
    dsimp [NANO.C.Proofs.sof3Gate21]
    exact ExS.ite hgate21 (truthy_boolVal false) ExS.skip
  have hl0_2a : s2a.locals 0 = some (.ptr bd 0) := by rfl
  have hl2_2a : s2a.locals 2 = some (.int u64 off) := by rfl
  have hmD2a : s2a.mem bd = some d := hm
  have hmI2a : s2a.mem ip = some blk := hinfo
  have hro2a : s2a.ro = false := hro
  -- precision store
  have hf19 : EvE Gen.prog s2a (.field (.var 1) 19) (.ptr ip 19) :=
    NANO.C.Proofs.sf_field s2a ip 19 blk hl1_2a hmI2a (by rw [hblklen]; omega)
  have hi0 : EvE Gen.prog s2a (.index (.var 0) (.var 2) 1) (.ptr bd off) := by
    exact EvE.index (EvE.var hl0_2a) (EvE.var hl2_2a) (by simp [ptrAddN, hmD2a]; omega)
  have hpE : EvE Gen.prog s2a (.load (.int NANO.C.Proofs.sfU8) (.index (.var 0) (.var 2) 1))
      (.int NANO.C.Proofs.sfU8 prec) := EvE.load hi0 (jhLoadU8 hmD2a hDprec (by omega) hprec8)
  let b1 := sfSet blk 19 prec
  let s3 : State := { s2a with mem := s2a.mem.upd ip b1 }
  have hs1 : ExS Gen.prog s2a
      (.store (.int NANO.C.Proofs.sfU8) (.field (.var 1) 19)
        (.load (.int NANO.C.Proofs.sfU8) (.index (.var 0) (.var 2) 1))) .normal s3 := by
    dsimp [s3, b1, sfSet]
    exact ExS.store hf19 hpE hro2a (jhStoreU8 hmI2a (by rw [hblklen]; omega) hprec8)
  have hmD3 : s3.mem bd = some d := by dsimp [s3, Mem.upd]; simp [hbdne, hmD2a]
  have hmI3 : s3.mem ip = some b1 := by dsimp [s3, Mem.upd]; simp [hmI2a]
  have hl0_3 : s3.locals 0 = some (.ptr bd 0) := hl0_2a
  have hl1_3 : s3.locals 1 = some (.ptr ip 0) := hl1_2a
  have hl2_3 : s3.locals 2 = some (.int u64 off) := hl2_2a
  have hro3 : s3.ro = false := hro2a
  have hb1len : b1.length = 3328 := by
    dsimp [b1]
    rw [sfSet_length _ _ _ (by rw [hblklen]; omega)]
    exact hblklen
  -- height store
  have hi1 : EvE Gen.prog s3 (.index (.var 0)
      (.bin .add (some u64) (.var 2) (.cast u64 (.const (.int u32 1)))) 1)
      (.ptr bd (off + 1)) := sf_index_bytes s3 bd off 1 d hl0_3 hl2_3 hmD3
      (by omega) (by omega) (lt_of_le_of_lt (by omega : off + 1 ≤ d.length) hdlen)
  have hf12 : EvE Gen.prog s3 (.field (.var 1) 12) (.ptr ip 12) :=
    NANO.C.Proofs.sf_field s3 ip 12 b1 hl1_3 hmI3 (by rw [hb1len]; omega)
  have hcH : EvE Gen.prog s3
      (.cast NANO.C.Proofs.sfU32 (.call 3 [(.index (.var 0)
        (.bin .add (some u64) (.var 2) (.cast u64 (.const (.int u32 1)))) 1)]))
      (.int NANO.C.Proofs.sfU32 hgt) := by
    have hcallE : EvE Gen.prog s3
        (.call 3 [(.index (.var 0)
          (.bin .add (some u64) (.var 2) (.cast u64 (.const (.int u32 1)))) 1)])
        (.int NANO.C.Proofs.sfU16 hgt) := by
      have hbody0 := ni_read_u16be_exs s3.mem bd d hmD3 (off + 1) (by omega) hdlen true
      have hbody : ExS Gen.prog
          ⟨frameLocals Gen.ni_read_u16be.params [.ptr bd (off + 1)], s3.mem, true⟩
          Gen.ni_read_u16be.body (.ret (some (.int NANO.C.Proofs.sfU16 (rd16be d (off + 1)))))
          ⟨frameLocals Gen.ni_read_u16be.params [.ptr bd (off + 1)], s3.mem, true⟩ := by
        change ExS Gen.prog
          ⟨frameLocals [0] [.ptr bd (off + 1)], s3.mem, true⟩
          Gen.ni_read_u16be.body (.ret (some (.int u16 (rd16be d (off + 1)))))
          ⟨frameLocals [0] [.ptr bd (off + 1)], s3.mem, true⟩
        exact hbody0
      simpa [hHgt, NANO.C.Proofs.sfU16, u16] using (EvE.call (EvArgs.cons hi1 EvArgs.nil) rfl rfl hbody)
    exact EvE.cast hcallE (by
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : hgt < 4294967296)])
  let b2 := jbrPatch b1 12 (encodeLE 4 hgt)
  let s4 : State := { s3 with mem := s3.mem.upd ip b2 }
  have hs2 : ExS Gen.prog s3
      (.store (.int NANO.C.Proofs.sfU32) (.field (.var 1) 12)
        (.cast NANO.C.Proofs.sfU32 (.call 3 [(.index (.var 0)
          (.bin .add (some u64) (.var 2) (.cast u64 (.const (.int u32 1)))) 1)])))
      .normal s4 := by
    dsimp [s4, b2]
    exact ExS.store hf12 hcH hro3
      (jhStoreU32 hmI3 (by rw [hb1len]; omega) (by omega : hgt < 4294967296))
  have hmI4 : s4.mem ip = some b2 := by dsimp [s4, Mem.upd]; simp [hmI3]
  have hb2len : b2.length = 3328 := by
    dsimp [b2]
    rw [sfPatch_length _ _ _ (by rw [hb1len]; simp [encodeLE_length])]
    exact hb1len
  have hmD4 : s4.mem bd = some d := by simpa [s4, s3, Mem.upd, hbdne] using hmD2a
  have hl0_4 : s4.locals 0 = some (.ptr bd 0) := hl0_3
  have hl1_4 : s4.locals 1 = some (.ptr ip 0) := hl1_3
  have hl2_4 : s4.locals 2 = some (.int u64 off) := hl2_3
  have hro4 : s4.ro = false := hro3
  -- width store
  have hi3 : EvE Gen.prog s4 (.index (.var 0)
      (.bin .add (some u64) (.var 2) (.cast u64 (.const (.int u32 3)))) 1)
      (.ptr bd (off + 3)) := sf_index_bytes s4 bd off 3 d hl0_4 hl2_4 hmD4
      (by omega) (by omega) (lt_of_le_of_lt (by omega : off + 3 ≤ d.length) hdlen)
  have hf8 : EvE Gen.prog s4 (.field (.var 1) 8) (.ptr ip 8) :=
    NANO.C.Proofs.sf_field s4 ip 8 b2 hl1_4 hmI4 (by rw [hb2len]; omega)
  have hcW : EvE Gen.prog s4
      (.cast NANO.C.Proofs.sfU32 (.call 3 [(.index (.var 0)
        (.bin .add (some u64) (.var 2) (.cast u64 (.const (.int u32 3)))) 1)]))
      (.int NANO.C.Proofs.sfU32 wid) := by
    have hcallE : EvE Gen.prog s4
        (.call 3 [(.index (.var 0)
          (.bin .add (some u64) (.var 2) (.cast u64 (.const (.int u32 3)))) 1)])
        (.int NANO.C.Proofs.sfU16 wid) := by
      have hbody0 := ni_read_u16be_exs s4.mem bd d hmD4 (off + 3) (by omega) hdlen true
      have hbody : ExS Gen.prog
          ⟨frameLocals Gen.ni_read_u16be.params [.ptr bd (off + 3)], s4.mem, true⟩
          Gen.ni_read_u16be.body (.ret (some (.int NANO.C.Proofs.sfU16 (rd16be d (off + 3)))))
          ⟨frameLocals Gen.ni_read_u16be.params [.ptr bd (off + 3)], s4.mem, true⟩ := by
        change ExS Gen.prog
          ⟨frameLocals [0] [.ptr bd (off + 3)], s4.mem, true⟩
          Gen.ni_read_u16be.body (.ret (some (.int u16 (rd16be d (off + 3)))))
          ⟨frameLocals [0] [.ptr bd (off + 3)], s4.mem, true⟩
        exact hbody0
      simpa [hWid, NANO.C.Proofs.sfU16, u16] using (EvE.call (EvArgs.cons hi3 EvArgs.nil) rfl rfl hbody)
    exact EvE.cast hcallE (by
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : wid < 4294967296)])
  let b3 := jbrPatch b2 8 (encodeLE 4 wid)
  let s5 : State := { s4 with mem := s4.mem.upd ip b3 }
  have hs3 : ExS Gen.prog s4
      (.store (.int NANO.C.Proofs.sfU32) (.field (.var 1) 8)
        (.cast NANO.C.Proofs.sfU32 (.call 3 [(.index (.var 0)
          (.bin .add (some u64) (.var 2) (.cast u64 (.const (.int u32 3)))) 1)])))
      .normal s5 := by
    dsimp [s5, b3]
    exact ExS.store hf8 hcW hro4
      (jhStoreU32 hmI4 (by rw [hb2len]; omega) (by omega : wid < 4294967296))
  have hmI5 : s5.mem ip = some b3 := by dsimp [s5, Mem.upd]; simp [hmI4]
  have hb3len : b3.length = 3328 := by
    dsimp [b3]
    rw [sfPatch_length _ _ _ (by rw [hb2len]; simp [encodeLE_length])]
    exact hb2len
  have hmD5 : s5.mem bd = some d := by simpa [s5, s4, s3, Mem.upd, hbdne] using hmD2a
  have hl0_5 : s5.locals 0 = some (.ptr bd 0) := hl0_4
  have hl1_5 : s5.locals 1 = some (.ptr ip 0) := hl1_4
  have hl2_5 : s5.locals 2 = some (.int u64 off) := hl2_4
  have hro5 : s5.ro = false := hro4
  -- ncomp store
  have hi5 : EvE Gen.prog s5 (.index (.var 0)
      (.bin .add (some u64) (.var 2) (.cast u64 (.const (.int u32 5)))) 1)
      (.ptr bd (off + 5)) := sf_index_bytes s5 bd off 5 d hl0_5 hl2_5 hmD5
      (by omega) (by omega) (lt_of_le_of_lt (by omega : off + 5 ≤ d.length) hdlen)
  have hnE : EvE Gen.prog s5
      (.load (.int NANO.C.Proofs.sfU8) (.index (.var 0)
        (.bin .add (some u64) (.var 2) (.cast u64 (.const (.int u32 5)))) 1))
      (.int NANO.C.Proofs.sfU8 ncomp) := EvE.load hi5 (jhLoadU8 hmD5 hNcomp (by omega) hncomp8)
  have hf22 : EvE Gen.prog s5 (.field (.var 1) 22) (.ptr ip 22) :=
    NANO.C.Proofs.sf_field s5 ip 22 b3 hl1_5 hmI5 (by rw [hb3len]; omega)
  let b4 := sfSet b3 22 ncomp
  let s6 : State := { s5 with mem := s5.mem.upd ip b4 }
  have hs4 : ExS Gen.prog s5
      (.store (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)
        (.load (.int NANO.C.Proofs.sfU8) (.index (.var 0)
          (.bin .add (some u64) (.var 2) (.cast u64 (.const (.int u32 5)))) 1)))
      .normal s6 := by
    dsimp [s6, b4, sfSet]
    exact ExS.store hf22 hnE hro5 (jhStoreU8 hmI5 (by rw [hb3len]; omega) hncomp8)
  have hmem6 : s6.mem = m.upd ip (NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp) := by
    dsimp [s6, s5, s4, s3, b4, b3, b2, b1, NANO.C.Proofs.sof2PrologueBlock, sfSet]
    repeat rw [sf_mem_upd_upd]
  have hro6 : s6.ro = false := hro5
  have hl1_6 : s6.locals 1 = some (.ptr ip 0) := hl1_5
  have hl3_6 : s6.locals 3 = some (.int u64 sdl) := by rfl
  refine ⟨s1a, s2a, s3, s4, s5, s6, hs5, hs6, hs21, hs1, hs2, hs3, hs4,
    hmem6, hro6, hl1_6, hl3_6⟩


private theorem sof_gate22_skip (s : State) (ip prec wid hgt : Nat) (blk : List UInt8)
    (hl1 : s.locals 1 = some (.ptr ip 0)) (hinfo : s.mem ip = some blk)
    (hlen : 35 ≤ blk.length)
    (hp : (blk.drop 19).take 1 = [prec.toUInt8])
    (hw : (blk.drop 8).take 4 = encodeLE 4 wid)
    (hh : (blk.drop 12).take 4 = encodeLE 4 hgt)
    (hprec : prec < 256) (hwidB : wid < 4294967296) (hhgtB : hgt < 4294967296)
    (hprecEq : prec = 8) (hwidNe : wid ≠ 0) (hhgtNe : hgt ≠ 0) :
    ExS Gen.prog s NANO.C.Proofs.sof3Gate22 .normal s := by
  have hpE : EvE Gen.prog s (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 19))
      (.int NANO.C.Proofs.sfU8 prec) :=
    EvE.load (NANO.C.Proofs.sf_field s ip 19 blk hl1 hinfo (by omega))
      (jhLoadU8 hinfo hp (by omega) hprec)
  have hwE : EvE Gen.prog s (.load (.int NANO.C.Proofs.sfU32) (.field (.var 1) 8))
      (.int NANO.C.Proofs.sfU32 wid) :=
    EvE.load (NANO.C.Proofs.sf_field s ip 8 blk hl1 hinfo (by omega))
      (jhLoadU32 hinfo hw (by omega) hwidB)
  have hhE : EvE Gen.prog s (.load (.int NANO.C.Proofs.sfU32) (.field (.var 1) 12))
      (.int NANO.C.Proofs.sfU32 hgt) :=
    EvE.load (NANO.C.Proofs.sf_field s ip 12 blk hl1 hinfo (by omega))
      (jhLoadU32 hinfo hh (by omega) hhgtB)
  have hcP : EvE Gen.prog s
      (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 19)))
      (.int NANO.C.Proofs.sfU32 prec) := EvE.cast hpE (by
        simp [evalCast, IntTy.modulus,
          Nat.mod_eq_of_lt (by omega : prec < 4294967296)])
  have hneP : EvE Gen.prog s
      (.bin .ne (some NANO.C.Proofs.sfU32)
        (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 19)))
        (.const (.int NANO.C.Proofs.sfU32 8))) (boolVal false) :=
    EvE.bin hcP (EvE.const _) (by rw [bin_u32_ne]; simp [hprecEq])
  have hzW : EvE Gen.prog s
      (.bin .eq (some NANO.C.Proofs.sfU32) (.load (.int NANO.C.Proofs.sfU32) (.field (.var 1) 8))
        (.const (.int NANO.C.Proofs.sfU32 0))) (boolVal false) :=
    EvE.bin hwE (EvE.const _) (by rw [bin_u32_eq]; simp [hwidNe])
  have hzH : EvE Gen.prog s
      (.bin .eq (some NANO.C.Proofs.sfU32) (.load (.int NANO.C.Proofs.sfU32) (.field (.var 1) 12))
        (.const (.int NANO.C.Proofs.sfU32 0))) (boolVal false) :=
    EvE.bin hhE (EvE.const _) (by rw [bin_u32_eq]; simp [hhgtNe])
  have hgate : EvE Gen.prog s
      (.lor (.lor (.bin .ne (some NANO.C.Proofs.sfU32)
              (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 19)))
              (.const (.int NANO.C.Proofs.sfU32 8)))
            (.bin .eq (some NANO.C.Proofs.sfU32)
              (.load (.int NANO.C.Proofs.sfU32) (.field (.var 1) 8))
              (.const (.int NANO.C.Proofs.sfU32 0))))
        (.bin .eq (some NANO.C.Proofs.sfU32)
          (.load (.int NANO.C.Proofs.sfU32) (.field (.var 1) 12))
          (.const (.int NANO.C.Proofs.sfU32 0)))) (boolVal false) :=
    EvE.lor_false
      (EvE.lor_false hneP (truthy_boolVal false) hzW (truthy_boolVal false))
      (truthy_boolVal false) hzH (truthy_boolVal false)
  dsimp [NANO.C.Proofs.sof3Gate22]
  exact ExS.ite hgate (truthy_boolVal false) ExS.skip

private theorem sof_gate6_skip (s : State) (ip ncomp : Nat) (blk : List UInt8)
    (hl1 : s.locals 1 = some (.ptr ip 0)) (hinfo : s.mem ip = some blk)
    (hlen : 23 ≤ blk.length)
    (hn : (blk.drop 22).take 1 = [ncomp.toUInt8]) (hncompB : ncomp < 256)
    (hncompVal : ncomp = 1 ∨ ncomp = 3) :
    ExS Gen.prog s NANO.C.Proofs.sof3Gate6 .normal s := by
  have hnE : EvE Gen.prog s (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22))
      (.int NANO.C.Proofs.sfU8 ncomp) :=
    EvE.load (NANO.C.Proofs.sf_field s ip 22 blk hl1 hinfo (by omega))
      (jhLoadU8 hinfo hn (by omega) hncompB)
  have hc : EvE Gen.prog s
      (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)))
      (.int NANO.C.Proofs.sfU32 ncomp) := EvE.cast hnE (by
        simp [evalCast, IntTy.modulus,
          Nat.mod_eq_of_lt (by omega : ncomp < 4294967296)])
  have hgate : EvE Gen.prog s
      (.land (.bin .ne (some NANO.C.Proofs.sfU32)
          (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)))
          (.const (.int NANO.C.Proofs.sfU32 1)))
        (.bin .ne (some NANO.C.Proofs.sfU32)
          (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)))
          (.const (.int NANO.C.Proofs.sfU32 3)))) (boolVal false) := by
    by_cases h1 : ncomp = 1
    · have hne1F : EvE Gen.prog s
          (.bin .ne (some NANO.C.Proofs.sfU32)
            (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)))
            (.const (.int NANO.C.Proofs.sfU32 1))) (boolVal false) :=
        EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [h1])
      exact EvE.land_false hne1F (truthy_boolVal false)
    · have h3 : ncomp = 3 := by rcases hncompVal with h | h <;> omega
      have hne1T : EvE Gen.prog s
          (.bin .ne (some NANO.C.Proofs.sfU32)
            (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)))
            (.const (.int NANO.C.Proofs.sfU32 1))) (boolVal true) :=
        EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [h1])
      have hne3F : EvE Gen.prog s
          (.bin .ne (some NANO.C.Proofs.sfU32)
            (.cast NANO.C.Proofs.sfU32 (.load (.int NANO.C.Proofs.sfU8) (.field (.var 1) 22)))
            (.const (.int NANO.C.Proofs.sfU32 3))) (boolVal false) :=
        EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [h3])
      exact EvE.land_true hne1T (truthy_boolVal true) hne3F (truthy_boolVal false)
  dsimp [NANO.C.Proofs.sof3Gate6]
  exact ExS.ite hgate (truthy_boolVal false) ExS.skip

/-- Shared data for the three post-store SOF gates. -/
private theorem sof_callee_data (m : Mem) (bd ip off sdl prec hgt wid ncomp : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false)
    (hm : m bd = some d) (hinfo : m ip = some blk) (hbdne : bd ≠ ip)
    (hdlen : d.length < U64MAX) (hblklen : blk.length = 3328) (hsdl6 : 6 ≤ sdl)
    (hDprec : (d.drop off).take 1 = [prec.toUInt8]) (hprec8 : prec < 256)
    (hHgt : rd16be d (off + 1) = hgt) (hhgt16 : hgt < 65536)
    (hWid : rd16be d (off + 3) = wid) (hwid16 : wid < 65536)
    (hNcomp : (d.drop (off + 5)).take 1 = [ncomp.toUInt8]) (hncomp8 : ncomp < 256)
    (hoff6 : off + 6 ≤ d.length) :
    ∃ s1 s2 s3 s4 s5 s6 : State,
      ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, ro⟩
        NANO.C.Proofs.sof3Set5 .normal s1 ∧
      ExS Gen.prog s1 NANO.C.Proofs.sof3Set6 .normal s2 ∧
      ExS Gen.prog s2 NANO.C.Proofs.sof3Gate21 .normal s2 ∧
      ExS Gen.prog s2 sofStore19 .normal s3 ∧
      ExS Gen.prog s3 sofStore12 .normal s4 ∧
      ExS Gen.prog s4 sofStore8 .normal s5 ∧
      ExS Gen.prog s5 sofStore22 .normal s6 ∧
      s6.mem = m.upd ip (NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp) ∧
      s6.ro = false ∧ s6.locals 1 = some (.ptr ip 0) ∧ s6.locals 3 = some (.int u64 sdl) ∧
      (NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp).length = 3328 ∧
      ((NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp).drop 19).take 1 = [prec.toUInt8] ∧
      ((NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp).drop 8).take 4 = encodeLE 4 wid ∧
      ((NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp).drop 12).take 4 = encodeLE 4 hgt ∧
      ((NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp).drop 22).take 1 = [ncomp.toUInt8] := by
  obtain ⟨s1, s2, s3, s4, s5, s6, hs5, hs6, hs21, hs19, hs12, hs8, hs22,
    hmem6, hro6, hl1, hl3⟩ :=
    sof_prefix m bd ip off sdl prec hgt wid ncomp d blk ro hro hm hinfo hbdne
      hdlen hblklen hsdl6 hDprec hprec8 hHgt hhgt16 hWid hwid16 hNcomp hncomp8 hoff6
  obtain ⟨hlen1, hlen2, hlen3, hlenP⟩ :=
    NANO.C.Proofs.sof2_prologue_lengths blk prec hgt wid ncomp hblklen
  refine ⟨s1, s2, s3, s4, s5, s6, hs5, hs6, hs21, hs19, hs12, hs8, hs22,
    hmem6, hro6, hl1, hl3, hlenP, ?_, ?_, ?_, ?_⟩
  · exact NANO.C.Proofs.sof2_prologue_slice19 blk prec hgt wid ncomp hblklen hprec8
  · exact NANO.C.Proofs.sof2_prologue_slice8 blk prec hgt wid ncomp hblklen (by omega)
  · exact NANO.C.Proofs.sof2_prologue_slice12 blk prec hgt wid ncomp hblklen (by omega) (by omega)
  · exact NANO.C.Proofs.sof2_prologue_slice22 blk prec hgt wid ncomp hblklen hncomp8

private theorem sof_callee22 (m : Mem) (bd ip off sdl prec hgt wid ncomp : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false)
    (hm : m bd = some d) (hinfo : m ip = some blk) (hbdne : bd ≠ ip)
    (hdlen : d.length < U64MAX) (hblklen : blk.length = 3328) (hsdl6 : 6 ≤ sdl)
    (hDprec : (d.drop off).take 1 = [prec.toUInt8]) (hprec8 : prec < 256)
    (hHgt : rd16be d (off + 1) = hgt) (hhgt16 : hgt < 65536)
    (hWid : rd16be d (off + 3) = wid) (hwid16 : wid < 65536)
    (hNcomp : (d.drop (off + 5)).take 1 = [ncomp.toUInt8]) (hncomp8 : ncomp < 256)
    (hoff6 : off + 6 ≤ d.length)
    (hcond : prec ≠ 8 ∨ (prec = 8 ∧ wid = 0) ∨ (prec = 8 ∧ wid ≠ 0 ∧ hgt = 0)) :
    ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, ro⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 22))) sF ∧
      sF.mem = m.upd ip (NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp) ∧
      sF.ro = false ∧ SofPost blk (NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp) prec hgt wid ncomp := by
  obtain ⟨s1, s2, s3, s4, s5, s6, hs5, hs6, hs21, hs19, hs12, hs8, hs22,
    hmem6, hro6, hl1, hl3, hlenP, hsl19, hsl8, hsl12, hsl22⟩ :=
    sof_callee_data m bd ip off sdl prec hgt wid ncomp d blk ro hro hm hinfo hbdne
      hdlen hblklen hsdl6 hDprec hprec8 hHgt hhgt16 hWid hwid16 hNcomp hncomp8 hoff6
  let blkP := NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp
  have hmIP : s6.mem ip = some blkP := by simpa [blkP] using hmem6 ▸ (by
    simp [Mem.upd, hinfo] : (m.upd ip blkP) ip = some blkP)
  have hcondEv := sof_gate22_true_ev s6 ip prec wid hgt sdl blkP hl1 hmIP
    (by rw [hlenP]; omega) hsl19 hsl8 hsl12 hprec8 (by omega) (by omega) hcond
  have hGateSeq : ExS Gen.prog s6
      NANO.C.Proofs.sof3Rest
      (.ret (some (.int i32 22))) s6 := by
    dsimp [NANO.C.Proofs.sof3Rest]
    exact ExS.seq_ret (by
      dsimp [NANO.C.Proofs.sof3Gate22]
      exact ExS.ite hcondEv (truthy_boolVal true) (ExS.ret (EvE.const _)))
  have hbody : ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, ro⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 22))) s6 := by
    dsimp [Gen.ni_jpeg_header_sof, NANO.C.Proofs.sof3Set5, NANO.C.Proofs.sof3Set6,
      NANO.C.Proofs.sof3Gate21, sofStore19, sofStore12, sofStore8, sofStore22]
    exact ExS.seq hs5 (ExS.seq hs6 (ExS.seq hs21
      (ExS.seq hs19 (ExS.seq hs12 (ExS.seq hs8 (ExS.seq hs22
        (by simpa [NANO.C.Proofs.sof3Rest, NANO.C.Proofs.sof3Gate22,
          NANO.C.Proofs.sof3Gate6, NANO.C.Proofs.sof3Gate23,
          NANO.C.Proofs.sof3Set4, NANO.C.Proofs.sof2FinalStores] using hGateSeq)))))))
  refine ⟨s6, hbody, hmem6, hro6, ?_⟩
  dsimp [SofPost, blkP]

private theorem sof_callee6 (m : Mem) (bd ip off sdl prec hgt wid ncomp : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false)
    (hm : m bd = some d) (hinfo : m ip = some blk) (hbdne : bd ≠ ip)
    (hdlen : d.length < U64MAX) (hblklen : blk.length = 3328) (hsdl6 : 6 ≤ sdl)
    (hDprec : (d.drop off).take 1 = [prec.toUInt8]) (hprec8 : prec < 256)
    (hHgt : rd16be d (off + 1) = hgt) (hhgt16 : hgt < 65536)
    (hWid : rd16be d (off + 3) = wid) (hwid16 : wid < 65536)
    (hNcomp : (d.drop (off + 5)).take 1 = [ncomp.toUInt8]) (hncomp8 : ncomp < 256)
    (hoff6 : off + 6 ≤ d.length)
    (hprecEq : prec = 8) (hwidNe : wid ≠ 0) (hhgtNe : hgt ≠ 0)
    (hbad : ncomp ≠ 1 ∧ ncomp ≠ 3) :
    ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, ro⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 6))) sF ∧
      sF.mem = m.upd ip (NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp) ∧
      sF.ro = false ∧ SofPost blk (NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp) prec hgt wid ncomp := by
  obtain ⟨s1, s2, s3, s4, s5, s6, hs5, hs6, hs21, hs19, hs12, hs8, hs22,
    hmem6, hro6, hl1, hl3, hlenP, hsl19, hsl8, hsl12, hsl22⟩ :=
    sof_callee_data m bd ip off sdl prec hgt wid ncomp d blk ro hro hm hinfo hbdne
      hdlen hblklen hsdl6 hDprec hprec8 hHgt hhgt16 hWid hwid16 hNcomp hncomp8 hoff6
  let blkP := NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp
  have hmIP : s6.mem ip = some blkP := by rw [hmem6]; simp [Mem.upd, hinfo, blkP]
  have hskip22 : ExS Gen.prog s6 NANO.C.Proofs.sof3Gate22 .normal s6 :=
    sof_gate22_skip s6 ip prec wid hgt blkP hl1 hmIP (by rw [hlenP]; omega)
      hsl19 hsl8 hsl12 hprec8 (by omega) (by omega) hprecEq hwidNe hhgtNe
  have hcondEv := sof_gate6_true_ev s6 ip ncomp blkP hl1 hmIP
    (by rw [hlenP]; omega) hsl22 hncomp8 hbad
  have hGateSeq : ExS Gen.prog s6
      NANO.C.Proofs.sof3Rest
      (.ret (some (.int i32 6))) s6 := by
    dsimp [NANO.C.Proofs.sof3Rest]
    exact ExS.seq hskip22 (ExS.seq_ret (by
      dsimp [NANO.C.Proofs.sof3Gate6]
      exact ExS.ite hcondEv (truthy_boolVal true) (ExS.ret (EvE.const _))))
  have hbody : ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, ro⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 6))) s6 := by
    dsimp [Gen.ni_jpeg_header_sof, NANO.C.Proofs.sof3Set5, NANO.C.Proofs.sof3Set6,
      NANO.C.Proofs.sof3Gate21, sofStore19, sofStore12, sofStore8, sofStore22]
    exact ExS.seq hs5 (ExS.seq hs6 (ExS.seq hs21
      (ExS.seq hs19 (ExS.seq hs12 (ExS.seq hs8 (ExS.seq hs22
        (by simpa [NANO.C.Proofs.sof3Rest, NANO.C.Proofs.sof3Gate22,
          NANO.C.Proofs.sof3Gate6, NANO.C.Proofs.sof3Gate23,
          NANO.C.Proofs.sof3Set4, NANO.C.Proofs.sof2FinalStores] using hGateSeq)))))))
  refine ⟨s6, hbody, hmem6, hro6, ?_⟩
  dsimp [SofPost, blkP]

private theorem sof_callee23 (m : Mem) (bd ip off sdl prec hgt wid ncomp : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false)
    (hm : m bd = some d) (hinfo : m ip = some blk) (hbdne : bd ≠ ip)
    (hdlen : d.length < U64MAX) (hblklen : blk.length = 3328) (hsdl6 : 6 ≤ sdl)
    (hDprec : (d.drop off).take 1 = [prec.toUInt8]) (hprec8 : prec < 256)
    (hHgt : rd16be d (off + 1) = hgt) (hhgt16 : hgt < 65536)
    (hWid : rd16be d (off + 3) = wid) (hwid16 : wid < 65536)
    (hNcomp : (d.drop (off + 5)).take 1 = [ncomp.toUInt8]) (hncomp8 : ncomp < 256)
    (hoff6 : off + 6 ≤ d.length)
    (hprecEq : prec = 8) (hwidNe : wid ≠ 0) (hhgtNe : hgt ≠ 0)
    (hncompVal : ncomp = 1 ∨ ncomp = 3) (hbad : sdl < 6 + 3 * ncomp) :
    ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, ro⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 23))) sF ∧
      sF.mem = m.upd ip (NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp) ∧
      sF.ro = false ∧ SofPost blk (NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp) prec hgt wid ncomp := by
  obtain ⟨s1, s2, s3, s4, s5, s6, hs5, hs6, hs21, hs19, hs12, hs8, hs22,
    hmem6, hro6, hl1, hl3, hlenP, hsl19, hsl8, hsl12, hsl22⟩ :=
    sof_callee_data m bd ip off sdl prec hgt wid ncomp d blk ro hro hm hinfo hbdne
      hdlen hblklen hsdl6 hDprec hprec8 hHgt hhgt16 hWid hwid16 hNcomp hncomp8 hoff6
  let blkP := NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp
  have hmIP : s6.mem ip = some blkP := by rw [hmem6]; simp [Mem.upd, hinfo, blkP]
  have hskip22 : ExS Gen.prog s6 NANO.C.Proofs.sof3Gate22 .normal s6 :=
    sof_gate22_skip s6 ip prec wid hgt blkP hl1 hmIP (by rw [hlenP]; omega)
      hsl19 hsl8 hsl12 hprec8 (by omega) (by omega) hprecEq hwidNe hhgtNe
  have hskip6 : ExS Gen.prog s6 NANO.C.Proofs.sof3Gate6 .normal s6 :=
    sof_gate6_skip s6 ip ncomp blkP hl1 hmIP (by rw [hlenP]; omega) hsl22 hncomp8 hncompVal
  have hcondEv := sof_gate23_true_ev s6 ip sdl ncomp blkP hl1 hl3 hmIP
    (by rw [hlenP]; omega) hsl22 hncomp8 hbad
  have hGateSeq : ExS Gen.prog s6
      NANO.C.Proofs.sof3Rest
      (.ret (some (.int i32 23))) s6 := by
    dsimp [NANO.C.Proofs.sof3Rest]
    exact ExS.seq hskip22 (ExS.seq hskip6 (ExS.seq_ret (by
      dsimp [NANO.C.Proofs.sof3Gate23]
      exact ExS.ite hcondEv (truthy_boolVal true) (ExS.ret (EvE.const _)))))
  have hbody : ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, ro⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 23))) s6 := by
    dsimp [Gen.ni_jpeg_header_sof, NANO.C.Proofs.sof3Set5, NANO.C.Proofs.sof3Set6,
      NANO.C.Proofs.sof3Gate21, sofStore19, sofStore12, sofStore8, sofStore22]
    exact ExS.seq hs5 (ExS.seq hs6 (ExS.seq hs21
      (ExS.seq hs19 (ExS.seq hs12 (ExS.seq hs8 (ExS.seq hs22
        (by simpa [NANO.C.Proofs.sof3Rest, NANO.C.Proofs.sof3Gate22,
          NANO.C.Proofs.sof3Gate6, NANO.C.Proofs.sof3Gate23,
          NANO.C.Proofs.sof3Set4, NANO.C.Proofs.sof2FinalStores] using hGateSeq)))))))
  refine ⟨s6, hbody, hmem6, hro6, ?_⟩
  dsimp [SofPost, blkP]



/-! ### Specialized SOF error theorems (no WalkTrace, no callee witness) -/

private theorem sof_err_bounds (d : List UInt8) (segLen : Nat) (hSegLen : rd16be d 3 = segLen) :
    segLen < 65536 ∧ segLen < U64MAX := by
  have h16 : segLen < 65536 := by rw [← hSegLen]; exact rd16be_lt d 3
  constructor
  · exact h16
  · change segLen < 18446744073709551616
    omega

theorem ni_jpeg_header_exs_sof22 (m : Mem) (bd ip size mk segLen : Nat) (d blk : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hinfo : m ip = some blk)
    (hsl : size ≤ d.length) (hlen : d.length < U64MAX) (hsize : 4 ≤ size)
    (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (hbdne : bd ≠ ip) (hblklen : blk.length = 3328)
    (hlt : 2 + 1 < size) (hmark : byteAt d 2 = mk)
    (hnotTrunc : ¬ 2 + 3 > size) (hSegLen : rd16be d 3 = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ 2 + 3 + segLen - 2 > size))
    (hmkval : mk = 192) (hsdl6 : 6 ≤ segLen - 2)
    (prec hgt wid ncomp : Nat)
    (hDprec : (d.drop 5).take 1 = [prec.toUInt8]) (hprec8 : prec < 256)
    (hHgt : rd16be d 6 = hgt) (hhgt16 : hgt < 65536)
    (hWid : rd16be d 8 = wid) (hwid16 : wid < 65536)
    (hNcomp : (d.drop 10).take 1 = [ncomp.toUInt8]) (hncomp8 : ncomp < 256)
    (hcond : prec ≠ 8 ∨ (prec = 8 ∧ wid = 0) ∨ (prec = 8 ∧ wid ≠ 0 ∧ hgt = 0))
    (hspecSeg : jpegSeg d size mk 3 ({} : JpegSt) = .error 22)
    (hspecLoop : jpegHeaderLoop (size + 1) d size 2 {} = .error 22)
    (hspec : jpegHeader size d = .error 22) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 22))) s' ∧
      s'.mem = m.upd ip blkF ∧ jpegHeader size d = .error 22 := by
  have hs16 := (sof_err_bounds d segLen hSegLen).1
  have hoff4 : 2 + 4 < U64MAX := by norm_num [U64MAX]
  have hoffseg : 2 + 3 + segLen < U64MAX := by
    change 2 + 3 + segLen < 18446744073709551616
    omega
  have hoff6 : 5 + 6 ≤ d.length := by omega
  have hseg : rd16be d 3 = (segLen - 2) + 2 := by omega
  let blkP := NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp
  have hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 5, .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 22))) sF ∧
      sF.mem = m.upd ip blkP ∧ sF.ro = false ∧
      SofPost blk blkP prec hgt wid ncomp :=
    sof_callee22 m bd ip 5 (segLen - 2) prec hgt wid ncomp d blk false rfl hm hinfo hbdne
      hlen hblklen hsdl6 hDprec hprec8 hHgt hhgt16 hWid hwid16 hNcomp hncomp8 hoff6 hcond
  have H : WalkTraceRelaxed bd ip size d ro m (size + 1) 2 ({} : JpegSt) 22 :=
    walkTrace_sof_relaxed m bd ip size 2 mk segLen 22 d ro blkP hro hm hsl hlen
      (by norm_num [U64MAX]) hoff4 hoffseg (size + 1) (by omega) ({} : JpegSt)
      hlt hmark hnotTrunc hSegLen hnotBad hmkval (by norm_num) (by norm_num) (by norm_num)
      (hcallee.imp (by intro sF h; exact ⟨h.1, h.2.1, h.2.2.1⟩)) hspecSeg
  exact ni_jpeg_header_exs_of_walk_relaxed m bd ip size d ro hro hm hsl hlen blk hinfo 22
    H hspec hsize hd0 hd1

theorem ni_jpeg_header_exs_sof6 (m : Mem) (bd ip size mk segLen : Nat) (d blk : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hinfo : m ip = some blk)
    (hsl : size ≤ d.length) (hlen : d.length < U64MAX) (hsize : 4 ≤ size)
    (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (hbdne : bd ≠ ip) (hblklen : blk.length = 3328)
    (hlt : 2 + 1 < size) (hmark : byteAt d 2 = mk)
    (hnotTrunc : ¬ 2 + 3 > size) (hSegLen : rd16be d 3 = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ 2 + 3 + segLen - 2 > size))
    (hmkval : mk = 192) (hsdl6 : 6 ≤ segLen - 2)
    (prec hgt wid ncomp : Nat)
    (hDprec : (d.drop 5).take 1 = [prec.toUInt8]) (hprec8 : prec < 256)
    (hHgt : rd16be d 6 = hgt) (hhgt16 : hgt < 65536)
    (hWid : rd16be d 8 = wid) (hwid16 : wid < 65536)
    (hNcomp : (d.drop 10).take 1 = [ncomp.toUInt8]) (hncomp8 : ncomp < 256)
    (hprecEq : prec = 8) (hwidNe : wid ≠ 0) (hhgtNe : hgt ≠ 0)
    (hbad : ncomp ≠ 1 ∧ ncomp ≠ 3)
    (hspecSeg : jpegSeg d size mk 3 ({} : JpegSt) = .error 6)
    (hspecLoop : jpegHeaderLoop (size + 1) d size 2 {} = .error 6)
    (hspec : jpegHeader size d = .error 6) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 6))) s' ∧
      s'.mem = m.upd ip blkF ∧ jpegHeader size d = .error 6 := by
  have hs16 := (sof_err_bounds d segLen hSegLen).1
  have hoff4 : 2 + 4 < U64MAX := by norm_num [U64MAX]
  have hoffseg : 2 + 3 + segLen < U64MAX := by
    change 2 + 3 + segLen < 18446744073709551616
    omega
  have hoff6 : 5 + 6 ≤ d.length := by omega
  let blkP := NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp
  have hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 5, .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 6))) sF ∧
      sF.mem = m.upd ip blkP ∧ sF.ro = false ∧
      SofPost blk blkP prec hgt wid ncomp :=
    sof_callee6 m bd ip 5 (segLen - 2) prec hgt wid ncomp d blk false rfl hm hinfo hbdne
      hlen hblklen hsdl6 hDprec hprec8 hHgt hhgt16 hWid hwid16 hNcomp hncomp8 hoff6
      hprecEq hwidNe hhgtNe hbad
  have H : WalkTraceRelaxed bd ip size d ro m (size + 1) 2 ({} : JpegSt) 6 :=
    walkTrace_sof_relaxed m bd ip size 2 mk segLen 6 d ro blkP hro hm hsl hlen
      (by norm_num [U64MAX]) hoff4 hoffseg (size + 1) (by omega) ({} : JpegSt)
      hlt hmark hnotTrunc hSegLen hnotBad hmkval (by norm_num) (by norm_num) (by norm_num)
      (hcallee.imp (by intro sF h; exact ⟨h.1, h.2.1, h.2.2.1⟩)) hspecSeg
  exact ni_jpeg_header_exs_of_walk_relaxed m bd ip size d ro hro hm hsl hlen blk hinfo 6
    H hspec hsize hd0 hd1

theorem ni_jpeg_header_exs_sof23 (m : Mem) (bd ip size mk segLen : Nat) (d blk : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hinfo : m ip = some blk)
    (hsl : size ≤ d.length) (hlen : d.length < U64MAX) (hsize : 4 ≤ size)
    (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (hbdne : bd ≠ ip) (hblklen : blk.length = 3328)
    (hlt : 2 + 1 < size) (hmark : byteAt d 2 = mk)
    (hnotTrunc : ¬ 2 + 3 > size) (hSegLen : rd16be d 3 = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ 2 + 3 + segLen - 2 > size))
    (hmkval : mk = 192) (hsdl6 : 6 ≤ segLen - 2)
    (prec hgt wid ncomp : Nat)
    (hDprec : (d.drop 5).take 1 = [prec.toUInt8]) (hprec8 : prec < 256)
    (hHgt : rd16be d 6 = hgt) (hhgt16 : hgt < 65536)
    (hWid : rd16be d 8 = wid) (hwid16 : wid < 65536)
    (hNcomp : (d.drop 10).take 1 = [ncomp.toUInt8]) (hncomp8 : ncomp < 256)
    (hprecEq : prec = 8) (hwidNe : wid ≠ 0) (hhgtNe : hgt ≠ 0)
    (hncompVal : ncomp = 1 ∨ ncomp = 3) (hbad23 : segLen - 2 < 6 + 3 * ncomp)
    (hspecSeg : jpegSeg d size mk 3 ({} : JpegSt) = .error 23)
    (hspecLoop : jpegHeaderLoop (size + 1) d size 2 {} = .error 23)
    (hspec : jpegHeader size d = .error 23) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 23))) s' ∧
      s'.mem = m.upd ip blkF ∧ jpegHeader size d = .error 23 := by
  have hs16 := (sof_err_bounds d segLen hSegLen).1
  have hoff4 : 2 + 4 < U64MAX := by norm_num [U64MAX]
  have hoffseg : 2 + 3 + segLen < U64MAX := by
    change 2 + 3 + segLen < 18446744073709551616
    omega
  have hoff6 : 5 + 6 ≤ d.length := by omega
  let blkP := NANO.C.Proofs.sof2PrologueBlock blk prec hgt wid ncomp
  have hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 5, .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 23))) sF ∧
      sF.mem = m.upd ip blkP ∧ sF.ro = false ∧
      SofPost blk blkP prec hgt wid ncomp :=
    sof_callee23 m bd ip 5 (segLen - 2) prec hgt wid ncomp d blk false rfl hm hinfo hbdne
      hlen hblklen hsdl6 hDprec hprec8 hHgt hhgt16 hWid hwid16 hNcomp hncomp8 hoff6
      hprecEq hwidNe hhgtNe hncompVal hbad23
  have H : WalkTraceRelaxed bd ip size d ro m (size + 1) 2 ({} : JpegSt) 23 :=
    walkTrace_sof_relaxed m bd ip size 2 mk segLen 23 d ro blkP hro hm hsl hlen
      (by norm_num [U64MAX]) hoff4 hoffseg (size + 1) (by omega) ({} : JpegSt)
      hlt hmark hnotTrunc hSegLen hnotBad hmkval (by norm_num) (by norm_num) (by norm_num)
      (hcallee.imp (by intro sF h; exact ⟨h.1, h.2.1, h.2.2.1⟩)) hspecSeg
  exact ni_jpeg_header_exs_of_walk_relaxed m bd ip size d ro hro hm hsl hlen blk hinfo 23
    H hspec hsize hd0 hd1

/-! ### Local/ro preservation for DHT loops (copied from NiJpegHeaderDhtTop2) -/

private theorem res_bind_ok2 {α β : Type} (x : Res α) (f : α → Res β) {r : β}
    (h : x.bind f = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x <;> simp_all

private theorem execStmt_locals_preserve2 (p : Prog) (k : Nat) :
    ∀ n (s : State) (st : Stmt), stmtNoSet k st →
    ∀ o s', execStmt p n s st = .ok (o, s') → s'.locals k = s.locals k := by
  intro n
  induction n with
  | zero =>
      intro s st h o s' hres
      simp [execStmt] at hres
  | succ n ih =>
      intro s st h o s' hres
      cases st with
      | skip =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | set i e =>
          simp only [execStmt] at hres
          rcases res_bind_ok2 _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o
          subst s'
          have hki : k ≠ i := by intro hk; exact h hk.symm
          simp [Locals.upd, h, hki]
      | store ty a e =>
          simp only [execStmt] at hres
          rcases res_bind_ok2 _ _ hres with ⟨pa, hpa, hres1⟩
          rcases res_bind_ok2 _ _ hres1 with ⟨v, hv, hres2⟩
          rcases res_bind_ok2 _ _ hres2 with ⟨u, hu, hres3⟩
          rcases res_bind_ok2 _ _ hres3 with ⟨m, hm, hres4⟩
          simp at hres4
          rcases hres4 with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | eval e =>
          simp only [execStmt] at hres
          rcases res_bind_ok2 _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | call d f args =>
          exact False.elim h
      | seq a b =>
          have ha : stmtNoSet k a := h.1
          have hb : stmtNoSet k b := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok2 _ _ hres with ⟨r1, h1, hres1⟩
          rcases r1 with ⟨o1, s1⟩
          have hp1 := ih s a ha o1 s1 h1
          cases o1 with
          | normal =>
              have hp2 := ih s1 b hb o s' hres1
              rw [hp2, hp1]
          | brk =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | cont =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | ret v =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
      | ite c a b =>
          have ha : stmtNoSet k a := h.1
          have hb : stmtNoSet k b := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok2 _ _ hres with ⟨vc, hvc, hres1⟩
          rcases res_bind_ok2 _ _ hres1 with ⟨bc, hbc, hres2⟩
          cases bc
          · simp at hres2
            exact ih s b hb o s' hres2
          · simp at hres2
            exact ih s a ha o s' hres2
      | loop body step =>
          have hbody : stmtNoSet k body := h.1
          have hstep : stmtNoSet k step := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok2 _ _ hres with ⟨r1, h1, hres1⟩
          rcases r1 with ⟨o1, s1⟩
          have hp1 := ih s body hbody o1 s1 h1
          cases o1 with
          | brk =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | ret v =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | normal =>
              rcases res_bind_ok2 _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hp2 := ih s1 step hstep o2 s2 h2
              cases o2 with
              | normal =>
                  have hp3 := ih s2 (.loop body step) h o s' hres2
                  rw [hp3, hp2, hp1]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
          | cont =>
              rcases res_bind_ok2 _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hp2 := ih s1 step hstep o2 s2 h2
              cases o2 with
              | normal =>
                  have hp3 := ih s2 (.loop body step) h o s' hres2
                  rw [hp3, hp2, hp1]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
      | brk =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | cont =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | ret e =>
          cases e with
          | none =>
              simp [execStmt] at hres
              rcases hres with ⟨ho, hs⟩
              subst o
              subst s'
              rfl
          | some e =>
              change ((evalExpr p n s e).bind fun v => .ok (Outcome.ret (some v), s)) = .ok (o, s') at hres
              rcases res_bind_ok2 _ _ hres with ⟨v, hv, hres'⟩
              simp at hres'
              rcases hres' with ⟨ho, hs⟩
              subst o
              subst s'
              rfl

private theorem ExS.locals_preserve2 {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State}
    (h : ExS p s st o s') (k : Nat) (hno : stmtNoSet k st) :
    s'.locals k = s.locals k := by
  rcases h with ⟨K, hK⟩
  exact execStmt_locals_preserve2 p k (K + 10) s st hno o s' (hK (K + 10) (by omega))


private theorem execStmt_ro_preserve2 (p : Prog) :
    ∀ n (s : State) (st : Stmt), stmtNoCall st → ∀ o s',
      execStmt p n s st = .ok (o, s') → s'.ro = s.ro := by
  intro n
  induction n with
  | zero =>
      intro s st hnc o s' hres
      simp [execStmt] at hres
  | succ n ih =>
      intro s st hnc o s' hres
      cases st with
      | skip =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | set i e =>
          simp only [execStmt] at hres
          rcases res_bind_ok2 _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | store ty a e =>
          simp only [execStmt] at hres
          rcases res_bind_ok2 _ _ hres with ⟨pa, hpa, hres1⟩
          rcases res_bind_ok2 _ _ hres1 with ⟨v, hv, hres2⟩
          rcases res_bind_ok2 _ _ hres2 with ⟨u, hu, hres3⟩
          rcases res_bind_ok2 _ _ hres3 with ⟨m, hm, hres4⟩
          simp at hres4
          rcases hres4 with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | eval e =>
          simp only [execStmt] at hres
          rcases res_bind_ok2 _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | call d f args =>
          exact False.elim hnc
      | seq a b =>
          simp only [execStmt] at hres
          rcases res_bind_ok2 _ _ hres with ⟨r1, h1, hres1⟩
          rcases r1 with ⟨o1, s1⟩
          have h1a : stmtNoCall a := hnc.1
          have hp1 := ih s a h1a o1 s1 h1
          cases o1 with
          | normal =>
              have hp2 := ih s1 b hnc.2 o s' hres1
              rw [hp2, hp1]
          | brk =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | cont =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | ret v =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
      | ite c a b =>
          simp only [execStmt] at hres
          rcases res_bind_ok2 _ _ hres with ⟨vc, hvc, hres1⟩
          rcases res_bind_ok2 _ _ hres1 with ⟨bc, hbc, hres2⟩
          cases bc
          · simp at hres2
            exact ih s b hnc.2 o s' hres2
          · simp at hres2
            exact ih s a hnc.1 o s' hres2
      | loop body step =>
          simp only [execStmt] at hres
          rcases res_bind_ok2 _ _ hres with ⟨r1, h1, hres1⟩
          rcases r1 with ⟨o1, s1⟩
          have hp1 := ih s body hnc.1 o1 s1 h1
          cases o1 with
          | brk =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | ret v =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | normal =>
              rcases res_bind_ok2 _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hp2 := ih s1 step hnc.2 o2 s2 h2
              cases o2 with
              | normal =>
                  have hp3 := ih s2 (.loop body step) hnc o s' hres2
                  rw [hp3, hp2, hp1]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
          | cont =>
              rcases res_bind_ok2 _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hp2 := ih s1 step hnc.2 o2 s2 h2
              cases o2 with
              | normal =>
                  have hp3 := ih s2 (.loop body step) hnc o s' hres2
                  rw [hp3, hp2, hp1]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
      | brk =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | cont =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | ret e =>
          cases e with
          | none =>
              simp [execStmt] at hres
              rcases hres with ⟨ho, hs⟩
              subst o
              subst s'
              rfl
          | some e =>
              simp only [execStmt] at hres
              rcases res_bind_ok2 _ _ hres with ⟨v, hv, hres'⟩
              simp at hres'
              rcases hres' with ⟨ho, hs⟩
              subst o
              subst s'
              rfl


private theorem stmtNoCall_loop0_r : stmtNoCall Gen.ni_jpeg_header_dht_loop0 := by
  rw [← dhtLoop_eq]
  simp [stmtNoCall, dhtLoop, dhtBody, dhtThen, dhtStore, dhtSetCount, dhtStep]

private theorem stmtNoCall_loop1 : stmtNoCall Gen.ni_jpeg_header_dht_loop1 := by
  rw [← dhtValLoop_eq]
  simp [stmtNoCall, dhtValLoop, dhtValBody, dhtValStore, dhtStep]

private theorem stmtNoCall_loop2 : stmtNoCall Gen.ni_jpeg_header_dht_loop2 := by
  rw [← dhtMinLoop_eq]
  simp [stmtNoCall, dhtMinLoop, dhtMinBody, dhtMinInner, dhtMinThenZero,
    dhtMinThenNonzero, dhtStoreMinZero, dhtStoreMaxZero, dhtStorePtrZero,
    dhtStorePtrNz, dhtStoreMinNz, dhtSetCodeAdd1, dhtStoreMaxNz, dhtSetCodeInc,
    dhtSetKAdd, dhtShlCode, dhtStep]

private theorem ExS.ro_preserve2 {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State}
    (h : ExS p s st o s') (hnc : stmtNoCall st) : s'.ro = s.ro := by
  rcases h with ⟨K, hK⟩
  exact execStmt_ro_preserve2 p (K + 10) s st hnc o s' (hK (K + 10) (by omega))


/-! ### DHT concrete relaxed callees (first segment, p = 0) -/

def dhtPrefixToGate27 : Stmt :=
  (Stmt.seq (Stmt.seq (Stmt.seq (Stmt.seq (Stmt.seq (Stmt.seq (Stmt.seq (Stmt.seq (Stmt.seq (Stmt.seq (Stmt.seq NANO.C.Proofs.dhtSet8Zero NANO.C.Proofs.dhtSet11Zero) NANO.C.Proofs.dhtSet12Zero) NANO.C.Proofs.dhtGate25) NANO.C.Proofs.dhtSet5Load) NANO.C.Proofs.dhtSet4Inc1) NANO.C.Proofs.dhtSet6Cls) NANO.C.Proofs.dhtSet7Id) NANO.C.Proofs.dhtGate26) NANO.C.Proofs.dhtSet10Idx) (Stmt.seq NANO.C.Proofs.dhtSet9Zero Gen.ni_jpeg_header_dht_loop0)) NANO.C.Proofs.dhtSet4Add16)
private theorem dht_zero_locals2 (s : State) :
    ∃ s1 s2 s3 : State,
      ExS Gen.prog s NANO.C.Proofs.dhtSet8Zero .normal s1 ∧
      ExS Gen.prog s1 NANO.C.Proofs.dhtSet11Zero .normal s2 ∧
      ExS Gen.prog s2 NANO.C.Proofs.dhtSet12Zero .normal s3 ∧
      s3.locals 0 = s.locals 0 ∧ s3.locals 1 = s.locals 1 ∧
      s3.locals 2 = s.locals 2 ∧ s3.locals 3 = s.locals 3 ∧
      s3.locals 4 = s.locals 4 ∧ s3.locals 8 = some (.int NANO.C.Proofs.dhtU32 0) ∧
      s3.mem = s.mem ∧ s3.ro = s.ro := by
  let s1 : State := { s with locals := s.locals.upd 8 (.int NANO.C.Proofs.dhtU32 0) }
  let s2 : State := { s1 with locals := s1.locals.upd 11 (.int NANO.C.Proofs.dhtI32 0) }
  let s3 : State := { s2 with locals := s2.locals.upd 12 (.int NANO.C.Proofs.dhtU32 0) }
  have h1 : ExS Gen.prog s NANO.C.Proofs.dhtSet8Zero .normal s1 := by
    dsimp [NANO.C.Proofs.dhtSet8Zero, s1]
    exact ExS.set (EvE.const (.int NANO.C.Proofs.dhtU32 0))
  have h2 : ExS Gen.prog s1 NANO.C.Proofs.dhtSet11Zero .normal s2 := by
    dsimp [NANO.C.Proofs.dhtSet11Zero, s2]
    exact ExS.set (EvE.const (.int NANO.C.Proofs.dhtI32 0))
  have h3 : ExS Gen.prog s2 NANO.C.Proofs.dhtSet12Zero .normal s3 := by
    dsimp [NANO.C.Proofs.dhtSet12Zero, s3]
    exact ExS.set (EvE.const (.int NANO.C.Proofs.dhtU32 0))
  exact ⟨s1, s2, s3, h1, h2, h3, rfl, rfl, rfl, rfl, rfl,
    (by rfl : s3.locals 8 = some (.int NANO.C.Proofs.dhtU32 0)), rfl, rfl⟩

private theorem dht_outer_true2 (s : State) (sdl : Nat)
    (hl3 : s.locals 3 = some (.int u64 sdl))
    (hl4 : s.locals 4 = some (.int u64 0)) (hsdl : 0 < sdl) :
    EvE Gen.prog s NANO.C.Proofs.dhtOuterCond (boolVal true) := by
  exact EvE.bin (EvE.var hl4) (EvE.var hl3) (by rw [bin_u64_lt]; simp [hsdl])

private theorem dht_bin_shr_i32_u32 (x : Nat) (hx : x < 2147483648) :
    evalBin .shr (some NANO.C.Proofs.dhtI32) (.int NANO.C.Proofs.dhtI32 x)
      (.int NANO.C.Proofs.dhtU32 4) = .ok (.int NANO.C.Proofs.dhtI32 (x / 16)) := by
  have h := bin_shr_i32 (x := x) (k := 4) hx (by omega)
  simpa [evalBin, evalBinInt, binInt, NANO.C.isPtr, IntTy.toInt] using h

private theorem dht_and15 (x : Nat) : x &&& 15 = x % 16 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 4
  simpa using this

private theorem dht_u8_u32_cast (n : Nat) (h : n < 256) :
    evalCast NANO.C.Proofs.dhtU32 (.int NANO.C.Proofs.dhtU8 n) = .ok (.int NANO.C.Proofs.dhtU32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

private theorem dht_i32_u8_cast (k : Nat) (hk : k < 256) :
    evalCast NANO.C.Proofs.dhtU8 (.int NANO.C.Proofs.dhtI32 k) = .ok (.int NANO.C.Proofs.dhtU8 k) := by
  simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt,
    show ¬ (2147483648 ≤ k) by omega, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ (k : Int))
      (by omega : (k : Int) < 256)]

private theorem dht_u32_u8_cast (k : Nat) (hk : k < 256) :
    evalCast NANO.C.Proofs.dhtU8 (.int NANO.C.Proofs.dhtU32 k) = .ok (.int NANO.C.Proofs.dhtU8 k) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hk]

/-- Build the DHT callee up to (but not including) gate 27.  The 16-byte
    bits-copy loop updates the info block; its result is `dhtBitsWrite`. -/
private theorem dht_callee_prefix (m : Mem) (bd ip off sdl info : Nat) (d blk : List UInt8)
    (hmd : m bd = some d) (hinfoMem : m ip = some blk) (hbdne : bd ≠ ip)
    (hdl : d.length < U64MAX) (hblklen : blk.length = 3328)
    (hsdl64 : sdl < U64MAX) (hsdlpos : 0 < sdl)
    (hnot25 : ¬ 17 > sdl) (hinfo : byteAt d off = info)
    (hnot26 : ¬ (info % 16 > 3 ∨ info / 16 > 1))
    (count : Nat) (hcount : dhtCount d (off + 1) 16 = count)
    (hcnt32 : count < 4294967296)
    (hsrc : off + 1 + 16 ≤ d.length) (hoffpi : off + 1 + 16 < U64MAX)
    (hsum : dhtCount d (off + 1) 16 < 4294967296) :
    ∃ s1 sF : State, ∃ blkF : List UInt8,
      ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, false⟩
        (.set 4 (.cast NANO.C.Proofs.dhtU64 (.const (.int NANO.C.Proofs.dhtU32 0)))) .normal s1 ∧
      ExS Gen.prog s1 dhtPrefixToGate27 .normal sF ∧
      sF.mem = m.upd ip blkF ∧ sF.ro = false ∧
      sF.locals 3 = some (.int u64 sdl) ∧
      sF.locals 4 = some (.int u64 17) ∧
      sF.locals 8 = some (.int NANO.C.Proofs.dhtU32 count) ∧
      s1.locals 3 = some (.int u64 sdl) ∧ s1.locals 4 = some (.int u64 0) ∧
      DhtPost blk blkF d (info / 16 * 4 + info % 16) (off + 1) := by
  classical
  let s0 : State := ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, false⟩
  have hsetE : EvE Gen.prog s0 (.cast NANO.C.Proofs.dhtU64
      (.const (.int NANO.C.Proofs.dhtU32 0))) (.int u64 0) :=
    EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega))
  let s1 : State := { s0 with locals := s0.locals.upd 4 (.int u64 0) }
  have hSet4 : ExS Gen.prog s0 (.set 4 (.cast NANO.C.Proofs.dhtU64
      (.const (.int NANO.C.Proofs.dhtU32 0)))) .normal s1 := by
    dsimp [s1]
    exact ExS.set hsetE
  have hl0 : s1.locals 0 = some (.ptr bd 0) := by rfl
  have hl1 : s1.locals 1 = some (.ptr ip 0) := by rfl
  have hl2 : s1.locals 2 = some (.int u64 off) := by rfl
  have hl3 : s1.locals 3 = some (.int u64 sdl) := by rfl
  have hl4 : s1.locals 4 = some (.int u64 0) := by rfl
  have hro1 : s1.ro = false := rfl
  have hmem1 : s1.mem = m := rfl
  obtain ⟨s2, s3, s4, hz8, hz11, hz12, H0, H1, H2, H3, H4, H8, Hm4, Hro4⟩ := dht_zero_locals2 s1
  have hl3_4 : s4.locals 3 = some (.int u64 sdl) := by rw [H3]; exact hl3
  have hl4_4 : s4.locals 4 = some (.int u64 0) := by rw [H4]; exact hl4
  have hm4 : s4.mem = m := by rw [Hm4, hmem1]
  have hro4 : s4.ro = false := by rw [Hro4, hro1]
  have hskip25 : ExS Gen.prog s4 NANO.C.Proofs.dhtGate25 .normal s4 :=
    NANO.C.Proofs.dht_gate25_skip_exs s4 0 sdl hl3_4 hl4_4 (by omega) hnot25
  have hmBD4 : s4.mem bd = some d := by rw [hm4]; exact hmd
  have hl0_4 : s4.locals 0 = some (.ptr bd 0) := by rw [H0]; exact hl0
  have hl1_4 : s4.locals 1 = some (.ptr ip 0) := by rw [H1]; exact hl1
  have hl2_4 : s4.locals 2 = some (.int u64 off) := by rw [H2]; exact hl2
  have hoffU : off < U64MAX := by
    have hle : off ≤ off + 1 + 16 := by omega
    exact lt_of_le_of_lt (le_trans hle hsrc) hdl
  have hoffD : off ≤ d.length := by
    exact le_trans (show off ≤ off + 1 + 16 by omega) hsrc
  have hAdd5 : EvE Gen.prog s4 (.bin .add (some u64) (.var 2) (.var 4))
      (.int u64 (off + 0)) :=
    EvE.bin (EvE.var hl2_4) (EvE.var hl4_4) (by
      rw [bin_u64_add]
      exact lt_of_le_of_lt (show off + 0 ≤ off + 1 + 16 by omega) (lt_of_le_of_lt hsrc hdl))
  have hPtr5 : EvE Gen.prog s4 (.index (.var 0)
      (.bin .add (some u64) (.var 2) (.var 4)) 1) (.ptr bd off) := by
    refine EvE.index (EvE.var hl0_4) hAdd5 ?_
    simp [ptrAddN, hmBD4, hoffU, hoffD]
  have hLoad5 : EvE Gen.prog s4
      (.load (.int NANO.C.Proofs.dhtU8) (.index (.var 0)
        (.bin .add (some u64) (.var 2) (.var 4)) 1)) (.int NANO.C.Proofs.dhtU8 info) := by
    have h := EvE.load hPtr5 (load_u8_at s4.mem bd off d hmBD4 (by omega))
    simpa [hinfo] using h
  let s5 : State := { s4 with locals := s4.locals.upd 5 (.int NANO.C.Proofs.dhtU8 info) }
  have hSet5 : ExS Gen.prog s4 NANO.C.Proofs.dhtSet5Load .normal s5 := by
    dsimp [NANO.C.Proofs.dhtSet5Load, s5]
    exact ExS.set hLoad5
  have hl4_5 : s5.locals 4 = some (.int u64 0) := by simpa [s5] using hl4_4
  have hl5_5 : s5.locals 5 = some (.int NANO.C.Proofs.dhtU8 info) := by simp [s5]
  have hCast4 : EvE Gen.prog s5 (.cast u64 (.var 4)) (.int u64 0) :=
    EvE.cast (EvE.var hl4_5) (by simp [evalCast, IntTy.modulus, IntTy.toInt])
  have hAdd4 : EvE Gen.prog s5
      (.bin .add (some u64) (.cast u64 (.var 4)) (.const (.int u64 1)))
      (.int u64 1) :=
    EvE.bin hCast4 (EvE.const _) (by rw [bin_u64_add]; norm_num)
  have hCast4out : EvE Gen.prog s5
      (.cast u64 (.bin .add (some u64) (.cast u64 (.var 4)) (.const (.int u64 1))))
      (.int u64 1) :=
    EvE.cast hAdd4 (by simp [evalCast, IntTy.modulus, IntTy.toInt])
  let s6 : State := { s5 with locals := s5.locals.upd 4 (.int u64 1) }
  have hSet4Inc1 : ExS Gen.prog s5 NANO.C.Proofs.dhtSet4Inc1 .normal s6 := by
    dsimp [NANO.C.Proofs.dhtSet4Inc1, s6]
    exact ExS.set hCast4out
  have hl4_6 : s6.locals 4 = some (.int u64 1) := by simp [s6]
  have hl5_6 : s6.locals 5 = some (.int NANO.C.Proofs.dhtU8 info) := by simpa [s6] using hl5_5
  have hinfo256 : info < 256 := by rw [← hinfo]; exact byteAt_lt d off
  have hCast5i32 : EvE Gen.prog s6 (.cast NANO.C.Proofs.dhtI32 (.var 5))
      (.int NANO.C.Proofs.dhtI32 info) :=
    EvE.cast (EvE.var hl5_6) (by
      simp [evalCast, IntTy.modulus, IntTy.toInt,
        Nat.mod_eq_of_lt (by omega : info < 4294967296)])
  have hShr : EvE Gen.prog s6
      (.bin .shr (some NANO.C.Proofs.dhtI32) (.cast NANO.C.Proofs.dhtI32 (.var 5))
        (.const (.int NANO.C.Proofs.dhtU32 4))) (.int NANO.C.Proofs.dhtI32 (info / 16)) :=
    EvE.bin hCast5i32 (EvE.const _) (dht_bin_shr_i32_u32 info (by omega))
  have hCastCls : EvE Gen.prog s6
      (.cast NANO.C.Proofs.dhtU8 (.bin .shr (some NANO.C.Proofs.dhtI32)
        (.cast NANO.C.Proofs.dhtI32 (.var 5)) (.const (.int NANO.C.Proofs.dhtU32 4))))
      (.int NANO.C.Proofs.dhtU8 (info / 16)) :=
    EvE.cast hShr (dht_i32_u8_cast (info / 16)
      (lt_of_le_of_lt (Nat.div_le_self info 16) hinfo256))
  let s7 : State := { s6 with locals := s6.locals.upd 6 (.int NANO.C.Proofs.dhtU8 (info / 16)) }
  have hSet6 : ExS Gen.prog s6 NANO.C.Proofs.dhtSet6Cls .normal s7 := by
    dsimp [NANO.C.Proofs.dhtSet6Cls, s7]
    exact ExS.set hCastCls
  have hl5_7 : s7.locals 5 = some (.int NANO.C.Proofs.dhtU8 info) := by simpa [s7] using hl5_6
  have hl6_7 : s7.locals 6 = some (.int NANO.C.Proofs.dhtU8 (info / 16)) := by simp [s7]
  have hCast5u32 : EvE Gen.prog s7 (.cast NANO.C.Proofs.dhtU32 (.var 5))
      (.int NANO.C.Proofs.dhtU32 info) :=
    EvE.cast (EvE.var hl5_7) (dht_u8_u32_cast info hinfo256)
  have hBand : EvE Gen.prog s7
      (.bin .band (some NANO.C.Proofs.dhtU32) (.cast NANO.C.Proofs.dhtU32 (.var 5))
        (.const (.int NANO.C.Proofs.dhtU32 15))) (.int NANO.C.Proofs.dhtU32 (info &&& 15)) :=
    EvE.bin hCast5u32 (EvE.const _) (bin_u32_band info 15)
  have hBand' : EvE Gen.prog s7
      (.bin .band (some NANO.C.Proofs.dhtU32) (.cast NANO.C.Proofs.dhtU32 (.var 5))
        (.const (.int NANO.C.Proofs.dhtU32 15))) (.int NANO.C.Proofs.dhtU32 (info % 16)) := by
    simpa [dht_and15] using hBand
  have hCastId : EvE Gen.prog s7
      (.cast NANO.C.Proofs.dhtU8 (.bin .band (some NANO.C.Proofs.dhtU32)
        (.cast NANO.C.Proofs.dhtU32 (.var 5)) (.const (.int NANO.C.Proofs.dhtU32 15))))
      (.int NANO.C.Proofs.dhtU8 (info % 16)) :=
    EvE.cast hBand' (dht_u32_u8_cast (info % 16)
      (lt_of_lt_of_le (Nat.mod_lt info (by omega : 0 < 16)) (by norm_num : 16 ≤ 256)))
  let s8 : State := { s7 with locals := s7.locals.upd 7 (.int NANO.C.Proofs.dhtU8 (info % 16)) }
  have hSet7 : ExS Gen.prog s7 NANO.C.Proofs.dhtSet7Id .normal s8 := by
    dsimp [NANO.C.Proofs.dhtSet7Id, s8]
    exact ExS.set hCastId
  have hl6_8 : s8.locals 6 = some (.int NANO.C.Proofs.dhtU8 (info / 16)) := by simpa [s8] using hl6_7
  have hl7_8 : s8.locals 7 = some (.int NANO.C.Proofs.dhtU8 (info % 16)) := by simp [s8]
  have hclsE : EvE Gen.prog s8 (.cast NANO.C.Proofs.dhtU32 (.var 6))
      (.int NANO.C.Proofs.dhtU32 (info / 16)) :=
    EvE.cast (EvE.var hl6_8) (dht_u8_u32_cast (info / 16)
      (lt_of_le_of_lt (Nat.div_le_self info 16) hinfo256))
  have hidE : EvE Gen.prog s8 (.cast NANO.C.Proofs.dhtU32 (.var 7))
      (.int NANO.C.Proofs.dhtU32 (info % 16)) :=
    EvE.cast (EvE.var hl7_8) (dht_u8_u32_cast (info % 16)
      (lt_of_lt_of_le (Nat.mod_lt info (by omega : 0 < 16)) (by norm_num : 16 ≤ 256)))
  have h1 : EvE Gen.prog s8
      (.bin .gt (some NANO.C.Proofs.dhtU32) (.cast NANO.C.Proofs.dhtU32 (.var 7))
        (.const (.int NANO.C.Proofs.dhtU32 3))) (boolVal (decide (info % 16 > 3))) :=
    EvE.bin hidE (EvE.const _) (by rw [bin_u32_gt])
  have h2 : EvE Gen.prog s8
      (.bin .gt (some NANO.C.Proofs.dhtU32) (.cast NANO.C.Proofs.dhtU32 (.var 6))
        (.const (.int NANO.C.Proofs.dhtU32 1))) (boolVal (decide (info / 16 > 1))) :=
    EvE.bin hclsE (EvE.const _) (by rw [bin_u32_gt])
  have hcond : EvE Gen.prog s8 NANO.C.Proofs.dhtCond26 (boolVal false) := by
    have hidnot : ¬ info % 16 > 3 := by intro h; exact hnot26 (Or.inl h)
    have hclsnot : ¬ info / 16 > 1 := by intro h; exact hnot26 (Or.inr h)
    have h1f : EvE Gen.prog s8
        (.bin .gt (some NANO.C.Proofs.dhtU32) (.cast NANO.C.Proofs.dhtU32 (.var 7))
          (.const (.int NANO.C.Proofs.dhtU32 3))) (boolVal false) := by
      simpa [decide_eq_false hidnot] using h1
    have h2f : EvE Gen.prog s8
        (.bin .gt (some NANO.C.Proofs.dhtU32) (.cast NANO.C.Proofs.dhtU32 (.var 6))
          (.const (.int NANO.C.Proofs.dhtU32 1))) (boolVal false) := by
      simpa [decide_eq_false hclsnot] using h2
    exact EvE.lor_false h1f (truthy_boolVal false) h2f (truthy_boolVal false)
  have hskip26 : ExS Gen.prog s8 NANO.C.Proofs.dhtGate26 .normal s8 := by
    dsimp [NANO.C.Proofs.dhtGate26]
    exact ExS.ite hcond (truthy_boolVal false) ExS.skip
  -- index = cls * 4 + id
  have hclsC : EvE Gen.prog s8 (.cast NANO.C.Proofs.dhtU32 (.var 6))
      (.int NANO.C.Proofs.dhtU32 (info / 16)) :=
    EvE.cast (EvE.var hl6_8) (dht_u8_u32_cast (info / 16)
      (lt_of_le_of_lt (Nat.div_le_self info 16) hinfo256))
  have hidC : EvE Gen.prog s8 (.cast NANO.C.Proofs.dhtU32 (.var 7))
      (.int NANO.C.Proofs.dhtU32 (info % 16)) :=
    EvE.cast (EvE.var hl7_8) (dht_u8_u32_cast (info % 16)
      (lt_of_lt_of_le (Nat.mod_lt info (by omega : 0 < 16)) (by norm_num : 16 ≤ 256)))
  have hmulIdx : EvE Gen.prog s8
      (.bin .mul (some NANO.C.Proofs.dhtU32) (.cast NANO.C.Proofs.dhtU32 (.var 6))
        (.const (.int NANO.C.Proofs.dhtU32 4))) (.int NANO.C.Proofs.dhtU32 ((info / 16) * 4)) :=
    EvE.bin hclsC (EvE.const _) (by
      simp [evalBin, evalBinInt, binInt, intOf, NANO.C.isPtr, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : (info / 16) * 4 < 4294967296)])
  have haddIdx : EvE Gen.prog s8
      (.bin .add (some NANO.C.Proofs.dhtU32)
        (.bin .mul (some NANO.C.Proofs.dhtU32) (.cast NANO.C.Proofs.dhtU32 (.var 6))
          (.const (.int NANO.C.Proofs.dhtU32 4))) (.cast NANO.C.Proofs.dhtU32 (.var 7)))
      (.int NANO.C.Proofs.dhtU32 ((info / 16) * 4 + info % 16)) :=
    EvE.bin hmulIdx hidC (by
      simp [evalBin, evalBinInt, binInt, intOf, NANO.C.isPtr, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : (info / 16) * 4 + info % 16 < 4294967296)])
  have hcastIdx : EvE Gen.prog s8
      (.cast NANO.C.Proofs.dhtU8 (.bin .add (some NANO.C.Proofs.dhtU32)
        (.bin .mul (some NANO.C.Proofs.dhtU32) (.cast NANO.C.Proofs.dhtU32 (.var 6))
          (.const (.int NANO.C.Proofs.dhtU32 4))) (.cast NANO.C.Proofs.dhtU32 (.var 7))))
      (.int NANO.C.Proofs.dhtU8 ((info / 16) * 4 + info % 16)) :=
    EvE.cast haddIdx (dht_u32_u8_cast _ (by
      have hclsle : info / 16 ≤ 1 := by
        have hn : ¬ info / 16 > 1 := by intro h; exact hnot26 (Or.inr h)
        omega
      have hidle : info % 16 ≤ 3 := by
        have hn : ¬ info % 16 > 3 := by intro h; exact hnot26 (Or.inl h)
        omega
      omega))
  let s9 : State := { s8 with locals := (s8.locals.upd 10
    (.int NANO.C.Proofs.dhtU8 ((info / 16) * 4 + info % 16))) }
  have hSet10 : ExS Gen.prog s8 NANO.C.Proofs.dhtSet10Idx .normal s9 := by
    dsimp [NANO.C.Proofs.dhtSet10Idx, s9]
    exact ExS.set hcastIdx
  have hl0_9 : s9.locals 0 = some (.ptr bd 0) := by simpa [s9, s8, s7, s6, s5] using hl0_4
  have hl1_9 : s9.locals 1 = some (.ptr ip 0) := by simpa [s9, s8, s7, s6, s5] using hl1_4
  have hl2_9 : s9.locals 2 = some (.int u64 off) := by simpa [s9, s8, s7, s6, s5] using hl2_4
  have hl4_9 : s9.locals 4 = some (.int u64 1) := by simpa [s9, s8, s7, s6, s5] using hl4_6
  have hl10_9 : s9.locals 10 = some (.int NANO.C.Proofs.dhtU8 ((info / 16) * 4 + info % 16)) := by simp [s9]
  have hro9 : s9.ro = false := hro4
  have hmI9 : s9.mem ip = some blk := by simpa [s9, s8, s7, s6, s5, hm4] using hinfoMem
  have hmem9 : ∀ j, j ≠ ip → s9.mem j = m j := by
    intro j hj
    simp [s9, s8, s7, s6, s5, hm4, hj]
  let s10 : State := { s9 with locals := s9.locals.upd 9 (.int NANO.C.Proofs.dhtI32 0) }
  have hSet9 : ExS Gen.prog s9 NANO.C.Proofs.dhtSet9Zero .normal s10 := by
    dsimp [NANO.C.Proofs.dhtSet9Zero, s10]
    exact ExS.set (EvE.const (.int NANO.C.Proofs.dhtI32 0))
  have hl0_10 : s10.locals 0 = some (.ptr bd 0) := by simpa [s10] using hl0_9
  have hl1_10 : s10.locals 1 = some (.ptr ip 0) := by simpa [s10] using hl1_9
  have hl2_10 : s10.locals 2 = some (.int u64 off) := by simpa [s10] using hl2_9
  have hl4_10 : s10.locals 4 = some (.int u64 1) := by simpa [s10] using hl4_9
  have hl10_10 : s10.locals 10 = some (.int NANO.C.Proofs.dhtU8 ((info / 16) * 4 + info % 16)) := by simpa [s10] using hl10_9
  have hro10 : s10.ro = false := hro9
  have hmI10 : s10.mem ip = some blk := by simpa [s10] using hmI9
  have hmem10 : ∀ j, j ≠ ip → s10.mem j = m j := by
    intro j hj
    simpa [s10] using hmem9 j hj
  have hl3_10 : s10.locals 3 = some (.int u64 sdl) := by
    simpa [s10, s9, s8, s7, s6, s5] using hl3_4
  have hl9_10 : s10.locals 9 = some (.int NANO.C.Proofs.dhtI32 0) := by simp [s10]
  have hl8_10 : s10.locals 8 = some (.int NANO.C.Proofs.dhtU32 0) := by
    simpa [s10, s9, s8, s7, s6, s5] using H8
  have hidxlt : (info / 16) * 4 + info % 16 < 8 := by
    have hclsle : info / 16 ≤ 1 := by
      have hn : ¬ info / 16 > 1 := by intro h; exact hnot26 (Or.inr h)
      omega
    have hidle : info % 16 ≤ 3 := by
      have hn : ¬ info % 16 > 3 := by intro h; exact hnot26 (Or.inl h)
      omega
    omega
  obtain ⟨s11, blkF, hloop0, hl9_11, hl8_11, hmI11, hlenF, hbytesF, houtF, hmem11⟩ :=
    NANO.C.Proofs.dht_count_loop_exs_zero m bd ip off 1 ((info / 16) * 4 + info % 16)
      d blk hmd hdl hsrc hoffpi hsum hblklen hidxlt hbdne s10 hro10
      hl0_10 hl1_10 hl2_10 hl4_10 hl10_10 hmI10 hmem10 hl9_10 hl8_10
  have hblkF : blkF = NANO.C.Proofs.dhtBitsWrite blk d ((info / 16) * 4 + info % 16) (off + 1) := by
    apply NANO.C.Proofs.dht_bits_stage_block (blk := blk) (blkF := blkF) (d := d)
      ((info / 16) * 4 + info % 16) (off + 1) hblklen hlenF hbytesF houtF
  have hcount' : NANO.C.Proofs.dhtCount d (off + 1) 16 = count := hcount
  have hl8_11' : s11.locals 8 = some (.int NANO.C.Proofs.dhtU32 count) := by
    rw [hl8_11, ← hcount']
  -- set4Add16: local 4 = 1 + 16 = 17
  have hnoSet4 : NANO.C.Proofs.stmtNoSet 4 Gen.ni_jpeg_header_dht_loop0 := by
    rw [← NANO.C.Proofs.dhtLoop_eq]
    simp [NANO.C.Proofs.stmtNoSet, NANO.C.Proofs.dhtLoop, NANO.C.Proofs.dhtBody,
      NANO.C.Proofs.dhtThen, NANO.C.Proofs.dhtStore, NANO.C.Proofs.dhtSetCount,
      NANO.C.Proofs.dhtStep]
  have hl4_11 : s11.locals 4 = some (.int u64 1) := by
    rw [ExS.locals_preserve2 hloop0 4 hnoSet4]
    exact hl4_10
  have hnoSet3 : NANO.C.Proofs.stmtNoSet 3 Gen.ni_jpeg_header_dht_loop0 := by
    rw [← NANO.C.Proofs.dhtLoop_eq]
    simp [NANO.C.Proofs.stmtNoSet, NANO.C.Proofs.dhtLoop, NANO.C.Proofs.dhtBody,
      NANO.C.Proofs.dhtThen, NANO.C.Proofs.dhtStore, NANO.C.Proofs.dhtSetCount,
      NANO.C.Proofs.dhtStep]
  have hl3_11 : s11.locals 3 = some (.int u64 sdl) := by
    rw [ExS.locals_preserve2 hloop0 3 hnoSet3]
    exact hl3_10
  have hCast4b : EvE Gen.prog s11 (.cast u64 (.var 4)) (.int u64 1) :=
    EvE.cast (EvE.var hl4_11) (by simp [evalCast, IntTy.modulus, IntTy.toInt])
  have hAdd16inner : EvE Gen.prog s11
      (.bin .add (some u64) (.cast u64 (.var 4))
        (.cast u64 (.cast u64 (.const (.int NANO.C.Proofs.dhtU32 16)))))
      (.int u64 (1 + 16)) := by
    have hc16 : EvE Gen.prog s11 (.cast u64 (.const (.int NANO.C.Proofs.dhtU32 16)))
        (.int u64 16) := EvE.cast (EvE.const _) (u32_u64_cast 16 (by omega))
    have hc16b : EvE Gen.prog s11
        (.cast u64 (.cast u64 (.const (.int NANO.C.Proofs.dhtU32 16)))) (.int u64 16) :=
      EvE.cast hc16 (by simp [evalCast, IntTy.modulus, IntTy.toInt])
    exact EvE.bin hCast4b hc16b (by rw [bin_u64_add]; norm_num)
  have hAdd16a : EvE Gen.prog s11
      (.cast u64 (.bin .add (some u64) (.cast u64 (.var 4))
        (.cast u64 (.cast u64 (.const (.int NANO.C.Proofs.dhtU32 16))))))
      (.int u64 (1 + 16)) :=
    EvE.cast hAdd16inner (by simp [evalCast, IntTy.modulus, IntTy.toInt])
  let s12 : State := { s11 with locals := s11.locals.upd 4 (.int u64 (1 + 16)) }
  have hSet4Add16 : ExS Gen.prog s11 NANO.C.Proofs.dhtSet4Add16 .normal s12 := by
    dsimp [NANO.C.Proofs.dhtSet4Add16, s12]
    exact ExS.set hAdd16a
  have hl3_12 : s12.locals 3 = some (.int u64 sdl) := by simpa [s12] using hl3_11
  have hl4_12 : s12.locals 4 = some (.int u64 17) := by
    simpa [s12] using hAdd16a
  have hl8_12 : s12.locals 8 = some (.int NANO.C.Proofs.dhtU32 count) := by
    simpa [s12] using hl8_11'
  have hmem11' : s11.mem = m.upd ip blkF := by
    ext j
    by_cases hj : j = ip
    · subst j
      rw [hmI11]
      simp [Mem.upd]
    · rw [hmem11 j hj]
      simp [Mem.upd, hj]
  have hmem12 : s12.mem = m.upd ip blkF := by simpa [s12] using hmem11' 
  have hnoCall0 : NANO.C.Proofs.stmtNoCall Gen.ni_jpeg_header_dht_loop0 := by
    rw [← NANO.C.Proofs.dhtLoop_eq]
    simp [NANO.C.Proofs.stmtNoCall, NANO.C.Proofs.dhtLoop, NANO.C.Proofs.dhtBody,
      NANO.C.Proofs.dhtThen, NANO.C.Proofs.dhtStore, NANO.C.Proofs.dhtSetCount,
      NANO.C.Proofs.dhtStep]
  have hro11 : s11.ro = false := by
    rw [ExS.ro_preserve2 hloop0 hnoCall0]
    exact hro10
  have hro12 : s12.ro = false := by simpa [s12] using hro11
  have hPrefix : ExS Gen.prog s1 dhtPrefixToGate27 .normal s12 := by
    dsimp [dhtPrefixToGate27]
    exact ExS.seq (ExS.seq (ExS.seq (ExS.seq (ExS.seq (ExS.seq (ExS.seq
      (ExS.seq (ExS.seq (ExS.seq (ExS.seq hz8 hz11) hz12) hskip25) hSet5)
      hSet4Inc1) hSet6) hSet7) hskip26) hSet10)
      (ExS.seq hSet9 hloop0)) hSet4Add16
  refine ⟨s1, s12, blkF, hSet4, hPrefix, hmem12, hro12, hl3_12, hl4_12, hl8_12,
    (by rfl : s1.locals 3 = some (.int u64 sdl)),
    (by rfl : s1.locals 4 = some (.int u64 0)), ?_⟩
  · dsimp [DhtPost]
    exact hblkF

private theorem dht_callee27 (m : Mem) (bd ip off sdl info : Nat) (d blk : List UInt8)
    (hmd : m bd = some d) (hinfoMem : m ip = some blk) (hbdne : bd ≠ ip)
    (hdl : d.length < U64MAX) (hblklen : blk.length = 3328)
    (hsdl64 : sdl < U64MAX) (hsdlpos : 0 < sdl)
    (hnot25 : ¬ 17 > sdl) (hinfo : byteAt d off = info)
    (hnot26 : ¬ (info % 16 > 3 ∨ info / 16 > 1))
    (count : Nat) (hcount : dhtCount d (off + 1) 16 = count)
    (hcnt32 : count < 4294967296)
    (hsrc : off + 1 + 16 ≤ d.length) (hoffpi : off + 1 + 16 < U64MAX)
    (hsum : dhtCount d (off + 1) 16 < 4294967296)
    (hgate27 : count = 0 ∨ count > 256) :
    ∃ sF : State, ∃ blkF : List UInt8, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 27))) sF ∧
      sF.mem = m.upd ip blkF ∧ sF.ro = false ∧
      DhtPost blk blkF d (info / 16 * 4 + info % 16) (off + 1) := by
  obtain ⟨s1, s12, blkF, hSet4, hPrefix, hmem12, hro12, hl3, hl4, hl8, hl3_1, hl4_1, hpost⟩ :=
    dht_callee_prefix m bd ip off sdl info d blk hmd hinfoMem hbdne hdl hblklen
      hsdl64 hsdlpos hnot25 hinfo hnot26 count hcount hcnt32 hsrc hoffpi hsum
  have hGate27 : ExS Gen.prog s12 NANO.C.Proofs.dhtGate27
      (.ret (some (.int NANO.C.Proofs.dhtI32 27))) s12 :=
    NANO.C.Proofs.dht_gate27_exs s12 count hl8 hgate27
  have hGateSeq : ExS Gen.prog s12
      (.seq NANO.C.Proofs.dhtGate27
        (.seq NANO.C.Proofs.dhtGate28
          (.seq (.seq NANO.C.Proofs.dhtSet9Zero Gen.ni_jpeg_header_dht_loop1)
            (.seq NANO.C.Proofs.dhtSet4AddCount
              (.seq (.seq NANO.C.Proofs.dhtSet9One Gen.ni_jpeg_header_dht_loop2)
                NANO.C.Proofs.dhtFinalStores)))))
      (.ret (some (.int i32 27))) s12 := by
    exact ExS.seq_ret hGate27
  have hSegBody : ExS Gen.prog s1 NANO.C.Proofs.dhtSegBody
      (.ret (some (.int i32 27))) s12 := by
    dsimp [NANO.C.Proofs.dhtSegBody]
    rw [← ExS.seq_assoc_iff, ← ExS.seq_assoc_iff, ← ExS.seq_assoc_iff,
      ← ExS.seq_assoc_iff, ← ExS.seq_assoc_iff, ← ExS.seq_assoc_iff,
      ← ExS.seq_assoc_iff, ← ExS.seq_assoc_iff, ← ExS.seq_assoc_iff,
      ← ExS.seq_assoc_iff, ← ExS.seq_assoc_iff]
    simpa [dhtPrefixToGate27] using (ExS.seq hPrefix hGateSeq)
  have hOuter : EvE Gen.prog s1 NANO.C.Proofs.dhtOuterCond (boolVal true) :=
    dht_outer_true2 s1 sdl hl3_1 hl4_1 hsdlpos
  have hITE : ExS Gen.prog s1
      (.ite NANO.C.Proofs.dhtOuterCond NANO.C.Proofs.dhtSegBody .brk)
      (.ret (some (.int i32 27))) s12 :=
    ExS.ite hOuter (truthy_boolVal true) hSegBody
  have hLoop : ExS Gen.prog s1 NANO.C.Proofs.dhtSegLoop
      (.ret (some (.int i32 27))) s12 := by
    rw [NANO.C.Proofs.dhtSegLoop_eq]
    exact ExS.loop_ret hITE
  have hbody : ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 27))) s12 := by
    simpa [Gen.ni_jpeg_header_dht, NANO.C.Proofs.dhtSegLoop_eq]
      using ExS.seq hSet4 (ExS.seq_ret hLoop)
  exact ⟨s12, blkF, hbody, hmem12, hro12, hpost⟩

private theorem dht_callee28 (m : Mem) (bd ip off sdl info : Nat) (d blk : List UInt8)
    (hmd : m bd = some d) (hinfoMem : m ip = some blk) (hbdne : bd ≠ ip)
    (hdl : d.length < U64MAX) (hblklen : blk.length = 3328)
    (hsdl64 : sdl < U64MAX) (hsdlpos : 0 < sdl)
    (hnot25 : ¬ 17 > sdl) (hinfo : byteAt d off = info)
    (hnot26 : ¬ (info % 16 > 3 ∨ info / 16 > 1))
    (count : Nat) (hcount : dhtCount d (off + 1) 16 = count)
    (hcnt32 : count < 4294967296)
    (hsrc : off + 1 + 16 ≤ d.length) (hoffpi : off + 1 + 16 < U64MAX)
    (hsum : dhtCount d (off + 1) 16 < 4294967296)
    (hnot27 : ¬ (count = 0 ∨ count > 256))
    (hgate28 : 17 + count > sdl) :
    ∃ sF : State, ∃ blkF : List UInt8, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 28))) sF ∧
      sF.mem = m.upd ip blkF ∧ sF.ro = false ∧
      DhtPost blk blkF d (info / 16 * 4 + info % 16) (off + 1) := by
  obtain ⟨s1, s12, blkF, hSet4, hPrefix, hmem12, hro12, hl3, hl4, hl8, hl3_1, hl4_1, hpost⟩ :=
    dht_callee_prefix m bd ip off sdl info d blk hmd hinfoMem hbdne hdl hblklen
      hsdl64 hsdlpos hnot25 hinfo hnot26 count hcount hcnt32 hsrc hoffpi hsum
  have hSkip27 : ExS Gen.prog s12 NANO.C.Proofs.dhtGate27 .normal s12 :=
    NANO.C.Proofs.dht_gate27_skip_exs s12 count hl8 hnot27
  have hGate28 : ExS Gen.prog s12 NANO.C.Proofs.dhtGate28
      (.ret (some (.int NANO.C.Proofs.dhtI32 28))) s12 :=
    NANO.C.Proofs.dht_gate28_exs s12 17 sdl count hl3 hl4 hl8 hcnt32
      (by omega) (by omega) hsdl64 hgate28
  have hGateSeq : ExS Gen.prog s12
      (.seq NANO.C.Proofs.dhtGate27
        (.seq NANO.C.Proofs.dhtGate28
          (.seq (.seq NANO.C.Proofs.dhtSet9Zero Gen.ni_jpeg_header_dht_loop1)
            (.seq NANO.C.Proofs.dhtSet4AddCount
              (.seq (.seq NANO.C.Proofs.dhtSet9One Gen.ni_jpeg_header_dht_loop2)
                NANO.C.Proofs.dhtFinalStores)))))
      (.ret (some (.int i32 28))) s12 := by
    exact ExS.seq hSkip27 (ExS.seq_ret hGate28)
  have hSegBody : ExS Gen.prog s1 NANO.C.Proofs.dhtSegBody
      (.ret (some (.int i32 28))) s12 := by
    dsimp [NANO.C.Proofs.dhtSegBody]
    rw [← ExS.seq_assoc_iff, ← ExS.seq_assoc_iff, ← ExS.seq_assoc_iff,
      ← ExS.seq_assoc_iff, ← ExS.seq_assoc_iff, ← ExS.seq_assoc_iff,
      ← ExS.seq_assoc_iff, ← ExS.seq_assoc_iff, ← ExS.seq_assoc_iff,
      ← ExS.seq_assoc_iff, ← ExS.seq_assoc_iff]
    simpa [dhtPrefixToGate27] using (ExS.seq hPrefix hGateSeq)
  have hOuter : EvE Gen.prog s1 NANO.C.Proofs.dhtOuterCond (boolVal true) :=
    dht_outer_true2 s1 sdl hl3_1 hl4_1 hsdlpos
  have hITE : ExS Gen.prog s1
      (.ite NANO.C.Proofs.dhtOuterCond NANO.C.Proofs.dhtSegBody .brk)
      (.ret (some (.int i32 28))) s12 :=
    ExS.ite hOuter (truthy_boolVal true) hSegBody
  have hLoop : ExS Gen.prog s1 NANO.C.Proofs.dhtSegLoop
      (.ret (some (.int i32 28))) s12 := by
    rw [NANO.C.Proofs.dhtSegLoop_eq]
    exact ExS.loop_ret hITE
  have hbody : ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 28))) s12 := by
    simpa [Gen.ni_jpeg_header_dht, NANO.C.Proofs.dhtSegLoop_eq]
      using ExS.seq hSet4 (ExS.seq_ret hLoop)
  exact ⟨s12, blkF, hbody, hmem12, hro12, hpost⟩

/-! ### Specialized DHT error theorems (no WalkTrace, no callee witness) -/

theorem ni_jpeg_header_exs_dht27 (m : Mem) (bd ip size mk segLen : Nat) (d blk : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hinfo : m ip = some blk)
    (hsl : size ≤ d.length) (hlen : d.length < U64MAX) (hsize : 4 ≤ size)
    (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (hbdne : bd ≠ ip) (hblklen : blk.length = 3328)
    (hlt : 2 + 1 < size) (hmark : byteAt d 2 = mk)
    (hnotTrunc : ¬ 2 + 3 > size) (hSegLen : rd16be d 3 = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ 2 + 3 + segLen - 2 > size))
    (hmkval : mk = 196) (hsdlpos : 0 < segLen - 2)
    (hnot25 : ¬ 17 > segLen - 2)
    (inf : Nat) (hinf : byteAt d 5 = inf)
    (hnot26 : ¬ (inf % 16 > 3 ∨ inf / 16 > 1))
    (count : Nat) (hcount : dhtCount d 6 16 = count)
    (hcnt32 : count < 4294967296)
    (hsrc : 5 + 1 + 16 ≤ d.length)
    (hgate27 : count = 0 ∨ count > 256)
    (hspecSeg : jpegSeg d size mk 3 ({} : JpegSt) = .error 27)
    (hspecLoop : jpegHeaderLoop (size + 1) d size 2 {} = .error 27)
    (hspec : jpegHeader size d = .error 27) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 27))) s' ∧
      s'.mem = m.upd ip blkF ∧ jpegHeader size d = .error 27 := by
  have hs16 := (sof_err_bounds d segLen hSegLen).1
  have hoff4 : 2 + 4 < U64MAX := by norm_num [U64MAX]
  have hoffseg : 2 + 3 + segLen < U64MAX := by
    change 2 + 3 + segLen < 18446744073709551616
    omega
  have hsdl64 : segLen - 2 < U64MAX := by
    change segLen - 2 < 18446744073709551616
    omega
  have hoffpi : 5 + 1 + 16 < U64MAX := by norm_num [U64MAX]
  have hsum : dhtCount d 6 16 < 4294967296 := by
    rw [hcount]
    exact hcnt32
  let blkF := NANO.C.Proofs.dhtBitsWrite blk d (inf / 16 * 4 + inf % 16) 6
  have hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 5, .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 27))) sF ∧
      sF.mem = m.upd ip blkF ∧ sF.ro = false :=
    (dht_callee27 m bd ip 5 (segLen - 2) inf d blk hm hinfo hbdne hlen hblklen
      hsdl64 hsdlpos hnot25 hinf hnot26 count hcount hcnt32 hsrc hoffpi hsum hgate27).imp
      (by intro sF h; rcases h with ⟨blkF', hb, hmF, hrF, hpst⟩; exact ⟨hb, by
      have hmF' := hmF
      rw [show blkF' = blkF from hpst] at hmF'
      exact hmF', hrF⟩)
  have H : WalkTraceRelaxed bd ip size d ro m (size + 1) 2 ({} : JpegSt) 27 :=
    walkTrace_dht_relaxed m bd ip size 2 mk segLen 27 d ro blkF hro hm hsl hlen
      (by norm_num [U64MAX]) hoff4 hoffseg (size + 1) (by omega) ({} : JpegSt)
      hlt hmark hnotTrunc hSegLen hnotBad hmkval (by norm_num) (by norm_num) (by norm_num)
      hcallee hspecSeg
  exact ni_jpeg_header_exs_of_walk_relaxed m bd ip size d ro hro hm hsl hlen blk hinfo 27
    H hspec hsize hd0 hd1

theorem ni_jpeg_header_exs_dht28 (m : Mem) (bd ip size mk segLen : Nat) (d blk : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hinfo : m ip = some blk)
    (hsl : size ≤ d.length) (hlen : d.length < U64MAX) (hsize : 4 ≤ size)
    (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (hbdne : bd ≠ ip) (hblklen : blk.length = 3328)
    (hlt : 2 + 1 < size) (hmark : byteAt d 2 = mk)
    (hnotTrunc : ¬ 2 + 3 > size) (hSegLen : rd16be d 3 = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ 2 + 3 + segLen - 2 > size))
    (hmkval : mk = 196) (hsdlpos : 0 < segLen - 2)
    (hnot25 : ¬ 17 > segLen - 2)
    (inf : Nat) (hinf : byteAt d 5 = inf)
    (hnot26 : ¬ (inf % 16 > 3 ∨ inf / 16 > 1))
    (count : Nat) (hcount : dhtCount d 6 16 = count)
    (hcnt32 : count < 4294967296)
    (hsrc : 5 + 1 + 16 ≤ d.length)
    (hnot27 : ¬ (count = 0 ∨ count > 256))
    (hgate28 : 17 + count > segLen - 2)
    (hspecSeg : jpegSeg d size mk 3 ({} : JpegSt) = .error 28)
    (hspecLoop : jpegHeaderLoop (size + 1) d size 2 {} = .error 28)
    (hspec : jpegHeader size d = .error 28) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 28))) s' ∧
      s'.mem = m.upd ip blkF ∧ jpegHeader size d = .error 28 := by
  have hs16 := (sof_err_bounds d segLen hSegLen).1
  have hoff4 : 2 + 4 < U64MAX := by norm_num [U64MAX]
  have hoffseg : 2 + 3 + segLen < U64MAX := by
    change 2 + 3 + segLen < 18446744073709551616
    omega
  have hsdl64 : segLen - 2 < U64MAX := by
    change segLen - 2 < 18446744073709551616
    omega
  have hoffpi : 5 + 1 + 16 < U64MAX := by norm_num [U64MAX]
  have hsum : dhtCount d 6 16 < 4294967296 := by
    rw [hcount]
    exact hcnt32
  let blkF := NANO.C.Proofs.dhtBitsWrite blk d (inf / 16 * 4 + inf % 16) 6
  have hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 5, .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 28))) sF ∧
      sF.mem = m.upd ip blkF ∧ sF.ro = false :=
    (dht_callee28 m bd ip 5 (segLen - 2) inf d blk hm hinfo hbdne hlen hblklen
      hsdl64 hsdlpos hnot25 hinf hnot26 count hcount hcnt32 hsrc hoffpi hsum
      hnot27 hgate28).imp
      (by intro sF h; rcases h with ⟨blkF', hb, hmF, hrF, hpst⟩; exact ⟨hb, by
      have hmF' := hmF
      rw [show blkF' = blkF from hpst] at hmF'
      exact hmF', hrF⟩)
  have H : WalkTraceRelaxed bd ip size d ro m (size + 1) 2 ({} : JpegSt) 28 :=
    walkTrace_dht_relaxed m bd ip size 2 mk segLen 28 d ro blkF hro hm hsl hlen
      (by norm_num [U64MAX]) hoff4 hoffseg (size + 1) (by omega) ({} : JpegSt)
      hlt hmark hnotTrunc hSegLen hnotBad hmkval (by norm_num) (by norm_num) (by norm_num)
      hcallee hspecSeg
  exact ni_jpeg_header_exs_of_walk_relaxed m bd ip size d ro hro hm hsl hlen blk hinfo 28
    H hspec hsize hd0 hd1

end NANO.C.Proofs.Full
