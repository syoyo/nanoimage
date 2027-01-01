/-
  Final, branch-disjunct form of the JPEG header refinement.

  The single theorem `ni_jpeg_header_exs` takes only input/well-formedness
  data, spec verdicts, and one disjunction enumerating the possible first
  marker branches.  No `WalkTrace` and no callee-witness hypotheses occur in
  its statement: the specialised branch theorems already conclude the full
  header `ExS`, and the terminal EOI branch is instantiated from the spec.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeader
import NANO.C.Proofs.NiJpegHeaderDqt
import NANO.C.Proofs.NiJpegHeaderSuccess
import NANO.C.Proofs.NiJpegHeaderSof
import NANO.C.Proofs.NiJpegHeaderSofFull
import NANO.C.Proofs.NiJpegHeaderSofLoop2
import NANO.C.Proofs.NiJpegHeaderSofTop2
import NANO.C.Proofs.NiJpegHeaderSofTop3
import NANO.C.Proofs.NiJpegHeaderDht
import NANO.C.Proofs.NiJpegHeaderDhtLoop
import NANO.C.Proofs.NiJpegHeaderDhtValues
import NANO.C.Proofs.NiJpegHeaderDhtMinMax
import NANO.C.Proofs.NiJpegHeaderDhtFull
import NANO.C.Proofs.NiJpegHeaderDhtTop3
import NANO.C.Proofs.NiJpegHeaderSos
import NANO.C.Proofs.NiJpegHeaderSosFull
import NANO.C.Proofs.NiJpegHeaderSosLoop
import NANO.C.Proofs.NiJpegHeaderSosTop2
import NANO.C.Proofs.NiJpegHeaderSosTop3
import NANO.C.Proofs.NiJpegHeaderWalk
import NANO.C.Proofs.NiJpegHeaderWalk2
import NANO.C.Proofs.NiJpegHeaderWalk3
import NANO.C.Proofs.NiJpegHeaderWalkSegments
import NANO.C.Proofs.NiJpegHeaderWalkErrors
import NANO.C.Proofs.NiJpegHeaderWalkRelaxed
import NANO.C.Proofs.NiJpegHeaderWalkFull

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs.Final
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.Full

abbrev U64MAX : Nat := 18446744073709551616

/-- The SOI part of the spec verdict. -/
def SOIok (size : Nat) (d : List UInt8) : Prop :=
  4 ≤ size ∧ byteAt d 0 = 255 ∧ byteAt d 1 = 216

theorem jpegHeaderSt_of_header {size : Nat} {d : List UInt8} {code : Nat}
    (h : jpegHeader size d = .error code) : jpegHeaderSt size d = .error code := by
  unfold jpegHeader at h
  cases hs : jpegHeaderSt size d with
  | error e => simpa [hs] using h
  | ok _ => simp [hs] at h

theorem jpegHeaderLoop_of_header {size : Nat} {d : List UInt8} {code : Nat}
    (hw : SOIok size d) (h : jpegHeader size d = .error code) :
    jpegHeaderLoop (size + 1) d size 2 ({} : JpegSt) = .error code := by
  have hs := jpegHeaderSt_of_header h
  unfold jpegHeaderSt at hs
  have hbad : ¬ (size < 4 ∨ byteAt d 0 ≠ 255 ∨ byteAt d 1 ≠ 216) := by
    rcases hw with ⟨h4, h0, h1⟩
    omega
  rw [if_neg hbad] at hs
  exact hs

theorem mem_upd_self (m : Mem) (ip : Nat) (blk : List UInt8) (h : m ip = some blk) :
    m.upd ip blk = m := by
  ext j
  by_cases hj : j = ip
  · subst j
    simp [Mem.upd, h]
  · simp [Mem.upd, hj]

/-- Lift a memory-preserving branch result to the relaxed conclusion. -/
theorem of_mem_eq (m : Mem) (ip : Nat) (blk : List UInt8) (h : m ip = some blk)
    (s' : State) (hs : s'.mem = m) :
    s'.mem = m.upd ip blk := by
  rw [hs, mem_upd_self m ip blk h]

/-- Lift a memory-preserving branch result to the relaxed conclusion. -/
theorem finish_nw (m : Mem) (bd ip size : Nat) (d : List UInt8) (ro : Bool)
    (blk : List UInt8) (hinfo : m ip = some blk) (code : Nat)
    (H : ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 code))) s' ∧
      s'.mem = m ∧ jpegHeader size d = .error code) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 code))) s' ∧
      s'.mem = m.upd ip blkF ∧ jpegHeader size d = .error code := by
  rcases H with ⟨s', hs, hmF, hspec⟩
  exact ⟨s', blk, hs, by rw [hmF, mem_upd_self m ip blk hinfo], hspec⟩

/-- Common first-marker hypotheses: valid SOI, an in-range non-fill first
    marker which is neither EOI nor SOS. -/
def Prev (size : Nat) (d : List UInt8) : Prop :=
  SOIok size d ∧ 3 < size ∧ byteAt d 2 ≠ 255 ∧
  byteAt d 2 ≠ 217 ∧ byteAt d 2 ≠ 218

/-- The generic segment-length gates have passed. -/
def SegOK (size : Nat) (d : List UInt8) : Prop :=
  ¬ 2 + 3 > size ∧
  let segLen := rd16be d 3
  ¬ (segLen < 2 ∨ 2 + 3 + segLen - 2 > size)

/-- The spec rejects the first segment with the given code. -/
def SpecSeg (size : Nat) (d : List UInt8) (code : Nat) : Prop :=
  jpegSeg d size (byteAt d 2) 3 ({} : JpegSt) = .error code

/-- A DQT callee witness for an error verdict, with the info block it wrote. -/
theorem dqt_callee_relaxed (m : Mem) (bd ip off sdl e : Nat) (d blk : List UInt8)
    (hm : m bd = some d) (hdl : d.length < U64MAX)
    (hsdl64 : sdl + 65 < U64MAX) (hinst : off + sdl ≤ d.length)
    (hinfo : m ip = some blk) (hblklen : 295 ≤ blk.length) (hbdne : bd ≠ ip)
    (ro : Bool) (hro : ro = false) (he0 : e ≠ 0)
    (hspec : jpegDQT d sdl off ({} : JpegSt) = .error e) :
    ∃ blkF sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, ro⟩
      Gen.ni_jpeg_header_dqt.body (.ret (some (.int i32 e))) sF ∧
      sF.mem = m.upd ip blkF ∧ sF.ro = false := by
  obtain ⟨sF, o, blkF, hbody, hmemIp, hroF, hmemOther, hres⟩ :=
    Success.ni_jpeg_header_dqt_exs_long m bd ip off sdl blk.length d blk hblklen hm hdl hsdl64 hinst
      hinfo rfl hbdne ro hro
  have ho : o = .ret (some (.int i32 e)) := by
    rcases hres with ho0 | hoE
    · rcases ho0 with ⟨_, hok⟩
      rw [hspec] at hok
      simp at hok
    · rcases hoE with ⟨e', hoE, herr⟩
      rw [hspec] at herr
      cases herr
      exact hoE
  refine ⟨blkF, sF, ?_, ?_, hroF⟩
  · simpa [ho] using hbody
  · ext j
    by_cases hj : j = ip
    · subst j
      simp [Mem.upd, hmemIp]
    · simp [Mem.upd, hj, hmemOther j hj]

/-! ### Relaxed DQT trace (callee may write the info block) -/

theorem dqt_tail (m : Mem) (bd ip size off mk segLen e : Nat) (d : List UInt8) (ro : Bool)
    (blkF : List UInt8)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (hoff4 : off + 4 < U64MAX) (hoffseg : off + 3 + segLen < U64MAX)
    (hlt : off + 1 < size) (hmark : byteAt d off = mk)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hmkval : mk = 219)
    (he0 : e ≠ 0) (he31 : e < 2147483648) (he32 : e ≠ 32)
    (hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_dqt.body (.ret (some (.int i32 e))) sF ∧ sF.mem = m.upd ip blkF ∧ sF.ro = false)
    (sP : State) (mem : sP.mem = m) (pro : sP.ro = false)
    (hl0P : sP.locals 0 = some (.ptr bd 0))
    (hl1P : sP.locals 1 = some (.int u64 size))
    (hl2P : sP.locals 2 = some (.ptr ip 0))
    (hl3P : sP.locals 3 = some (.int u64 (off+1)))
    (hl4P : sP.locals 4 = some (.int u8 mk)) :
    ∃ t, ExS Gen.prog sP walkTailStmt (.ret (some (.int i32 e))) t ∧
      t.mem = m.upd ip blkF ∧ t.ro = false := by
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
  have hmemP : sP.mem bd = some d := mem.symm ▸ hm
  have hEoi : ExS Gen.prog sP NANO.C.Proofs.wEoi .normal sP :=
    eoi_skip sP mk hl4P hmk32 hmk217
  have hSos : ExS Gen.prog sP wSosITE .normal sP :=
    sos_skip sP mk hl4P hmk32 hmk218
  have hTr : ExS Gen.prog sP NANO.C.Proofs.wTrunc .normal sP :=
    trunc_skip sP size (off + 1) hl3P hl1P
      (by simpa [Nat.add_assoc] using hoff3)
      (by simpa [Nat.add_assoc] using hnotTrunc)
  have hsetE : EvE Gen.prog sP (.call 3 [(.index (.var 0) (.var 3) 1)])
      (.int u16 segLen) := by
    have h := w_setseglen_ev sP bd (off + 1) d hmemP hread hlen hoff4 hl0P hl3P
    simpa [hSegLen] using h
  have hset6 : ExS Gen.prog sP NANO.C.Proofs.wSetSegLen .normal sSeg := by
    dsimp [NANO.C.Proofs.wSetSegLen, sSeg]
    simpa [mem,pro] using ExS.set hsetE
  have hinc2E : EvE Gen.prog sSeg NANO.C.Proofs.wInc2Expr (.int u64 (off + 1 + 2)) :=
    NANO.C.Proofs.w_inc2_ev sSeg (off + 1) (by simpa [sSeg] using hl3P) hoff4
  have hinc2 : ExS Gen.prog sSeg NANO.C.Proofs.wInc2 .normal sDst := by
    simpa [NANO.C.Proofs.wInc2, NANO.C.Proofs.wInc2Expr, sDst, sSeg, Nat.add_assoc] using (ExS.set hinc2E)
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
    refine EvArgs.cons (EvE.var (by simpa [sSdl,sDst,sSeg] using hl0P : sSdl.locals 0 = some (.ptr bd 0)))
      (EvArgs.cons (EvE.var (by simpa [sSdl,sDst,sSeg] using hl2P : sSdl.locals 2 = some (.ptr ip 0)))
        (EvArgs.cons (EvE.var (by rfl : sSdl.locals 3 = some (.int u64 (off + 3))))
          (EvArgs.cons (EvE.var (by rfl : sSdl.locals 7 = some (.int u64 (segLen - 2)))) EvArgs.nil)))
  have hcall0 : ExS Gen.prog sSdl
      (.call (some 8) 49 [(.var 0), (.var 2), (.var 3), (.var 7)]) .normal sCall := by
    have hb : ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
        Gen.ni_jpeg_header_dqt.body (.ret (some (.int i32 e))) sF := by
      change ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
        Gen.ni_jpeg_header_dqt.body (.ret (some (.int i32 e))) sF
      simpa [sSdl, sDst, sSeg] using hbody
    have hc := ExS.call_dst (d := 8) (s' := sF) (v := .int i32 e) hargs
      (show Gen.prog 49 = some Gen.ni_jpeg_header_dqt from rfl)
      (show Gen.ni_jpeg_header_dqt.params.length = 4 from rfl) hb
    simpa [sCall, sSdl, sDst, sSeg] using hc
  have hrc : EvE Gen.prog sCall
      (.bin .ne (some i32) (.var 8) (.const (.int i32 0))) (boolVal true) :=
    w_rc_ne_ev sCall e (by rfl) he31 true (decide_eq_true he0)
  have hcallRet : ExS Gen.prog sSdl (.seq (.call (some 8) 49 [(.var 0), (.var 2), (.var 3), (.var 7)])
      (.ite (.bin .ne (some i32) (.var 8) (.const (.int i32 0)))
        (.ret (some (.var 8))) .skip))
      (.ret (some (.int i32 e))) sCall :=
    ExS.seq hcall0 (ExS.ite hrc (truthy_boolVal true) (ExS.ret (EvE.var (by rfl))))
  have hmarkerT : EvE Gen.prog sSdl NANO.C.Proofs.wDqtExpr (boolVal true) := by
    have h := NANO.C.Proofs.w_marker_ev sSdl mk (by simpa [sSdl,sDst,sSeg] using hl4P) 219 hmk32
      (decide (mk = 219)) rfl
    simpa [NANO.C.Proofs.wDqtExpr, hmkval] using h
  have hdispatch : ExS Gen.prog sSdl dispatchChain (.ret (some (.int i32 e))) sCall := by
    dsimp [dispatchChain]
    exact ExS.ite hmarkerT (truthy_boolVal true) hcallRet
  have htail : ExS Gen.prog sP walkTailStmt (.ret (some (.int i32 e))) sCall := by
    rw [walkTailStmt_eq]
    exact ExS.seq hEoi (ExS.seq hSos (ExS.seq hTr
      (ExS.seq hset6 (ExS.seq hinc2 (ExS.seq hbadSkip
        (ExS.seq hsetsdl (ExS.seq_ret hdispatch)))))))
  exact ⟨sCall,htail,hmemF,rfl⟩

noncomputable def walkTraceRelaxed_dqt (m : Mem) (bd ip size off mk segLen e : Nat) (d : List UInt8) (ro : Bool)
    (blkF : List UInt8)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (hoff4 : off + 4 < U64MAX) (hoffseg : off + 3 + segLen < U64MAX)
    (fuel : Nat) (hfuel : 0 < fuel) (st : JpegSt)
    (hlt : off + 1 < size) (hmark : byteAt d off = mk)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hmkval : mk = 219)
    (he0 : e ≠ 0) (he31 : e < 2147483648) (he32 : e ≠ 32)
    (hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 (off + 3), .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_dqt.body (.ret (some (.int i32 e))) sF ∧ sF.mem = m.upd ip blkF ∧ sF.ro = false)
    (hspecSeg : jpegSeg d size mk (off + 1) st = .error e) :
    WalkTraceRelaxed bd ip size d ro m fuel off st e := by
  have result :=
    dqt_tail m bd ip size off mk segLen e d ro blkF hro hm hsl hlen hoff3 hoff4
      hoffseg hlt hmark hnotTrunc hSegLen hnotBad hmkval he0 he31 he32 hcallee
      (stateAfterPrologue bd ip size off m ro mk) rfl rfl rfl rfl rfl rfl rfl
  let sCall := Classical.choose result
  have htail := (Classical.choose_spec result).1
  have hmemF := (Classical.choose_spec result).2.1
  have hroF := (Classical.choose_spec result).2.2
  have hmk255 : mk ≠ 255 := by omega
  have hmk217 : mk ≠ 217 := by omega
  have hmk218 : mk ≠ 218 := by omega
  refine WalkTraceRelaxed.step e mk sCall (.ret (some (.int i32 e))) blkF
    hlt hmark hmk255 hfuel ?_ ?_ htail ?_ ?_ ?_ ?_
  · intro hke; exact (he32 hke).elim
  · intro hke; exact (he32 hke).elim
  · exact hmemF
  · exact hroF
  · exact Or.inr rfl
  · obtain ⟨n, hfeq, hloop⟩ :=
      jpegHeaderLoop_eq_jpegSeg fuel d size off mk st hfuel hlt hmark hmk255 hmk217 hmk218
    rw [hfeq] at hloop ⊢
    rw [hloop]
    rw [hspecSeg]



/-- One DQT-error branch, lifted from its relaxed trace. -/
theorem dqt_branch (m : Mem) (bd ip size : Nat) (d : List UInt8) (ro : Bool) (hro : ro = false)
    (hm : m bd = some d) (hsl : size ≤ d.length) (hlen : d.length < U64MAX)
    (blk : List UInt8) (hinfo : m ip = some blk) (hbdne : bd ≠ ip)
    (e : Nat) (hspec : jpegHeader size d = .error e)
    (hprev : Prev size d) (hsegOk : SegOK size d) (hmkval : byteAt d 2 = 219)
    (hblk295 : 295 ≤ blk.length) (he0 : e ≠ 0) (he31 : e < 2147483648) (he32 : e ≠ 32)
    (hspecDqt : jpegDQT d (rd16be d 3 - 2) 5 ({} : JpegSt) = .error e)
    (hspecSeg : SpecSeg size d e) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 e))) s' ∧
      s'.mem = m.upd ip blkF ∧ jpegHeader size d = .error e := by
  rcases hprev with ⟨hw, hlt, hmk255, hmk217, hmk218⟩
  rcases hsegOk with ⟨hnotTrunc, hnotBad⟩
  have hs16 : rd16be d 3 < 65536 := rd16be_lt d 3
  have hsdl64 : rd16be d 3 - 2 + 65 < U64MAX := by
    dsimp [U64MAX]
    omega
  have hinst : 5 + (rd16be d 3 - 2) ≤ d.length := by omega
  have hseg2 : 2 ≤ rd16be d 3 := by omega
  obtain ⟨blkF, sF, hbody, hmemF, hroF⟩ :=
    dqt_callee_relaxed m bd ip 5 (rd16be d 3 - 2) e d blk hm hlen hsdl64 hinst
      hinfo hblk295 hbdne ro hro he0 hspecDqt
  have H : WalkTraceRelaxed bd ip size d ro m (size + 1) 2 ({} : JpegSt) e :=
    walkTraceRelaxed_dqt m bd ip size 2 (byteAt d 2) (rd16be d 3) e d ro blkF hro hm
      hsl hlen (by norm_num [U64MAX]) (by norm_num [U64MAX])
      (by omega : 2 + 3 + rd16be d 3 < U64MAX) (size + 1) (by omega) ({} : JpegSt)
      hlt rfl hnotTrunc rfl hnotBad hmkval he0 he31 he32
      ⟨sF, by simpa [hro] using hbody, hmemF, hroF⟩ hspecSeg
  exact NANO.C.Proofs.Full.ni_jpeg_header_exs_of_walk_relaxed m bd ip size d ro hro hm
    hsl hlen blk hinfo e H hspec hw.1 hw.2.1 hw.2.2

/-- First-marker errors with concrete generated execution proofs. -/
def Covered (size : Nat) (d blk : List UInt8) (code : Nat) : Prop :=
      (code = 1 ∧ ¬ SOIok size d) ∨
      (code = 2 ∧ Prev size d ∧ 2 + 3 > size) ∨
      (code = 3 ∧ Prev size d ∧ ¬ 2 + 3 > size ∧
        let segLen := rd16be d 3
        segLen < 2 ∨ 2 + 3 + segLen - 2 > size) ∨
      (code = 6 ∧ Prev size d ∧ SegOK size d ∧ byteAt d 2 = 192 ∧ blk.length = 3328 ∧
        ∃ prec hgt wid ncomp : Nat,
          (d.drop 5).take 1 = [prec.toUInt8] ∧ prec < 256 ∧
          rd16be d 6 = hgt ∧ hgt < 65536 ∧
          rd16be d 8 = wid ∧ wid < 65536 ∧
          (d.drop 10).take 1 = [ncomp.toUInt8] ∧ ncomp < 256 ∧
          prec = 8 ∧ wid ≠ 0 ∧ hgt ≠ 0 ∧ (ncomp ≠ 1 ∧ ncomp ≠ 3) ∧
          let segLen := rd16be d 3
          6 ≤ segLen - 2 ∧ SpecSeg size d 6) ∨
      (code = 21 ∧ Prev size d ∧ SegOK size d ∧ byteAt d 2 = 192 ∧
        let segLen := rd16be d 3
        segLen - 2 < 6 ∧ SpecSeg size d 21) ∨
      (code = 22 ∧ Prev size d ∧ SegOK size d ∧ byteAt d 2 = 192 ∧ blk.length = 3328 ∧
        ∃ prec hgt wid ncomp : Nat,
          (d.drop 5).take 1 = [prec.toUInt8] ∧ prec < 256 ∧
          rd16be d 6 = hgt ∧ hgt < 65536 ∧
          rd16be d 8 = wid ∧ wid < 65536 ∧
          (d.drop 10).take 1 = [ncomp.toUInt8] ∧ ncomp < 256 ∧
          let segLen := rd16be d 3
          6 ≤ segLen - 2 ∧
          (prec ≠ 8 ∨ (prec = 8 ∧ wid = 0) ∨ (prec = 8 ∧ wid ≠ 0 ∧ hgt = 0)) ∧
          SpecSeg size d 22) ∨
      (code = 23 ∧ Prev size d ∧ SegOK size d ∧ byteAt d 2 = 192 ∧ blk.length = 3328 ∧
        ∃ prec hgt wid ncomp : Nat,
          (d.drop 5).take 1 = [prec.toUInt8] ∧ prec < 256 ∧
          rd16be d 6 = hgt ∧ hgt < 65536 ∧
          rd16be d 8 = wid ∧ wid < 65536 ∧
          (d.drop 10).take 1 = [ncomp.toUInt8] ∧ ncomp < 256 ∧
          prec = 8 ∧ wid ≠ 0 ∧ hgt ≠ 0 ∧ (ncomp = 1 ∨ ncomp = 3) ∧
          let segLen := rd16be d 3
          6 ≤ segLen - 2 ∧ segLen - 2 < 6 + 3 * ncomp ∧ SpecSeg size d 23) ∨
      (code = 25 ∧ Prev size d ∧ SegOK size d ∧ byteAt d 2 = 196 ∧
        let segLen := rd16be d 3
        0 < segLen - 2 ∧ 17 > segLen - 2 ∧ SpecSeg size d 25) ∨
      (code = 26 ∧ Prev size d ∧ SegOK size d ∧ byteAt d 2 = 196 ∧
        let segLen := rd16be d 3
        0 < segLen - 2 ∧ ¬ 17 > segLen - 2 ∧
        let info := byteAt d 5
        (info % 16 > 3 ∨ info / 16 > 1) ∧
        2 + 3 + (rd16be d 3 - 2) ≤ d.length ∧ SpecSeg size d 26) ∨
      (code = 27 ∧ Prev size d ∧ SegOK size d ∧ byteAt d 2 = 196 ∧ blk.length = 3328 ∧
        let segLen := rd16be d 3
        0 < segLen - 2 ∧ ¬ 17 > segLen - 2 ∧
        ∃ inf count : Nat,
          byteAt d 5 = inf ∧ ¬ (inf % 16 > 3 ∨ inf / 16 > 1) ∧
          dhtCount d 6 16 = count ∧ count < 4294967296 ∧
          5 + 1 + 16 ≤ d.length ∧ (count = 0 ∨ count > 256) ∧
          SpecSeg size d 27) ∨
      (code = 28 ∧ Prev size d ∧ SegOK size d ∧ byteAt d 2 = 196 ∧ blk.length = 3328 ∧
        let segLen := rd16be d 3
        0 < segLen - 2 ∧ ¬ 17 > segLen - 2 ∧
        ∃ inf count : Nat,
          byteAt d 5 = inf ∧ ¬ (inf % 16 > 3 ∨ inf / 16 > 1) ∧
          dhtCount d 6 16 = count ∧ count < 4294967296 ∧
          5 + 1 + 16 ≤ d.length ∧
          ¬ (count = 0 ∨ count > 256) ∧ 17 + count > segLen - 2 ∧
          SpecSeg size d 28) ∨
      (code = 30 ∧ Prev size d ∧ SegOK size d ∧
        byteAt d 2 ≠ 219 ∧ byteAt d 2 ≠ 192 ∧ byteAt d 2 ≠ 196 ∧
        byteAt d 2 = 221 ∧
        let segLen := rd16be d 3
        segLen - 2 ≠ 2 ∧ SpecSeg size d 30) ∨
      (code = 31 ∧ Prev size d ∧ SegOK size d ∧
        byteAt d 2 ≠ 219 ∧ byteAt d 2 ≠ 192 ∧ byteAt d 2 ≠ 196 ∧
        byteAt d 2 ≠ 221 ∧
        ((193 ≤ byteAt d 2 ∧ byteAt d 2 ≤ 207 ∧ byteAt d 2 ≠ 196 ∧
          byteAt d 2 ≠ 200 ∧ byteAt d 2 ≠ 204) ∨ byteAt d 2 = 194) ∧
        SpecSeg size d 31) ∨
      (code = 32 ∧ SOIok size d ∧ 3 < size ∧ byteAt d 2 = 217) ∨
      (code = 18 ∧ Prev size d ∧ SegOK size d ∧ byteAt d 2 = 219 ∧ 295 ≤ blk.length ∧
        jpegDQT d (rd16be d 3 - 2) 5 ({} : JpegSt) = .error 18 ∧ SpecSeg size d 18) ∨
      (code = 19 ∧ Prev size d ∧ SegOK size d ∧ byteAt d 2 = 219 ∧ 295 ≤ blk.length ∧
        jpegDQT d (rd16be d 3 - 2) 5 ({} : JpegSt) = .error 19 ∧ SpecSeg size d 19) ∨
      (code = 20 ∧ Prev size d ∧ SegOK size d ∧ byteAt d 2 = 219 ∧ 295 ≤ blk.length ∧
        jpegDQT d (rd16be d 3 - 2) 5 ({} : JpegSt) = .error 20 ∧ SpecSeg size d 20) ∨
      False

theorem Covered.bounds {size code : Nat} {d blk : List UInt8}
    (h : Covered size d blk code) : 0 < code ∧ code < 2^31 := by
  unfold Covered at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first | contradiction | (obtain ⟨rfl,_⟩ := h; decide)

/-- Single final refinement over the landed terminating first-marker branches.
    The disjuncts are concrete branch conditions and spec verdicts; no trace
    or callee-existence hypothesis appears in the statement. -/
theorem ni_jpeg_header_exs (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (hsl : size ≤ d.length) (hlen : d.length < U64MAX)
    (blk : List UInt8) (hinfo : m ip = some blk)
    (hbdne : bd ≠ ip)
    (code : Nat) (hspec : jpegHeader size d = .error code)
    (Hcase : Covered size d blk code) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 code))) s' ∧
      s'.mem = m.upd ip blkF ∧ jpegHeader size d = .error code := by
  classical
  unfold Covered at Hcase
  rcases Hcase with h1 | h2 | h3 | h6 | h21 | h22 | h23 | h25 | h26 | h27 | h28 |
    h30 | h31 | h32 | h18 | h19 | h20 | hfalse
  · rcases h1 with ⟨rfl, hbad⟩
    have hbad' : size < 4 ∨ byteAt d 0 ≠ 255 ∨ byteAt d 1 ≠ 216 := by
      unfold SOIok at hbad
      omega
    obtain ⟨s', hs, hmF, hst⟩ :=
      NANO.C.Proofs.ni_jpeg_header_soi_exs m bd ip size d hm hsl hlen hbad' ro hro
    have hsp' : jpegHeader size d = .error 1 := by
      unfold jpegHeader
      rw [hst]
      rfl
    exact ⟨s', blk, hs, by rw [hmF, mem_upd_self m ip blk hinfo], hsp'⟩
  · rcases h2 with ⟨rfl, hprev, htrunc⟩
    rcases hprev with ⟨hw, hlt, hmk255, hmk217, hmk218⟩
    apply finish_nw m bd ip size d ro blk hinfo 2
    exact NANO.C.Proofs.Full.ni_jpeg_header_exs_trunc m bd ip size (byteAt d 2) d
      ro hro hm hsl hlen hw.1 hw.2.1 hw.2.2 hlt rfl hmk255 hmk217 hmk218 htrunc
      (jpegHeaderLoop_of_header hw (by simpa using hspec)) (by simpa using hspec)
  · rcases h3 with ⟨rfl, hprev, hnotTrunc, hbadLen⟩
    rcases hprev with ⟨hw, hlt, hmk255, hmk217, hmk218⟩
    apply finish_nw m bd ip size d ro blk hinfo 3
    exact NANO.C.Proofs.Full.ni_jpeg_header_exs_badlen m bd ip size (byteAt d 2) (rd16be d 3) d
      ro hro hm hsl hlen hw.1 hw.2.1 hw.2.2 hlt rfl hmk255 hmk217 hmk218 hnotTrunc rfl hbadLen
      (jpegHeaderLoop_of_header hw (by simpa using hspec)) (by simpa using hspec)
  · rcases h6 with ⟨rfl, hprev, hsegOk, hmkval, hblk3328, prec, hgt, wid, ncomp, hDprec, hprec8,
      hHgt, hhgt16, hWid, hwid16, hNcomp, hncomp8, hprecEq, hwidNe, hhgtNe, hbad, hsdl6, hspecSeg⟩
    rcases hprev with ⟨hw, hlt, hmk255, hmk217, hmk218⟩
    rcases hsegOk with ⟨hnotTrunc, hnotBad⟩
    exact NANO.C.Proofs.Full.ni_jpeg_header_exs_sof6 m bd ip size (byteAt d 2) (rd16be d 3)
      d blk ro hro hm hinfo hsl hlen hw.1 hw.2.1 hw.2.2 hbdne hblk3328 hlt rfl hnotTrunc rfl
      hnotBad hmkval hsdl6 prec hgt wid ncomp hDprec hprec8 hHgt hhgt16 hWid hwid16
      hNcomp hncomp8 hprecEq hwidNe hhgtNe hbad hspecSeg (jpegHeaderLoop_of_header hw (by simpa using hspec))
      (by simpa using hspec)
  · rcases h21 with ⟨rfl, hprev, hsegOk, hmkval, hsdl6, hspecSeg⟩
    rcases hprev with ⟨hw, hlt, hmk255, hmk217, hmk218⟩
    rcases hsegOk with ⟨hnotTrunc, hnotBad⟩
    apply finish_nw m bd ip size d ro blk hinfo 21
    exact NANO.C.Proofs.Full.ni_jpeg_header_exs_sof21 m bd ip size (byteAt d 2) (rd16be d 3) d
      ro hro hm hsl hlen hw.1 hw.2.1 hw.2.2 hlt rfl hmk255 hmk217 hmk218 hnotTrunc rfl
      hnotBad hmkval hsdl6 hspecSeg (jpegHeaderLoop_of_header hw (by simpa using hspec)) (by simpa using hspec)
  · rcases h22 with ⟨rfl, hprev, hsegOk, hmkval, hblk3328, prec, hgt, wid, ncomp, hDprec, hprec8,
      hHgt, hhgt16, hWid, hwid16, hNcomp, hncomp8, hsdl6, hcond, hspecSeg⟩
    rcases hprev with ⟨hw, hlt, hmk255, hmk217, hmk218⟩
    rcases hsegOk with ⟨hnotTrunc, hnotBad⟩
    exact NANO.C.Proofs.Full.ni_jpeg_header_exs_sof22 m bd ip size (byteAt d 2) (rd16be d 3)
      d blk ro hro hm hinfo hsl hlen hw.1 hw.2.1 hw.2.2 hbdne hblk3328 hlt rfl hnotTrunc rfl
      hnotBad hmkval hsdl6 prec hgt wid ncomp hDprec hprec8 hHgt hhgt16 hWid hwid16
      hNcomp hncomp8 hcond hspecSeg (jpegHeaderLoop_of_header hw (by simpa using hspec)) (by simpa using hspec)
  · rcases h23 with ⟨rfl, hprev, hsegOk, hmkval, hblk3328, prec, hgt, wid, ncomp, hDprec, hprec8,
      hHgt, hhgt16, hWid, hwid16, hNcomp, hncomp8, hprecEq, hwidNe, hhgtNe, hncompVal,
      hsdl6, hbad23, hspecSeg⟩
    rcases hprev with ⟨hw, hlt, hmk255, hmk217, hmk218⟩
    rcases hsegOk with ⟨hnotTrunc, hnotBad⟩
    exact NANO.C.Proofs.Full.ni_jpeg_header_exs_sof23 m bd ip size (byteAt d 2) (rd16be d 3)
      d blk ro hro hm hinfo hsl hlen hw.1 hw.2.1 hw.2.2 hbdne hblk3328 hlt rfl hnotTrunc rfl
      hnotBad hmkval hsdl6 prec hgt wid ncomp hDprec hprec8 hHgt hhgt16 hWid hwid16
      hNcomp hncomp8 hprecEq hwidNe hhgtNe hncompVal hbad23 hspecSeg
      (jpegHeaderLoop_of_header hw (by simpa using hspec)) (by simpa using hspec)
  · rcases h25 with ⟨rfl, hprev, hsegOk, hmkval, hsdlpos, hgtsdl, hspecSeg⟩
    rcases hprev with ⟨hw, hlt, hmk255, hmk217, hmk218⟩
    rcases hsegOk with ⟨hnotTrunc, hnotBad⟩
    apply finish_nw m bd ip size d ro blk hinfo 25
    exact NANO.C.Proofs.Full.ni_jpeg_header_exs_dht25 m bd ip size (byteAt d 2) (rd16be d 3) d
      ro hro hm hsl hlen hw.1 hw.2.1 hw.2.2 hlt rfl hmk255 hmk217 hmk218 hnotTrunc rfl
      hnotBad hmkval hsdlpos hgtsdl hspecSeg (jpegHeaderLoop_of_header hw (by simpa using hspec)) (by simpa using hspec)
  · rcases h26 with ⟨hc26, hprev, hsegOk, hmkval, hsdlpos, hnot25, hgate, hinst, hspecSeg⟩
    subst code
    rcases hprev with ⟨hw, hlt, hmk255, hmk217, hmk218⟩
    rcases hsegOk with ⟨hnotTrunc, hnotBad⟩
    apply finish_nw m bd ip size d ro blk hinfo 26
    exact NANO.C.Proofs.Full.ni_jpeg_header_exs_dht26 m bd ip size (byteAt d 2) (rd16be d 3)
      (byteAt d 5) d ro hro hm hsl hlen hw.1 hw.2.1 hw.2.2 hlt rfl hmk255 hmk217 hmk218
      hnotTrunc rfl hnotBad hmkval hsdlpos hnot25 hinst rfl hgate hspecSeg
      (jpegHeaderLoop_of_header hw (by simpa using hspec)) (by simpa using hspec)
  · rcases h27 with ⟨rfl, hprev, hsegOk, hmkval, hblk3328, hsdlpos, hnot25, inf, count, hinf, hnot26,
      hcount, hcnt32, hsrc, hgate27, hspecSeg⟩
    rcases hprev with ⟨hw, hlt, hmk255, hmk217, hmk218⟩
    rcases hsegOk with ⟨hnotTrunc, hnotBad⟩
    exact NANO.C.Proofs.Full.ni_jpeg_header_exs_dht27 m bd ip size (byteAt d 2) (rd16be d 3)
      d blk ro hro hm hinfo hsl hlen hw.1 hw.2.1 hw.2.2 hbdne hblk3328 hlt rfl hnotTrunc rfl
      hnotBad hmkval hsdlpos hnot25 inf hinf hnot26 count hcount hcnt32 hsrc hgate27
      hspecSeg (jpegHeaderLoop_of_header hw (by simpa using hspec)) (by simpa using hspec)
  · rcases h28 with ⟨rfl, hprev, hsegOk, hmkval, hblk3328, hsdlpos, hnot25, inf, count, hinf, hnot26,
      hcount, hcnt32, hsrc, hnot27, hgate28, hspecSeg⟩
    rcases hprev with ⟨hw, hlt, hmk255, hmk217, hmk218⟩
    rcases hsegOk with ⟨hnotTrunc, hnotBad⟩
    exact NANO.C.Proofs.Full.ni_jpeg_header_exs_dht28 m bd ip size (byteAt d 2) (rd16be d 3)
      d blk ro hro hm hinfo hsl hlen hw.1 hw.2.1 hw.2.2 hbdne hblk3328 hlt rfl hnotTrunc rfl
      hnotBad hmkval hsdlpos hnot25 inf hinf hnot26 count hcount hcnt32 hsrc hnot27 hgate28
      hspecSeg (jpegHeaderLoop_of_header hw (by simpa using hspec)) (by simpa using hspec)
  · rcases h30 with ⟨rfl, hprev, hsegOk, hDB, hSOF, hDHT, hmk221, hsdlne, hspecSeg⟩
    rcases hprev with ⟨hw, hlt, hmk255, hmk217, hmk218⟩
    rcases hsegOk with ⟨hnotTrunc, hnotBad⟩
    apply finish_nw m bd ip size d ro blk hinfo 30
    exact NANO.C.Proofs.Full.ni_jpeg_header_exs_dri30 m bd ip size (byteAt d 2) (rd16be d 3) d
      ro hro hm hsl hlen hw.1 hw.2.1 hw.2.2 hlt rfl hmk255 hmk217 hmk218 hnotTrunc rfl
      hnotBad hDB hSOF hDHT hmk221 hsdlne (jpegHeaderLoop_of_header hw (by simpa using hspec))
      (by simpa using hspec)
  · rcases h31 with ⟨rfl, hprev, hsegOk, hDB, hSOF, hDHT, hDRI, henc, hspecSeg⟩
    rcases hprev with ⟨hw, hlt, hmk255, hmk217, hmk218⟩
    rcases hsegOk with ⟨hnotTrunc, hnotBad⟩
    apply finish_nw m bd ip size d ro blk hinfo 31
    exact NANO.C.Proofs.Full.ni_jpeg_header_exs_enc m bd ip size (byteAt d 2) (rd16be d 3) d
      ro hro hm hsl hlen hw.1 hw.2.1 hw.2.2 hlt rfl hmk255 hmk217 hmk218 hnotTrunc rfl
      hnotBad hDB hSOF hDHT hDRI henc (jpegHeaderLoop_of_header hw (by simpa using hspec))
      (by simpa using hspec)
  · rcases h32 with ⟨rfl, hw, hlt, heoi⟩
    apply finish_nw m bd ip size d ro blk hinfo 32
    have H : NANO.C.Proofs.WalkTrace bd ip size d ro m (size + 1) 2 ({} : JpegSt) 32 :=
      NANO.C.Proofs.WalkTrace.eoi m (size + 1) 2 ({} : JpegSt) hlt heoi
    exact NANO.C.Proofs.ni_jpeg_header_exs m bd ip size d hsl hlen hw.1 hw.2.1 hw.2.2
      ro hro hm H (by simpa using hspec)
  · rcases h18 with ⟨hc18, hprev, hsegOk, hmkval, hblk295, hspecDqt, hspecSeg⟩
    subst code
    exact dqt_branch m bd ip size d ro hro hm hsl hlen blk hinfo hbdne 18 hspec
      hprev hsegOk hmkval hblk295 (by omega) (by omega) (by omega) hspecDqt hspecSeg
  · rcases h19 with ⟨hc19, hprev, hsegOk, hmkval, hblk295, hspecDqt, hspecSeg⟩
    subst code
    exact dqt_branch m bd ip size d ro hro hm hsl hlen blk hinfo hbdne 19 hspec
      hprev hsegOk hmkval hblk295 (by omega) (by omega) (by omega) hspecDqt hspecSeg
  · rcases h20 with ⟨hc20, hprev, hsegOk, hmkval, hblk295, hspecDqt, hspecSeg⟩
    subst code
    exact dqt_branch m bd ip size d ro hro hm hsl hlen blk hinfo hbdne 20 hspec
      hprev hsegOk hmkval hblk295 (by omega) (by omega) (by omega) hspecDqt hspecSeg
  · exfalso
    exact hfalse

end NANO.C.Proofs.Final
