import NANO.C.Proofs.NiJpegHeaderTraceBuild
import NANO.C.Proofs.NiJpegHeaderTraceLift
import NANO.C.Proofs.NiJpegReject

namespace NANO.C.Proofs.Trace
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.Full NANO.C.Proofs.Success
  NANO.C.Proofs.SuccessFull NANO.C.Proofs.StateInv
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

/-- The marker walk consumes complete segments and reaches EOI or
    runs out of input before SOS. No machine execution occurs in this predicate. -/
inductive MissingScan (d : Block) (size : Nat) : Nat → Nat → JpegSt → Prop
  | short {n off st} (stop : size ≤ off+1) : MissingScan d size (n+1) off st
  | fill {n off st} (hoff : off+1 < size)
      (skip : jpegSkipFF (size+1) d size off = size) : MissingScan d size (n+1) off st
  | eoi {n off off1 st} (hoff : off+1 < size)
      (skip : jpegSkipFF (size+1) d size off = off1) (inside : off1 < size)
      (mark : byteAt d off1 = 217) : MissingScan d size (n+1) off st
  | step {n off off1 mk noff st st'} (hoff : off+1 < size)
      (skip : jpegSkipFF (size+1) d size off = off1) (mark : byteAt d off1 = mk)
      (realMark : mk ≠ 255) (notEOI : mk ≠ 217) (notSOS : mk ≠ 218)
      (seg : jpegSeg d size mk (off1+1) st = .ok (st',noff))
      (rest : MissingScan d size n noff st') : MissingScan d size (n+1) off st

/-- Execute a complete segment and re-establish the parser invariant
    for either another successful step or a terminal error. -/
theorem segment_transition (bd ip size : Nat) (d : Block) (ro : Bool)
    (hro : ro = false) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616) (hbdne : bd ≠ ip)
    {n off off1 mk noff : Nat} {st st' : JpegSt}
    (hoff : off+1 < size) (hskip : jpegSkipFF (size+1) d size off = off1)
    (hmark : byteAt d off1 = mk) (hmk255 : mk ≠ 255) (hmk217 : mk ≠ 217)
    (hmk218 : mk ≠ 218) (hseg : jpegSeg d size mk (off1+1) st = .ok (st',noff))
    (m : Mem) (blk : Block) (sStart : State)
    (hvalid : headerTablesFit d size (n+1) off st) (hm : m bd = some d)
    (hip : m ip = some blk) (hinfo : InfoMatches blk st)
    (hsStart : StateAgree bd ip size off sStart) (hmStart : sStart.mem = m) :
    ∃ sEnd b, ExS Gen.prog sStart walkOuterBody .normal sEnd ∧
      headerTablesFit d size n noff st' ∧ InfoMatches b st' ∧
      StateAgree bd ip size noff sEnd ∧ sEnd.mem = m.upd ip b ∧
      noff ≤ size ∧ off1 < size := by
  simp only [headerTablesFit,hskip,hmark] at hvalid
  have hnoff := SpecOk.jpegSeg_nextOff d size mk (off1+1) st st' noff hseg
  let segLen := rd16be d (off1 + 1)
  have hSegLen : rd16be d (off1 + 1) = segLen := rfl
  have hseg' : jpegSeg d size mk (off1 + 1) st = .ok (st', SuccessFull.nextOffOf off1 segLen) := by
    have h := hseg
    rw [hnoff] at h
    exact h
  obtain ⟨htr, _, _⟩ := SpecOk.jpegSeg_gate_facts d size mk (off1 + 1) st st' noff hseg
  have hltoff1 : off1 + 1 < size := by omega
  have hbuild := build_segment m bd ip size off1 mk segLen d blk ro hro hm hsl
    hlen hsize2 hip hbdne hltoff1 hmark hmk255 hmk217 hmk218 hSegLen hseg' hinfo hvalid.1
  obtain ⟨sFF, sM, sP, hFF, hGe, hSet4, hInc1, hagreeP, hmemP, hguard⟩ :=
    prologue_parts_from_skip m bd ip size off off1 d ro sStart hro hm hsl hlen
      hsize2 hoff hskip (Nat.lt_of_succ_lt hbuild.w.hlt) mk hbuild.w.hmark hbuild.w.hmk255 hbuild.w.hoff3
      hsStart hmStart hsStart.2.2.1
  obtain ⟨sEnd, htail, hagreeEnd, hmemEnd, hmemDEnd⟩ :=
    hbuild.w.run sP hagreeP hmemP
  have htail' : ExS Gen.prog sP Full.walkTailStmt .normal sEnd := by
    simpa [Full.walkTailStmt, Gen.ni_jpeg_header_walk_loop1] using htail
  have hbody : ExS Gen.prog sStart Full.walkBranchStmt .normal sEnd :=
    ExS.seq hFF (ExS.seq hGe (ExS.seq hSet4 (ExS.seq hInc1 htail')))
  have hfull : ExS Gen.prog sStart NANO.C.Proofs.walkOuterBody .normal sEnd := by
    dsimp [NANO.C.Proofs.walkOuterBody]
    exact ExS.ite hguard (truthy_boolVal true) hbody
  have noffBound : noff ≤ size := by
    obtain ⟨_,bad,_⟩ := SpecOk.jpegSeg_gate_facts d size mk (off1+1) st st' noff hseg
    omega
  have nextEq : noff = SuccessFull.nextOffOf off1 segLen := hnoff
  exact ⟨sEnd,hbuild.w.blkF,hfull,hvalid.2 hmk218 st' noff hseg,hbuild.hinfoF,
    by rw [nextEq]; exact hagreeEnd,hmemEnd,noffBound,by omega⟩

theorem missing_loop (bd ip size : Nat) (d : Block) (ro : Bool)
    (hro : ro = false) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 3 < 18446744073709551616) (hbdne : bd ≠ ip)
    {fuel off : Nat} {st : JpegSt} (path : MissingScan d size fuel off st)
    (m : Mem) (blk : Block) (sStart : State)
    (hvalid : headerTablesFit d size fuel off st) (hm : m bd = some d)
    (hip : m ip = some blk) (hinfo : InfoMatches blk st)
    (hsStart : StateAgree bd ip size off sStart) (hmStart : sStart.mem = m)
    (bound : off ≤ size) :
    ∃ s' b, ExS Gen.prog sStart Gen.ni_jpeg_header_walk_loop1 .normal s' ∧
      s'.mem = m.upd ip b ∧ s'.ro = false ∧ jpegHeaderLoop fuel d size off st = .error 32 := by
  have room := hsize2
  replace hsize2 : size + 2 < 18446744073709551616 := by omega
  induction path generalizing m blk sStart with
  | @short n off st stop =>
    have hguard : EvE Gen.prog sStart wGuardExpr (boolVal false) :=
      w_guard_ev sStart size off hsStart.2.2.2.1 hsStart.2.1 (by omega) false
        (decide_eq_false (by omega : ¬off + 1 < size))
    have body : ExS Gen.prog sStart walkOuterBody .brk sStart :=
      ExS.ite hguard (truthy_boolVal false) ExS.brk
    refine ⟨sStart,blk,ExS.loop_brk body,?_,hsStart.2.2.2.2,?_⟩
    · rw [hmStart]
      ext j
      by_cases eq : j = ip
      · subst j; simp [Mem.upd,hip]
      · simp [Mem.upd,eq]
    · simp [jpegHeaderLoop,show ¬off+1 < size by omega]
  | @fill n off st hoff hskip =>
    rcases hsStart with ⟨hl0, hl1, hl2S, hl3, hroS⟩
    have hguard : EvE Gen.prog sStart NANO.C.Proofs.wGuardExpr (boolVal true) :=
      NANO.C.Proofs.w_guard_ev sStart size off hl3 hl1 (by omega) true
        (decide_eq_true hoff)
    obtain ⟨sFF, hFF, hmFFeq, hroFF, hFFl⟩ :=
      NANO.C.Proofs.walk_ff_loop_exs m bd ip size d off (size + 1) ro hro hm hsl hlen
        (by omega) sStart.locals hl0 hl1 hl3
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
    have hFFl' : sFF.locals = sStart.locals.upd 3 (.int u64 size) := by
      simpa [hskip, hro] using hFFl
    have hmFF : sFF.mem bd = some d := by rw [hmFFeq]; exact hm
    have hl0FF : sFF.locals 0 = some (.ptr bd 0) := by
      rw [hFFl']; simpa using hl0
    have hl1FF : sFF.locals 1 = some (.int u64 size) := by
      rw [hFFl']; simpa using hl1
    have hl3FF : sFF.locals 3 = some (.int u64 size) := by
      rw [hFFl']; simp
    have ge : EvE Gen.prog sFF wGeExpr (boolVal true) :=
      w_ge_ev sFF size size hl3FF hl1FF true (decide_eq_true (Nat.le_refl _))
    have stop : ExS Gen.prog sFF wGe .brk sFF :=
      ExS.ite ge (truthy_boolVal true) ExS.brk
    have body : ExS Gen.prog sStart walkOuterBody .brk sFF :=
      ExS.ite hguard (truthy_boolVal true) (ExS.seq hFF' (ExS.seq_brk stop))
    refine ⟨sFF,blk,ExS.loop_brk body,?_,hroFF,?_⟩
    · rw [hmFFeq]
      ext j
      by_cases eq : j = ip
      · subst j; simp [Mem.upd,hip]
      · simp [Mem.upd,eq]
    · simp [jpegHeaderLoop,hoff,hskip]
  | @eoi n off off1 st hoff skip inside mark =>
    obtain ⟨sFF,sM,sP,hFF,hGe,hSet,hInc,agree,mem,guard⟩ :=
      prologue_parts_from_skip m bd ip size off off1 d ro sStart hro hm hsl hlen
        hsize2 hoff skip inside 217 mark (by decide) (by omega) hsStart hmStart hsStart.2.2.1
    have eoi : EvE Gen.prog sP wEoiExpr (boolVal true) :=
      w_marker_ev sP 217 agree.2.2.2.2.1 217 (by omega) true (by norm_num)
    have stop : ExS Gen.prog sP wEoi .brk sP :=
      ExS.ite eoi (truthy_boolVal true) ExS.brk
    have body : ExS Gen.prog sStart walkOuterBody .brk sP :=
      ExS.ite guard (truthy_boolVal true) (ExS.seq hFF
        (ExS.seq hGe (ExS.seq hSet (ExS.seq hInc (ExS.seq_brk stop)))))
    refine ⟨sP,blk,ExS.loop_brk body,?_,agree.2.2.2.2.2,?_⟩
    · rw [mem]
      ext j
      by_cases eq : j = ip
      · subst j; simp [Mem.upd,hip]
      · simp [Mem.upd,eq]
    · simp [jpegHeaderLoop,hoff,skip,inside,mark]
  | @step n off off1 mk noff st st' hoff hskip hmark hmk255 hmk217 hmk218 hseg rest ih =>
        obtain ⟨sEnd,b,hfull,valid,info,agree,hmemEnd,noffBound,inside⟩ :=
          segment_transition bd ip size d ro hro hsl hlen hsize2 hbdne hoff hskip
            hmark hmk255 hmk217 hmk218 hseg m blk sStart hvalid hm hip hinfo hsStart hmStart
        obtain ⟨sF,blkFF,hloopF,hmemF,hroF,hspecF⟩ := ih (m.upd ip b)
          b sEnd valid (by simp [Mem.upd,hbdne,hm]) (by simp [Mem.upd]) info agree hmemEnd noffBound
        have hmemF' : sF.mem = m.upd ip blkFF := by
          rw [hmemF]
          ext j
          by_cases hj : j = ip
          · subst j; simp [Mem.upd]
          · simp [Mem.upd, hj]
        have hloop : ExS Gen.prog sStart Gen.ni_jpeg_header_walk_loop1
            .normal sF := by
          dsimp [Gen.ni_jpeg_header_walk_loop1]
          exact ExS.loop_next
            (by simpa [NANO.C.Proofs.walkOuterBody, Gen.ni_jpeg_header_walk_loop1] using hfull)
            (Or.inl rfl) ExS.skip
            (by simpa [Gen.ni_jpeg_header_walk_loop1] using hloopF)
        refine ⟨sF,blkFF,hloop,hmemF',hroF,?_⟩
        simp [jpegHeaderLoop,hoff,hskip,show off1 < size by omega,hmark,hmk217,hmk218,hseg,hspecF]

theorem missing_header (m : Mem) (bd ip size : Nat) (d blk : Block)
    (hm : m bd = some d) (hip : m ip = some blk) (bi : bd ≠ ip)
    (hinfo : InfoMatches blk {}) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (room : size + 3 < 18446744073709551616)
    (soi : Final.SOIok size d) (valid : headerTablesFit d size (size+1) 2 {})
    (path : MissingScan d size (size+1) 2 {}) :
    JpegHeaderErrExs m bd ip size 32 false ∧ jpegHeader size d = .error 32 := by
  obtain ⟨hsize4,hd0,hd1⟩ := soi
  let s0 : State := ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
  let s1 : State := ⟨s0.locals.upd 3 (.int u64 2), m, false⟩
  have hs1 : StateAgree bd ip size 2 s1 := by
    simp [StateAgree, s1, s0, frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sL,blkF,hloop,hmem,hroL,hspecLoop⟩ :=
    missing_loop bd ip size d false rfl hsl hlen room bi path m blk s1 valid hm hip hinfo hs1 rfl (by omega)
  have hspec : jpegHeader size d = .error 32 := by
    have gate : ¬(size < 4 ∨ byteAt d 0 ≠ 255 ∨ byteAt d 1 ≠ 216) := by simp [hd0,hd1,hsize4]
    have err : jpegHeaderSt size d = .error 32 := by
      unfold jpegHeaderSt
      rw [if_neg gate]
      exact hspecLoop
    simp [jpegHeader,err]
  have hwalk : ExS Gen.prog s0 Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 32))) sL := by
    dsimp [Gen.ni_jpeg_header_walk]
    exact ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
      (ExS.seq (by simpa [s1] using hloop) (ExS.ret (EvE.const _)))
  obtain ⟨t,run,eq⟩ := header_from_walk m bd ip size d hm hsl hsize4 hd0 hd1 32 sL hwalk
  exact ⟨⟨t,run,blkF,eq.trans hmem⟩,hspec⟩

theorem missing_scan_entries (m : Mem) (bd ip o scratch op bp dp tp brp cap : Nat)
    (d : Block) (input : m bd = some d) (len : d.length < 4294967295)
    (parsed : m ip = some (List.replicate 3328 0)) (bi : bd ≠ ip) (io : ip ≠ o)
    (soi : Final.SOIok d.length d)
    (valid : headerTablesFit d d.length (d.length+1) 2 {})
    (path : MissingScan d d.length (d.length+1) 2 {}) :
    jpegHeader d.length d = .error 32 ∧
    Info.Refines .jpeg m bd d.length ip o scratch (.error 32) ∧
    ∃ s', ExS Gen.prog (jpegLoadState bd ip op bp dp tp brp d.length cap m false)
        jpegLoadStmt (.ret (some (.int i32 32))) s' ∧
      (∃ blkF, s'.mem = m.upd ip blkF) ∧ s'.ro = false := by
  obtain ⟨hdr,spec⟩ := missing_header m bd ip d.length d _ input parsed bi infoMatches_zero
    (Nat.le_refl _) (by omega) (by omega) soi valid path
  refine ⟨spec,?_,ni_jpeg_load_short_exs m bd ip op bp dp tp brp d.length cap 32 false
    rfl (by decide) (by decide) hdr⟩
  obtain ⟨t,run,_⟩ := hdr
  exact Info.reject (k:=.jpeg) (t:=t) io (by decide) (by decide) run

end NANO.C.Proofs.Trace
