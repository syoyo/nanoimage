import NANO.C.Proofs.NiJpegNoScan
import NANO.C.Proofs.NiJpegReject

namespace NANO.C.Proofs
open NANO NANO.C
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/-- The remaining-byte guard excludes code 18 at every table boundary. -/
theorem jpeg_dqt_errors (d : Block) (sdl off : Nat) (st : JpegSt) (e : Nat)
    (bad : jpegDQT d sdl off st = .error e) : e = 19 ∨ e = 20 := by
  suffices ∀ n p s, jpegDQT.go d sdl off n p s = .error e → e = 19 ∨ e = 20 from
    this (sdl+1) 0 st bad
  intro n
  induction n with
  | zero => intro p s h; cases h
  | succ n ih =>
    intro p s h
    rw [jpegDQT.go] at h
    split at h
    · rw [ite_eq_right (by omega : ¬p + 1 > sdl)] at h
      dsimp only at h
      split at h
      · cases h; exact Or.inl rfl
      split at h
      · cases h; exact Or.inr rfl
      exact ih _ _ h
    · cases h

/-- Table selectors, precision and payload lengths are independent of
    the quantization tables already installed by earlier segments. -/
theorem jpeg_dqt_error_state (d : Block) (n off e : Nat) (st other : JpegSt)
    (bad : jpegDQT d n off st = .error e) : jpegDQT d n off other = .error e := by
  suffices ∀ k p s t, jpegDQT.go d n off k p s = .error e →
      jpegDQT.go d n off k p t = .error e from this (n+1) 0 st other bad
  intro k
  induction k with
  | zero => intro p s t h; cases h
  | succ k ih =>
    intro p s t h
    rw [jpegDQT.go] at h ⊢
    split
    · next lt =>
        simp only [ite_eq_right (by omega : ¬ p + 1 > n)] at h ⊢
        rw [ite_eq_left lt] at h
        split
        · next invalid => rw [ite_eq_left invalid] at h; exact h
        · next valid =>
          rw [ite_eq_right valid] at h
          split
          · next short => rw [ite_eq_left short] at h; exact h
          · next fit => rw [ite_eq_right fit] at h; exact ih _ _ _ h
    · next stop => rw [ite_eq_right stop] at h; cases h

namespace Trace
open SuccessFull StateInv

/-- A failing quantization table after any number of complete segments.
    Each marker can follow any number of FF fill bytes. -/
inductive DqtFailure (d : Block) (e : Nat) : Nat → Nat → JpegSt → Prop
  | reject {k pos off n st} (guard : pos+1 < d.length)
      (skip : jpegSkipFF (d.length+1) d d.length pos = off)
      (mark : byteAt d off = 219) (size : rd16be d (off+1) = n)
      (valid : 2 ≤ n) (fit : off+3+(n-2) ≤ d.length)
      (bad : jpegDQT d (n-2) (off+3) st = .error e) :
      DqtFailure d e (k+1) pos st
  | step {k pos off mk next st st'} (guard : pos+1 < d.length)
      (skip : jpegSkipFF (d.length+1) d d.length pos = off)
      (mark : byteAt d off = mk) (realMark : mk ≠ 255)
      (notEOI : mk ≠ 217) (notSOS : mk ≠ 218)
      (seg : jpegSeg d d.length mk (off+1) st = .ok (st',next))
      (rest : DqtFailure d e k next st') : DqtFailure d e (k+1) pos st

theorem dqt_loop (bd ip : Nat) (d : Block) (len : d.length < 4294967295)
    (bi : bd ≠ ip) {e fuel pos : Nat} {st : JpegSt} (path : DqtFailure d e fuel pos st)
    (m : Mem) (blk : Block) (s : State)
    (valid : headerTablesFit d d.length fuel pos st) (input : m bd = some d)
    (parsed : m ip = some blk) (info : InfoMatches blk st)
    (start : StateAgree bd ip d.length pos s) (memory : s.mem = m) :
    ∃ u b, ExS Gen.prog s Gen.ni_jpeg_header_walk_loop1 (.ret (some (.int i32 e))) u ∧
      u.mem = m.upd ip b ∧ jpegHeaderLoop fuel d d.length pos st = .error e ∧
      (e = 19 ∨ e = 20) := by
  have room : d.length < 18446744073709551616 := by omega
  induction path generalizing m blk s with
  | @step k pos off mk next st st' guard skip mark realMark notEOI notSOS seg rest ih =>
    obtain ⟨t,b,body,fit,inv,agree,mem,_,inside⟩ :=
      segment_transition bd ip d.length d false rfl (Nat.le_refl _) room (by omega)
        bi guard skip mark realMark notEOI notSOS seg m blk s valid input parsed info start memory
    obtain ⟨u,c,loop,eq,spec,codes⟩ := ih (m.upd ip b) b t fit
      (by simp [Mem.upd,bi,input]) (by simp [Mem.upd]) inv agree mem
    refine ⟨u,c,ExS.loop_next body (Or.inl rfl) ExS.skip loop,by simpa using eq,?_,codes⟩
    simp [jpegHeaderLoop,guard,skip,inside,mark,notEOI,notSOS,seg,spec]
  | @reject k pos off n st guard skip mark size lower fit bad =>
    have bounds := jpeg_dqt_errors _ _ _ _ _ bad
    have seg : jpegSeg d d.length 219 (off+1) st = .error e := by
      have tr : ¬ off+1+2 > d.length := by omega
      have ok : ¬(n < 2 ∨ off+1+2+n-2 > d.length) := by omega
      simp only [jpegSeg, ite_eq_right tr, size, ite_eq_right ok, bad]
      rfl
    obtain ⟨b,v,body,vm,vr⟩ := Final.dqt_callee_relaxed m bd ip (off+3) (n-2) e d _ input room
      (by unfold Final.U64MAX; omega) fit parsed (by rw [info.hlen]; decide) bi false rfl
      (by omega) (jpeg_dqt_error_state _ _ _ _ _ {} bad)
    obtain ⟨ff,sm,p,ffRun,ge,set,inc,agree,mem,test⟩ :=
      prologue_parts_from_skip m bd ip d.length pos off d false s rfl input (Nat.le_refl _)
        room (by omega) guard skip (by omega) 219 mark (by decide) (by omega) start memory start.2.2.1
    obtain ⟨l0,l1,l2,l3,l4,ro⟩ := agree
    obtain ⟨u,tail,um,ur⟩ := Final.dqt_tail m bd ip d.length off 219 n e d false b rfl
      input (Nat.le_refl _) room (by unfold Final.U64MAX; omega) (by unfold Final.U64MAX; omega)
      (by unfold Final.U64MAX; omega) (by omega) mark (by omega) size (by omega) rfl
      (by omega) (by omega) (by omega) ⟨v,body,vm,vr⟩ p mem ro l0 l1 l2 l3 l4
    have outer : ExS Gen.prog s walkOuterBody (.ret (some (.int i32 e))) u :=
      ExS.ite test (truthy_boolVal true)
        (ExS.seq ffRun (ExS.seq ge (ExS.seq set (ExS.seq inc tail))))
    refine ⟨u,b,ExS.loop_ret outer,um,?_,bounds⟩
    simp [jpegHeaderLoop,guard,skip,show off < d.length by omega,mark,seg]

theorem jpeg_dqt_entries (m : Mem) (bd ip o scratch op bp dp tp brp cap : Nat)
    (d : Block) (e : Nat) (input : m bd = some d) (len : d.length < 4294967295)
    (parsed : m ip = some (List.replicate 3328 0)) (bi : bd ≠ ip) (io : ip ≠ o)
    (soi : Final.SOIok d.length d)
    (valid : headerTablesFit d d.length (d.length+1) 2 {})
    (path : DqtFailure d e (d.length+1) 2 {}) :
    jpegHeader d.length d = .error e ∧
    Info.Refines .jpeg m bd d.length ip o scratch (.error e) ∧
    ∃ s', ExS Gen.prog (jpegLoadState bd ip op bp dp tp brp d.length cap m false)
        jpegLoadStmt (.ret (some (.int i32 e))) s' ∧
      (∃ blkF, s'.mem = m.upd ip blkF) ∧ s'.ro = false := by
  obtain ⟨sz,h0,h1⟩ := soi
  let s0 : State := ⟨frameLocals [0,1,2] [.ptr bd 0,.int u64 d.length,.ptr ip 0],m,false⟩
  let s1 : State := ⟨s0.locals.upd 3 (.int u64 2),m,false⟩
  obtain ⟨u,b,loop,um,err,bounds⟩ := dqt_loop bd ip d len bi path m _ s1 valid input
    parsed infoMatches_zero ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl
  have spec : jpegHeader d.length d = .error e := by
    have gate : ¬(d.length < 4 ∨ byteAt d 0 ≠ 255 ∨ byteAt d 1 ≠ 216) := by omega
    have hdr : jpegHeaderSt d.length d = .error e := by
      unfold jpegHeaderSt
      rw [ite_eq_right gate]
      exact err
    simp [jpegHeader,hdr]
  have walk : ExS Gen.prog s0 Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 e))) u :=
    ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
      (ExS.seq_ret loop)
  obtain ⟨t,run,eq⟩ := Trace.header_from_walk m bd ip d.length d input (Nat.le_refl _)
    sz h0 h1 e u walk
  exact ⟨spec,Info.reject (k:=.jpeg) (t:=t) io (by omega) (by omega) run,
    ni_jpeg_load_short_exs m bd ip op bp dp tp brp d.length cap e false rfl
      (by omega) (by omega) ⟨t,run,b,eq.trans um⟩⟩

end Trace
end NANO.C.Proofs
