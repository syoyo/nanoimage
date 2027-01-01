import NANO.C.Proofs.NiGifBadExt
namespace NANO.C.Proofs.GifBad
open NANO NANO.C
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def Walk (s : State) (e : Nat) :=
  ∃ t r, ExS Gen.prog s Gen.ni_gif_header_loop1 r t ∧
    (r = ret e ∨ (r = .normal ∧ e = 20))

def inner := seqPush gifLoopHead (seqPush gifLoopBranch (.ret (some (.const (.int i32 19)))))

theorem toGen {s t : State} {r : Outcome} (h : ExS Gen.prog s gifLoopBodyStmt r t) :
    ExS Gen.prog s inner r t := by
  unfold gifLoopBodyStmt at h
  exact ExS_seqPush_of_seq _ _ (ExS.seq_congr_right
    (fun _ _ _ h1 => ExS_seqPush_of_seq gifLoopBranch (.ret (some (.const (.int i32 19)))) h1) h)

variable {d : Block} {bd off e : Nat} {s : State}
theorem stop (f : At d bd off s) (lt : off < d.length)
    (h : ∃ t, ExS Gen.prog s gifLoopBodyStmt (ret e) t) : Walk s e := by
  obtain ⟨t,run⟩ := h
  have g := EvE.bin (p := Gen.prog) (s := s) (EvE.var f.l3) (EvE.var f.l1) (bin_u64_lt _ _)
  rw [decide_eq_true lt] at g
  exact ⟨t,ret e,ExS.loop_ret (ExS.ite g (truthy_boolVal true) (toGen run)),.inl rfl⟩

theorem more (f : At d bd off s) (lt : off < d.length) {u : State}
    (h : ExS Gen.prog s gifLoopBodyStmt .cont u) (next : Walk u e) : Walk s e := by
  obtain ⟨t,r,run,good⟩ := next
  have g := EvE.bin (p := Gen.prog) (s := s) (EvE.var f.l3) (EvE.var f.l1) (bin_u64_lt _ _)
  rw [decide_eq_true lt] at g
  exact ⟨t,r,ExS.loop_next (ExS.ite g (truthy_boolVal true) (toGen h)) (.inr rfl) ExS.skip run,good⟩

theorem walk (n : Nat) (gct global info idx trans : Nat) (f : At d bd off s)
    (l2 : s.locals 2 = some (.ptr info 0)) (l4 : s.locals 4 = some (.int u64 gct))
    (l5 : s.locals 5 = some (.int u64 global)) (l6 : s.locals 6 = some (.int u8 idx))
    (l7 : s.locals 7 = some (.int i32 trans)) (room : d.length < off+n)
    (err : gifFindImage n d d.length gct global idx trans off = .error e) :
    Walk s e := by
  induction n generalizing s off idx trans with
  | zero =>
    have g := EvE.bin (p := Gen.prog) (s := s) (EvE.var f.l3) (EvE.var f.l1) (bin_u64_lt _ _)
    rw [decide_eq_false (by omega : ¬ off < d.length)] at g
    simp [gifFindImage] at err
    exact ⟨s,.normal,ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),.inr ⟨rfl,err.symm⟩⟩
  | succ n ih =>
    rw [gifFindImage] at err
    by_cases lt : off < d.length
    case neg =>
      have g := EvE.bin (p := Gen.prog) (s := s) (EvE.var f.l3) (EvE.var f.l1) (bin_u64_lt _ _)
      rw [decide_eq_false lt] at g
      rw [ite_eq_right lt] at err
      cases err
      exact ⟨s,.normal,ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),.inr ⟨rfl,rfl⟩⟩
    rw [ite_eq_left lt] at err
    have := f.sz
    by_cases tr : byteAt d off = 59
    · simp only [tr,ite_true,Except.error.injEq] at err
      subst e
      apply stop f lt
      simpa only [tr,ite_true] using unknown f lt (by omega) (by omega)
    by_cases ext : byteAt d off = 33
    · simp only [ite_eq_right tr,ite_eq_left ext] at err
      by_cases label : off+1 < d.length
      case neg =>
        rw [ite_eq_right label] at err
        cases err
        exact stop f lt (extension f lt ext (by simp [BadExt,label]))
      rw [ite_eq_left label] at err
      by_cases tag : byteAt d (off+1) = 249
      · rw [ite_eq_left tag] at err
        by_cases valid : gceOK d (off+2)
        · obtain ⟨⟨sz,four⟩,zero⟩ := valid
          rw [ite_eq_left ⟨sz,four⟩,ite_eq_left zero] at err
          obtain ⟨u,body,l3,h6,h7,mem,ro,h0,h1,h2,h4,h5⟩ :=
            ni_gif_loop_gce_step_exs bd info d.length off gct global d s f.mem (by omega)
              f.l0 f.l1 l2 f.l3 l4 l5 lt label (Nat.le_refl _) ext tag four sz zero f.ro
          exact more f lt body (ih _ _
            ⟨mem ▸ f.mem,h0.trans f.l0,h1.trans f.l1,l3,ro,f.sz⟩ (h2.trans l2) (h4.trans l4)
            (h5.trans l5) h6 h7 (by omega) err)
        · have eq : e = 7 := by
            unfold gceOK at valid
            split at err
            · split at err
              · exact False.elim (valid ⟨by assumption,by assumption⟩)
              · cases err; rfl
            · cases err; rfl
          exact stop f lt (extension f lt ext (by
            unfold BadExt; rw [ite_eq_left label,ite_eq_left tag]; exact ⟨eq,valid⟩))
      · rw [ite_eq_right tag] at err
        cases skip : gifSkipSubblocks d.length d d.length (off+2) with
        | none =>
          rw [skip] at err
          cases err
          exact stop f lt (extension f lt ext (by
            unfold BadExt; rw [ite_eq_left label,ite_eq_right tag]; exact ⟨rfl,skip⟩))
        | some j =>
          rw [skip] at err
          obtain ⟨advance,_⟩ := skipProgress _ _ _ _ skip
          obtain ⟨u,body,l3,_,mem,ro,h0,h1,h2,h4,h5,h6,h7⟩ :=
            ni_gif_loop_sub_step_exs bd info d.length off j gct global idx trans d s f.mem
              (by omega) f.l0 f.l1 l2 f.l3 l4 l5 l6 l7 lt label (Nat.le_refl _) ext tag skip f.ro
          exact more f lt body (ih idx trans
            ⟨mem ▸ f.mem,h0.trans f.l0,h1.trans f.l1,l3,ro,f.sz⟩ (h2.trans l2) (h4.trans l4)
            (h5.trans l5) (h6.trans l6) (h7.trans l7) (by omega) err)
    simp only [ite_eq_right tr,ite_eq_right ext] at err
    by_cases img : byteAt d off = 44
    · rw [ite_eq_left img] at err
      refine stop f lt (descriptor f lt img l4 l5 ?_)
      unfold BadDesc desc
      dsimp only
      split
      next fit =>
        rw [ite_eq_left fit] at err
        split
        next z => rw [ite_eq_left z] at err; cases err; rfl
        next z =>
          rw [ite_eq_right z] at err
          split
          next l => rw [ite_eq_left l] at err; cases err; rfl
          next l =>
            rw [ite_eq_right l] at err
            by_cases t : (if gifTableEntries (byteAt d (off+9)) = 0 then global else gifTableEntries (byteAt d (off+9))) = 0
            · simp only [ite_eq_left t] at err ⊢; cases err; rfl
            · simp only [ite_eq_right t]
              simp only [ite_eq_right t] at err
              by_cases q : (if gifTableEntries (byteAt d (off+9)) = 0 then off+10 else off+10+gifTableEntries (byteAt d (off+9))*3) ≥ d.length
              · simp only [ite_eq_left q] at err; cases err; exact ⟨rfl,q⟩
              · simp only [ite_eq_right q] at err; contradiction
      next fit =>
        rw [ite_eq_right fit] at err
        cases err; rfl
    rw [ite_eq_right img] at err
    cases err
    apply stop f lt
    simpa only [ite_eq_right tr] using unknown f lt ext img
end NANO.C.Proofs.GifBad
