import NANO.C.Proofs.NiGifBadIntro
namespace NANO.C.Proofs.GifBad
open NANO NANO.C
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
variable {d : Block} {bd off : Nat} {s : State}

theorem skipProgress (n : Nat) (d : Block) (i j : Nat)
    (h : gifSkipSubblocks n d d.length i = some j) : i < j ∧ j ≤ d.length := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [gifSkipSubblocks] at h
    split at h
    · split at h
      · cases h; omega
      · split at h
        · obtain ⟨_,_⟩ := ih _ h; omega
        · contradiction
    · contradiction

theorem subLoop (n : Nat) (f : At d bd off s) (l : s.locals 15 = some (.int i32 0))
    (fuel : d.length < off+n) (bad : gifSkipSubblocks n d d.length off = none) :
    ∃ t, ExS Gen.prog s Gen.ni_gif_header_loop0 (ret 5) t ∨
      ExS Gen.prog s Gen.ni_gif_header_loop0 .normal t ∧ t.locals 15 = some (.int i32 0) := by
  induction n generalizing s off with
  | zero =>
    have g := EvE.bin (s := s) (p := Gen.prog) (EvE.var f.l3) (EvE.var f.l1) (bin_u64_lt _ _)
    rw [decide_eq_false (by omega : ¬ off < d.length)] at g
    exact ⟨s,.inr ⟨ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),l⟩⟩
  | succ n ih =>
    have g := EvE.bin (s := s) (p := Gen.prog) (EvE.var f.l3) (EvE.var f.l1) (bin_u64_lt _ _)
    by_cases lt : off < d.length
    case neg =>
      rw [decide_eq_false lt] at g
      exact ⟨s,.inr ⟨ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),l⟩⟩
    rw [decide_eq_true lt] at g
    rw [gifSkipSubblocks,ite_eq_left lt] at bad
    let v := byteAt d off
    have nz : v ≠ 0 := by
      intro z
      rw [ite_eq_left z] at bad
      contradiction
    rw [ite_eq_right nz] at bad
    have hv : v < 256 := byteAt_lt ..
    let u := set s 16 (.int u8 v)
    let w := set u 3 (.int u64 (off+1))
    have fu : At d bd off u := f.set _ _ (by decide)
    have fw : At d bd (off+1) w := fu.jump _
    have lw : w.locals 16 = some (.int u8 v) := rfl
    have test := matchesByte (s := w) lw hv 0
    rw [decide_eq_false nz] at test
    have := f.sz
    have value := EvE.cast (s := w) (p := Gen.prog) (EvE.var lw) (u8_u64_cast _ hv)
    have guard := EvE.bin (EvE.bin (EvE.var fw.l3) value (bin_u64_add _ _ (by omega)))
      (EvE.var fw.l1) (bin_u64_gt _ _)
    by_cases fit : off+1+v ≤ d.length
    case neg =>
      rw [decide_eq_true (by omega : off+1+v > d.length)] at guard
      exact ⟨w,.inl (ExS.loop_ret (ExS.ite g (truthy_boolVal true)
        (ExS.seq (ExS.set (f.read lt)) (ExS.seq (fu.inc 1 (by decide) lt)
          (ExS.seq (ExS.ite test (truthy_boolVal false) ExS.skip)
            (ExS.seq_ret (ExS.ite guard (truthy_boolVal true) (ExS.ret (EvE.const _)))))))))⟩
    rw [decide_eq_false (by omega : ¬ off+1+v > d.length)] at guard
    rw [ite_eq_left fit] at bad
    have jump := EvE.cast (EvE.bin (EvE.cast (EvE.var fw.l3) (cast _ (by omega)))
      (EvE.cast value (cast _ (by omega))) (bin_u64_add _ _ (by omega))) (cast _ (by omega))
    let z := set w 3 (.int u64 (off+1+v))
    have body : ExS Gen.prog s gifLoop0Body .normal z :=
      ExS.ite g (truthy_boolVal true)
        (ExS.seq (ExS.set (f.read lt)) (ExS.seq (fu.inc 1 (by decide) lt)
          (ExS.seq (ExS.ite test (truthy_boolVal false) ExS.skip)
            (ExS.seq (ExS.ite guard (truthy_boolVal false) ExS.skip) (ExS.set jump)))))
    obtain ⟨t,h⟩ := ih (fw.jump (off+1+v)) l (by omega) bad
    rcases h with h|⟨h,k⟩
    · exact ⟨t,.inl (ExS.loop_next body (.inl rfl) ExS.skip h)⟩
    · exact ⟨t,.inr ⟨ExS.loop_next body (.inl rfl) ExS.skip h,k⟩⟩

theorem sub (f : At d bd off s) (h : 0 < off) (x : Nat)
    (l14 : s.locals 14 = some (.int u8 x)) (small : x < 256) (hx : x ≠ 249)
    (bad : gifSkipSubblocks d.length d d.length off = none) :
    ∃ t, ExS Gen.prog s gifExtTail (ret 5) t := by
  have g := matchesByte (s := s) l14 small 249
  rw [decide_eq_false hx] at g
  obtain ⟨t,run⟩ := subLoop d.length (f.set 15 (.int i32 0) (by decide)) rfl (by omega) bad
  refine ⟨t,ExS.seq_ret (ExS.ite g (truthy_boolVal false) (ExS.seq (ExS.set (EvE.const _)) ?_))⟩
  rcases run with early|⟨loop,l⟩
  · exact ExS.seq_ret early
  · exact ExS.seq loop (ExS.ite (EvE.bin (EvE.var l) (EvE.const _) (bin_i32_eq 0 0))
      (truthy_boolVal true) (ExS.ret (EvE.const _)))
end NANO.C.Proofs.GifBad
