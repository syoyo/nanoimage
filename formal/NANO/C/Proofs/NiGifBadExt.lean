import NANO.C.Proofs.NiGifBadSub
namespace NANO.C.Proofs.GifBad
open NANO NANO.C
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
variable {d : Block} {bd off : Nat} {s : State}

theorem At.readPlus (f : At d bd off s) (k : Nat) (hk : k ≤ 4) (lt : off+k < d.length) :
    EvE Gen.prog s (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 3)
      (.cast u64 (.const (.int u32 k)))) 1)) (.int u8 (byteAt d (off+k))) := by
  have := f.sz
  exact EvE.load (EvE.index (EvE.var f.l0) (EvE.bin (EvE.var f.l3)
    (EvE.cast (EvE.const _) (u32_u64_cast _ (by omega))) (bin_u64_add _ _ (by omega)))
    (ptrAddN_ok f.mem (by omega))) (load_byte_at _ _ _ f.mem _ lt)

def gceOK (d : Block) (i : Nat) :=
  (i+6 ≤ d.length ∧ byteAt d i = 4) ∧ byteAt d (i+5) = 0

theorem gce (f : At d bd off s) (pos : off ≤ d.length)
    (l14 : s.locals 14 = some (.int u8 249)) (bad : ¬ gceOK d off) :
    ∃ t, ExS Gen.prog s gifExtTail (ret 7) t := by
  have := f.sz
  have g := matchesByte (s := s) l14 (by decide) 249
  have fit := EvE.bin (p := Gen.prog) (s := s) (EvE.bin (EvE.var f.l3)
    (EvE.cast (EvE.const _) (u32_u64_cast 6 (by decide))) (bin_u64_add _ _ (by omega)))
    (EvE.var f.l1) (bin_u64_gt _ _)
  by_cases short : off+6 > d.length
  · rw [decide_eq_true short] at fit
    exact ⟨s,ExS.seq_ret (ExS.ite g (truthy_boolVal true) (ExS.seq_ret
      (ExS.ite (EvE.lor_true fit (truthy_boolVal true)) (truthy_boolVal true) (ExS.ret (EvE.const _)))))⟩
  rw [decide_eq_false short] at fit
  have first := EvE.bin (EvE.cast (f.read (by omega)) (u8_u32_cast _ (byteAt_lt ..)))
    (EvE.const _) (bin_u32_ne _ 4)
  by_cases wrong : byteAt d off ≠ 4
  · rw [decide_eq_true wrong] at first
    exact ⟨s,ExS.seq_ret (ExS.ite g (truthy_boolVal true) (ExS.seq_ret
      (ExS.ite (EvE.lor_false fit (truthy_boolVal false) first (truthy_boolVal true))
        (truthy_boolVal true) (ExS.ret (EvE.const _)))))⟩
  rw [decide_eq_false wrong] at first
  have flag := EvE.bin (EvE.bin (EvE.cast (f.readPlus 1 (by decide) (by omega))
    (u8_u32_cast _ (byteAt_lt ..))) (EvE.const _) (bin_u32_band _ 1))
    (EvE.const _) (bin_u32_ne _ 0)
  have fu := f.set 7 (boolVal (decide (byteAt d (off+1) &&& 1 ≠ 0))) (by decide)
  have fv := fu.set 6 (.int u8 (byteAt d (off+4))) (by decide)
  have fw := fv.jump (off+5)
  have last := EvE.bin (EvE.cast (fw.read (by omega)) (u8_u32_cast _ (byteAt_lt ..)))
    (EvE.const _) (bin_u32_ne _ 0)
  have nz : byteAt d (off+5) ≠ 0 := fun z => bad ⟨⟨by omega,by omega⟩,z⟩
  rw [decide_eq_true nz] at last
  exact ⟨_,ExS.seq_ret (ExS.ite g (truthy_boolVal true)
    (ExS.seq (ExS.ite (EvE.lor_false fit (truthy_boolVal false) first (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.set flag) (ExS.seq (ExS.set (fu.readPlus 4 (by decide) (by omega)))
        (ExS.seq (fv.inc 5 (by decide) (by omega)) (ExS.seq_ret (ExS.ite last
          (truthy_boolVal true) (ExS.ret (EvE.const _)))))))))⟩

def BadExt (d : Block) (i e : Nat) : Prop :=
  if i < d.length then
    if byteAt d i = 249 then e = 7 ∧ ¬ gceOK d (i+1)
    else e = 5 ∧ gifSkipSubblocks d.length d d.length (i+1) = none
  else e = 5

theorem extBranch (f : At d bd off s) (pos : 0 < off) {e : Nat} (bad : BadExt d off e) :
    ∃ t, ExS Gen.prog s gifExtBranch (ret e) t := by
  have g := EvE.bin (s := s) (p := Gen.prog) (EvE.var f.l3) (EvE.var f.l1) (bin_u64_ge _ _)
  unfold BadExt at bad
  by_cases lt : off < d.length
  case neg =>
    rw [ite_eq_right lt] at bad
    subst e
    rw [decide_eq_true (by omega : off ≥ d.length)] at g
    exact ⟨s,ExS.seq_ret (ExS.ite g (truthy_boolVal true) (ExS.ret (EvE.const _)))⟩
  rw [ite_eq_left lt] at bad
  rw [decide_eq_false (by omega : ¬ off ≥ d.length)] at g
  let u := set s 14 (.int u8 (byteAt d off))
  let v := set u 3 (.int u64 (off+1))
  have fu : At d bd off u := f.set _ _ (by decide)
  have fv : At d bd (off+1) v := fu.jump _
  have label : v.locals 14 = some (.int u8 (byteAt d off)) := rfl
  have run : ∃ t, ExS Gen.prog v gifExtTail (ret e) t := by
    split at bad
    · rename_i h
      obtain ⟨rfl,bad⟩ := bad
      rw [h] at label
      exact gce fv lt label bad
    · rename_i h
      obtain ⟨rfl,bad⟩ := bad
      exact sub fv (by omega) _ label (byteAt_lt ..) h bad
  obtain ⟨t,h⟩ := run
  exact ⟨t,ExS.seq (ExS.ite g (truthy_boolVal false) ExS.skip)
    (ExS.seq (ExS.set (f.read lt)) (ExS.seq (fu.inc 1 (by decide) lt) h))⟩

theorem extension (f : At d bd off s) (lt : off < d.length) (ext : byteAt d off = 33)
    {e : Nat} (bad : BadExt d (off+1) e) :
    ∃ t, ExS Gen.prog s gifLoopBodyStmt (ret e) t := by
  obtain ⟨u,_,lu,l13,mu,ro,keep,cont⟩ := ni_gif_head_pre_exs bd d.length off d s f.mem
    (by have := f.sz; omega) f.l0 f.l1 f.l3 lt (Nat.le_refl _) ext f.ro
  have fu : At d bd (off+1) u := ⟨mu ▸ f.mem,keep _ _ (by decide) (by decide) f.l0,
    keep _ _ (by decide) (by decide) f.l1,lu,ro,f.sz⟩
  obtain ⟨t,h⟩ := extBranch fu (by omega) bad
  have g := matchesByte (s := u) l13 (by decide) 33
  exact ⟨t,ExS.seq_ret (cont _ _ _ (ExS.ite (b := .skip) g (truthy_boolVal true) h))⟩
end NANO.C.Proofs.GifBad
