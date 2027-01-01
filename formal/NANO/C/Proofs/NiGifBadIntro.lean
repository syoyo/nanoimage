import NANO.C.Proofs.NiGifBadDesc
namespace NANO.C.Proofs.GifBad
open NANO NANO.C
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

structure At (d : Block) (bd off : Nat) (s : State) : Prop where
  mem : s.mem bd = some d
  l0 : s.locals 0 = some (.ptr bd 0)
  l1 : s.locals 1 = some (.int u64 d.length)
  l3 : s.locals 3 = some (.int u64 off)
  ro : s.ro = false
  sz : d.length+1024 < 2^64

variable {d : Block} {bd off : Nat} {s : State}

theorem At.set (f : At d bd off s) (i : Nat) (v : Val) (hi : 4 ≤ i) :
    At d bd off (GifBad.set s i v) := by
  refine ⟨f.mem,?_,?_,?_,f.ro,f.sz⟩
  all_goals simp [GifBad.set,Locals.upd,show 0 ≠ i by omega,show 1 ≠ i by omega,
    show 3 ≠ i by omega,f.l0,f.l1,f.l3]

theorem At.jump (f : At d bd off s) (i : Nat) :
    At d bd i (GifBad.set s 3 (.int u64 i)) :=
  ⟨f.mem,f.l0,f.l1,rfl,f.ro,f.sz⟩

theorem At.read (f : At d bd off s) (lt : off < d.length) :
    EvE Gen.prog s (.load (.int u8) (.index (.var 0) (.var 3) 1)) (.int u8 (byteAt d off)) :=
  EvE.load (EvE.index (EvE.var f.l0) (EvE.var f.l3) (ptrAddN_ok f.mem (by omega)))
    (load_byte_at _ _ _ f.mem off lt)

theorem cast (i : Nat) (lt : i < 2^64) : evalCast u64 (.int u64 i) = .ok (.int u64 i) := by
  simp [evalCast,IntTy.modulus,u64,Nat.mod_eq_of_lt lt]

def inc (k : Nat) : Stmt := .set 3 (.cast u64 (.bin .add (some u64)
  (.cast u64 (.var 3)) (.cast u64 (.cast u64 (.const (.int u32 k))))))

theorem At.inc (f : At d bd off s) (k : Nat) (hk : k ≤ 9) (fit : off+k ≤ d.length) :
    ExS Gen.prog s (GifBad.inc k) .normal (GifBad.set s 3 (.int u64 (off+k))) := by
  have := f.sz
  exact ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var f.l3) (cast _ (by omega)))
    (EvE.cast (EvE.cast (EvE.const _) (u32_u64_cast _ (by omega))) (cast _ (by omega)))
    (bin_u64_add _ _ (by omega))) (cast _ (by omega)))

theorem matchesByte {i x : Nat} (l : s.locals i = some (.int u8 x)) (sm : x < 256) (n : Nat) :
    EvE Gen.prog s (.bin .eq (some u32) (.cast u32 (.var i)) (.const (.int u32 n)))
      (boolVal (decide (x = n))) :=
  EvE.bin (EvE.cast (EvE.var l) (u8_u32_cast _ sm)) (EvE.const _) (bin_u32_eq ..)

theorem unknown (f : At d bd off s) (lt : off < d.length)
    (ext : byteAt d off ≠ 33) (image : byteAt d off ≠ 44) :
    ∃ t, ExS Gen.prog s gifLoopBodyStmt (ret (if byteAt d off = 59 then 20 else 19)) t := by
  let u := set s 13 (.int u8 (byteAt d off))
  let t := set u 3 (.int u64 (off+1))
  have fu : At d bd off u := f.set _ _ (by decide)
  have l13 : t.locals 13 = some (.int u8 (byteAt d off)) := rfl
  have g := matchesByte (s := t) l13 (byteAt_lt ..) 59
  have e := matchesByte (s := t) l13 (byteAt_lt ..) 33
  have b := matchesByte (s := t) l13 (byteAt_lt ..) 44
  rw [decide_eq_false ext] at e
  rw [decide_eq_false image] at b
  split
  next tr =>
    rw [decide_eq_true tr] at g
    exact ⟨t,ExS.seq_ret (ExS.seq (ExS.set (f.read lt)) (ExS.seq (fu.inc 1 (by decide) lt)
      (ExS.seq_ret (ExS.ite g (truthy_boolVal true) (ExS.ret (EvE.const _))))))⟩
  next tr =>
    rw [decide_eq_false tr] at g
    exact ⟨t,ExS.seq (ExS.seq (ExS.set (f.read lt)) (ExS.seq (fu.inc 1 (by decide) lt)
      (ExS.seq (ExS.ite g (truthy_boolVal false) ExS.skip) (ExS.ite e (truthy_boolVal false) ExS.skip))))
      (ExS.seq (ExS.ite b (truthy_boolVal false) ExS.skip) (ExS.ret (EvE.const _)))⟩

def BadDesc (d : Block) (off global e : Nat) :=
  if off+10 ≤ d.length then desc d.length (off+10) (rd16le d (off+5)) (rd16le d (off+7))
    (byteAt d (off+9)) global e else e = 8

theorem descriptor (f : At d bd off s) (lt : off < d.length)
    (img : byteAt d off = 44) {gct global e : Nat}
    (g4 : s.locals 4 = some (.int u64 gct)) (g5 : s.locals 5 = some (.int u64 global))
    (err : BadDesc d off global e) :
    ∃ t, ExS Gen.prog s gifLoopBodyStmt (ret e) t := by
  have := f.sz
  obtain ⟨u,head,lu,l13,mu,ro,keep⟩ := ni_gif_loop_head_exs bd d.length off d s f.mem
    (by omega) f.l0 f.l1 f.l3 lt (Nat.le_refl _) img f.ro
  have fu : At d bd (off+1) u := ⟨mu ▸ f.mem,keep _ _ (by decide) (by decide) f.l0,
    keep _ _ (by decide) (by decide) f.l1,lu,ro,f.sz⟩
  have g := matchesByte (s := u) l13 (by decide) 44
  have body : ∃ t, ExS Gen.prog u gifDescBody (ret e) t := by
    unfold BadDesc at err
    split at err
    next valid =>
      obtain ⟨v,run,_,l1,l3,l17,l18,l19,l20,loc,_,_,cont⟩ :=
        ni_gif_header_desc_prefix_exs bd d (by omega) d.length (off+1) u fu.mem fu.l0 fu.l1 fu.l3
          valid (Nat.le_refl _) ro
      have l4 := loc 4 _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (keep _ _ (by decide) (by decide) g4)
      have l5 := loc 5 _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (keep _ _ (by decide) (by decide) g5)
      obtain ⟨t,h⟩ := gates (s := v) l1 l3 l4 l5 l17 l18 l19 l20 (rd16le_lt ..)
        (rd16le_lt ..) (byteAt_lt ..) (by omega) err
      exact ⟨t,cont _ _ _ (ExS_seqPush_of_seq _ _ (ExS.seq_ret h))⟩
    next short =>
      subst e
      let v := set u 20 (.int u64 0)
      have fv : At d bd (off+1) v := fu.set _ _ (by decide)
      have test := EvE.bin (p := Gen.prog) (s := v) (EvE.bin (EvE.var fv.l3)
        (EvE.cast (EvE.const _) (u32_u64_cast 9 (by decide))) (bin_u64_add _ _ (by omega)))
        (EvE.var fv.l1) (bin_u64_gt _ _)
      rw [decide_eq_true (by omega : off+1+9 > d.length)] at test
      exact ⟨v,ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl))
        (ExS.seq_ret (ExS.ite test (truthy_boolVal true) (ExS.ret (EvE.const _))))⟩
  obtain ⟨t,h⟩ := body
  exact ⟨t,ExS.seq head (ExS.seq_ret (ExS.ite g (truthy_boolVal true) h))⟩
end NANO.C.Proofs.GifBad
