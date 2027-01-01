import NANO.C.Proofs.NiInflateHistogram

namespace NANO.C.Proofs.Inflate.Build
open NANO NANO.C
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {q : Ctx} {s : State} {b : Block}

private theorem countEv (f : Frame q s b) (k : Nat) (hk : k < 16)
    (lk : s.locals 6 = some (.int u32 k)) (counts : Counts q b q.lay.n) :
    EvE Gen.prog s (.load (.int u16) (.index (.var 1) (.var 6) 2))
      (.int u16 (freq q.a k q.lay.n)) := by
  have fit := f.countFit k hk
  exact EvE.load (EvE.index (EvE.var f.l1) (EvE.var lk) (ptrAddN_ok f.ms (by rw [f.size]; omega)))
    (f.read _ _ fit (counts k hk))

private theorem sub32 (a b : Nat) (le : b ≤ a) :
    evalBin .sub (some u32) (.int u32 a) (.int u32 b) = .ok (.int u32 (a-b)) := by
  simp [evalBin,evalBinInt,binInt,intOf,isPtr,u32,le]

theorem spaceLoop (fuel k left : Nat) (f : Frame q s b)
    (lk : s.locals 6 = some (.int u32 k)) (ll : s.locals 7 = some (.int u32 left))
    (counts : Counts q b q.lay.n) (endAt : fuel+k = 16)
    (pos : 1 ≤ k) (bound : left ≤ 2^(k-1)) :
    ∃ t, ExS Gen.prog s Gen.ni_inflate_build_loop2
      (if space q.a q.lay.n fuel k left then .normal else .ret (some (.int i32 0))) t ∧ Frame q t b := by
  induction fuel generalizing k left s with
  | zero =>
    have g := EvE.bin (p := Gen.prog) (s := s) (EvE.var lk) (EvE.const _) (bin_u32_le k 15)
    rw [decide_eq_false (by omega : ¬ k ≤ 15)] at g
    exact ⟨s,ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),f⟩
  | succ fuel ih =>
    have g := EvE.bin (p := Gen.prog) (s := s) (EvE.var lk) (EvE.const _) (bin_u32_le k 15)
    rw [decide_eq_true (by omega : k ≤ 15)] at g
    have p : 2^(k-1) ≤ 2^14 := Nat.pow_le_pow_right (by decide) (by omega)
    let a := setL s 7 (.int u32 (left*2))
    have fa : Frame q a b := f.set _ _ (by decide)
    have lka : a.locals 6 = some (.int u32 k) := by simpa [a,setL,Locals.upd] using lk
    have la : a.locals 7 = some (.int u32 (left*2)) := rfl
    let n := freq q.a k q.lay.n
    have size := q.lay.stop
    have hn : n ≤ q.lay.n := freq_le ..
    have count := EvE.cast (countEv fa k (by omega) lka counts) (gif_cast_u16_u32 n (by omega))
    have shift := EvE.cast (s := s) (p := Gen.prog)
      (EvE.bin (EvE.cast (EvE.var ll) (u32_u32_cast _ (by omega)))
        (EvE.const _) (shl left 1 (by decide) (by omega))) (u32_u32_cast _ (by omega))
    have test := EvE.bin (EvE.var la) count (bin_u32_lt (left*2) n)
    rw [space]
    by_cases over : left*2 < n
    · rw [ite_eq_left over]
      rw [decide_eq_true over] at test
      exact ⟨a,ExS.loop_ret (ExS.ite g (truthy_boolVal true)
        (ExS.seq (ExS.set shift) (ExS.seq_ret (ExS.ite test (truthy_boolVal true)
          (ExS.ret (EvE.const _)))))),fa⟩
    rw [ite_eq_right over]
    rw [decide_eq_false over] at test
    let u := setL a 7 (.int u32 (left*2-n))
    let v := setL u 6 (.int u32 (k+1))
    have fv : Frame q v b := (fa.set _ _ (by decide)).set _ _ (by decide)
    have lv : v.locals 7 = some (.int u32 (left*2-n)) := rfl
    have lku : u.locals 6 = some (.int u32 k) := by simpa [u,setL,Locals.upd] using lka
    have bn : left*2-n ≤ 2^(k+1-1) := by
      rw [show k+1-1 = (k-1)+1 by omega,Nat.pow_succ]
      omega
    obtain ⟨t,run,ft⟩ := ih (k+1) _ fv rfl lv (by omega) (by omega) bn
    refine ⟨t,?_,ft⟩
    exact ExS.loop_next (s1 := u) (s2 := v) (ExS.ite g (truthy_boolVal true)
      (ExS.seq (ExS.set shift) (ExS.seq (ExS.ite test (truthy_boolVal false) ExS.skip)
        (ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var la) (u32_u32_cast _ (by omega)))
          (EvE.cast count (u32_u32_cast _ (by omega))) (sub32 _ _ (by omega)))
          (u32_u32_cast _ (by omega))))))) (Or.inl rfl) (incK k lku (by omega)) run

def Starts (q : Ctx) (b : Block) (k : Nat) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → get b (32+j*2) = prior q.a j q.lay.n

theorem keepCounts (q : Ctx) (b : Block) (o v : Nat)
    (size : b.length = 1088) (fit : o+2 ≤ 768)
    (ne : o+2 ≤ 64 ∨ q.lay.z ≤ o) (counts : Counts q b q.lay.n) :
    Counts q (put b o v) q.lay.n := by
  have := q.lay.lower
  have := q.lay.between
  intro k hk
  rw [get_ne (by omega) _ (by omega),counts k hk]

theorem offsetLoop (fuel k : Nat) (f : Frame q s b) (lk : s.locals 6 = some (.int u32 k))
    (counts : Counts q b q.lay.n) (starts : Starts q b k) (pos : 1 ≤ k) (endAt : fuel+k = 15) :
    ∃ t, ExS Gen.prog s Gen.ni_inflate_build_loop3 .normal t ∧
      Frame q t (offsets q.a q.lay.n fuel k b) ∧
      Counts q (offsets q.a q.lay.n fuel k b) q.lay.n ∧
      Starts q (offsets q.a q.lay.n fuel k b) 15 := by
  induction fuel generalizing b k s with
  | zero =>
    have g := EvE.bin (s := s) (p := Gen.prog) (EvE.var lk) (EvE.const _) (bin_u32_lt k 15)
    rw [decide_eq_false (by omega : ¬ k < 15)] at g
    exact ⟨s,ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),f,counts,
      fun j hj hj' => starts j hj (by omega)⟩
  | succ fuel ih =>
    have g := EvE.bin (s := s) (p := Gen.prog) (EvE.var lk) (EvE.const _) (bin_u32_lt k 15)
    rw [decide_eq_true (by omega : k < 15)] at g
    have size := f.size
    have bound := q.lay.stop
    let o := 32+(k+1)*2
    let x := prior q.a (k+1) q.lay.n
    have hx : x ≤ q.lay.n := prior_le ..
    let a := save s q (put b o x)
    let u := setL a 6 (.int u32 (k+1))
    have fu : Frame q u (put b o x) := (f.save _ _ (by omega)).set _ _ (by decide)
    have next : Starts q (put b o x) (k+1) := by
      intro j p le
      by_cases eq : j = k+1
      · subst j; exact get_put (by omega) _ (by omega)
      rw [get_ne (by omega) _ (by omega),starts j p (by omega)]
    have ct := keepCounts q b o x size (by omega) (Or.inl (by omega)) counts
    obtain ⟨t,loop,ft,ct',s15⟩ := ih _ fu rfl ct next (by omega) (by omega)
    have hp := prior_le q.a k q.lay.n
    have hc := freq_le q.a k q.lay.n
    have ptr := addr (s := s) f.l0 f.ms 32 (by omega)
    have part := EvE.cast (EvE.load (EvE.index (elem := 2) ptr (EvE.var lk)
        (ptrAddN_ok f.ms (by omega))) (f.read _ _ (by omega) (starts k pos (Nat.le_refl _))))
      (gif_cast_u16_i32 _ (by omega))
    have count := EvE.cast (countEv f k (by omega) lk counts) (gif_cast_u16_i32 _ (by omega))
    have sum := EvE.cast (EvE.bin part count (signedAdd _ _ (by omega))) (narrow _ (by omega))
    rw [← prior_succ _ _ _ pos] at sum
    have index := EvE.bin (p := Gen.prog) (s := s) (EvE.var lk)
      (EvE.const _) (bin_u32_add k 1 (by omega))
    refine ⟨t,?_,ft,ct',s15⟩
    exact ExS.loop_next (s1 := a) (ExS.ite g (truthy_boolVal true)
      (ExS.store (EvE.index ptr index (ptrAddN_ok f.ms (by omega))) sum f.ro
        (f.write o x (by omega) (by omega)))) (Or.inl rfl) (incK k lk (by omega)) loop

end NANO.C.Proofs.Inflate.Build
