import NANO.C.Proofs.NiInflateOffsets
namespace NANO.C.Proofs.Inflate.Build
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

private theorem byLength (a : Nat → Nat) (n i j : Nat) (hi : i < n) (hk : 0 < a i)
    (lt : a i < a j) : slot a n (a i) i < slot a n (a j) j := by
  have mono : prior a (a i+1) n ≤ prior a (a j) n := by
    clear hi
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [prior,prior]
      (repeat' split) <;> omega
  rw [prior_succ _ _ _ hk] at mono
  have count := freq_mono a (a i) (i+1) n hi
  rw [freq,ite_eq_left rfl] at count
  unfold slot
  omega

theorem distinctSlots (a : Nat → Nat) (n i j : Nat) (hi : i < j) (hj : j < n)
    (ki : 0 < a i) (kj : 0 < a j) : slot a n (a i) i ≠ slot a n (a j) j := by
  rcases Nat.lt_trichotomy (a i) (a j) with h|h|h
  · exact Nat.ne_of_lt (byLength a n i j (by omega) ki h)
  · rw [← h]
    have count := freq_mono a (a i) (i+1) j hi
    rw [freq,ite_eq_left rfl] at count
    unfold slot
    omega
  · exact Nat.ne_of_gt (byLength a n j i hj kj h)

def Placed (q : Ctx) (b : Block) (i : Nat) : Prop :=
  ∀ j, j < i → 0 < q.a j → get b (q.lay.z+slot q.a q.lay.n (q.a j) j*2) = j

def Cursor (q : Ctx) (b : Block) (i : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 15 → get b (32+k*2) = slot q.a q.lay.n k i

variable {q : Ctx} {s : State} {b : Block}

private theorem placedStep (i : Nat) (hi : i < q.lay.n) (ki : 0 < q.a i)
    (size : b.length = 1088) (placed : Placed q b i) :
    let j := slot q.a q.lay.n (q.a i) i
    Placed q (put (put b (q.lay.z+j*2) i) (32+q.a i*2) (j+1)) (i+1) := by
  have bound := slot_lt q.a q.lay.n i ki hi
  have := q.lay.lower
  have := q.lay.between
  have := q.lay.upper
  have := q.lay.stop
  have := q.lengths i hi
  dsimp only
  have len := put_len (b := b) (o := q.lay.z+slot q.a q.lay.n (q.a i) i*2) (by omega) i
  intro t ht pt
  rw [get_ne (by omega) _ (by omega)]
  by_cases eq : t = i
  · subst t; exact get_put (by omega) _ (by omega)
  have different := distinctSlots q.a q.lay.n t i (by omega) hi pt ki
  rw [get_ne (by omega) _ (by omega),placed t (by omega) pt]

private theorem cursorStep (i : Nat) (hi : i < q.lay.n) (ki : 0 < q.a i)
    (size : b.length = 1088) (cur : Cursor q b i) :
    let j := slot q.a q.lay.n (q.a i) i
    Cursor q (put (put b (q.lay.z+j*2) i) (32+q.a i*2) (j+1)) (i+1) := by
  have bound := slot_lt q.a q.lay.n i ki hi
  have := q.lay.lower
  have := q.lay.between
  have := q.lay.upper
  have := q.lay.stop
  have := q.lengths i hi
  dsimp only
  have len := put_len (b := b) (o := q.lay.z+slot q.a q.lay.n (q.a i) i*2) (by omega) i
  intro t pt ht
  by_cases eq : q.a i = t
  · subst t
    rw [get_put (by omega) _ (by omega)]
    simp [slot,freq,Nat.add_assoc]
  rw [get_ne (by omega) _ (by omega),get_ne (by omega) _ (by omega),cur t pt ht]
  simp [slot,freq,eq]

private theorem cursorEv (f : Frame q s b) (i : Nat) (hi : i < q.lay.n)
    (lk : s.locals 8 = some (.int u8 (q.a i))) :
    EvE Gen.prog s (.index (.field (.var 0) 32) (.var 8) 2) (.ptr q.sb (32+q.a i*2)) := by
  have := q.lengths i hi
  exact EvE.index (addr f.l0 f.ms 32 (by rw [f.size]; decide)) (EvE.var lk)
    (ptrAddN_ok f.ms (by rw [f.size]; omega))

theorem insertLoop (fuel i : Nat) (f : Frame q s b) (l : s.locals 5 = some (.int u64 i))
    (endAt : fuel+i = q.lay.n) (counts : Counts q b q.lay.n)
    (cur : Cursor q b i) (placed : Placed q b i) :
    ∃ t, ExS Gen.prog s Gen.ni_inflate_build_loop4 .normal t ∧
      Frame q t (insert q.a q.lay fuel i b) ∧
      Counts q (insert q.a q.lay fuel i b) q.lay.n ∧
      Placed q (insert q.a q.lay fuel i b) q.lay.n := by
  induction fuel generalizing i b s with
  | zero =>
    have g := EvE.bin (p := Gen.prog) (s := s) (EvE.var l) (EvE.var f.l4) (bin_u64_lt i _)
    rw [decide_eq_false (by omega : ¬ i < q.lay.n)] at g
    exact ⟨s,ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),f,counts,
      fun j hj => placed j (by omega)⟩
  | succ fuel ih =>
    have hi : i < q.lay.n := by omega
    have g := EvE.bin (p := Gen.prog) (s := s) (EvE.var l) (EvE.var f.l4) (bin_u64_lt i _)
    rw [decide_eq_true hi] at g
    have size := f.size
    have low := q.lay.lower
    have mid := q.lay.between
    have maxZ := q.lay.upper
    have stop := q.lay.stop
    have small := q.lengths i hi
    let a := setL s 8 (.int u8 (q.a i))
    have fa : Frame q a b := f.set _ _ (by decide)
    have la : a.locals 8 = some (.int u8 (q.a i)) := rfl
    have li : a.locals 5 = some (.int u64 i) := by simpa [a,setL,Locals.upd] using l
    have check := EvE.bin (p := Gen.prog) (s := a) (EvE.cast (EvE.var la)
      (gif_cast_u8_u32 _ (by omega))) (EvE.const _) (bin_u32_ne _ 0)
    rw [insert]
    by_cases z : q.a i = 0
    · rw [ite_eq_left z]
      rw [decide_eq_false (by omega : ¬ q.a i ≠ 0)] at check
      have next : Cursor q b (i+1) := by
        intro k p h
        rw [cur k p h]
        simp only [slot,freq,ite_eq_right (by omega : ¬ q.a i = k),Nat.add_zero]
      have pl : Placed q b (i+1) := by
        intro j hj hjp
        have : j ≠ i := by intro eq; subst j; omega
        exact placed j (by omega) hjp
      obtain ⟨t,loop,ft,ct,pt⟩ := ih (i+1) (fa.set 5 (.int u64 (i+1)) (by decide))
        rfl (by omega) counts next pl
      exact ⟨t,ExS.loop_next (s1 := a) (ExS.ite g (truthy_boolVal true)
        (ExS.seq (ExS.set (f.lengthEv i l hi)) (ExS.ite check (truthy_boolVal false) ExS.skip)))
        (Or.inl rfl) (incI i li (by omega)) loop,ft,ct,pt⟩
    rw [ite_eq_right z]
    rw [decide_eq_true z] at check
    have ki : 0 < q.a i := by omega
    let j := slot q.a q.lay.n (q.a i) i
    have hj : j < q.lay.n := slot_lt q.a q.lay.n i ki hi
    let o := q.lay.z+j*2
    let p := 32+q.a i*2
    let u := save a q (put b o i)
    let v := save u q (put (put b o i) p (j+1))
    have fu : Frame q u (put b o i) := fa.save _ _ (by omega)
    have fv : Frame q v (put (put b o i) p (j+1)) := fu.save _ _ (by omega)
    have cu := keepCounts q b o i size (by omega) (Or.inr (by omega)) counts
    have cv := keepCounts q _ p (j+1) fu.size (by omega) (Or.inl (by omega)) cu
    have fetch := EvE.load (cursorEv fa i hi la)
      (fa.read p j (by omega) (cur (q.a i) ki (by omega)))
    have ci : evalCast u16 (.int u64 i) = .ok (.int u16 i) := by
      simp [evalCast,u16,IntTy.modulus,Nat.mod_eq_of_lt (by omega : i < 65536)]
    have write := ExS.store (EvE.index (s := a) (elem := 2) (EvE.var fa.l2) fetch
      (ptrAddN_ok fa.ms (by omega))) (EvE.cast (EvE.var li) ci) fa.ro (fa.write o i (by omega) (by omega))
    have ep := cursorEv fu i hi la
    have getj : get (put b o i) p = j := by
      rw [get_ne (by omega) _ (by omega)]
      exact cur (q.a i) ki (by omega)
    have read := EvE.load ep (fu.read p j (by omega) getj)
    have advance := ExS.store ep (EvE.cast (EvE.bin
      (EvE.cast read (gif_cast_u16_i32 _ (by omega))) (EvE.const _) (signedAdd j 1 (by omega)))
      (narrow _ (by omega))) fu.ro (fu.write p (j+1) (by omega) (by omega))
    obtain ⟨t,loop,ft,ct,pt⟩ := ih (i+1) (fv.set 5 (.int u64 (i+1)) (by decide))
      rfl (by omega) cv (cursorStep i hi ki size cur) (placedStep i hi ki size placed)
    refine ⟨t,?_,ft,ct,pt⟩
    exact ExS.loop_next (s1 := v) (ExS.ite g (truthy_boolVal true)
      (ExS.seq (ExS.set (f.lengthEv i l hi))
        (ExS.ite check (truthy_boolVal true) (ExS.seq write advance))))
      (Or.inl rfl) (incI i li (by omega)) loop

end NANO.C.Proofs.Inflate.Build
