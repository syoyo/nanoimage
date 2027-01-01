import NANO.C.Proofs.NiGifHeaderOk
namespace NANO.C.Proofs.GifBad
open NANO NANO.C
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
def ret (e : Nat) : Outcome := .ret (some (.int i32 e))
def set (s : State) (j : Nat) (v : Val) := {s with locals := s.locals.upd j v}

def desc (size off iw ih packed global : Nat) (e : Nat) : Prop :=
  let l := gifTableEntries packed
  if iw = 0 ∨ ih = 0 then e = 8
  else if l ≠ 0 ∧ off+l*3 > size then e = 9
  else if (if l = 0 then global else l) = 0 then e = 10
  else e = 11 ∧ (if l = 0 then off else off+l*3) ≥ size

theorem dimensions {s : State} {w h : Nat} {i j : Nat}
    (wi : s.locals i = some (.int u16 w)) (hj : s.locals j = some (.int u16 h))
    (sw : w < 65536) (sh : h < 65536) :
    EvE Gen.prog s (.lor (.bin .eq (some u32) (.cast u32 (.var i)) (.const (.int u32 0)))
      (.bin .eq (some u32) (.cast u32 (.var j)) (.const (.int u32 0))))
      (boolVal (decide (w = 0 ∨ h = 0))) := by
  have x := EvE.bin (p := Gen.prog) (s := s) (EvE.cast (EvE.var wi) (NANO.C.u16_u32_cast _ sw))
    (EvE.const _) (bin_u32_eq w 0)
  have y := EvE.bin (p := Gen.prog) (s := s) (EvE.cast (EvE.var hj) (NANO.C.u16_u32_cast _ sh))
    (EvE.const _) (bin_u32_eq h 0)
  by_cases z : w = 0
  · rw [decide_eq_true z] at x
    rw [decide_eq_true (Or.inl z)]
    exact EvE.lor_true x (truthy_boolVal true)
  rw [decide_eq_false z] at x
  simp only [z,false_or]
  exact EvE.lor_false x (truthy_boolVal false) y (truthy_boolVal _)

theorem bitTest {s : State} {v i : Nat} (l : s.locals i = some (.int u8 v)) (hv : v < 256) :
    EvE Gen.prog s (.bin .ne (some u32) (.bin .band (some u32) (.cast u32 (.var i))
      (.const (.int u32 128))) (.const (.int u32 0))) (boolVal (decide (v &&& 128 ≠ 0))) :=
  EvE.bin (EvE.bin (EvE.cast (EvE.var l) (u8_u32_cast _ hv)) (EvE.const _) (bin_u32_band _ _))
    (EvE.const _) (bin_u32_ne _ _)

theorem tableExpr {s : State} {v i : Nat} (l : s.locals i = some (.int u8 v)) (hv : v < 256) :
    EvE Gen.prog s (.bin .shl (some u64) (.cast u64 (.const (.int u32 1)))
      (.bin .add (some u32) (.bin .band (some u32) (.cast u32 (.var i))
        (.const (.int u32 7))) (.const (.int u32 1)))) (.int u64 (2^((v &&& 7)+1))) := by
  have : v &&& 7 ≤ 7 := Nat.and_le_right
  exact EvE.bin (EvE.cast (EvE.const _) (u32_u64_cast _ (by decide)))
    (EvE.bin (EvE.bin (EvE.cast (EvE.var l) (u8_u32_cast _ hv))
      (EvE.const _) (bin_u32_band v 7)) (EvE.const _) (bin_u32_add _ _ (by omega)))
    (gif_shl_one _ (by omega))

theorem ne64 (k : Nat) : evalBin .ne (some u64) (.int u64 k) (.int u64 0)
    = .ok (boolVal (decide (k ≠ 0))) := rfl

theorem gates {s : State} {size off gct global iw ih packed e : Nat}
    (l1 : s.locals 1 = some (.int u64 size)) (l3 : s.locals 3 = some (.int u64 off))
    (l4 : s.locals 4 = some (.int u64 gct)) (l5 : s.locals 5 = some (.int u64 global))
    (l17 : s.locals 17 = some (.int u16 iw)) (l18 : s.locals 18 = some (.int u16 ih))
    (l19 : s.locals 19 = some (.int u8 packed)) (l20 : s.locals 20 = some (.int u64 0))
    (wi : iw < 65536) (hi : ih < 65536) (hp : packed < 256) (fit : off+768 < 2^64)
    (err : desc size off iw ih packed global e) :
    ∃ t, ExS Gen.prog s gifDescGates (ret e) t := by
  have dims := dimensions (s := s) l17 l18 wi hi
  have flag := bitTest (s := s) l19 hp
  simp only [desc,gifTableEntries] at err
  by_cases z : iw = 0 ∨ ih = 0
  · rw [ite_eq_left z] at err
    rw [decide_eq_true z] at dims
    subst e
    exact ⟨s,ExS.seq_ret (ExS.ite dims (truthy_boolVal true) (ExS.ret (EvE.const _)))⟩
  rw [ite_eq_right z] at err
  rw [decide_eq_false z] at dims
  by_cases l : packed &&& 128 ≠ 0
  · let n := 2^((packed &&& 7)+1)
    have bound : n ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (packed &&& 7)+1 ≤ 8 by have : packed &&& 7 ≤ 7 := Nat.and_le_right; omega)
    have pos : n ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    rw [decide_eq_true l] at flag
    simp only [ite_eq_left l] at err
    let u := set s 20 (.int u64 n)
    have lu : u.locals 20 = some (.int u64 n) := rfl
    have has := EvE.bin (p := Gen.prog) (s := u) (EvE.var lu)
      (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide))) (ne64 n)
    rw [decide_eq_true pos] at has
    have u3 : u.locals 3 = some (.int u64 off) := l3
    have u1 : u.locals 1 = some (.int u64 size) := l1
    have after := EvE.bin (s := u) (p := Gen.prog) (EvE.var u3)
      (EvE.bin (EvE.var lu) (EvE.cast (EvE.const _) (u32_u64_cast 3 (by decide)))
        (NANO.C.bin_u64_mul _ _ (by omega))) (bin_u64_add _ _ (by omega))
    have guard := EvE.bin after (EvE.var u1) (bin_u64_gt _ _)
    by_cases trunc : off+n*3 > size
    · have eq : e = 9 := by simp only [n] at trunc pos; simpa [trunc,pos] using err
      subst e
      rw [decide_eq_true trunc] at guard
      exact ⟨u,ExS.seq (ExS.ite dims (truthy_boolVal false) ExS.skip)
        (ExS.seq (ExS.ite flag (truthy_boolVal true) (ExS.set (tableExpr l19 hp)))
          (ExS.seq_ret (ExS.ite has (truthy_boolVal true)
            (ExS.seq_ret (ExS.ite guard (truthy_boolVal true) (ExS.ret (EvE.const _)))))))⟩
    have last : e = 11 ∧ off+n*3 ≥ size := by simp only [n] at trunc pos; simpa [trunc,pos] using err
    obtain ⟨rfl,lim⟩ := last
    rw [decide_eq_false trunc] at guard
    let v := set (set u 21 (.int u64 off)) 22 (.int u64 n)
    let t := set v 23 (.int u64 (off+n*3))
    have l22 : t.locals 22 = some (.int u64 n) := rfl
    have l23 : t.locals 23 = some (.int u64 (off+n*3)) := rfl
    have nz := EvE.bin (s := t) (p := Gen.prog) (EvE.var l22)
      (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide))) (bin_u64_eq _ _)
    rw [decide_eq_false pos] at nz
    have v3 : v.locals 3 = some (.int u64 off) := l3
    have v20 : v.locals 20 = some (.int u64 n) := lu
    have after' := EvE.bin (s := v) (p := Gen.prog) (EvE.var v3)
      (EvE.bin (EvE.var v20) (EvE.cast (EvE.const _) (u32_u64_cast 3 (by decide)))
        (NANO.C.bin_u64_mul _ _ (by omega))) (bin_u64_add _ _ (by omega))
    exact ⟨t,ExS.seq (ExS.ite dims (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.ite flag (truthy_boolVal true) (ExS.set (tableExpr l19 hp)))
        (ExS.seq (ExS.ite has (truthy_boolVal true)
          (ExS.seq (ExS.ite guard (truthy_boolVal false) ExS.skip) (ExS.seq
            (ExS.set (EvE.var l3)) (ExS.seq (ExS.set (EvE.var lu)) (ExS.set after')))))
          (ExS.seq (ExS.ite nz (truthy_boolVal false) ExS.skip)
            (ExS.ite (EvE.bin (EvE.var l23) (EvE.var l1) (bin_u64_ge_true _ _ lim))
              (truthy_boolVal true) (ExS.ret (EvE.const _))))))⟩
  · rw [decide_eq_false l] at flag
    simp only [ite_eq_right l,ne_eq,not_true_eq_false,false_and,ite_false,ite_true] at err
    let t := set (set (set s 21 (.int u64 gct)) 22 (.int u64 global)) 23 (.int u64 off)
    have l22 : t.locals 22 = some (.int u64 global) := rfl
    have l23 : t.locals 23 = some (.int u64 off) := rfl
    have nz := EvE.bin (s := t) (p := Gen.prog) (EvE.var l22)
      (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide))) (bin_u64_eq _ _)
    refine ⟨t,ExS.seq (ExS.ite dims (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.ite flag (truthy_boolVal false) ExS.skip)
        (ExS.seq (s1 := t) (ExS.ite (EvE.bin (EvE.var l20)
          (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide))) (ne64 0)) (truthy_boolVal false)
          (ExS.seq (ExS.set (EvE.var l4)) (ExS.seq (ExS.set (EvE.var l5)) (ExS.set (EvE.var l3))))) ?_))⟩
    split at err
    · rename_i zero
      subst e
      rw [decide_eq_true zero] at nz
      exact ExS.seq_ret (ExS.ite nz (truthy_boolVal true) (ExS.ret (EvE.const _)))
    · rename_i nonzero
      obtain ⟨rfl,lim⟩ := err
      rw [decide_eq_false nonzero] at nz
      exact ExS.seq (ExS.ite nz (truthy_boolVal false) ExS.skip)
        (ExS.ite (EvE.bin (EvE.var l23) (EvE.var l1) (bin_u64_ge_true _ _ lim))
          (truthy_boolVal true) (ExS.ret (EvE.const _)))
end NANO.C.Proofs.GifBad
