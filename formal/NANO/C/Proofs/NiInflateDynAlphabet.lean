import NANO.C.Proofs.NiInflateDynOrder
namespace NANO.C.Proofs.Inflate.Dyn
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def alphabet (q : Ctx) : Nat → Nat → Cur → Option Cur
  | 0,_,c => some c
  | n+1,i,c =>
    match bits q c 3 with
    | none => none
    | some u => alphabet q n (i+1) (write u (order i) u.v)

theorem alphabetRun {q : Ctx} {s : State} {c : Cur} {p : Build.Sizes}
    (fuel i k : Nat) (f : Frame q s c) (a : Args p s)
    (li : s.locals 7 = some (.int u64 i)) (lk : s.locals 6 = some (.int u64 k))
    (endAt : fuel+i = k) (small : k ≤ 19) (prev : Small c 19) :
    ∃ t, match alphabet q fuel i c with
    | none => ExS Gen.prog s Gen.ni_inflate_dynamic_loop1 (ret 0) t
    | some y => ExS Gen.prog s Gen.ni_inflate_dynamic_loop1 .normal t ∧
      Frame q t y ∧ Args p t ∧ Small y 19 := by
  induction fuel generalizing i c s with
  | zero =>
    have g := EvE.bin (s := s) (p := Gen.prog) (EvE.var li) (EvE.var lk) (bin_u64_lt i k)
    rw [decide_eq_false (by omega : ¬ i < k)] at g
    exact ⟨s,ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),f,a,prev⟩
  | succ fuel ih =>
    have g := EvE.bin (s := s) (p := Gen.prog) (EvE.var li) (EvE.var lk) (bin_u64_lt i k)
    rw [decide_eq_true (by omega : i < k)] at g
    obtain ⟨u,call,h⟩ := read f 3 (by decide)
    rw [alphabet]
    cases eq : bits q c 3 with
    | none =>
      rw [eq] at h
      exact ⟨u,ExS.loop_ret (ExS.ite g (truthy_boolVal true)
        (ExS.seq call (ExS.seq_ret h)))⟩
    | some y =>
      rw [eq] at h
      obtain ⟨ok,fu,hv,eqr,loc⟩ := h
      have au := a.keep loc
      have lu := (loc 7 (by decide)).trans li
      have ho := orderLt i (by omega)
      let v := save u q (write y (order i) y.v)
      have fw := (fu.write (order i) y.v).set 7 (.int u64 (i+1)) (by decide)
      have good := fu.small (order i) y.v 19 (by omega) (by omega) (sameSmall eqr prev)
      obtain ⟨t,ht⟩ := ih (i+1) fw ⟨au.l4,au.l5⟩ rfl ((loc 6 (by decide)).trans lk)
        (by omega) good
      have body := ExS.seq call (ExS.seq ok (ordered fu lu (by omega) hv))
      refine ⟨t,?_⟩
      simp only
      cases last : alphabet q fuel (i+1) (write y (order i) y.v) with
      | none =>
        rw [last] at ht
        exact ExS.loop_next (ExS.ite g (truthy_boolVal true) body) (Or.inl rfl)
          (nextRun (s := v) lu (by omega)) ht
      | some z =>
        rw [last] at ht
        exact ⟨ExS.loop_next (ExS.ite g (truthy_boolVal true) body) (Or.inl rfl)
          (nextRun (s := v) lu (by omega)) ht.1,ht.2⟩
end NANO.C.Proofs.Inflate.Dyn
