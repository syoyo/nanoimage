import NANO.C.Proofs.NiInflateRawDispatch
namespace NANO.C.Proofs.Inflate.Raw
open NANO NANO.C
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

def run (q : Ctx) : Nat → Nat → Cur → Except Nat Cur
  | 0,_,_ => .error 1
  | fuel+1,last,c =>
    if last = 0 then
      match bits q c 1 with
      | none => .error 1
      | some u =>
        match bits q u 2 with
        | none => .error 1
        | some v =>
          match dispatch q v with
          | .error n => .error n
          | .ok y => run q fuel u.val y
    else .ok c

theorem loop {q : Ctx} {s : State} {c : Cur} (fuel last : Nat)
    (f : Frame q s c) (l : s.locals 7 = some (.int i32 last)) (small : last < 2)
    (room : left q c < fuel) :
    ∃ t, match run q fuel last c with
      | .error n => ExS Gen.prog s Gen.ni_inflate_raw_loop0 (ret n) t ∧ (0 < n ∧ n < 2^31)
      | .ok y => ExS Gen.prog s Gen.ni_inflate_raw_loop0 .normal t ∧ Frame q t y := by
  induction fuel generalizing last c s with
  | zero => omega
  | succ fuel ih =>
    have g := EvE.bin (p := Gen.prog) (s := s) (EvE.var l) (EvE.const _)
      (gif_bin_i32_eq_small last 0 (by omega) (by decide))
    rw [run]
    by_cases z : last = 0
    case neg =>
      rw [ite_eq_right z]
      rw [decide_eq_false z] at g
      exact ⟨s,ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),f⟩
    rw [ite_eq_left z]
    rw [decide_eq_true z] at g
    obtain ⟨u,call,h⟩ := read f 1 (by decide)
    cases eq : bits q c 1 with
    | none =>
      rw [eq] at h
      exact ⟨u,ExS.loop_ret (ExS.ite g (truthy_boolVal true)
        (ExS.seq call (ExS.seq_ret h))),by decide⟩
    | some y =>
      rw [eq] at h
      obtain ⟨ok,fu,hy,ry,_⟩ := h
      let v := Build.setL u 7 (.int i32 y.val)
      have fv : Frame q v y := ⟨fu.toReady,fu.ro,fu.l0,fu.l1,fu.l2,fu.l3,fu.l4,fu.l5⟩
      have save : ExS Gen.prog u (.set 7 (.cast i32 value)) .normal v :=
        ExS.set (EvE.cast (fu.value (by omega)) (Codes.castUI _ (by omega)))
      obtain ⟨w,call2,h2⟩ := read fv 2 (by decide)
      simp only
      cases eq2 : bits q y 2 with
      | none =>
        rw [eq2] at h2
        exact ⟨w,ExS.loop_ret (ExS.ite g (truthy_boolVal true)
          (ExS.seq call (ExS.seq ok (ExS.seq save (ExS.seq call2 (ExS.seq_ret h2)))))),by decide⟩
      | some b =>
        rw [eq2] at h2
        obtain ⟨ok2,fw,hb,rb,lw⟩ := h2
        obtain ⟨a,ha⟩ := dispatchRun fw hb
        simp only
        cases act : dispatch q b with
        | error n =>
          rw [act] at ha
          exact ⟨a,ExS.loop_ret (ExS.ite g (truthy_boolVal true)
            (ExS.seq call (ExS.seq ok (ExS.seq save (ExS.seq call2 (ExS.seq ok2 ha.1)))))),ha.2⟩
        | ok next =>
          rw [act] at ha
          obtain ⟨work,fa,la,less⟩ := ha
          have body := ExS.seq call (ExS.seq ok (ExS.seq save (ExS.seq call2 (ExS.seq ok2 work))))
          obtain ⟨t,ht⟩ := ih y.val fa (la.trans lw) hy (by omega)
          refine ⟨t,?_⟩
          simp only
          cases final : run q fuel y.val next with
          | error n =>
            rw [final] at ht
            exact ⟨ExS.loop_next (ExS.ite g (truthy_boolVal true) body)
              (Or.inl rfl) ExS.skip ht.1,ht.2⟩
          | ok endState =>
            rw [final] at ht
            exact ⟨ExS.loop_next (ExS.ite g (truthy_boolVal true) body)
              (Or.inl rfl) ExS.skip ht.1,ht.2⟩
end NANO.C.Proofs.Inflate.Raw
