/-
  Fuel monotonicity for MiniC and associativity of sequential composition.

  All three executors (`evalExpr`, `evalArgs`, `execStmt`) use the fuel only as
  a depth budget: a successful run at fuel `n` gives the same result at every
  larger fuel.  We prove this by induction on `n` for the three executors at
  once, since an expression call at fuel `n + 1` invokes `execStmt` at fuel `n`.

  From this we get that `ExS` (eventual termination) is stable under
  reassociation of `.seq`, by unfolding both association trees at a fixed
  sufficiently large fuel, extracting `ExS` hypotheses for the individual
  statements, and rebuilding with the `ExS.seq*` rules.
-/
import NANO.C.Logic

namespace NANO.C

set_option maxRecDepth 100000
set_option linter.unnecessarySimpa false

private theorem mono_all (p : Prog) : ∀ n : Nat,
    (∀ (s : State) (e : Expr) (v : Val),
      evalExpr p n s e = .ok v → ∀ m, n ≤ m → evalExpr p m s e = .ok v) ∧
    (∀ (s : State) (es : List Expr) (vs : List Val),
      evalArgs p n s es = .ok vs → ∀ m, n ≤ m → evalArgs p m s es = .ok vs) ∧
    (∀ (s : State) (st : Stmt) (o : Outcome) (s' : State),
      execStmt p n s st = .ok (o, s') → ∀ m, n ≤ m → execStmt p m s st = .ok (o, s')) := by
  intro n
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro s e v h
        simp [evalExpr] at h
      · intro s es vs h
        simp [evalArgs] at h
      · intro s st o s' h
        simp [execStmt] at h
  | succ n ih =>
      rcases ih with ⟨hE, hA, hS⟩
      refine ⟨?_, ?_, ?_⟩
      · intro s e v h m hm
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hnk : n ≤ k := by omega
        cases e with
        | const v' => simpa [evalExpr] using h
        | var i => simpa [evalExpr] using h
        | load ty a =>
            cases ha : evalExpr p n s a with
            | ok pa =>
                have ha' := hE s a pa ha k hnk
                simpa [evalExpr, ha, ha'] using h
            | ub => simp [evalExpr, ha] at h
            | timeout => simp [evalExpr, ha] at h
        | index base idx elem =>
            cases hb : evalExpr p n s base with
            | ok pb =>
                have hb' := hE s base pb hb k hnk
                cases hi : evalExpr p n s idx with
                | ok vi =>
                    have hi' := hE s idx vi hi k hnk
                    simpa [evalExpr, hb, hb', hi, hi'] using h
                | ub => simp [evalExpr, hb, hi] at h
                | timeout => simp [evalExpr, hb, hi] at h
            | ub => simp [evalExpr, hb] at h
            | timeout => simp [evalExpr, hb] at h
        | field base off =>
            cases hb : evalExpr p n s base with
            | ok pb =>
                have hb' := hE s base pb hb k hnk
                simpa [evalExpr, hb, hb'] using h
            | ub => simp [evalExpr, hb] at h
            | timeout => simp [evalExpr, hb] at h
        | bin op t a b =>
            cases ha : evalExpr p n s a with
            | ok va =>
                have ha' := hE s a va ha k hnk
                cases hb : evalExpr p n s b with
                | ok vb =>
                    have hb' := hE s b vb hb k hnk
                    simpa [evalExpr, ha, ha', hb, hb'] using h
                | ub => simp [evalExpr, ha, hb] at h
                | timeout => simp [evalExpr, ha, hb] at h
            | ub => simp [evalExpr, ha] at h
            | timeout => simp [evalExpr, ha] at h
        | un op t a =>
            cases ha : evalExpr p n s a with
            | ok va =>
                have ha' := hE s a va ha k hnk
                simpa [evalExpr, ha, ha'] using h
            | ub => simp [evalExpr, ha] at h
            | timeout => simp [evalExpr, ha] at h
        | cast t a =>
            cases ha : evalExpr p n s a with
            | ok va =>
                have ha' := hE s a va ha k hnk
                simpa [evalExpr, ha, ha'] using h
            | ub => simp [evalExpr, ha] at h
            | timeout => simp [evalExpr, ha] at h
        | land a b =>
            cases ha : evalExpr p n s a with
            | ok va =>
                have ha' := hE s a va ha k hnk
                cases hta : truthy va with
                | ok ba =>
                    cases ba with
                    | false => simpa [evalExpr, ha, ha', hta] using h
                    | true =>
                        cases hb : evalExpr p n s b with
                        | ok vb =>
                            have hb' := hE s b vb hb k hnk
                            cases htb : truthy vb with
                            | ok bb => simpa [evalExpr, ha, ha', hta, hb, hb', htb] using h
                            | ub => simp [evalExpr, ha, hta, hb, htb] at h
                            | timeout => simp [evalExpr, ha, hta, hb, htb] at h
                        | ub => simp [evalExpr, ha, hta, hb] at h
                        | timeout => simp [evalExpr, ha, hta, hb] at h
                | ub => simp [evalExpr, ha, hta] at h
                | timeout => simp [evalExpr, ha, hta] at h
            | ub => simp [evalExpr, ha] at h
            | timeout => simp [evalExpr, ha] at h
        | lor a b =>
            cases ha : evalExpr p n s a with
            | ok va =>
                have ha' := hE s a va ha k hnk
                cases hta : truthy va with
                | ok ba =>
                    cases ba with
                    | true => simpa [evalExpr, ha, ha', hta] using h
                    | false =>
                        cases hb : evalExpr p n s b with
                        | ok vb =>
                            have hb' := hE s b vb hb k hnk
                            cases htb : truthy vb with
                            | ok bb => simpa [evalExpr, ha, ha', hta, hb, hb', htb] using h
                            | ub => simp [evalExpr, ha, hta, hb, htb] at h
                            | timeout => simp [evalExpr, ha, hta, hb, htb] at h
                        | ub => simp [evalExpr, ha, hta, hb] at h
                        | timeout => simp [evalExpr, ha, hta, hb] at h
                | ub => simp [evalExpr, ha, hta] at h
                | timeout => simp [evalExpr, ha, hta] at h
            | ub => simp [evalExpr, ha] at h
            | timeout => simp [evalExpr, ha] at h
        | cond c a b =>
            cases hc : evalExpr p n s c with
            | ok vc =>
                have hc' := hE s c vc hc k hnk
                cases htc : truthy vc with
                | ok bc =>
                    cases bc with
                    | true =>
                        cases ha : evalExpr p n s a with
                        | ok va =>
                            have ha' := hE s a va ha k hnk
                            simpa [evalExpr, hc, hc', htc, ha, ha'] using h
                        | ub => simp [evalExpr, hc, htc, ha] at h
                        | timeout => simp [evalExpr, hc, htc, ha] at h
                    | false =>
                        cases hb : evalExpr p n s b with
                        | ok vb =>
                            have hb' := hE s b vb hb k hnk
                            simpa [evalExpr, hc, hc', htc, hb, hb'] using h
                        | ub => simp [evalExpr, hc, htc, hb] at h
                        | timeout => simp [evalExpr, hc, htc, hb] at h
                | ub => simp [evalExpr, hc, htc] at h
                | timeout => simp [evalExpr, hc, htc] at h
            | ub => simp [evalExpr, hc] at h
            | timeout => simp [evalExpr, hc] at h
        | call f args =>
            cases ha : evalArgs p n s args with
            | ok vs =>
                have ha' := hA s args vs ha k hnk
                cases hf : p f with
                | none => simp [evalExpr, ha, hf] at h
                | some fn =>
                    by_cases hlen : fn.params.length = vs.length
                    · cases hb : execStmt p n ⟨frameLocals fn.params vs, s.mem, true⟩ fn.body with
                      | ok res =>
                          have hb' := hS _ _ _ _ hb k hnk
                          rcases res with ⟨o, sbody⟩
                          cases o <;>
                            simpa [evalExpr, ha, ha', hf, hlen, hb, hb'] using h
                      | ub => simp [evalExpr, ha, hf, hlen, hb] at h
                      | timeout => simp [evalExpr, ha, hf, hlen, hb] at h
                    · simp [evalExpr, ha, hf, hlen] at h
            | ub => simp [evalExpr, ha] at h
            | timeout => simp [evalExpr, ha] at h
        | memcmp pa pb pn =>
            cases hpa : evalExpr p n s pa with
            | ok va =>
                have hpa' := hE s pa va hpa k hnk
                cases hpb : evalExpr p n s pb with
                | ok vb =>
                    have hpb' := hE s pb vb hpb k hnk
                    cases hpn : evalExpr p n s pn with
                    | ok vn =>
                        have hpn' := hE s pn vn hpn k hnk
                        simpa [evalExpr, hpa, hpa', hpb, hpb', hpn, hpn'] using h
                    | ub => simp [evalExpr, hpa, hpb, hpn] at h
                    | timeout => simp [evalExpr, hpa, hpb, hpn] at h
                | ub => simp [evalExpr, hpa, hpb] at h
                | timeout => simp [evalExpr, hpa, hpb] at h
            | ub => simp [evalExpr, hpa] at h
            | timeout => simp [evalExpr, hpa] at h
        | strlen pa =>
            cases hpa : evalExpr p n s pa with
            | ok va =>
                have hpa' := hE s pa va hpa k hnk
                simpa [evalExpr, hpa, hpa'] using h
            | ub => simp [evalExpr, hpa] at h
            | timeout => simp [evalExpr, hpa] at h
      · intro s es vs h m hm
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hnk : n ≤ k := by omega
        cases es with
        | nil => simpa [evalArgs] using h
        | cons e es =>
            cases he : evalExpr p n s e with
            | ok v =>
                have he' := hE s e v he k hnk
                cases hes : evalArgs p n s es with
                | ok vs' =>
                    have hes' := hA s es vs' hes k hnk
                    simpa [evalArgs, he, he', hes, hes'] using h
                | ub => simp [evalArgs, he, hes] at h
                | timeout => simp [evalArgs, he, hes] at h
            | ub => simp [evalArgs, he] at h
            | timeout => simp [evalArgs, he] at h
      · intro s st o s' h m hm
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hnk : n ≤ k := by omega
        cases st with
        | skip => simpa [execStmt] using h
        | set i e =>
            cases he : evalExpr p n s e with
            | ok v =>
                have he' := hE s e v he k hnk
                simpa [execStmt, he, he'] using h
            | ub => simp [execStmt, he] at h
            | timeout => simp [execStmt, he] at h
        | store ty a e =>
            cases ha : evalExpr p n s a with
            | ok pa =>
                have ha' := hE s a pa ha k hnk
                cases he : evalExpr p n s e with
                | ok v =>
                    have he' := hE s e v he k hnk
                    simpa [execStmt, ha, ha', he, he'] using h
                | ub => simp [execStmt, ha, he] at h
                | timeout => simp [execStmt, ha, he] at h
            | ub => simp [execStmt, ha] at h
            | timeout => simp [execStmt, ha] at h
        | eval e =>
            cases he : evalExpr p n s e with
            | ok v =>
                have he' := hE s e v he k hnk
                simpa [execStmt, he, he'] using h
            | ub => simp [execStmt, he] at h
            | timeout => simp [execStmt, he] at h
        | call dst f args =>
            cases ha : evalArgs p n s args with
            | ok vs =>
                have ha' := hA s args vs ha k hnk
                cases hf : p f with
                | none => simp [execStmt, ha, hf] at h
                | some fn =>
                    by_cases hlen : fn.params.length = vs.length
                    · let sf : State := ⟨frameLocals fn.params vs, s.mem, s.ro⟩
                      cases hb : execStmt p n sf fn.body with
                      | ok res =>
                          have hb' := hS _ _ _ _ hb k hnk
                          rcases res with ⟨ob, sb⟩
                          cases ob <;> cases dst <;>
                            simpa [execStmt, ha, ha', hf, hlen, sf, hb, hb'] using h
                      | ub => simp [execStmt, ha, hf, hlen, sf, hb] at h
                      | timeout => simp [execStmt, ha, hf, hlen, sf, hb] at h
                    · simp [execStmt, ha, hf, hlen] at h
            | ub => simp [execStmt, ha] at h
            | timeout => simp [execStmt, ha] at h
        | seq a b =>
            cases ha : execStmt p n s a with
            | ok res =>
                rcases res with ⟨oa, sa⟩
                have ha' := hS s a oa sa ha k hnk
                cases oa with
                | normal =>
                    cases hb : execStmt p n sa b with
                    | ok res2 =>
                        rcases res2 with ⟨ob, sb⟩
                        have hb' := hS sa b ob sb hb k hnk
                        simpa [execStmt, ha, ha', hb, hb'] using h
                    | ub => simp [execStmt, ha, hb] at h
                    | timeout => simp [execStmt, ha, hb] at h
                | brk | cont | ret => simpa [execStmt, ha, ha'] using h
            | ub => simp [execStmt, ha] at h
            | timeout => simp [execStmt, ha] at h
        | ite c a b =>
            cases hc : evalExpr p n s c with
            | ok vc =>
                have hc' := hE s c vc hc k hnk
                cases htc : truthy vc with
                | ok bc =>
                    cases bc with
                    | true =>
                        cases ha : execStmt p n s a with
                        | ok res =>
                            rcases res with ⟨oa, sa⟩
                            have ha' := hS s a oa sa ha k hnk
                            simpa [execStmt, hc, hc', htc, ha, ha'] using h
                        | ub => simp [execStmt, hc, htc, ha] at h
                        | timeout => simp [execStmt, hc, htc, ha] at h
                    | false =>
                        cases hb : execStmt p n s b with
                        | ok res =>
                            rcases res with ⟨ob, sb⟩
                            have hb' := hS s b ob sb hb k hnk
                            simpa [execStmt, hc, hc', htc, hb, hb'] using h
                        | ub => simp [execStmt, hc, htc, hb] at h
                        | timeout => simp [execStmt, hc, htc, hb] at h
                | ub => simp [execStmt, hc, htc] at h
                | timeout => simp [execStmt, hc, htc] at h
            | ub => simp [execStmt, hc] at h
            | timeout => simp [execStmt, hc] at h
        | loop body step =>
            cases hb : execStmt p n s body with
            | ok res =>
                rcases res with ⟨ob, sb⟩
                have hb' := hS s body ob sb hb k hnk
                cases ob with
                | brk | ret => simpa [execStmt, hb, hb'] using h
                | normal | cont =>
                    cases hs' : execStmt p n sb step with
                    | ok res2 =>
                        rcases res2 with ⟨o2, s2⟩
                        have hs2 := hS sb step o2 s2 hs' k hnk
                        cases o2 with
                        | normal =>
                            cases hl : execStmt p n s2 (.loop body step) with
                            | ok res3 =>
                                rcases res3 with ⟨o3, s3⟩
                                have hl' := hS s2 (.loop body step) o3 s3 hl k hnk
                                simpa [execStmt, hb, hb', hs', hs2, hl, hl'] using h
                            | ub => simp [execStmt, hb, hs', hl] at h
                            | timeout => simp [execStmt, hb, hs', hl] at h
                        | brk | cont | ret => simp [execStmt, hb, hs'] at h
                    | ub => simp [execStmt, hb, hs'] at h
                    | timeout => simp [execStmt, hb, hs'] at h
            | ub => simp [execStmt, hb] at h
            | timeout => simp [execStmt, hb] at h
        | brk => simpa [execStmt] using h
        | cont => simpa [execStmt] using h
        | ret oe =>
            cases oe with
            | none => simpa [execStmt] using h
            | some e =>
                cases he : evalExpr p n s e with
                | ok v =>
                    have he' := hE s e v he k hnk
                    simpa [execStmt, he, he'] using h
                | ub => simp [execStmt, he] at h
                | timeout => simp [execStmt, he] at h

theorem evalExpr_mono (p : Prog) : ∀ n s e v,
    evalExpr p n s e = .ok v → ∀ m, n ≤ m → evalExpr p m s e = .ok v :=
  fun n => (mono_all p n).1

theorem evalArgs_mono (p : Prog) : ∀ n s es vs,
    evalArgs p n s es = .ok vs → ∀ m, n ≤ m → evalArgs p m s es = .ok vs :=
  fun n => (mono_all p n).2.1

theorem execStmt_mono (p : Prog) : ∀ n s st o s',
    execStmt p n s st = .ok (o, s') → ∀ m, n ≤ m → execStmt p m s st = .ok (o, s') :=
  fun n => (mono_all p n).2.2

/-! ### Associativity of `ExS.seq`

A single successful execution at a fixed large fuel can be unfolded into
successful executions of the individual statements.  Fuel monotonicity turns
those one-shot results into `ExS` hypotheses, which are then reassembled. -/

private theorem ExS.seq_cont' {p s a b s1} (ha : ExS p s a .cont s1) :
    ExS p s (.seq a b) .cont s1 := by
  obtain ⟨K, hK⟩ := ha
  refine ⟨K + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [execStmt, hK m (by omega)]

/-- Unfold `(a ; b) ; c` at fuel `L + 2` and reassociate. -/
private theorem seq_seq_of_ok {p : Prog} {s : State} {a b c : Stmt}
    {r : Outcome} {s' : State} {L : Nat}
    (h : execStmt p (L + 2) s (.seq (.seq a b) c) = .ok (r, s')) :
    ExS p s (.seq a (.seq b c)) r s' := by
  change Res.bind (execStmt p (L + 1) s (.seq a b))
      (fun x => match x.1 with
        | .normal => execStmt p (L + 1) x.2 c
        | o => .ok (o, x.2)) = .ok (r, s') at h
  cases hsub : execStmt p (L + 1) s (.seq a b) with
  | ub => simp [hsub] at h
  | timeout => simp [hsub] at h
  | ok res =>
      rcases res with ⟨o1, s1⟩
      have houter : (match o1 with
          | .normal => execStmt p (L + 1) s1 c
          | o => .ok (o, s1)) = .ok (r, s') := by
        rw [hsub] at h
        simpa only [Res.bind_ok] using h
      change Res.bind (execStmt p L s a)
          (fun x => match x.1 with
            | .normal => execStmt p L x.2 b
            | o => .ok (o, x.2)) = .ok (o1, s1) at hsub
      cases ha : execStmt p L s a with
      | ub => simp [ha] at hsub
      | timeout => simp [ha] at hsub
      | ok resA =>
          rcases resA with ⟨oa, sa⟩
          have haE : ExS p s a oa sa :=
            ⟨L, fun m hm => execStmt_mono p L s a oa sa ha m hm⟩
          rw [ha] at hsub
          simp only [Res.bind_ok] at hsub
          cases oa with
          | normal =>
              have hb : execStmt p L sa b = .ok (o1, s1) := by simpa using hsub
              have hbE : ExS p sa b o1 s1 :=
                ⟨L, fun m hm => execStmt_mono p L sa b o1 s1 hb m hm⟩
              cases o1 with
              | normal =>
                  have hc : execStmt p (L + 1) s1 c = .ok (r, s') := by simpa using houter
                  have hcE : ExS p s1 c r s' :=
                    ⟨L + 1, fun m hm => execStmt_mono p (L + 1) s1 c r s' hc m hm⟩
                  exact ExS.seq haE (ExS.seq hbE hcE)
              | brk =>
                  have heq : (.brk, s1) = (r, s') := by simpa using houter
                  cases heq
                  exact ExS.seq haE (ExS.seq_brk hbE)
              | cont =>
                  have heq : (.cont, s1) = (r, s') := by simpa using houter
                  cases heq
                  exact ExS.seq haE (ExS.seq_cont' hbE)
              | ret v =>
                  have heq : (.ret v, s1) = (r, s') := by simpa using houter
                  cases heq
                  exact ExS.seq haE (ExS.seq_ret hbE)
          | brk =>
              have heq : (.brk, sa) = (o1, s1) := by simpa using hsub
              cases heq
              have heq2 : (.brk, s1) = (r, s') := by simpa using houter
              cases heq2
              exact ExS.seq_brk haE
          | cont =>
              have heq : (.cont, sa) = (o1, s1) := by simpa using hsub
              cases heq
              have heq2 : (.cont, s1) = (r, s') := by simpa using houter
              cases heq2
              exact ExS.seq_cont' haE
          | ret v =>
              have heq : (.ret v, sa) = (o1, s1) := by simpa using hsub
              cases heq
              have heq2 : (.ret v, s1) = (r, s') := by simpa using houter
              cases heq2
              exact ExS.seq_ret haE

/-- Unfold `a ; (b ; c)` at fuel `L + 2` and reassociate. -/
private theorem seq_of_seq_seq_ok {p : Prog} {s : State} {a b c : Stmt}
    {r : Outcome} {s' : State} {L : Nat}
    (h : execStmt p (L + 2) s (.seq a (.seq b c)) = .ok (r, s')) :
    ExS p s (.seq (.seq a b) c) r s' := by
  change Res.bind (execStmt p (L + 1) s a)
      (fun x => match x.1 with
        | .normal => execStmt p (L + 1) x.2 (.seq b c)
        | o => .ok (o, x.2)) = .ok (r, s') at h
  cases ha : execStmt p (L + 1) s a with
  | ub => simp [ha] at h
  | timeout => simp [ha] at h
  | ok res =>
      rcases res with ⟨oa, sa⟩
      have haE : ExS p s a oa sa :=
        ⟨L + 1, fun m hm => execStmt_mono p (L + 1) s a oa sa ha m hm⟩
      rw [ha] at h
      simp only [Res.bind_ok] at h
      cases oa with
      | normal =>
          change Res.bind (execStmt p L sa b)
              (fun x => match x.1 with
                | .normal => execStmt p L x.2 c
                | o => .ok (o, x.2)) = .ok (r, s') at h
          cases hb : execStmt p L sa b with
          | ub => simp [hb] at h
          | timeout => simp [hb] at h
          | ok resB =>
              rcases resB with ⟨ob, sb⟩
              have hbE : ExS p sa b ob sb :=
                ⟨L, fun m hm => execStmt_mono p L sa b ob sb hb m hm⟩
              rw [hb] at h
              simp only [Res.bind_ok] at h
              cases ob with
              | normal =>
                  have hc : execStmt p L sb c = .ok (r, s') := by simpa using h
                  have hcE : ExS p sb c r s' :=
                    ⟨L, fun m hm => execStmt_mono p L sb c r s' hc m hm⟩
                  exact ExS.seq (ExS.seq haE hbE) hcE
              | brk =>
                  have heq : (.brk, sb) = (r, s') := by simpa using h
                  cases heq
                  exact ExS.seq_brk (ExS.seq haE hbE)
              | cont =>
                  have heq : (.cont, sb) = (r, s') := by simpa using h
                  cases heq
                  exact ExS.seq_cont' (ExS.seq haE hbE)
              | ret v =>
                  have heq : (.ret v, sb) = (r, s') := by simpa using h
                  cases heq
                  exact ExS.seq_ret (ExS.seq haE hbE)
      | brk =>
          have heq : (.brk, sa) = (r, s') := by simpa using h
          cases heq
          exact ExS.seq_brk (ExS.seq_brk haE)
      | cont =>
          have heq : (.cont, sa) = (r, s') := by simpa using h
          cases heq
          exact ExS.seq_cont' (ExS.seq_cont' haE)
      | ret v =>
          have heq : (.ret v, sa) = (r, s') := by simpa using h
          cases heq
          exact ExS.seq_ret (ExS.seq_ret haE)

theorem ExS.seq_assoc {p : Prog} {s : State} {a b c : Stmt}
    {r : Outcome} {s' : State} :
    ExS p s (.seq (.seq a b) c) r s' → ExS p s (.seq a (.seq b c)) r s' := by
  intro h
  obtain ⟨K, hK⟩ := h
  exact seq_seq_of_ok (L := K + 1) (hK (K + 3) (by omega))

theorem ExS.seq_assoc_symm {p : Prog} {s : State} {a b c : Stmt}
    {r : Outcome} {s' : State} :
    ExS p s (.seq a (.seq b c)) r s' → ExS p s (.seq (.seq a b) c) r s' := by
  intro h
  obtain ⟨K, hK⟩ := h
  exact seq_of_seq_seq_ok (L := K + 1) (hK (K + 3) (by omega))

theorem ExS.seq_assoc_rev {p : Prog} {s : State} {a b c : Stmt}
    {r : Outcome} {s' : State} :
    ExS p s (.seq a (.seq b c)) r s' → ExS p s (.seq (.seq a b) c) r s' :=
  ExS.seq_assoc_symm

theorem ExS.seq_assoc_iff {p : Prog} {s : State} {a b c : Stmt}
    {r : Outcome} {s' : State} :
    ExS p s (.seq (.seq a b) c) r s' ↔ ExS p s (.seq a (.seq b c)) r s' :=
  ⟨ExS.seq_assoc, ExS.seq_assoc_symm⟩

theorem ExS.seq_congr_right {p : Prog} {s : State} {a b1 b2 : Stmt}
    {r : Outcome} {s' : State}
    (hb : ∀ s1 r1 s2, ExS p s1 b1 r1 s2 → ExS p s1 b2 r1 s2)
    (h : ExS p s (.seq a b1) r s') :
    ExS p s (.seq a b2) r s' := by
  obtain ⟨K, hK⟩ := h
  have hrun := hK (K + 1) (by omega)
  change Res.bind (execStmt p K s a)
      (fun x => match x.1 with
        | .normal => execStmt p K x.2 b1
        | o => .ok (o, x.2)) = .ok (r, s') at hrun
  cases ha : execStmt p K s a with
  | ub => simp [ha] at hrun
  | timeout => simp [ha] at hrun
  | ok resA =>
      rcases resA with ⟨oa, sa⟩
      have haE : ExS p s a oa sa :=
        ⟨K, fun m hm => execStmt_mono p K s a oa sa ha m hm⟩
      rw [ha] at hrun
      simp only [Res.bind_ok] at hrun
      cases oa with
      | normal =>
          have hb1 : execStmt p K sa b1 = .ok (r, s') := by simpa using hrun
          have hb1E : ExS p sa b1 r s' :=
            ⟨K, fun m hm => execStmt_mono p K sa b1 r s' hb1 m hm⟩
          exact ExS.seq haE (hb sa r s' hb1E)
      | brk =>
          have heq : (.brk, sa) = (r, s') := by simpa using hrun
          cases heq
          exact ExS.seq_brk haE
      | cont =>
          have heq : (.cont, sa) = (r, s') := by simpa using hrun
          cases heq
          exact ExS.seq_cont' haE
      | ret v =>
          have heq : (.ret v, sa) = (r, s') := by simpa using hrun
          cases heq
          exact ExS.seq_ret haE

end NANO.C
