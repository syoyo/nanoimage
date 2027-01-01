/-
  Exact bridge from the generated MCU block loop (`ni_jpeg_decode_into_loop2`)
  to the component-specific exact block bodies of `NiJpegDecodeRowExact`.

  The generated loop body selects the DC predictor with state-dependent
  conditionals on local 21 and computes `pdc` with a nested `.cond`.  This
  module does not assume an abstract `ExS` step hypothesis about the generated
  loop body: instead it proves an `ExS`-level congruence between the generated
  DC stage and the selected `niJpegDecodeDcStmtC{c}` (using evaluated `EvE`
  comparisons and `ExS.ite`/`ExS.cond` rules), and runs the exact u8-counter
  induction for loop 2 with a step stated at the level of
  `jpegBlockBodyWith dcStmt`.

  The three `loop2_then_C{c}_exact` theorems compose the congruence with
  `mcu_comp_body_C{c}_exact`, so each generated block iteration is exact from
  caller-side data alone.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Mono
import NANO.C.Proofs.NiJpegDecodeOutputLoops
import NANO.C.Proofs.NiJpegDecodeBlockCompose
import NANO.C.Proofs.NiJpegDecodeRowExact
import NANO.C.Proofs.NiJpegDecodeLoop7Post

open NANO NANO.C NANO.C.Proofs

def loop2Body : Stmt :=
  match Gen.ni_jpeg_decode_into_loop2 with
  | .loop b _ => b
  | _ => .skip

def loop2Step : Stmt :=
  match Gen.ni_jpeg_decode_into_loop2 with
  | .loop _ s => s
  | _ => .skip

def loop2Then : Stmt :=
  match loop2Body with
  | .ite _ a _ => a
  | _ => .skip

theorem loop2_body_eq : Gen.ni_jpeg_decode_into_loop2 = .loop loop2Body loop2Step := by
  rfl

theorem loop2Body_shape : loop2Body = .ite (loopCondOf loop2Body) loop2Then .brk := by
  rfl

theorem loop2Cond_eq : loopCondOf loop2Body =
    (.bin .lt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 27)) (.cast ⟨32, true⟩ (.var 36))) := by
  rfl

def predGenStmt : Stmt :=
  .ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21)) (.const (.int ⟨32, false⟩ 0)))
    (.set 22 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.var 22)) (.cast ⟨32, true⟩ (.var 30)))))
    (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21)) (.const (.int ⟨32, false⟩ 1)))
      (.set 23 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 23)) (.cast ⟨32, true⟩ (.var 30)))))
      (.set 24 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 24)) (.cast ⟨32, true⟩ (.var 30))))))

def dcGenInner : Stmt :=
  .seq (.call (some 31) 40 [.var 8, .cast ⟨32, false⟩ (.var 28)])
  (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
    (.ret (some (.const (.int ⟨32, true⟩ 14)))) .skip)
  (.seq (.set 29 (.load (.int ⟨32, false⟩) (.field (.var 8) 36)))
  (.seq (.set 30 (.call 37 [.var 29, .cast ⟨32, false⟩ (.var 28)])) predGenStmt)))

def dcGenStoreStmt : Stmt :=
  .store (.int ⟨16, true⟩) (.index (.var 5) (.var 37) 2)
    (.cast ⟨16, true⟩ (.bin .mul (some ⟨32, true⟩) (.var 25)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.index (.field (.var 2) 39) (.var 33) 64) (.const (.int ⟨32, true⟩ 0)) 1)))))

def dcGenStmtList : List Stmt :=
  [ .call (some 31) 41 [.var 8, .var 2,
      .cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3316) (.var 21) 1))],
    .ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
      (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip,
    .set 28 (.load (.int ⟨8, false⟩) (.field (.var 8) 40)),
    .ite (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 11)))
      (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip,
    .ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 0)))
      dcGenInner .skip,
    .set 25 (.cond (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21)) (.const (.int ⟨32, false⟩ 0))) (.var 22)
      (.cond (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21)) (.const (.int ⟨32, false⟩ 1))) (.var 23) (.var 24))),
    dcRangeGate, dcGenStoreStmt ]

def dcGenStmt : Stmt := niJpegDecodePrologueAux dcGenStmtList

def loop2RestStmts : List Stmt :=
  dcGenStmtList ++
    [ .set 26 (.const (.int ⟨32, false⟩ 1)),
      Gen.ni_jpeg_decode_into_loop1,
      jpegIdctCallStmt ]

def loop2ThenExplicit : Stmt :=
  .seq (.set 37 jpegBlockBaseExpr)
    (niJpegDecodePrologueAux
      ((.seq (.set 26 (.const (.int ⟨32, false⟩ 0))) Gen.ni_jpeg_decode_into_loop0) ::
        loop2RestStmts))

theorem loop2Then_eq_explicit : loop2Then = loop2ThenExplicit := by
  rfl

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace NANO.C.Proofs
open NANO NANO.C
open NANO NANO.C NANO.C.Proofs

theorem ExS.seq_split_normal {p : Prog} {s : State} {a b : Stmt} {s' : State}
    (h : ExS p s (.seq a b) .normal s') :
    ∃ s1 : State, ExS p s a .normal s1 ∧ ExS p s1 b .normal s' := by
  obtain ⟨K, hK⟩ := h
  have hrun := hK (K + 3) (by omega)
  change Res.bind (execStmt p (K + 2) s a)
      (fun x => match x.1 with
        | .normal => execStmt p (K + 2) x.2 b
        | o => .ok (o, x.2)) = Res.ok (Outcome.normal, s') at hrun
  cases ha : execStmt p (K + 2) s a with
  | ub => simp [ha] at hrun
  | timeout => simp [ha] at hrun
  | ok res =>
      rcases res with ⟨oa, sa⟩
      have haE : ExS p s a oa sa :=
        ⟨K + 2, fun m hm => execStmt_mono p (K + 2) s a oa sa ha m hm⟩
      cases oa with
      | normal =>
          have hb : execStmt p (K + 2) sa b = Res.ok (Outcome.normal, s') := by
            simpa [ha] using hrun
          exact ⟨sa, haE, ⟨K + 2, fun m hm => execStmt_mono p (K + 2) sa b .normal s' hb m hm⟩⟩
      | brk =>
          have heq : (Outcome.brk, sa) = (Outcome.normal, s') := by simpa [ha] using hrun
          cases heq
      | cont =>
          have heq : (Outcome.cont, sa) = (Outcome.normal, s') := by simpa [ha] using hrun
          cases heq
      | ret v =>
          have heq : (Outcome.ret v, sa) = (Outcome.normal, s') := by simpa [ha] using hrun
          cases heq

def noSet21 : Stmt → Prop
  | .skip => True
  | .set i _ => i ≠ 21
  | .store _ _ _ => True
  | .eval _ => True
  | .call d _ _ => d ≠ some 21
  | .seq a b => noSet21 a ∧ noSet21 b
  | .ite _ a b => noSet21 a ∧ noSet21 b
  | .loop a b => noSet21 a ∧ noSet21 b
  | .brk => True
  | .cont => True
  | .ret _ => True

theorem ExS.set_eq {p : Prog} {s : State} {i : Nat} {e : Expr} {s' : State}
    (h : ExS p s (.set i e) .normal s') : ∃ v : Val, s' = { s with locals := s.locals.upd i v } := by
  obtain ⟨K, hK⟩ := h
  have hrun := hK (K + 2) (by omega)
  change Res.bind (evalExpr p (K + 1) s e)
      (fun v => Res.ok (Outcome.normal, { s with locals := s.locals.upd i v })) = Res.ok (Outcome.normal, s') at hrun
  cases he : evalExpr p (K + 1) s e with
  | ub => simp [he] at hrun
  | timeout => simp [he] at hrun
  | ok v =>
          have heq : { s with locals := s.locals.upd i v } = s' := by simpa [he] using hrun
          exact ⟨v, heq.symm⟩

theorem ExS.call_locals_of_ne {p : Prog} {s : State} {d : Option Nat} {f : Nat}
    {args : List Expr} {s' : State}
    (h : ExS p s (.call d f args) .normal s') (hne : d ≠ some 21) :
    s'.locals 21 = s.locals 21 := by
  obtain ⟨K, hK⟩ := h
  have hrun := hK (K + 3) (by omega)
  change Res.bind (evalArgs p (K + 2) s args)
    (fun vs => match p f with
      | none => .ub
      | some fn =>
          if hlen : fn.params.length = vs.length then
            Res.bind (execStmt p (K + 2) ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body)
              (fun x => match x.1, d with
                | .ret (some v), some dd => Res.ok (Outcome.normal,
                    { { s with mem := x.2.mem } with locals := ({ s with mem := x.2.mem }.locals).upd dd v })
                | .ret _, none => Res.ok (Outcome.normal, { s with mem := x.2.mem })
                | Outcome.normal, none => .ok (Outcome.normal, { s with mem := x.2.mem })
                | _, _ => .ub)
          else .ub) = .ok (Outcome.normal, s') at hrun
  cases hargs : evalArgs p (K + 2) s args with
  | ub => simp [hargs] at hrun
  | timeout => simp [hargs] at hrun
  | ok vs =>
      cases hf : p f with
      | none => simp [hargs, hf] at hrun
      | some fn =>
          by_cases hlen : fn.params.length = vs.length
          · cases hb : execStmt p (K + 2) ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body with
            | ub => simp [hargs, hf, hlen, hb] at hrun
            | timeout => simp [hargs, hf, hlen, hb] at hrun
            | ok res =>
                rcases res with ⟨o, sb⟩
                cases o with
                | normal =>
                    cases d with
                    | none =>
                        have heq : { s with mem := sb.mem } = s' := by simpa [hargs, hf, hlen, hb] using hrun
                        rw [← heq]
                    | some dd =>
                        have hbad : Res.ub = Res.ok (Outcome.normal, s') := by simpa [hargs, hf, hlen, hb] using hrun
                        cases hbad
                | brk =>
                    have hbad : Res.ub = Res.ok (Outcome.normal, s') := by simpa [hargs, hf, hlen, hb] using hrun
                    cases hbad
                | cont =>
                    have hbad : Res.ub = Res.ok (Outcome.normal, s') := by simpa [hargs, hf, hlen, hb] using hrun
                    cases hbad
                | ret ov =>
                    cases ov with
                    | none =>
                        cases d with
                        | none =>
                            have heq : { s with mem := sb.mem } = s' := by simpa [hargs, hf, hlen, hb] using hrun
                            rw [← heq]
                        | some dd =>
                            have hbad : Res.ub = Res.ok (Outcome.normal, s') := by simpa [hargs, hf, hlen, hb] using hrun
                            cases hbad
                    | some v =>
                        cases d with
                        | none =>
                            have heq : { s with mem := sb.mem } = s' := by simpa [hargs, hf, hlen, hb] using hrun
                            rw [← heq]
                        | some dd =>
                            have hdd : dd ≠ 21 := by
                              intro h21
                              apply hne
                              simp [h21]
                            have heq : { { s with mem := sb.mem } with locals := ({ s with mem := sb.mem }.locals).upd dd v } = s' :=
                              by simpa [hargs, hf, hlen, hb] using hrun
                            rw [← heq]
                            by_cases h21 : 21 = dd
                            · subst dd
                              exact (hdd rfl).elim
                            · simp [Locals.upd, h21]
          · simp [hargs, hf, hlen] at hrun

theorem ExS.ite_split {p : Prog} {s : State} {c : Expr} {a b : Stmt} {s' : State}
    (h : ExS p s (.ite c a b) .normal s') :
    ExS p s a .normal s' ∨ ExS p s b .normal s' := by
  obtain ⟨K, hK⟩ := h
  have hrun := hK (K + 3) (by omega)
  change Res.bind (evalExpr p (K + 2) s c)
    (fun vc => Res.bind (truthy vc) (fun bc => if bc then execStmt p (K + 2) s a else execStmt p (K + 2) s b))
      = Res.ok (Outcome.normal, s') at hrun
  cases hc : evalExpr p (K + 2) s c with
  | ub => simp [hc] at hrun
  | timeout => simp [hc] at hrun
  | ok vc =>
      cases hvc : truthy vc with
      | ub => simp [hc, hvc] at hrun
      | timeout => simp [hc, hvc] at hrun
      | ok bc =>
          cases bc with
          | true =>
              have ha : execStmt p (K + 2) s a = Res.ok (Outcome.normal, s') := by simpa [hc, hvc] using hrun
              exact Or.inl ⟨K + 2, fun m hm => execStmt_mono p (K + 2) s a .normal s' ha m hm⟩
          | false =>
              have hb : execStmt p (K + 2) s b = Res.ok (Outcome.normal, s') := by simpa [hc, hvc] using hrun
              exact Or.inr ⟨K + 2, fun m hm => execStmt_mono p (K + 2) s b .normal s' hb m hm⟩

private theorem res_bind_ok {α β : Type} (x : Res α) (f : α → Res β) {r : β}
    (h : x.bind f = Res.ok r) : ∃ a, x = Res.ok a ∧ f a = Res.ok r := by
  cases x <;> simp_all

theorem execStmt_locals21_preserve (p : Prog) :
    ∀ n (s : State) (st : Stmt), noSet21 st →
    ∀ o s', execStmt p n s st = Res.ok (o, s') → s'.locals 21 = s.locals 21 := by
  intro n
  induction n with
  | zero =>
      intro s st h o s' hres
      simp [execStmt] at hres
  | succ n ih =>
      intro s st h o s' hres
      cases st with
      | skip =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | set i e =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o
          subst s'
          have hi : i ≠ 21 := h
          by_cases h21i : 21 = i
          · subst i
            exact (hi rfl).elim
          · simp [Locals.upd, h21i]
      | store ty a e =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨pa, hpa, hres1⟩
          rcases res_bind_ok _ _ hres1 with ⟨v, hv, hres2⟩
          rcases res_bind_ok _ _ hres2 with ⟨u, hu, hres3⟩
          rcases res_bind_ok _ _ hres3 with ⟨m, hm, hres4⟩
          simp at hres4
          rcases hres4 with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | eval e =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | call d f args =>
          have hd : d ≠ some 21 := h
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨vs, hvs, hres1⟩
          cases hf : p f with
          | none => simp [hf] at hres1
          | some fn =>
              by_cases hlen : fn.params.length = vs.length
              · simp [hf, hlen] at hres1
                rcases res_bind_ok _ _ hres1 with ⟨r, hr, hres2⟩
                rcases r with ⟨ob, sb⟩
                cases ob with
                | normal =>
                    cases d with
                    | none =>
                        simp at hres2
                        rcases hres2 with ⟨ho, hs⟩
                        subst o
                        subst s'
                        rfl
                    | some dd => cases hres2
                | brk => cases hres2
                | cont => cases hres2
                | ret ov =>
                    cases ov with
                    | none =>
                        cases d with
                        | none =>
                            simp at hres2
                            rcases hres2 with ⟨ho, hs⟩
                            subst o
                            subst s'
                            rfl
                        | some dd => cases hres2
                    | some v =>
                        cases d with
                        | none =>
                            simp at hres2
                            rcases hres2 with ⟨ho, hs⟩
                            subst o
                            subst s'
                            rfl
                        | some dd =>
                            simp at hres2
                            rcases hres2 with ⟨ho, hs⟩
                            subst o
                            subst s'
                            have hdd : dd ≠ 21 := by
                              intro h21
                              apply hd
                              simp [h21]
                            by_cases h21dd : 21 = dd
                            · subst dd
                              exact (hdd rfl).elim
                            · simp [Locals.upd, h21dd]
              · simp [hf, hlen] at hres1
      | seq a b =>
          have ha : noSet21 a := h.1
          have hb : noSet21 b := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨r1, h1, hres1⟩
          rcases r1 with ⟨o1, s1⟩
          have hp1 := ih s a ha o1 s1 h1
          cases o1 with
          | normal =>
              rw [ih s1 b hb o s' hres1, hp1]
          | brk =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | cont =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | ret v =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
      | ite c a b =>
          have ha : noSet21 a := h.1
          have hb : noSet21 b := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨vc, hvc, hres1⟩
          rcases res_bind_ok _ _ hres1 with ⟨bc, hbc, hres2⟩
          cases bc
          · simp at hres2
            exact ih s b hb o s' hres2
          · simp at hres2
            exact ih s a ha o s' hres2
      | loop body step =>
          have hbody : noSet21 body := h.1
          have hstep : noSet21 step := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨r1, h1, hres1⟩
          rcases r1 with ⟨o1, s1⟩
          have hp1 := ih s body hbody o1 s1 h1
          cases o1 with
          | brk =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | ret v =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | normal =>
              rcases res_bind_ok _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hp2 := ih s1 step hstep o2 s2 h2
              cases o2 with
              | normal =>
                  rw [ih s2 (.loop body step) h o s' hres2, hp2, hp1]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
          | cont =>
              rcases res_bind_ok _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hp2 := ih s1 step hstep o2 s2 h2
              cases o2 with
              | normal =>
                  rw [ih s2 (.loop body step) h o s' hres2, hp2, hp1]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
      | brk =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | cont =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | ret oe =>
          simp only [execStmt] at hres
          cases oe with
          | none =>
              simp at hres
              rcases hres with ⟨ho, hs⟩
              subst o
              subst s'
              rfl
          | some e =>
              rcases res_bind_ok _ _ hres with ⟨v, hv, hres'⟩
              simp at hres'
              rcases hres' with ⟨ho, hs⟩
              subst o
              subst s'
              rfl

theorem ExS.locals21_preserve {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State}
    (hno : noSet21 st) (h : ExS p s st o s') : s'.locals 21 = s.locals 21 := by
  obtain ⟨K, hK⟩ := h
  exact execStmt_locals21_preserve p (K + 10) s st hno o s' (hK (K + 10) (by omega))

theorem ExS.seq_skip_left_iff {p : Prog} {s : State} {b : Stmt} {r : Outcome} {s' : State} :
    ExS p s (.seq .skip b) r s' ↔ ExS p s b r s' := by
  constructor
  · intro h
    obtain ⟨K, hK⟩ := h
    have hrun := hK (K + 3) (by omega)
    change Res.bind (execStmt p (K + 2) s .skip)
      (fun x => match x.1 with | .normal => execStmt p (K + 2) x.2 b | o => Res.ok (o, x.2)) = Res.ok (r, s') at hrun
    have hs : execStmt p (K + 2) s .skip = Res.ok (Outcome.normal, s) := by simp [execStmt]
    rw [hs] at hrun
    simp only [Res.bind_ok] at hrun
    have hb : execStmt p (K + 2) s b = Res.ok (r, s') := by simpa using hrun
    exact ⟨K + 2, fun m hm => execStmt_mono p (K + 2) s b r s' hb m hm⟩
  · intro h
    exact ExS.seq ExS.skip h

theorem ExS.seq_skip_right_iff {p : Prog} {s : State} {a : Stmt} {r : Outcome} {s' : State} :
    ExS p s (.seq a .skip) r s' ↔ ExS p s a r s' := by
  constructor
  · intro h
    obtain ⟨K, hK⟩ := h
    have hrun := hK (K + 3) (by omega)
    change Res.bind (execStmt p (K + 2) s a)
      (fun x => match x.1 with | .normal => execStmt p (K + 2) x.2 .skip | o => Res.ok (o, x.2)) = Res.ok (r, s') at hrun
    cases ha : execStmt p (K + 2) s a with
    | ub => simp [ha] at hrun
    | timeout => simp [ha] at hrun
    | ok res =>
        rcases res with ⟨oa, sa⟩
        have haE : ExS p s a oa sa :=
          ⟨K + 2, fun m hm => execStmt_mono p (K + 2) s a oa sa ha m hm⟩
        cases oa with
        | normal =>
            have hb : execStmt p (K + 2) sa .skip = Res.ok (r, s') := by simpa [ha] using hrun
            have heq : (Outcome.normal, sa) = (r, s') := by simpa [execStmt] using hb
            cases heq
            exact haE
        | brk =>
            have heq : (Outcome.brk, sa) = (r, s') := by simpa [ha] using hrun
            cases heq
            exact haE
        | cont =>
            have heq : (Outcome.cont, sa) = (r, s') := by simpa [ha] using hrun
            cases heq
            exact haE
        | ret v =>
            have heq : (Outcome.ret v, sa) = (r, s') := by simpa [ha] using hrun
            cases heq
            exact haE
  · intro h
    cases r with
    | normal =>
        obtain ⟨K, hK⟩ := h
        refine ⟨K + 2, fun n hn => ?_⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        change Res.bind (execStmt p (m + 1) s a)
          (fun x => match x.1 with | .normal => execStmt p (m + 1) x.2 .skip | o => Res.ok (o, x.2)) = Res.ok (Outcome.normal, s')
        rw [hK (m + 1) (by omega)]
        simp [execStmt]
    | brk => exact ExS.seq_brk h
    | cont =>
        obtain ⟨K, hK⟩ := h
        refine ⟨K + 2, fun n hn => ?_⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        change Res.bind (execStmt p (m + 1) s a)
          (fun x => match x.1 with | .normal => execStmt p (m + 1) x.2 .skip | o => Res.ok (o, x.2)) = Res.ok (Outcome.cont, s')
        rw [hK (m + 1) (by omega)]
        simp [execStmt]
    | ret v => exact ExS.seq_ret h

theorem EvE.cond_of_true {p : Prog} {s : State} {c a b : Expr} {v vc : Val}
    (hc : EvE p s c vc) (ht : truthy vc = Res.ok true) (h : EvE p s (.cond c a b) v) :
    EvE p s a v := by
  obtain ⟨K1, h1⟩ := hc
  obtain ⟨K2, h2⟩ := h
  refine ⟨max K1 K2 + 2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcm := h1 m (by omega)
  have hhm := h2 (m + 1) (by omega)
  change Res.bind (evalExpr p m s c)
    (fun vc => Res.bind (truthy vc) (fun bc => if bc then evalExpr p m s a else evalExpr p m s b)) = Res.ok v at hhm
  have ha_m : evalExpr p m s a = Res.ok v := by simpa [hcm, ht] using hhm
  exact evalExpr_mono p m s a v ha_m (m + 1) (by omega)

theorem EvE.cond_of_false {p : Prog} {s : State} {c a b : Expr} {v vc : Val}
    (hc : EvE p s c vc) (ht : truthy vc = Res.ok false) (h : EvE p s (.cond c a b) v) :
    EvE p s b v := by
  obtain ⟨K1, h1⟩ := hc
  obtain ⟨K2, h2⟩ := h
  refine ⟨max K1 K2 + 2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcm := h1 m (by omega)
  have hhm := h2 (m + 1) (by omega)
  change Res.bind (evalExpr p m s c)
    (fun vc => Res.bind (truthy vc) (fun bc => if bc then evalExpr p m s a else evalExpr p m s b)) = Res.ok v at hhm
  have hb_m : evalExpr p m s b = Res.ok v := by simpa [hcm, ht] using hhm
  exact evalExpr_mono p m s b v hb_m (m + 1) (by omega)

theorem ExS.ite_of_true {p : Prog} {s : State} {c : Expr} {a b : Stmt}
    {r : Outcome} {s' : State} (hc : EvE p s c (boolVal true))
    (h : ExS p s (.ite c a b) r s') : ExS p s a r s' := by
  obtain ⟨K1, h1⟩ := hc
  obtain ⟨K2, h2⟩ := h
  refine ⟨max K1 K2 + 2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcm := h1 m (by omega)
  have hhm := h2 (m + 1) (by omega)
  change Res.bind (evalExpr p m s c)
    (fun vc => Res.bind (truthy vc) (fun bc => if bc then execStmt p m s a else execStmt p m s b)) = Res.ok (r, s') at hhm
  have ha_m : execStmt p m s a = Res.ok (r, s') := by simpa [hcm, truthy_boolVal] using hhm
  exact execStmt_mono p m s a r s' ha_m (m + 1) (by omega)

theorem ExS.ite_of_false {p : Prog} {s : State} {c : Expr} {a b : Stmt}
    {r : Outcome} {s' : State} (hc : EvE p s c (boolVal false))
    (h : ExS p s (.ite c a b) r s') : ExS p s b r s' := by
  obtain ⟨K1, h1⟩ := hc
  obtain ⟨K2, h2⟩ := h
  refine ⟨max K1 K2 + 2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcm := h1 m (by omega)
  have hhm := h2 (m + 1) (by omega)
  change Res.bind (evalExpr p m s c)
    (fun vc => Res.bind (truthy vc) (fun bc => if bc then execStmt p m s a else execStmt p m s b)) = Res.ok (r, s') at hhm
  have hb_m : execStmt p m s b = Res.ok (r, s') := by simpa [hcm, truthy_boolVal] using hhm
  exact execStmt_mono p m s b r s' hb_m (m + 1) (by omega)

theorem ExS.ite_split_ev {p : Prog} {s : State} {c : Expr} {a b : Stmt}
    {r : Outcome} {s' : State} (h : ExS p s (.ite c a b) r s') :
    ∃ vc : Val, ∃ bc : Bool, EvE p s c vc ∧ truthy vc = Res.ok bc ∧
      ExS p s (if bc then a else b) r s' := by
  obtain ⟨K, hK⟩ := h
  have hrun := hK (K + 3) (by omega)
  change Res.bind (evalExpr p (K + 2) s c)
    (fun vc => Res.bind (truthy vc) (fun bc => if bc then execStmt p (K + 2) s a else execStmt p (K + 2) s b))
      = Res.ok (r, s') at hrun
  cases hc : evalExpr p (K + 2) s c with
  | ub => simp [hc] at hrun
  | timeout => simp [hc] at hrun
  | ok vc =>
      cases hvc : truthy vc with
      | ub => simp [hc, hvc] at hrun
      | timeout => simp [hc, hvc] at hrun
      | ok bc =>
          cases bc with
          | true =>
              have hbr : execStmt p (K + 2) s a = Res.ok (r, s') := by simpa [hc, hvc] using hrun
              refine ⟨vc, true, ⟨K + 2, fun m hm => evalExpr_mono p (K + 2) s c vc hc m hm⟩, hvc,
                ⟨K + 2, fun m hm => execStmt_mono p (K + 2) s a r s' hbr m hm⟩⟩
          | false =>
              have hbr : execStmt p (K + 2) s b = Res.ok (r, s') := by simpa [hc, hvc] using hrun
              refine ⟨vc, false, ⟨K + 2, fun m hm => evalExpr_mono p (K + 2) s c vc hc m hm⟩, hvc,
                ⟨K + 2, fun m hm => execStmt_mono p (K + 2) s b r s' hbr m hm⟩⟩

theorem ExS.set_evE {p : Prog} {s : State} {i : Nat} {e : Expr} {s' : State}
    {r : Outcome} (h : ExS p s (.set i e) r s') : r = .normal ∧ ∃ v : Val, EvE p s e v ∧
      s' = { s with locals := s.locals.upd i v } := by
  obtain ⟨K, hK⟩ := h
  have hrun := hK (K + 2) (by omega)
  change Res.bind (evalExpr p (K + 1) s e)
      (fun v => Res.ok (Outcome.normal, { s with locals := s.locals.upd i v })) = Res.ok (r, s') at hrun
  cases he : evalExpr p (K + 1) s e with
  | ub => simp [he] at hrun
  | timeout => simp [he] at hrun
  | ok v =>
      have hr : Outcome.normal = r := by simp [he] at hrun; exact hrun.1
      subst r
      have heq : { s with locals := s.locals.upd i v } = s' := by simpa [he] using hrun
      exact ⟨rfl, v, ⟨K + 1, fun m hm => evalExpr_mono p (K + 1) s e v he m hm⟩, heq.symm⟩

theorem EvE.var_eq {p : Prog} {s : State} {i : Nat} {v : Val} (h : EvE p s (.var i) v) :
    s.locals i = some v := by
  obtain ⟨K, hK⟩ := h
  have hh := hK (K + 2) (by omega)
  cases hli : s.locals i with
  | none => simp [evalExpr, hli] at hh
  | some w =>
      have hwv : w = v := by simpa [evalExpr, hli] using hh
      exact congrArg some hwv

/-- Component specialization preserves all outcomes, including DC error returns. -/
def StmtC (c : Nat) (a b : Stmt) : Prop :=
  ∀ (s s' : State) (r : Outcome), s.locals 21 = some (.int ⟨8, false⟩ c) → c < 256 →
    (ExS Gen.prog s a r s' ↔ ExS Gen.prog s b r s')

theorem StmtC.refl (c : Nat) (a : Stmt) : StmtC c a a := by
  intro s s' r h1 h2
  rfl

private theorem mapSeq {p : Prog} {s s' : State} {r : Outcome} {a a' b1 b2 : Stmt}
    (haMap : ∀ o t, ExS p s a o t → ExS p s a' o t)
    (hbMap : ∀ t, ExS p s a .normal t → ExS p t b1 r s' → ExS p t b2 r s')
    (h : ExS p s (.seq a b1) r s') : ExS p s (.seq a' b2) r s' := by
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
      have ha' := haMap _ _ haE
      rw [ha] at hrun
      simp only [Res.bind_ok] at hrun
      cases oa with
      | normal =>
          have hb1 : execStmt p K sa b1 = .ok (r, s') := by simpa using hrun
          have hb1E : ExS p sa b1 r s' :=
            ⟨K, fun m hm => execStmt_mono p K sa b1 r s' hb1 m hm⟩
          exact ExS.seq ha' (hbMap sa haE hb1E)
      | brk =>
          have heq : (.brk, sa) = (r, s') := by simpa using hrun
          cases heq
          exact ExS.seq_brk ha'
      | cont =>
          have heq : (.cont, sa) = (r, s') := by simpa using hrun
          cases heq
          obtain ⟨L, hL⟩ := ha'
          refine ⟨L + 1, fun n hn => ?_⟩
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp [execStmt, hL m (by omega)]
      | ret v =>
          have heq : (.ret v, sa) = (r, s') := by simpa using hrun
          cases heq
          exact ExS.seq_ret ha'

theorem StmtC.seq {c : Nat} {a b a' b' : Stmt}
    (ha : StmtC c a a') (hna : noSet21 a) (hna' : noSet21 a')
    (hb : StmtC c b b') : StmtC c (.seq a b) (.seq a' b') := by
  intro s s' r hl21 hc256
  constructor
  · refine mapSeq (fun o t => (ha s t o hl21 hc256).1) ?_
    intro t ht
    exact (hb t s' r (by rw [ExS.locals21_preserve hna ht]; exact hl21) hc256).1
  · refine mapSeq (fun o t => (ha s t o hl21 hc256).2) ?_
    intro t ht
    exact (hb t s' r (by rw [ExS.locals21_preserve hna' ht]; exact hl21) hc256).2

theorem StmtC.ite {c : Nat} {cond : Expr} {a b a' b' : Stmt}
    (ha : StmtC c a a') (hb : StmtC c b b') :
    StmtC c (.ite cond a b) (.ite cond a' b') := by
  intro s s' r hl21 hc256
  constructor
  · intro h
    rcases ExS.ite_split_ev h with ⟨vc, bc, hvc, htbc, hbr⟩
    exact ExS.ite hvc htbc (by
      cases bc with
      | true => exact (ha s s' r hl21 hc256).1 hbr
      | false => exact (hb s s' r hl21 hc256).1 hbr)
  · intro h
    rcases ExS.ite_split_ev h with ⟨vc, bc, hvc, htbc, hbr⟩
    exact ExS.ite hvc htbc (by
      cases bc with
      | true => exact (ha s s' r hl21 hc256).2 hbr
      | false => exact (hb s s' r hl21 hc256).2 hbr)

def eqCond (k : Nat) : Expr :=
  .bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21)) (.const (.int ⟨32, false⟩ k))

def predExpr (j : Nat) : Expr :=
  .cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
    (.cast ⟨32, true⟩ (.var j)) (.cast ⟨32, true⟩ (.var 30)))

def predGenStmtC : Stmt :=
  .ite (eqCond 0) (.set 22 (predExpr 22))
    (.ite (eqCond 1) (.set 23 (predExpr 23)) (.set 24 (predExpr 24)))

def pdcCondExpr : Expr :=
  .cond (eqCond 0) (.var 22) (.cond (eqCond 1) (.var 23) (.var 24))

theorem evEqCond {s : State} {c k : Nat}
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c)) (hc256 : c < 256) :
    EvE Gen.prog s (eqCond k) (boolVal (decide (c = k))) := by
  have hcast : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ c) = .ok (.int ⟨32, false⟩ c) := by
    simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : c < 4294967296)]
  exact EvE.bin (EvE.cast (EvE.var hl21) hcast) (EvE.const _) (bin_u32_eq c k)

theorem StmtC.pred0 : StmtC 0 predGenStmtC (.set 22 (predExpr 22)) := by
  intro s s' r hl21 hc256
  have hEq0 : EvE Gen.prog s (eqCond 0) (boolVal true) := by
    simpa using evEqCond (s := s) (c := 0) (k := 0) hl21 hc256
  constructor
  · intro h
    exact ExS.ite_of_true hEq0 h
  · intro h
    exact ExS.ite hEq0 (truthy_boolVal true) h

theorem StmtC.pred1 : StmtC 1 predGenStmtC (.set 23 (predExpr 23)) := by
  intro s s' r hl21 hc256
  have hEq0 : EvE Gen.prog s (eqCond 0) (boolVal false) := by
    simpa using evEqCond (s := s) (c := 1) (k := 0) hl21 hc256
  have hEq1 : EvE Gen.prog s (eqCond 1) (boolVal true) := by
    simpa using evEqCond (s := s) (c := 1) (k := 1) hl21 hc256
  constructor
  · intro h
    exact ExS.ite_of_true hEq1 (ExS.ite_of_false hEq0 h)
  · intro h
    exact ExS.ite hEq0 (truthy_boolVal false)
      (ExS.ite hEq1 (truthy_boolVal true) h)

theorem StmtC.pred2 : StmtC 2 predGenStmtC (.set 24 (predExpr 24)) := by
  intro s s' r hl21 hc256
  have hEq0 : EvE Gen.prog s (eqCond 0) (boolVal false) := by
    simpa using evEqCond (s := s) (c := 2) (k := 0) hl21 hc256
  have hEq1 : EvE Gen.prog s (eqCond 1) (boolVal false) := by
    simpa using evEqCond (s := s) (c := 2) (k := 1) hl21 hc256
  constructor
  · intro h
    exact ExS.ite_of_false hEq1 (ExS.ite_of_false hEq0 h)
  · intro h
    exact ExS.ite hEq0 (truthy_boolVal false)
      (ExS.ite hEq1 (truthy_boolVal false) h)

theorem StmtC.pdc0 : StmtC 0 (.set 25 pdcCondExpr) (.set 25 (.var 22)) := by
  intro s s' r hl21 hc256
  have hEq0 : EvE Gen.prog s (eqCond 0) (boolVal true) := by
    simpa using evEqCond (s := s) (c := 0) (k := 0) hl21 hc256
  constructor
  · intro h
    obtain ⟨rfl, v, hvE, hvS⟩ := ExS.set_evE h
    have hvCond : EvE Gen.prog s pdcCondExpr v := hvE
    have hvVar : EvE Gen.prog s (.var 22) v :=
      EvE.cond_of_true hEq0 (truthy_boolVal true) hvCond
    have hl22 : s.locals 22 = some v := EvE.var_eq hvVar
    simpa [hvS] using (ExS.set (EvE.var hl22))
  · intro h
    obtain ⟨rfl, v, hvE, hvS⟩ := ExS.set_evE h
    have hl22 : s.locals 22 = some v := EvE.var_eq hvE
    have hvCond : EvE Gen.prog s pdcCondExpr v :=
      EvE.cond hEq0 (truthy_boolVal true) (by simpa using EvE.var hl22)
    simpa [hvS] using (ExS.set hvCond)

theorem StmtC.pdc1 : StmtC 1 (.set 25 pdcCondExpr) (.set 25 (.var 23)) := by
  intro s s' r hl21 hc256
  have hEq0 : EvE Gen.prog s (eqCond 0) (boolVal false) := by
    simpa using evEqCond (s := s) (c := 1) (k := 0) hl21 hc256
  have hEq1 : EvE Gen.prog s (eqCond 1) (boolVal true) := by
    simpa using evEqCond (s := s) (c := 1) (k := 1) hl21 hc256
  constructor
  · intro h
    obtain ⟨rfl, v, hvE, hvS⟩ := ExS.set_evE h
    have hvVar : EvE Gen.prog s (.var 23) v :=
      EvE.cond_of_true hEq1 (truthy_boolVal true) (EvE.cond_of_false hEq0 (truthy_boolVal false) hvE)
    have hl23 : s.locals 23 = some v := EvE.var_eq hvVar
    simpa [hvS] using (ExS.set (EvE.var hl23))
  · intro h
    obtain ⟨rfl, v, hvE, hvS⟩ := ExS.set_evE h
    have hl23 : s.locals 23 = some v := EvE.var_eq hvE
    have hvCond : EvE Gen.prog s pdcCondExpr v :=
      EvE.cond hEq0 (truthy_boolVal false)
        (EvE.cond hEq1 (truthy_boolVal true) (by simpa using EvE.var hl23))
    simpa [hvS] using (ExS.set hvCond)

theorem StmtC.pdc2 : StmtC 2 (.set 25 pdcCondExpr) (.set 25 (.var 24)) := by
  intro s s' r hl21 hc256
  have hEq0 : EvE Gen.prog s (eqCond 0) (boolVal false) := by
    simpa using evEqCond (s := s) (c := 2) (k := 0) hl21 hc256
  have hEq1 : EvE Gen.prog s (eqCond 1) (boolVal false) := by
    simpa using evEqCond (s := s) (c := 2) (k := 1) hl21 hc256
  constructor
  · intro h
    obtain ⟨rfl, v, hvE, hvS⟩ := ExS.set_evE h
    have hvVar : EvE Gen.prog s (.var 24) v :=
      EvE.cond_of_false hEq1 (truthy_boolVal false) (EvE.cond_of_false hEq0 (truthy_boolVal false) hvE)
    have hl24 : s.locals 24 = some v := EvE.var_eq hvVar
    simpa [hvS] using (ExS.set (EvE.var hl24))
  · intro h
    obtain ⟨rfl, v, hvE, hvS⟩ := ExS.set_evE h
    have hl24 : s.locals 24 = some v := EvE.var_eq hvE
    have hvCond : EvE Gen.prog s pdcCondExpr v :=
      EvE.cond hEq0 (truthy_boolVal false)
        (EvE.cond hEq1 (truthy_boolVal false) (by simpa using EvE.var hl24))
    simpa [hvS] using (ExS.set hvCond)

theorem predGenStmt_eq : predGenStmt = predGenStmtC := by rfl

theorem noSet_dcGenInner : noSet21 dcGenInner := by
  simp [noSet21, dcGenInner, predGenStmt, predGenStmtC, predExpr]

theorem noSet_dcInner0 : noSet21 dcInnerStmtC0 := by
  simp [noSet21, dcInnerStmtC0, predExpr]

theorem noSet_dcInner1 : noSet21 dcInnerStmtC1 := by
  simp [noSet21, dcInnerStmtC1, predExpr]

theorem noSet_dcInner2 : noSet21 dcInnerStmtC2 := by
  simp [noSet21, dcInnerStmtC2, predExpr]

theorem dcInnerCongr0 : StmtC 0 dcGenInner dcInnerStmtC0 := by
  dsimp [dcGenInner, dcInnerStmtC0, predGenStmtC, predExpr]
  exact StmtC.seq (StmtC.refl 0 _) (by simp [noSet21]) (by simp [noSet21])
    (StmtC.seq (StmtC.refl 0 _) (by simp [noSet21]) (by simp [noSet21])
      (StmtC.seq (StmtC.refl 0 _) (by simp [noSet21]) (by simp [noSet21])
        (StmtC.seq (StmtC.refl 0 _) (by simp [noSet21]) (by simp [noSet21])
          StmtC.pred0)))

theorem dcStageCongr0 : StmtC 0 dcGenStmt niJpegDecodeDcStmtC0 := by
  dsimp [dcGenStmt, dcGenStmtList, niJpegDecodeDcStmtC0, dcStmtListC0, dcGenStoreStmt,
    pdcCondExpr, predGenStmtC, predExpr, predGenStmt, niJpegDecodePrologueAux]
  exact StmtC.seq (StmtC.refl 0 _) (by simp [noSet21]) (by simp [noSet21])
    (StmtC.seq (StmtC.refl 0 _) (by simp [noSet21]) (by simp [noSet21])
      (StmtC.seq (StmtC.refl 0 _) (by simp [noSet21]) (by simp [noSet21])
        (StmtC.seq (StmtC.refl 0 _) (by simp [noSet21]) (by simp [noSet21])
          (StmtC.seq (StmtC.ite dcInnerCongr0 (StmtC.refl 0 _))
            (by simp [noSet21, dcGenInner, predGenStmt, predGenStmtC, predExpr])
            (by simp [noSet21, dcInnerStmtC0, predExpr])
            (StmtC.seq StmtC.pdc0
              (by simp [noSet21]) (by simp [noSet21])
              (StmtC.refl 0 _))))))

theorem dcInnerCongr1 : StmtC 1 dcGenInner dcInnerStmtC1 := by
  dsimp [dcGenInner, dcInnerStmtC1, predGenStmtC, predExpr]
  exact StmtC.seq (StmtC.refl 1 _) (by simp [noSet21]) (by simp [noSet21])
    (StmtC.seq (StmtC.refl 1 _) (by simp [noSet21]) (by simp [noSet21])
      (StmtC.seq (StmtC.refl 1 _) (by simp [noSet21]) (by simp [noSet21])
        (StmtC.seq (StmtC.refl 1 _) (by simp [noSet21]) (by simp [noSet21])
          StmtC.pred1)))

theorem dcStageCongr1 : StmtC 1 dcGenStmt niJpegDecodeDcStmtC1 := by
  dsimp [dcGenStmt, dcGenStmtList, niJpegDecodeDcStmtC1, dcStmtListC1, dcGenStoreStmt,
    pdcCondExpr, predGenStmtC, predExpr, predGenStmt, niJpegDecodePrologueAux]
  exact StmtC.seq (StmtC.refl 1 _) (by simp [noSet21]) (by simp [noSet21])
    (StmtC.seq (StmtC.refl 1 _) (by simp [noSet21]) (by simp [noSet21])
      (StmtC.seq (StmtC.refl 1 _) (by simp [noSet21]) (by simp [noSet21])
        (StmtC.seq (StmtC.refl 1 _) (by simp [noSet21]) (by simp [noSet21])
          (StmtC.seq (StmtC.ite dcInnerCongr1 (StmtC.refl 1 _))
            (by simp [noSet21, dcGenInner, predGenStmt, predGenStmtC, predExpr])
            (by simp [noSet21, dcInnerStmtC1, predExpr])
            (StmtC.seq StmtC.pdc1
              (by simp [noSet21]) (by simp [noSet21])
              (StmtC.refl 1 _))))))

theorem dcInnerCongr2 : StmtC 2 dcGenInner dcInnerStmtC2 := by
  dsimp [dcGenInner, dcInnerStmtC2, predGenStmtC, predExpr]
  exact StmtC.seq (StmtC.refl 2 _) (by simp [noSet21]) (by simp [noSet21])
    (StmtC.seq (StmtC.refl 2 _) (by simp [noSet21]) (by simp [noSet21])
      (StmtC.seq (StmtC.refl 2 _) (by simp [noSet21]) (by simp [noSet21])
        (StmtC.seq (StmtC.refl 2 _) (by simp [noSet21]) (by simp [noSet21])
          StmtC.pred2)))

theorem dcStageCongr2 : StmtC 2 dcGenStmt niJpegDecodeDcStmtC2 := by
  dsimp [dcGenStmt, dcGenStmtList, niJpegDecodeDcStmtC2, dcStmtListC2, dcGenStoreStmt,
    pdcCondExpr, predGenStmtC, predExpr, predGenStmt, niJpegDecodePrologueAux]
  exact StmtC.seq (StmtC.refl 2 _) (by simp [noSet21]) (by simp [noSet21])
    (StmtC.seq (StmtC.refl 2 _) (by simp [noSet21]) (by simp [noSet21])
      (StmtC.seq (StmtC.refl 2 _) (by simp [noSet21]) (by simp [noSet21])
        (StmtC.seq (StmtC.refl 2 _) (by simp [noSet21]) (by simp [noSet21])
          (StmtC.seq (StmtC.ite dcInnerCongr2 (StmtC.refl 2 _))
            (by simp [noSet21, dcGenInner, predGenStmt, predGenStmtC, predExpr])
            (by simp [noSet21, dcInnerStmtC2, predExpr])
            (StmtC.seq StmtC.pdc2
              (by simp [noSet21]) (by simp [noSet21])
              (StmtC.refl 2 _))))))

theorem noSet_pre37 : noSet21 (.set 37 jpegBlockBaseExpr) := by simp [noSet21]
theorem noSet_zeroStage :
    noSet21 (.seq (.set 26 (.const (.int ⟨32, false⟩ 0))) Gen.ni_jpeg_decode_into_loop0) := by
  simp [noSet21, Gen.ni_jpeg_decode_into_loop0]

private theorem appendStages (x : Stmt) (xs : List Stmt) (y : Stmt) (ys : List Stmt)
    {s t : State} {r : Outcome}
    (h : ExS Gen.prog s (.seq (niJpegDecodePrologueAux (x :: xs))
      (niJpegDecodePrologueAux (y :: ys))) r t) :
    ExS Gen.prog s (niJpegDecodePrologueAux ((x :: xs) ++ (y :: ys))) r t := by
  induction xs generalizing x s t r with
  | nil => exact h
  | cons z zs ih =>
    exact ExS.seq_congr_right (fun _ _ _ => ih z) (ExS.seq_assoc h)

theorem loop2Then_of_block_with (c : Nat) (hc256 : c < 256) (dcStmt : Stmt)
    (hdc : StmtC c dcGenStmt dcStmt) (s s' : State)
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    {r : Outcome} (hBlock : ExS Gen.prog s (jpegBlockBodyWith dcStmt) r s') :
    ExS Gen.prog s loop2ThenExplicit r s' := by
  refine mapSeq (fun _ _ h => h) ?_ hBlock
  intro sA hA
  have hlA := (ExS.locals21_preserve noSet_pre37 hA).trans hl21
  refine mapSeq (fun _ _ h => h) ?_
  intro sB hB
  have hlB := (ExS.locals21_preserve noSet_zeroStage hB).trans hlA
  intro h
  have gen := mapSeq (a := dcStmt) (a' := dcGenStmt)
    (b2 := .seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
      (.seq Gen.ni_jpeg_decode_into_loop1 jpegIdctCallStmt))
    (fun o t => (hdc sB t o hlB hc256).2)
    (fun _ _ htail => ExS.seq_assoc htail) h
  exact appendStages dcGenStmtList.head! dcGenStmtList.tail
    (.set 26 (.const (.int ⟨32, false⟩ 1))) [Gen.ni_jpeg_decode_into_loop1, jpegIdctCallStmt] gen

def dcStmtOfNat : Nat → Stmt
  | 0 => niJpegDecodeDcStmtC0
  | 1 => niJpegDecodeDcStmtC1
  | 2 => niJpegDecodeDcStmtC2
  | _ => niJpegDecodeDcStmtC0

theorem dcCongrOfNat (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    StmtC c dcGenStmt (dcStmtOfNat c) := by
  rcases hc with h | h | h
  · subst c
    simpa [dcStmtOfNat] using dcStageCongr0
  · subst c
    simpa [dcStmtOfNat] using dcStageCongr1
  · subst c
    simpa [dcStmtOfNat] using dcStageCongr2

theorem cast_u8_i32 (n : Nat) (hn : n < 256) :
    evalCast ⟨32, true⟩ (.int ⟨8, false⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  rw [evalCast]
  simp [IntTy.modulus, Nat.mod_eq_of_lt (lt_trans hn (by norm_num : 256 < 4294967296))]

theorem loop2_cond_of_invariant (s' : State) (bi bound : Nat)
    (hbi : bi < 256) (hbound : bound < 256)
    (hl27 : s'.locals 27 = some (.int ⟨8, false⟩ bi))
    (hl36 : s'.locals 36 = some (.int ⟨8, false⟩ bound)) :
    EvE Gen.prog s' (loopCondOf loop2Body) (boolVal (decide (bi < bound))) := by
  dsimp [loopCondOf, loop2Body]
  refine EvE.bin
    (EvE.cast (EvE.var hl27) (cast_u8_i32 bi hbi))
    (EvE.cast (EvE.var hl36) (cast_u8_i32 bound hbound)) ?_
  rw [bin_i32_lt, toInt_i32_small (lt_trans hbi (by norm_num : 256 < 2147483648)),
    toInt_i32_small (lt_trans hbound (by norm_num : 256 < 2147483648))]
  have hlt : ((bi : Int) < (bound : Int)) ↔ bi < bound := by omega
  simp [hlt]

theorem loop2_inc_exs (s : State) (bi : Nat) (hbi : bi < 256) (hbi1 : bi + 1 < 256)
    (hl27 : s.locals 27 = some (.int ⟨8, false⟩ bi)) :
    ExS Gen.prog s loop2Step .normal
      { s with locals := s.locals.upd 27 (.int ⟨8, false⟩ (bi + 1)) } := by
  have hbi31 : bi < 2147483648 := lt_trans hbi (by norm_num)
  have hbi131 : bi + 1 < 2147483648 := by omega
  have hbi1 : bi + 1 < 256 := by omega
  have hAdd : evalBin .add (some ⟨32, true⟩) (.int ⟨32, true⟩ bi) (.int ⟨32, true⟩ 1) =
      .ok (.int ⟨32, true⟩ (bi + 1)) := by
    rw [bin_i32_add, toInt_i32_small hbi31,
      toInt_i32_small (by norm_num : (1 : Nat) < 2147483648)]
    have hz : (bi : Int) + 1 = ((bi + 1 : Nat) : Int) := by norm_num
    change arith ⟨32, true⟩ ((bi : Int) + 1) = Res.ok (.int ⟨32, true⟩ (bi + 1))
    rw [hz]
    unfold arith
    have hin : IntTy.inRange ⟨32, true⟩ ((bi + 1 : Nat) : Int) = true := by
      simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.signed, IntTy.width]
      omega
    simp only [Bool.decide_true, IntTy.signed, hin, ↓reduceIte, Bool.true_eq]
    exact congrArg (fun n => Res.ok (Val.int ⟨32, true⟩ n)) (wrap_i32_ofNat hbi131)
  have hCast : evalCast ⟨8, false⟩ (.int ⟨32, true⟩ (bi + 1)) =
      .ok (.int ⟨8, false⟩ (bi + 1)) := by
    rw [evalCast]
    simp only [toInt_i32_small hbi131]
    change Res.ok (Val.int ⟨8, false⟩ (((bi + 1 : Nat) : Int) % 256).toNat) =
      Res.ok (Val.int ⟨8, false⟩ (bi + 1))
    congr
    have hm : ((bi + 1 : Nat) : Int) % (256 : Int) = ((bi + 1 : Nat) : Int) := by omega
    rw [hm]
    norm_num
  apply ExS.set
  exact EvE.cast (EvE.bin
    (EvE.cast (EvE.var hl27) (cast_u8_i32 bi hbi)) (EvE.const _) hAdd) hCast

theorem loop2_exact
    (Inv : Nat → State → Prop)
    (hLoc27 : ∀ (kk : Nat) (s' : State), Inv kk s' →
      s'.locals 27 = some (.int ⟨8, false⟩ kk))
    (hLoc21 : ∀ (kk : Nat) (s' : State), Inv kk s' →
      ∃ c : Nat, (c = 0 ∨ c = 1 ∨ c = 2) ∧ c < 256 ∧
        s'.locals 21 = some (.int ⟨8, false⟩ c))
    (s : State) (bi bound : Nat)
    (hinv : Inv bi s) (hle : bi ≤ bound) (hbound : bound < 256)
    (hLoc36State : ∀ (s' : State) (kk : Nat), kk ≤ bound →
      s'.locals 27 = some (.int ⟨8, false⟩ kk) →
      s'.locals 36 = some (.int ⟨8, false⟩ bound))
    (hstep : ∀ (s' : State) (kk : Nat), kk < bound → Inv kk s' →
      ∃ c : Nat, ∃ sDc sAfter : State,
        (c = 0 ∨ c = 1 ∨ c = 2) ∧ c < 256 ∧
        s'.locals 21 = some (.int ⟨8, false⟩ c) ∧
        ExS Gen.prog s' (jpegBlockBodyWith (dcStmtOfNat c)) .normal sDc ∧
        ExS Gen.prog sDc loop2Step .normal sAfter ∧ Inv (kk + 1) sAfter) :
    ∃ sFinal : State, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop2 .normal sFinal ∧
      Inv bound sFinal := by
  have hcond : ∀ (s' : State) (kk : Nat), kk ≤ bound → Inv kk s' →
      s'.locals 27 = some (.int ⟨8, false⟩ kk) →
      EvE Gen.prog s' (loopCondOf loop2Body) (boolVal (decide (kk < bound))) := by
    intro s' kk hkkle _hInv hlkk
    exact loop2_cond_of_invariant s' kk bound
      (lt_of_le_of_lt hkkle hbound) hbound hlkk (hLoc36State s' kk hkkle hlkk)
  refine exs_loop_u8_exact Gen.ni_jpeg_decode_into_loop2 loop2Body loop2Step
    loop2_body_eq loop2Body_shape Inv 27 hLoc27 s bi bound hinv hle hcond ?_
  intro s' kk hklt hInvkk
  obtain ⟨c, sDc, sAfter, hcCcases, hc256, hl21, hBlock, hInc0, hInvNext⟩ := hstep s' kk hklt hInvkk
  have hThen : ExS Gen.prog s' loop2Then .normal sDc :=
    loop2Then_of_block_with c hc256 (dcStmtOfNat c) (dcCongrOfNat c hcCcases)
      s' sDc hl21 hBlock
  have hcE : EvE Gen.prog s' (loopCondOf loop2Body) (boolVal true) := by
    have := hcond s' kk (by omega) hInvkk (hLoc27 kk s' hInvkk)
    simpa [decide_eq_true hklt] using this
  have hBody : ExS Gen.prog s' loop2Body .normal sDc := by
    rw [loop2Body_shape]
    exact ExS.ite hcE (truthy_boolVal true) hThen
  exact ⟨sDc, sAfter, hBody, hInc0, hInvNext⟩
theorem loop2_then_C0_exact
    (s : State) (infoPtr blockPtr declkPtr tmpPtr brPtr : Nat)
    (c bi base : Nat) (blk blkAc declkBlk tmpblk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.ptr blockPtr 0))
    (hl6 : s.locals 6 = some (.ptr declkPtr 0))
    (hl7 : s.locals 7 = some (.ptr tmpPtr 0))
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    (hl27 : s.locals 27 = some (.int ⟨8, false⟩ bi))
    (hc256 : c < 256) (hbi256 : bi < 256)
    (hbase : base = (c * 4 + bi) * 64)
    (hc4lt : c * 4 < 18446744073709551616)
    (hbaselt : c * 4 + bi < 18446744073709551616)
    (hbase64 : base + 64 < 18446744073709551616)
    (hro : s.ro = false)
    (hmB : s.mem blockPtr = some blk)
    (hlenB : (base + 64) * 2 ≤ blk.length)
    (hmD : s.mem declkPtr = some declkBlk)
    (hmT : s.mem tmpPtr = some tmpblk)
    (htmplen : tmpblk.length = 512)
    (hBneD : blockPtr ≠ declkPtr) (hBneT : blockPtr ≠ tmpPtr)
    (hDneT : declkPtr ≠ tmpPtr)
    (d : Dc0Data (mcuPostZero s base blockPtr blk) brPtr infoPtr blockPtr base)
    (hAcInvOf : ∀ sDc : State,
      ExS Gen.prog (mcuPostZero s base blockPtr blk) niJpegDecodeDcStmt .normal sDc →
      AcLoopInv blockPtr infoPtr brPtr base 1
        { sDc with locals := sDc.locals.upd 26 (.int ⟨32, false⟩ 1) })
    (hAcData : ∀ (s' : State) (kk : Nat), kk < 64 →
      AcLoopInv blockPtr infoPtr brPtr base kk s' →
      ∃ a : AcStepData s' kk,
        a.brPtr = brPtr ∧ a.blockPtr = blockPtr ∧ a.infoPtr = infoPtr ∧ a.base = base)
    (hAcFinal : ∀ (s' : State), AcLoopInvP blockPtr infoPtr brPtr base 64 s' →
      s'.mem declkPtr = some declkBlk ∧ s'.mem tmpPtr = some tmpblk ∧
      s'.locals 6 = some (.ptr declkPtr 0) ∧ s'.locals 7 = some (.ptr tmpPtr 0) ∧
      s'.mem blockPtr = some blkAc ∧ (base + 64) * 2 ≤ blkAc.length)
    (hDlenAc : base + 64 ≤ declkBlk.length)
    (hIdctData : ∀ (s' : State), AcLoopInvP blockPtr infoPtr brPtr base 64 s' →
      ∃ sIdct : State,
        ExS Gen.prog
          ⟨frameLocals [0, 1, 2]
            [.ptr blockPtr (base * 2), .ptr declkPtr base, .ptr tmpPtr 0], s'.mem, s'.ro⟩
          Gen.ni_jpeg_idct_block.body .normal sIdct)
    (hcEq : c = 0) :
    ∃ sDc sAc sIdct : State,
      ExS Gen.prog s loop2Then .normal (mcuBlockFinal sAc sIdct) := by
  obtain ⟨sDc, sAc, sIdct, hBlock, _⟩ :=
    mcu_comp_body_C0_exact s infoPtr blockPtr declkPtr tmpPtr brPtr c bi base blk blkAc declkBlk tmpblk hl2 hl5 hl6 hl7 hl8 hl21 hl27 hc256 hbi256 hbase hc4lt hbaselt hbase64 hro hmB hlenB hmD hmT htmplen hBneD hBneT hDneT d hAcInvOf hAcData hAcFinal hDlenAc hIdctData
  subst c
  refine ⟨sDc, sAc, sIdct, ?_⟩
  exact loop2Then_of_block_with 0 (by omega) (dcStmtOfNat 0) dcStageCongr0 s _ hl21
    (by simpa [dcStmtOfNat, jpegBlockBody, jpegBlockBodyWith, niJpegDecodeDcStmt,
      niJpegDecodeDcStmtC0, dcStmtList, dcStmtListC0, dcInnerStmt, dcInnerStmtC0] using hBlock)


theorem loop2_then_C1_exact
    (s : State) (infoPtr blockPtr declkPtr tmpPtr brPtr : Nat)
    (c bi base : Nat) (blk blkAc declkBlk tmpblk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.ptr blockPtr 0))
    (hl6 : s.locals 6 = some (.ptr declkPtr 0))
    (hl7 : s.locals 7 = some (.ptr tmpPtr 0))
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    (hl27 : s.locals 27 = some (.int ⟨8, false⟩ bi))
    (hc256 : c < 256) (hbi256 : bi < 256)
    (hbase : base = (c * 4 + bi) * 64)
    (hc4lt : c * 4 < 18446744073709551616)
    (hbaselt : c * 4 + bi < 18446744073709551616)
    (hbase64 : base + 64 < 18446744073709551616)
    (hro : s.ro = false)
    (hmB : s.mem blockPtr = some blk)
    (hlenB : (base + 64) * 2 ≤ blk.length)
    (hmD : s.mem declkPtr = some declkBlk)
    (hmT : s.mem tmpPtr = some tmpblk)
    (htmplen : tmpblk.length = 512)
    (hBneD : blockPtr ≠ declkPtr) (hBneT : blockPtr ≠ tmpPtr)
    (hDneT : declkPtr ≠ tmpPtr)
    (d : DcXData (mcuPostZero s base blockPtr blk) brPtr infoPtr blockPtr base 23 c)
    (hAcInvOf : ∀ sDc : State,
      ExS Gen.prog (mcuPostZero s base blockPtr blk) niJpegDecodeDcStmtC1 .normal sDc →
      AcLoopInv blockPtr infoPtr brPtr base 1
        { sDc with locals := sDc.locals.upd 26 (.int ⟨32, false⟩ 1) })
    (hAcData : ∀ (s' : State) (kk : Nat), kk < 64 →
      AcLoopInv blockPtr infoPtr brPtr base kk s' →
      ∃ a : AcStepData s' kk,
        a.brPtr = brPtr ∧ a.blockPtr = blockPtr ∧ a.infoPtr = infoPtr ∧ a.base = base)
    (hAcFinal : ∀ (s' : State), AcLoopInvP blockPtr infoPtr brPtr base 64 s' →
      s'.mem declkPtr = some declkBlk ∧ s'.mem tmpPtr = some tmpblk ∧
      s'.locals 6 = some (.ptr declkPtr 0) ∧ s'.locals 7 = some (.ptr tmpPtr 0) ∧
      s'.mem blockPtr = some blkAc ∧ (base + 64) * 2 ≤ blkAc.length)
    (hDlenAc : base + 64 ≤ declkBlk.length)
    (hIdctData : ∀ (s' : State), AcLoopInvP blockPtr infoPtr brPtr base 64 s' →
      ∃ sIdct : State,
        ExS Gen.prog
          ⟨frameLocals [0, 1, 2]
            [.ptr blockPtr (base * 2), .ptr declkPtr base, .ptr tmpPtr 0], s'.mem, s'.ro⟩
          Gen.ni_jpeg_idct_block.body .normal sIdct)
    (hcEq : c = 1) :
    ∃ sDc sAc sIdct : State,
      ExS Gen.prog s loop2Then .normal (mcuBlockFinal sAc sIdct) := by
  obtain ⟨sDc, sAc, sIdct, hBlock, _⟩ :=
    mcu_comp_body_C1_exact s infoPtr blockPtr declkPtr tmpPtr brPtr c bi base blk blkAc declkBlk tmpblk hl2 hl5 hl6 hl7 hl8 hl21 hl27 hc256 hbi256 hbase hc4lt hbaselt hbase64 hro hmB hlenB hmD hmT htmplen hBneD hBneT hDneT d hAcInvOf hAcData hAcFinal hDlenAc hIdctData
  subst c
  refine ⟨sDc, sAc, sIdct, ?_⟩
  exact loop2Then_of_block_with 1 (by omega) (dcStmtOfNat 1) dcStageCongr1 s _ hl21
    (by simpa [dcStmtOfNat, jpegBlockBody, jpegBlockBodyWith, niJpegDecodeDcStmt,
      niJpegDecodeDcStmtC0, dcStmtList, dcStmtListC0, dcInnerStmt, dcInnerStmtC0] using hBlock)


theorem loop2_then_C2_exact
    (s : State) (infoPtr blockPtr declkPtr tmpPtr brPtr : Nat)
    (c bi base : Nat) (blk blkAc declkBlk tmpblk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.ptr blockPtr 0))
    (hl6 : s.locals 6 = some (.ptr declkPtr 0))
    (hl7 : s.locals 7 = some (.ptr tmpPtr 0))
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    (hl27 : s.locals 27 = some (.int ⟨8, false⟩ bi))
    (hc256 : c < 256) (hbi256 : bi < 256)
    (hbase : base = (c * 4 + bi) * 64)
    (hc4lt : c * 4 < 18446744073709551616)
    (hbaselt : c * 4 + bi < 18446744073709551616)
    (hbase64 : base + 64 < 18446744073709551616)
    (hro : s.ro = false)
    (hmB : s.mem blockPtr = some blk)
    (hlenB : (base + 64) * 2 ≤ blk.length)
    (hmD : s.mem declkPtr = some declkBlk)
    (hmT : s.mem tmpPtr = some tmpblk)
    (htmplen : tmpblk.length = 512)
    (hBneD : blockPtr ≠ declkPtr) (hBneT : blockPtr ≠ tmpPtr)
    (hDneT : declkPtr ≠ tmpPtr)
    (d : DcXData (mcuPostZero s base blockPtr blk) brPtr infoPtr blockPtr base 24 c)
    (hAcInvOf : ∀ sDc : State,
      ExS Gen.prog (mcuPostZero s base blockPtr blk) niJpegDecodeDcStmtC2 .normal sDc →
      AcLoopInv blockPtr infoPtr brPtr base 1
        { sDc with locals := sDc.locals.upd 26 (.int ⟨32, false⟩ 1) })
    (hAcData : ∀ (s' : State) (kk : Nat), kk < 64 →
      AcLoopInv blockPtr infoPtr brPtr base kk s' →
      ∃ a : AcStepData s' kk,
        a.brPtr = brPtr ∧ a.blockPtr = blockPtr ∧ a.infoPtr = infoPtr ∧ a.base = base)
    (hAcFinal : ∀ (s' : State), AcLoopInvP blockPtr infoPtr brPtr base 64 s' →
      s'.mem declkPtr = some declkBlk ∧ s'.mem tmpPtr = some tmpblk ∧
      s'.locals 6 = some (.ptr declkPtr 0) ∧ s'.locals 7 = some (.ptr tmpPtr 0) ∧
      s'.mem blockPtr = some blkAc ∧ (base + 64) * 2 ≤ blkAc.length)
    (hDlenAc : base + 64 ≤ declkBlk.length)
    (hIdctData : ∀ (s' : State), AcLoopInvP blockPtr infoPtr brPtr base 64 s' →
      ∃ sIdct : State,
        ExS Gen.prog
          ⟨frameLocals [0, 1, 2]
            [.ptr blockPtr (base * 2), .ptr declkPtr base, .ptr tmpPtr 0], s'.mem, s'.ro⟩
          Gen.ni_jpeg_idct_block.body .normal sIdct)
    (hcEq : c = 2) :
    ∃ sDc sAc sIdct : State,
      ExS Gen.prog s loop2Then .normal (mcuBlockFinal sAc sIdct) := by
  obtain ⟨sDc, sAc, sIdct, hBlock, _⟩ :=
    mcu_comp_body_C2_exact s infoPtr blockPtr declkPtr tmpPtr brPtr c bi base blk blkAc declkBlk tmpblk hl2 hl5 hl6 hl7 hl8 hl21 hl27 hc256 hbi256 hbase hc4lt hbaselt hbase64 hro hmB hlenB hmD hmT htmplen hBneD hBneT hDneT d hAcInvOf hAcData hAcFinal hDlenAc hIdctData
  subst c
  refine ⟨sDc, sAc, sIdct, ?_⟩
  exact loop2Then_of_block_with 2 (by omega) (dcStmtOfNat 2) dcStageCongr2 s _ hl21
    (by simpa [dcStmtOfNat, jpegBlockBody, jpegBlockBodyWith, niJpegDecodeDcStmt,
      niJpegDecodeDcStmtC0, dcStmtList, dcStmtListC0, dcInnerStmt, dcInnerStmtC0] using hBlock)

end NANO.C.Proofs

#print axioms NANO.C.Proofs.loop2Then_of_block_with
#print axioms NANO.C.Proofs.loop2_exact
#print axioms NANO.C.Proofs.loop2_then_C0_exact
#print axioms NANO.C.Proofs.loop2_then_C1_exact
#print axioms NANO.C.Proofs.loop2_then_C2_exact
