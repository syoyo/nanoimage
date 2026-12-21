/-
  Generic memory-frame preservation for statements that only write through a
  single caller pointer local (plus concrete frame facts for the output-only
  loop 6 of `ni_jpeg_decode_into`).
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Proofs.NiJpegBlockRefine

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Syntactic base-local of a computed address expression. -/
def exprPtrBase : Expr → Option Nat
  | .var i => some i
  | .index b _ _ => exprPtrBase b
  | .field b _ => exprPtrBase b
  | _ => none

theorem ptrAdd_ok_ptr (m : Mem) (b o : Nat) (delta : Int) (v : Val)
    (h : ptrAdd m (.ptr b o) delta = .ok v) :
    ∃ off, v = .ptr b off := by
  simp only [ptrAdd] at h
  cases hm : m b with
  | none => simp [hm] at h
  | some blk =>
      simp only [hm] at h
      split_ifs at h
      simp only [Res.ok.injEq] at h
      exact ⟨_, h.symm⟩

theorem ptrAddN_ok_ptr (m : Mem) (b o k : Nat) (v : Val)
    (h : ptrAddN m (.ptr b o) k = .ok v) :
    ∃ off, v = .ptr b off := by
  simp only [ptrAddN] at h
  cases hm : m b with
  | none => simp [hm] at h
  | some blk =>
      simp only [hm] at h
      split_ifs at h
      simp only [Res.ok.injEq] at h
      exact ⟨_, h.symm⟩

private theorem res_bind_ok_m {α β : Type} (x : Res α) (f : α → Res β) {r : β}
    (h : x.bind f = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x <;> simp_all

theorem evalExpr_ptr_base (p : Prog) :
    ∀ fuel s e k b o,
      exprPtrBase e = some k →
      s.locals k = some (.ptr b o) →
      ∀ v, evalExpr p fuel s e = .ok v → ∃ off, v = .ptr b off := by
  intro fuel
  induction fuel with
  | zero =>
      intro s e k b o he hl v h
      simp [evalExpr] at h
  | succ n ih =>
      intro s e k b o he hl v h
      cases e with
      | const v0 => simp [exprPtrBase] at he
      | var i =>
          simp only [exprPtrBase, Option.some.injEq] at he
          subst i
          simp [evalExpr, hl] at h
          exact ⟨o, h.symm⟩
      | load ty a => simp [exprPtrBase] at he
      | index base idx elem =>
          simp only [exprPtrBase] at he
          simp only [evalExpr] at h
          cases hb : evalExpr p n s base with
          | ub => rw [hb] at h; simp at h
          | timeout => rw [hb] at h; simp at h
          | ok vb =>
              rw [hb] at h
              simp only [Bind.bind, Res.bind_ok] at h
              obtain ⟨off, rfl⟩ := ih s base k b o he hl vb hb
              cases hi : evalExpr p n s idx with
              | ub => rw [hi] at h; simp at h
              | timeout => rw [hi] at h; simp at h
              | ok vi =>
                  rw [hi] at h
                  simp only [Bind.bind, Res.bind_ok] at h
                  cases vi with
                  | int t vn =>
                      by_cases hs : t.signed <;>
                        simp only [hs, Bool.false_eq_true, ite_false, ite_true] at h
                      · cases hp : ptrAdd s.mem (.ptr b off) (t.toInt vn * elem) with
                        | ub => rw [hp] at h; simp at h
                        | timeout => rw [hp] at h; simp at h
                        | ok vp =>
                            rw [hp] at h
                            simp only [Res.ok.injEq] at h
                            subst v
                            exact ptrAdd_ok_ptr s.mem b off (t.toInt vn * elem) vp hp
                      · cases hp : ptrAddN s.mem (.ptr b off) (vn * elem) with
                        | ub => rw [hp] at h; simp at h
                        | timeout => rw [hp] at h; simp at h
                        | ok vp =>
                            rw [hp] at h
                            simp only [Res.ok.injEq] at h
                            subst v
                            exact ptrAddN_ok_ptr s.mem b off (vn * elem) vp hp
                  | f64 _ => simp at h
                  | ptr _ _ => simp at h
                  | null => simp at h
      | field base off =>
          simp only [exprPtrBase] at he
          simp only [evalExpr] at h
          cases hb : evalExpr p n s base with
          | ub => rw [hb] at h; simp at h
          | timeout => rw [hb] at h; simp at h
          | ok vb =>
              rw [hb] at h
              simp only [Bind.bind, Res.bind_ok] at h
              obtain ⟨off0, rfl⟩ := ih s base k b o he hl vb hb
              cases hp : ptrAddN s.mem (.ptr b off0) off with
              | ub => rw [hp] at h; simp at h
              | timeout => rw [hp] at h; simp at h
              | ok vp =>
                  rw [hp] at h
                  simp only [Res.ok.injEq] at h
                  subst v
                  exact ptrAddN_ok_ptr s.mem b off0 off vp hp
      | bin op t a b0 => simp [exprPtrBase] at he
      | un op t a => simp [exprPtrBase] at he
      | cast t a => simp [exprPtrBase] at he
      | land a b0 => simp [exprPtrBase] at he
      | lor a b0 => simp [exprPtrBase] at he
      | cond c a b0 => simp [exprPtrBase] at he
      | call f args => simp [exprPtrBase] at he
      | memcmp a b0 c => simp [exprPtrBase] at he
      | strlen a => simp [exprPtrBase] at he

/-- A statement writes no memory except (possibly) through blocks of local `k`;
    its other memory effects are none, and it has no statement-level calls. -/
def stmtMemFrameVia (k : Nat) : Stmt → Prop
  | .skip => True
  | .set _ _ => True
  | .store _ addr _ => exprPtrBase addr = some k
  | .eval _ => True
  | .call _ _ _ => False
  | .seq a b => stmtMemFrameVia k a ∧ stmtMemFrameVia k b
  | .ite _ a b => stmtMemFrameVia k a ∧ stmtMemFrameVia k b
  | .loop a b => stmtMemFrameVia k a ∧ stmtMemFrameVia k b
  | .brk => True
  | .cont => True
  | .ret _ => True

theorem writeBytes_ok_mem_ne (m : Mem) (b o : Nat) (bs : List UInt8) (m' : Mem)
    (h : writeBytes m b o bs = .ok m') :
    ∀ a, a ≠ b → m' a = m a := by
  intro a ha
  simp only [writeBytes] at h
  cases hm : m b with
  | none => simp [hm] at h
  | some blk =>
      simp only [hm] at h
      split_ifs at h
      simp only [Res.ok.injEq] at h
      subst m'
      simp [Mem.upd, ha]

theorem store_ptr_ok_mem_ne (m : Mem) (ty : Ty) (b o : Nat) (v : Val) (m' : Mem)
    (h : store m ty (.ptr b o) v = .ok m') :
    ∀ a, a ≠ b → m' a = m a := by
  intro a ha
  cases ty with
  | int t =>
      cases v with
      | int t' nn =>
          simp only [store] at h
          by_cases ht : t = t'
          · rw [if_pos ht] at h
            exact writeBytes_ok_mem_ne m b o (encodeLE t.bytes nn) m' h a ha
          · rw [if_neg ht] at h
            simp at h
      | f64 nn => simp [store] at h
      | ptr p0 p1 => simp [store] at h
      | null => simp [store] at h
  | f64 =>
      cases v with
      | f64 nn =>
          simp only [store] at h
          exact writeBytes_ok_mem_ne m b o (encodeLE 8 nn) m' h a ha
      | _ => simp [store] at h
  | ptr =>
      simp only [store] at h
      exact writeBytes_ok_mem_ne m b o (encodeLE 8 (ptrPack v)) m' h a ha

theorem execStmt_frame_via (p : Prog) (k : Nat) (outPtr : Nat) :
    ∀ n (s : State) (st : Stmt),
      stmtMemFrameVia k st →
      stmtNoSetAt k st →
      s.locals k = some (.ptr outPtr 0) →
      ∀ o s', execStmt p n s st = .ok (o, s') →
        s'.locals k = s.locals k ∧
        (∀ a, a ≠ outPtr → s'.mem a = s.mem a) := by
  intro n
  induction n with
  | zero =>
      intro s st hm hn hl o s' hres
      simp [execStmt] at hres
  | succ n ih =>
      intro s st hm hn hl o s' hres
      cases st with
      | skip =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o; subst s'
          exact ⟨rfl, fun a _ => rfl⟩
      | set i e =>
          simp only [execStmt] at hres
          rcases res_bind_ok_m _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o; subst s'
          have hki : k ≠ i := by intro h; exact hn h.symm
          refine ⟨?_, fun a _ => rfl⟩
          simp [Locals.upd, hn, hki]
      | store ty addr val =>
          simp only [execStmt] at hres
          rcases res_bind_ok_m _ _ hres with ⟨pa, hpa, hres1⟩
          rcases res_bind_ok_m _ _ hres1 with ⟨v, hv, hres2⟩
          cases hg : guard (!s.ro) with
          | ub => rw [hg] at hres2; simp at hres2
          | timeout => rw [hg] at hres2; simp at hres2
          | ok u =>
              rw [hg] at hres2
              simp only [Bind.bind, Res.bind_ok] at hres2
              rcases res_bind_ok_m _ _ hres2 with ⟨m', hm', hres3⟩
              simp at hres3
              rcases hres3 with ⟨ho, hs⟩
              subst o; subst s'
              obtain ⟨off, rfl⟩ := evalExpr_ptr_base p n s addr k outPtr 0 hm hl pa hpa
              refine ⟨rfl, ?_⟩
              intro a ha
              exact store_ptr_ok_mem_ne s.mem ty outPtr off v m' hm' a ha
      | eval e =>
          simp only [execStmt] at hres
          rcases res_bind_ok_m _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o; subst s'
          exact ⟨rfl, fun a _ => rfl⟩
      | call dst f args =>
          exact False.elim hm
      | seq a b =>
          have hma : stmtMemFrameVia k a := hm.1
          have hmb : stmtMemFrameVia k b := hm.2
          have hna : stmtNoSetAt k a := hn.1
          have hnb : stmtNoSetAt k b := hn.2
          simp only [execStmt] at hres
          rcases res_bind_ok_m _ _ hres with ⟨r1, h1, hres1⟩
          rcases r1 with ⟨o1, s1⟩
          have hp1 := ih s a hma hna hl o1 s1 h1
          cases o1 with
          | normal =>
              have hl1 : s1.locals k = some (.ptr outPtr 0) := hp1.1.trans hl
              have hp2 := ih s1 b hmb hnb hl1 o s' hres1
              refine ⟨hp2.1.trans hp1.1, fun a ha => ?_⟩
              rw [hp2.2 a ha, hp1.2 a ha]
          | brk =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o; subst s'
              exact hp1
          | cont =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o; subst s'
              exact hp1
          | ret v =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o; subst s'
              exact hp1
      | ite c a b =>
          have hma : stmtMemFrameVia k a := hm.1
          have hmb : stmtMemFrameVia k b := hm.2
          have hna : stmtNoSetAt k a := hn.1
          have hnb : stmtNoSetAt k b := hn.2
          simp only [execStmt] at hres
          rcases res_bind_ok_m _ _ hres with ⟨vc, hvc, hres1⟩
          rcases res_bind_ok_m _ _ hres1 with ⟨bc, hbc, hres2⟩
          cases bc
          · simp at hres2
            exact ih s b hmb hnb hl o s' hres2
          · simp at hres2
            exact ih s a hma hna hl o s' hres2
      | loop body step =>
          have hmb : stmtMemFrameVia k body := hm.1
          have hms : stmtMemFrameVia k step := hm.2
          have hnb : stmtNoSetAt k body := hn.1
          have hns : stmtNoSetAt k step := hn.2
          simp only [execStmt] at hres
          rcases res_bind_ok_m _ _ hres with ⟨r1, h1, hres1⟩
          rcases r1 with ⟨o1, s1⟩
          have hp1 := ih s body hmb hnb hl o1 s1 h1
          cases o1 with
          | brk =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o; subst s'
              exact hp1
          | ret v =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o; subst s'
              exact hp1
          | normal =>
              rcases res_bind_ok_m _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hl1 : s1.locals k = some (.ptr outPtr 0) := hp1.1.trans hl
              have hp2 := ih s1 step hms hns hl1 o2 s2 h2
              cases o2 with
              | normal =>
                  have hl2 : s2.locals k = some (.ptr outPtr 0) := hp2.1.trans hl1
                  have hp3 := ih s2 (.loop body step) hm hn hl2 o s' hres2
                  refine ⟨hp3.1.trans (hp2.1.trans hp1.1), fun a ha => ?_⟩
                  rw [hp3.2 a ha, hp2.2 a ha, hp1.2 a ha]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
          | cont =>
              rcases res_bind_ok_m _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hl1 : s1.locals k = some (.ptr outPtr 0) := hp1.1.trans hl
              have hp2 := ih s1 step hms hns hl1 o2 s2 h2
              cases o2 with
              | normal =>
                  have hl2 : s2.locals k = some (.ptr outPtr 0) := hp2.1.trans hl1
                  have hp3 := ih s2 (.loop body step) hm hn hl2 o s' hres2
                  refine ⟨hp3.1.trans (hp2.1.trans hp1.1), fun a ha => ?_⟩
                  rw [hp3.2 a ha, hp2.2 a ha, hp1.2 a ha]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
      | brk =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o; subst s'
          exact ⟨rfl, fun a _ => rfl⟩
      | cont =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o; subst s'
          exact ⟨rfl, fun a _ => rfl⟩
      | ret e =>
          cases e with
          | none =>
              simp [execStmt] at hres
              rcases hres with ⟨ho, hs⟩
              subst o; subst s'
              exact ⟨rfl, fun a _ => rfl⟩
          | some e =>
              simp only [execStmt] at hres
              rcases res_bind_ok_m _ _ hres with ⟨v, hv, hres'⟩
              simp at hres'
              rcases hres' with ⟨ho, hs⟩
              subst o; subst s'
              exact ⟨rfl, fun a _ => rfl⟩

theorem exs_mem_preserve_via {p : Prog} {s s' : State} {st : Stmt} {o : Outcome}
    {k outPtr : Nat}
    (h : ExS p s st o s')
    (hm : stmtMemFrameVia k st)
    (hn : stmtNoSetAt k st)
    (hl : s.locals k = some (.ptr outPtr 0)) :
    s'.locals k = s.locals k ∧
      (∀ a, a ≠ outPtr → s'.mem a = s.mem a) := by
  obtain ⟨K, hK⟩ := h
  exact execStmt_frame_via p k outPtr (K + 10) s st hm hn hl o s'
    (hK (K + 10) (by omega))

/-! ### Concrete frame facts for the output-only loop 6 -/

theorem stmtMemFrameVia_loop6 : stmtMemFrameVia 3 Gen.ni_jpeg_decode_into_loop6 := by
  simp [stmtMemFrameVia, exprPtrBase, Gen.ni_jpeg_decode_into_loop6,
    Gen.ni_jpeg_decode_into_loop5, Gen.ni_jpeg_decode_into_loop4]

theorem stmtNoSetAt_loop6_3 : stmtNoSetAt 3 Gen.ni_jpeg_decode_into_loop6 := by
  simp [stmtNoSetAt, Gen.ni_jpeg_decode_into_loop6,
    Gen.ni_jpeg_decode_into_loop5, Gen.ni_jpeg_decode_into_loop4]

theorem stmtNoSetAt_loop6_22 : stmtNoSetAt 22 Gen.ni_jpeg_decode_into_loop6 := by
  simp [stmtNoSetAt, Gen.ni_jpeg_decode_into_loop6,
    Gen.ni_jpeg_decode_into_loop5, Gen.ni_jpeg_decode_into_loop4]

theorem stmtNoSetAt_loop6_23 : stmtNoSetAt 23 Gen.ni_jpeg_decode_into_loop6 := by
  simp [stmtNoSetAt, Gen.ni_jpeg_decode_into_loop6,
    Gen.ni_jpeg_decode_into_loop5, Gen.ni_jpeg_decode_into_loop4]

theorem stmtNoSetAt_loop6_24 : stmtNoSetAt 24 Gen.ni_jpeg_decode_into_loop6 := by
  simp [stmtNoSetAt, Gen.ni_jpeg_decode_into_loop6,
    Gen.ni_jpeg_decode_into_loop5, Gen.ni_jpeg_decode_into_loop4]

/-- Frame across `ni_jpeg_decode_into_loop6`: caller local 3 holds `outPtr`,
    locals 22/23/24 are untouched, and all memory blocks other than `outPtr`
    are unchanged. -/
theorem ni_jpeg_decode_into_loop6_frame
    (s s' : State) (o : Outcome) (outPtr : Nat)
    (h : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop6 o s')
    (hl3 : s.locals 3 = some (.ptr outPtr 0)) :
    s'.locals 22 = s.locals 22 ∧
    s'.locals 23 = s.locals 23 ∧
    s'.locals 24 = s.locals 24 ∧
    (∀ a, a ≠ outPtr → s'.mem a = s.mem a) := by
  have hp := exs_mem_preserve_via h stmtMemFrameVia_loop6 stmtNoSetAt_loop6_3 hl3
  refine ⟨?_, ?_, ?_, hp.2⟩
  · exact exs_locals_preserve_at h 22 stmtNoSetAt_loop6_22
  · exact exs_locals_preserve_at h 23 stmtNoSetAt_loop6_23
  · exact exs_locals_preserve_at h 24 stmtNoSetAt_loop6_24

theorem ni_jpeg_decode_into_loop6_mem_preserve
    (s s' : State) (o : Outcome) (outPtr : Nat)
    (h : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop6 o s')
    (hl3 : s.locals 3 = some (.ptr outPtr 0)) :
    ∀ a, a ≠ outPtr → s'.mem a = s.mem a :=
  (ni_jpeg_decode_into_loop6_frame s s' o outPtr h hl3).2.2.2

end NANO.C.Proofs
