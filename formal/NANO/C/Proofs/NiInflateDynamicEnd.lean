import NANO.C.Proofs.NiInflateDynamicCall
namespace NANO.C.Proofs.Inflate.Build
open NANO NANO.C
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def suffix : Nat → Stmt → Stmt
  | n+1,.seq _ t => suffix n t
  | _,s => s

structure Sizes where
  nl : Nat
  nd : Nat
  lo : 257 ≤ nl
  hi : nl ≤ 288
  one : 1 ≤ nd
  maxD : nd ≤ 32

def Sizes.l (p : Sizes) : Layout := ⟨64,128,0,p.nl,by decide,by decide,
  by have := p.hi; omega,by have := p.hi; omega⟩
def Sizes.d (p : Sizes) : Layout := ⟨96,704,p.nl,p.nd,by decide,by decide,
  by have := p.maxD; omega,by have := p.hi; have := p.maxD; omega⟩

def second (p : Sizes) (a : Nat → Nat) (j : Nat) := a (p.nl+j)

def valid (p : Sizes) (a : Nat → Nat) := if a 256 = 0 then false else
  if success p.l a then success p.d (second p a) else false

theorem ni_inflate_dynamic_end (s : State) (sb : Nat) (b : Block) (p : Sizes) (a : Nat → Nat)
    (ms : s.mem sb = some b) (sz : b.length = 1088) (ro : s.ro = false)
    (l0 : s.locals 0 = some (.ptr sb 0))
    (l4 : s.locals 4 = some (.int u64 p.nl)) (l5 : s.locals 5 = some (.int u64 p.nd))
    (data : Filled a (p.nl+p.nd) b) (sm : ∀ j, j < p.nl+p.nd → a j < 16) :
    ∃ t x, ExS Gen.prog s (suffix 15 Gen.ni_inflate_dynamic.body)
      (.ret (some (.int i32 (if valid p a then 1 else 0)))) t ∧
      t.mem = s.mem.upd sb x ∧ x.length = 1088 ∧ x.take 32 = b.take 32 ∧
      (valid p a = true → t.ro = false ∧ (∀ j, j ≠ 3 → t.locals j = s.locals j) ∧
        x = (build (second p a) p.d (build a p.l b).2).2 ∧
        Represents p.l a x ∧ Represents p.d (second p a) x) := by
  have f : FixedState s.mem sb s b := by
    refine ⟨?_,sz,ro,l0⟩
    funext j
    by_cases eq : j = sb
    · subst j; simp [ms]
    · simp [eq]
  have := p.lo
  have read : EvE Gen.prog s (.load (.int u8) (.index (.field (.var 0) 768)
      (.const (.int i32 256)) 1)) (.int u8 (a 256)) := by
    rw [← data 256 (by omega)]
    refine EvE.load (EvE.index (addr l0 ms 768 (by omega)) (EvE.const _) ?_)
      (load_byte_at _ _ _ ms (768+256) (by omega))
    change ptrAdd s.mem (.ptr sb 768) 256 = _
    simp [ptrAdd,ms,sz]
  have guard := EvE.bin (EvE.cast read (u8_u32_cast _ (by have := sm 256 (by omega); omega)))
    (EvE.const _) (show evalBin .eq (some u32) (.int u32 (a 256)) (.int u32 0) =
      .ok (boolVal (decide (a 256 = 0))) from rfl)
  unfold valid
  by_cases e : a 256 = 0
  · rw [decide_eq_true e] at guard
    simp only [ite_eq_left e,Bool.false_eq_true,ite_false]
    exact ⟨s,b,ExS.seq_ret (ExS.ite guard (truthy_boolVal true) (ExS.ret (EvE.const _))),
      f.mem,sz,rfl,by simp⟩
  rw [decide_eq_false e] at guard
  rw [ite_eq_right e]
  obtain ⟨u,y,first,yEq,fu,lu,saved,rep,hy,bytes,_⟩ := dynamicCall p.l a
    (.cast u64 (.const (.int u32 0))) (.var 4) (EvE.cast (EvE.const _) rfl) (EvE.var l4)
    (by intro j hj; exact sm j (by change j < p.nl at hj; omega)) f
    (by intro j hj; simp only [Sizes.l,Nat.zero_add]; exact data j (by change j < p.nl at hj; omega))
  cases yes : success p.l a with
  | false =>
    simp only [yes,Bool.false_eq_true,ite_false] at lu ⊢
    have fail : EvE Gen.prog u (.un .lnot i32 (.var 3)) (boolVal true) :=
      EvE.un (EvE.var lu) rfl
    exact ⟨u,y,ExS.seq (ExS.ite guard (truthy_boolVal false) ExS.skip) (ExS.seq first
      (ExS.seq_ret (ExS.ite fail (truthy_boolVal true) (ExS.ret (EvE.const _))))),
      fu.mem,fu.size,hy,by simp⟩
  | true =>
    simp only [yes,ite_true] at lu ⊢
    have pass : EvE Gen.prog u (.un .lnot i32 (.var 3)) (boolVal false) :=
      EvE.un (EvE.var lu) rfl
    obtain ⟨t,x,last,xEq,ft,lt,kept,rd,hx,_,same⟩ := dynamicCall p.d (second p a) (.var 4) (.var 5)
      (EvE.var ((saved 4 (by decide)).trans l4)) (EvE.var ((saved 5 (by decide)).trans l5))
      (by intro j hj; exact sm (p.nl+j) (Nat.add_lt_add_left hj _)) fu
      (by intro j hj; rw [bytes]; exact data _ (Nat.add_lt_add_left hj _))
    refine ⟨t,x,ExS.seq (ExS.ite guard (truthy_boolVal false) ExS.skip) (ExS.seq first
      (ExS.seq (ExS.ite pass (truthy_boolVal false) ExS.skip)
        (ExS.seq last (ExS.ret (EvE.var lt))))),ft.mem,ft.size,hx.trans hy,?_⟩
    intro ok
    refine ⟨ft.ro,fun j ne => (kept j ne).trans (saved j ne),by rw [xEq,yEq],⟨?_,?_⟩,rd ok⟩
    · intro k hk
      rw [same _ (by intro o ho; simp only [Inside,Sizes.d,Sizes.l] at ho ⊢; omega)]
      exact (rep yes).1 k hk
    · intro j hj pos
      have h := slot_lt a p.l.n j pos hj
      have := p.hi
      rw [same _ (by intro o ho; simp only [Inside,Sizes.d,Sizes.l] at ho h ⊢; omega)]
      exact (rep yes).2 j hj pos
end NANO.C.Proofs.Inflate.Build
