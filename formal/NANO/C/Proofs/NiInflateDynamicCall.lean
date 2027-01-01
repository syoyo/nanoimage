import NANO.C.Proofs.NiInflateFixed
namespace NANO.C.Proofs.Inflate.Build
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem keepLength (q : Ctx) (b : Block) (sz : b.length = 1088) (j : Nat) :
    byteAt (build q.a q.lay b).2 (768+j) = byteAt b (768+j) := by
  refine (preserve q b (fun x => x.length = 1088 ∧ byteAt x (768+j) = byteAt b (768+j))
    ⟨sz,rfl⟩ ?_).2
  intro x o v ho hx
  have := q.lay.upper
  have := q.lay.between
  unfold Inside at ho
  have fit : o+2 ≤ x.length := by omega
  exact ⟨(put_len fit v).trans hx.1,(byte_ne fit v (by omega)).trans hx.2⟩

def success (l : Layout) (a : Nat → Nat) := space a l.n 15 1 1

def dynCall (l : Layout) (i n : Expr) : Stmt := .call (some 3) 55
  [.var 0,.field (.var 0) l.c,.field (.var 0) l.z,i,n]

theorem dynamicCall {m : Mem} {sb : Nat} {s : State} {b : Block}
    (l : Layout) (a : Nat → Nat) (i n : Expr)
    (hi : EvE Gen.prog s i (.int u64 l.start)) (hn : EvE Gen.prog s n (.int u64 l.n))
    (sm : ∀ j, j < l.n → a j < 16)
    (f : FixedState m sb s b) (data : ∀ j, j < l.n → byteAt b (768+(l.start+j)) = a j) :
    ∃ t x, ExS Gen.prog s (dynCall l i n) .normal t ∧ x = (build a l b).2 ∧ FixedState m sb t x ∧
      t.locals 3 = some (.int i32 (if success l a then 1 else 0)) ∧
      (∀ k, k ≠ 3 → t.locals k = s.locals k) ∧
      (success l a = true → Represents l a x) ∧ x.take 32 = b.take 32 ∧
      (∀ j, byteAt x (768+j) = byteAt b (768+j)) ∧
      ∀ j, (∀ o, Inside l o → j+2 ≤ o ∨ o+2 ≤ j) → get x j = get b j := by
  let q : Ctx := ⟨s.mem,sb,l,a,sm⟩
  obtain ⟨u,run,fu,counts,placed⟩ := ni_inflate_build_exs q b f.ms f.size data
  have yes : (build q.a q.lay b).1 = success l a := by
    simp only [q,build,success]
    split <;> simp_all
  rw [yes] at run
  have := l.between
  have := l.upper
  have := f.size
  have args : EvArgs Gen.prog s [.var 0,.field (.var 0) l.c,.field (.var 0) l.z,i,n]
    [.ptr sb 0,.ptr sb l.c,.ptr sb l.z,.int u64 l.start,.int u64 l.n] :=
    EvArgs.cons (EvE.var f.l) (EvArgs.cons (addr f.l f.ms _ (by omega))
      (EvArgs.cons (addr f.l f.ms _ (by omega)) (EvArgs.cons hi (EvArgs.cons hn EvArgs.nil))))
  have call := ExS.call_dst (d := 3) args (show Gen.prog 55 = some Gen.ni_inflate_build from rfl)
    rfl (by rw [f.ro]; exact run : ExS Gen.prog
      ⟨frameLocals Gen.ni_inflate_build.params
        [.ptr sb 0,.ptr sb l.c,.ptr sb l.z,.int u64 l.start,.int u64 l.n],s.mem,s.ro⟩
      Gen.ni_inflate_build.body (.ret (some (.int i32 (if success l a then 1 else 0)))) u)
  refine ⟨_,_,call,rfl,⟨?_,fu.size,f.ro,f.l⟩,rfl,?_,fun h => ⟨counts,placed (yes.trans h)⟩,
    keepPrefix q b f.size,keepLength q b f.size,keepWord q b f.size⟩
  · change u.mem = _
    rw [fu.mem]
    simp only [q,f.mem]
    funext j
    by_cases eq : j = sb
    · subst j; simp
    · simp [eq]
  · intro k hk
    simp [Locals.upd,hk]
end NANO.C.Proofs.Inflate.Build
