import NANO.C.Proofs.NiInflateFill
namespace NANO.C.Proofs.Inflate.Build
open NANO NANO.C
set_option maxHeartbeats 2500000

def lit : Layout := ⟨64,128,0,288,by decide,by decide,by decide,by decide⟩
def dist : Layout := ⟨96,704,0,32,by decide,by decide,by decide,by decide⟩

def Represents (l : Layout) (a : Nat → Nat) (x : Block) : Prop :=
  (∀ k, k < 16 → get x (l.c+k*2) = freq a k l.n) ∧
  (∀ j, j < l.n → 0 < a j → get x (l.z+slot a l.n (a j) j*2) = j)

def callStmt (l : Layout) : Stmt := .call (some 1) 55
  [.var 0,.field (.var 0) l.c,.field (.var 0) l.z,
    .cast u64 (.const (.int u32 0)),.cast u64 (.const (.int u32 l.n))]

theorem keepPrefix (q : Ctx) (b : Block) (size : b.length = 1088) : (build q.a q.lay b).2.take 32 = b.take 32 := by
  refine (preserve q b (fun x => x.length = 1088 ∧ x.take 32 = b.take 32) ⟨size,rfl⟩ ?_).2
  intro x o v ho hx
  have := q.lay.lower
  have := q.lay.between
  have h : 32 ≤ o := by unfold Inside at ho; omega
  have := q.lay.upper
  have fit : o+2 ≤ x.length := by unfold Inside at ho; omega
  refine ⟨(put_len fit v).trans hx.1,?_⟩
  · unfold put
    rw [List.append_assoc,List.take_append_of_le_length (by simp; omega :
      32 ≤ (x.take o).length),List.take_take,Nat.min_eq_left h,hx.2]

theorem fixedCall {m : Mem} {sb : Nat} {s : State} {b : Block}
    (l : Layout) (a : Nat → Nat) (start : l.start = 0)
    (sm : ∀ j, j < l.n → a j < 16) (ok : space a l.n 15 1 1 = true)
    (f : FixedState m sb s b) (data : Filled a l.n b) :
    ∃ t x, ExS Gen.prog s (callStmt l) .normal t ∧ x = (build a l b).2 ∧ FixedState m sb t x ∧
      t.locals 1 = some (.int i32 1) ∧ Represents l a x ∧ x.take 32 = b.take 32 ∧
      ∀ j, (∀ o, Inside l o → j+2 ≤ o ∨ o+2 ≤ j) → get x j = get b j := by
  let q : Ctx := ⟨s.mem,sb,l,a,sm⟩
  obtain ⟨u,run,fu,counts,placed⟩ := ni_inflate_build_exs q b f.ms f.size
    (by intro i hi; simpa only [q,start,Nat.zero_add] using data i hi)
  have yes : (build q.a q.lay b).1 = true := by simp only [q,build,ok,ite_true]
  rw [ite_eq_left yes] at run
  have := l.stop
  have := l.between
  have := l.upper
  have := f.size
  have args : EvArgs Gen.prog s [.var 0,.field (.var 0) l.c,.field (.var 0) l.z,
    .cast u64 (.const (.int u32 0)),.cast u64 (.const (.int u32 l.n))]
    [.ptr sb 0,.ptr sb l.c,.ptr sb l.z,.int u64 l.start,.int u64 l.n] :=
    EvArgs.cons (EvE.var f.l) (EvArgs.cons (addr f.l f.ms _ (by omega))
      (EvArgs.cons (addr f.l f.ms _ (by omega))
        (EvArgs.cons (EvE.cast (EvE.const _) (by rw [start]; rfl))
          (EvArgs.cons (EvE.cast (EvE.const _) (u32_u64_cast _ (by omega))) EvArgs.nil))))
  have call := ExS.call_dst (d := 1) args (show Gen.prog 55 = some Gen.ni_inflate_build from rfl)
    rfl (by rw [f.ro]; exact run : ExS Gen.prog
      ⟨frameLocals Gen.ni_inflate_build.params
        [.ptr sb 0,.ptr sb l.c,.ptr sb l.z,.int u64 l.start,.int u64 l.n],s.mem,s.ro⟩
      Gen.ni_inflate_build.body (.ret (some (.int i32 1))) u)
  refine ⟨_,_,call,rfl,⟨?_,fu.size,f.ro,f.l⟩,rfl,⟨counts,placed yes⟩,keepPrefix q b f.size,
    keepWord q b f.size⟩
  change u.mem = _
  rw [fu.mem]
  simp only [q,f.mem]
  funext j
  by_cases eq : j = sb
  · subst j; simp
  · simp [eq]
end NANO.C.Proofs.Inflate.Build
