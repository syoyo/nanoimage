import NANO.C.Proofs.NiInflateDynExpand
namespace NANO.C.Proofs.Inflate.Dyn
open NANO NANO.C
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {q : Ctx} {s : State} {c : Cur} {p : Build.Sizes} {i : Nat}

def branchStmt : Stmt := .ite (.bin .lt (some i32) Codes.symExpr (.const (.int i32 16)))
  (.seq (emit (.cast u8 Codes.symExpr)) inc) expandStmt

def branch (q : Ctx) (p : Build.Sizes) (c : Cur) (i : Nat) :=
  if c.z < 16 then some (write c i c.z,i+1) else expand q p c i

theorem branchRun (f : Frame q s c) (a : Args p s) (li : s.locals 7 = some (.int u64 i))
    (hi : i < total p) (prev : Small c i) (sm : c.z < 65536) :
    Expanded q p s i branchStmt (branch q p c i) := by
  have := totalBound p
  have cmp : evalBin .lt (some i32) (.int i32 c.z) (.int i32 16) =
      .ok (boolVal (decide (c.z < 16))) := by
    rw [bin_i32_lt,toInt_i32_small (by omega),toInt_i32_small (by decide)]
    simp only [Int.ofNat_lt]
  have g := EvE.bin (f.symbol sm) (EvE.const _) cmp
  unfold branch
  by_cases low : c.z < 16
  · rw [ite_eq_left low]
    rw [decide_eq_true low] at g
    let u := save s q (write c i c.z)
    refine ⟨set u 7 (.int u64 (i+1)),ExS.ite g (truthy_boolVal true)
      (ExS.seq (place f i c.z li (by omega) low (EvE.cast (f.symbol sm) (i32_u8_cast _ (by omega))))
        (advance (s := u) i li (by omega))),(f.write i c.z).set 7 _ (by decide),
      ⟨a.l4,a.l5⟩,rfl,by omega,hi,appendSmall f i c.z (by omega) low prev⟩
  rw [ite_eq_right low]
  rw [decide_eq_false low] at g
  obtain ⟨t,h⟩ := expandRun f a li hi prev sm
  refine ⟨t,?_⟩
  cases eq : expand q p c i with
  | none =>
    rw [eq] at h
    exact ExS.ite g (truthy_boolVal false) h
  | some pair =>
    obtain ⟨y,j⟩ := pair
    rw [eq] at h
    exact ⟨ExS.ite g (truthy_boolVal false) h.1,h.2⟩

def lengths (q : Ctx) (p : Build.Sizes) : Nat → Nat → Cur → Option Cur
  | 0,_,_ => none
  | fuel+1,i,c =>
    if i < total p then
      match decode q c with
      | none => none
      | some u =>
        match branch q p u i with
        | none => none
        | some (y,j) => lengths q p fuel j y
    else some c

theorem lengthsRun (fuel : Nat) (f : Frame q s c) (a : Args p s) (li : s.locals 7 = some (.int u64 i))
    (hi : i ≤ total p) (prev : Small c i) (room : total p < i+fuel) :
    ∃ t, match lengths q p fuel i c with
      | none => ExS Gen.prog s Gen.ni_inflate_dynamic_loop3 (ret 0) t
      | some y => ExS Gen.prog s Gen.ni_inflate_dynamic_loop3 .normal t ∧ Frame q t y ∧
          Args p t ∧ Small y (total p) := by
  induction fuel generalizing s i c with
  | zero => omega
  | succ fuel ih =>
    have g := EvE.bin (EvE.var li) a.limit (bin_u64_lt _ _)
    rw [lengths]
    by_cases lt : i < total p
    case neg =>
      rw [ite_eq_right lt]
      rw [decide_eq_false lt] at g
      have eq : total p = i := by omega
      exact ⟨s,ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),f,a,eq.symm ▸ prev⟩
    rw [ite_eq_left lt]
    rw [decide_eq_true lt] at g
    obtain ⟨u,call,h⟩ := readSym f
    cases eq : decode q c with
    | none =>
      rw [eq] at h
      exact ⟨u,ExS.loop_ret (ExS.ite g (truthy_boolVal true) (ExS.seq call (ExS.seq_ret h)))⟩
    | some y =>
      rw [eq] at h
      obtain ⟨ok,fu,sm,same,loc⟩ := h
      obtain ⟨v,hv⟩ := branchRun fu (a.keep loc) ((loc 7 (by decide)).trans li) lt
        (sameSmall same prev) sm
      simp only
      cases e : branch q p y i with
      | none =>
        rw [e] at hv
        exact ⟨v,ExS.loop_ret (ExS.ite g (truthy_boolVal true)
          (ExS.seq call (ExS.seq ok hv)))⟩
      | some pair =>
        obtain ⟨z,j⟩ := pair
        rw [e] at hv
        obtain ⟨out,fv,av,lj,lo,up,good⟩ := hv
        obtain ⟨t,ht⟩ := ih fv av lj up good (by omega)
        refine ⟨t,?_⟩
        simp only
        cases finish : lengths q p fuel j z with
        | none =>
          rw [finish] at ht
          exact ExS.loop_next (ExS.ite g (truthy_boolVal true) (ExS.seq call (ExS.seq ok out)))
            (Or.inl rfl) ExS.skip ht
        | some w =>
          rw [finish] at ht
          exact ⟨ExS.loop_next (ExS.ite g (truthy_boolVal true) (ExS.seq call (ExS.seq ok out)))
            (Or.inl rfl) ExS.skip ht.1,ht.2⟩
end NANO.C.Proofs.Inflate.Dyn
