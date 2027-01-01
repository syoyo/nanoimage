import NANO.C.Proofs.NiInflateFixedCall
namespace NANO.C.Proofs.Inflate.Build
open NANO NANO.C
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem get_take (x : Block) (j : Nat) (h : j+2 ≤ 768) : get (x.take 768) j = get x j := by
  unfold get
  rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega)]

theorem shorter {a b : Block} (eq : a.take 768 = b.take 768) : a.take 32 = b.take 32 := by
  simpa [List.take_take] using congrArg (List.take 32) eq

def fixed (b : Block) :=
  let padded := fillBytes 8 8 280 (fillBytes 7 24 256
    (fillBytes 9 112 144 (fillBytes 8 144 0 b)))
  let first := (build literals lit padded).2
  (build distances dist (fillBytes 5 32 0 first)).2

theorem ni_inflate_fixed_exs (m : Mem) (sb : Nat) (b : Block) (hm : m sb = some b)
    (sz : b.length = 1088) :
    ∃ t x, ExS Gen.prog ⟨frameLocals Gen.ni_inflate_fixed.params [.ptr sb 0],m,false⟩
      Gen.ni_inflate_fixed.body (.ret (some (.int i32 1))) t ∧
      x = fixed b ∧ t.mem = m.upd sb x ∧ x.length = 1088 ∧ x.take 32 = b.take 32 ∧
      Represents lit literals x ∧ Represents dist distances x := by
  have f : FixedState m sb ⟨frameLocals Gen.ni_inflate_fixed.params [.ptr sb 0],m,false⟩ b := by
    refine ⟨?_,sz,rfl,rfl⟩
    change m = _
    funext j
    by_cases eq : j = sb
    · subst j; simp [hm]
    · simp [eq]
  obtain ⟨_,_,r0,f0,d0,h0,e0⟩ := fill literals 0 144 8 (by decide) (by decide) (by decide) f
    (by simp [Filled]) (by intro j lo hi; simp [literals,hi])
  obtain ⟨_,_,r1,f1,d1,h1,e1⟩ := fill literals 144 256 9 (by decide) (by decide) (by decide) f0 d0
    (by intro j lo hi; simp [literals,hi,Nat.not_lt.mpr lo])
  obtain ⟨_,_,r2,f2,d2,h2,e2⟩ := fill literals 256 280 7 (by decide) (by decide) (by decide) f1 d1
    (by intro j lo hi; unfold literals; (repeat' split) <;> omega)
  obtain ⟨_,_,r3,f3,d3,h3,e3⟩ := fill literals 280 288 8 (by decide) (by decide) (by decide) f2 d2
    (by intro j lo hi; unfold literals; (repeat' split) <;> omega)
  obtain ⟨u,y,call,ey,fu,lu,rep,hy,_⟩ := fixedCall lit literals rfl
    (by intro j _; unfold literals; (repeat' split) <;> decide) lit_ok f3 d3
  have keep : EvE Gen.prog u (.un .lnot i32 (.var 1)) (boolVal false) :=
    EvE.un (EvE.var lu) rfl
  obtain ⟨v,z,r4,f4,d4,h4,e4⟩ := fill distances 0 32 5 (by decide) (by decide) (by decide) fu
    (by simp [Filled]) (by intros; rfl)
  obtain ⟨t,x,last,ex,ft,lt,rd,hx,same⟩ := fixedCall dist distances rfl
    (by intros; exact (by decide : 5 < 16)) dist_ok f4 d4
  refine ⟨t,x,?_,?_,ft.mem,ft.size,?_,?_,rd⟩
  · exact ExS.seq r0 (ExS.seq r1 (ExS.seq r2 (ExS.seq r3 (ExS.seq call
      (ExS.seq (ExS.ite keep (truthy_boolVal false) ExS.skip)
        (ExS.seq r4 (ExS.seq last (ExS.ret (EvE.var lt)))))))))
  · rw [ex,e4,ey,e3,e2,e1,e0]; rfl
  · rw [hx,shorter h4,hy,shorter h3,shorter h2,shorter h1,shorter h0]
  · have eq : ∀ j, (64 ≤ j ∧ j+2 ≤ 96) ∨ (128 ≤ j ∧ j+2 ≤ 704) → get x j = get y j := by
      intro j hj
      have fit : j+2 ≤ 768 := by omega
      rw [same j (by intro o ho; simp only [Inside,dist] at ho; omega),← get_take z j fit,
        h4,get_take y j fit]
    constructor
    · intro k hk
      rw [eq _ (.inl (by simp only [lit]; constructor <;> omega))]
      exact rep.1 k hk
    · intro j hj pos
      have h := slot_lt literals lit.n j pos hj
      rw [eq _ (.inr (by simp only [lit] at h ⊢; constructor <;> omega))]
      exact rep.2 j hj pos
end NANO.C.Proofs.Inflate.Build
