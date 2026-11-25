import NANO.C.Proofs.NiJpegIdctSpec

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

def idctAccSet (eL : Expr) : Stmt :=
  .set 4 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, true⟩)
    (.cast ⟨64, true⟩ (.var 4))
    (.cast ⟨64, true⟩ (.bin .mul (some ⟨64, true⟩)
      (.bin .mul (some ⟨64, true⟩) (.call Gen.fid_ni_jpeg_c [(.var 3)]) eL)
      (.call Gen.fid_ni_jpeg_cos [(.var 3), (.var 2)])))))

def idctAccSum (ival : Nat → Int) (col row k : Nat) : Int :=
  (List.range k).foldl
    (fun acc v => acc + jpegC v * ival v * jpegCos v row) 0

private theorem idctAccSum_succ (ival : Nat → Int) (col row k : Nat) :
    idctAccSum ival col row (k + 1) =
      idctAccSum ival col row k + jpegC k * ival k * jpegCos k row := by
  simp [idctAccSum, List.range_succ, List.foldl_append]

private theorem locals_upd_extract {l : Locals} (i : Nat) (v : Val) (j : Nat)
    (h : j ≠ i) {u : Val} (hj : l j = some u) : (l.upd i v) j = some u := by
  rw [Locals.upd_ne l v h]
  exact hj

private theorem evalCast_i32_id (n : Nat) (hn : n < 2147483648) :
    evalCast ⟨32, true⟩ (.int ⟨32, true⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  rw [evalCast, toInt_i32_small hn]
  have hm : (⟨32, true⟩ : IntTy).modulus = 4294967296 := rfl
  simp only [IntTy.wrap, hm]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

private theorem idct_inc3 {s : State} {k : Nat} (hk : k < 8)
    (l3 : s.locals 3 = some (.int ⟨32, true⟩ k)) :
    ExS Gen.prog s
      (.set 3 (.cast ⟨32, true⟩
        (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
          (.const (.int ⟨32, true⟩ 1)))))
      .normal { s with locals := s.locals.upd 3 (.int ⟨32, true⟩ (k + 1)) } := by
  have hc : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 3)) (.int ⟨32, true⟩ k) :=
    EvE.cast (EvE.var l3) (evalCast_i32_id k (by omega))
  have ha := ev_add_i32_small hc (EvE.const (v := .int ⟨32, true⟩ 1))
    (by omega) (by omega) (by omega)
  exact ExS.set (EvE.cast ha (evalCast_i32_id (k + 1) (by omega)))

/-- One state-generic accumulation step for the extracted helpers. -/
theorem idct_acc_step_generic {s : State} {eL : Expr} {b off col row k : Nat}
    {i sr I S : Int}
    (l0 : s.locals 0 = some (.ptr b off))
    (l1 : s.locals 1 = some (.int ⟨32, true⟩ col))
    (l2 : s.locals 2 = some (.int ⟨32, true⟩ row))
    (l3 : s.locals 3 = some (.int ⟨32, true⟩ k))
    (l4 : s.locals 4 = some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ sr)))
    (hL : EvE Gen.prog s eL (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ i)))
    (hcol : col < 8) (hrow : row < 8) (hk : k < 8)
    (hI64 : I ≤ 9223372036854775808)
    (hi1 : -I ≤ i) (hi2 : i ≤ I)
    (hs1 : -S ≤ sr) (hs2 : sr ≤ S)
    (hfit : S + 4096 * I * 4096 ≤ 9223372036854775807) :
    ExS Gen.prog s (idctAccSet eL) .normal
      { s with locals := s.locals.upd 4 (.int ⟨64, true⟩
        (IntTy.wrap ⟨64, true⟩ (sr + jpegC k * i * jpegCos k row))) } := by
  have hv3 : EvE Gen.prog s (.var 3) (.int ⟨32, true⟩ k) := EvE.var l3
  have hv2 : EvE Gen.prog s (.var 2) (.int ⟨32, true⟩ row) := EvE.var l2
  have hC : EvE Gen.prog s (.call Gen.fid_ni_jpeg_c [(.var 3)])
      (.int ⟨64, true⟩ (jpegC k).toNat) := ev_jpeg_c_var hv3 (by omega)
  have hCos : EvE Gen.prog s (.call Gen.fid_ni_jpeg_cos [(.var 3), (.var 2)])
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (jpegCos k row))) :=
    ev_jpeg_cos_var hv3 hv2 (by omega) (by omega)
  exact ExS.set (idct_acc_core_general (accLocal := 4) (EvE.var l4)
    hC hL hCos hI64 hi1 hi2 hs1 hs2 hfit)

/-- The common eight-iteration loop. The callback supplies the loaded input
    value at each counter value; all other arithmetic is shared. -/
theorem idct_acc_loop_generic {eL : Expr} {ival : Nat → Int}
    {b off col row : Nat} {blk : List UInt8} {I S : Int}
    (hcol : col < 8) (hrow : row < 8)
    (hload : ∀ (k : Nat) (s : State), k < 8 →
      s.locals 0 = some (.ptr b off) →
      s.locals 1 = some (.int ⟨32, true⟩ col) →
      s.locals 2 = some (.int ⟨32, true⟩ row) →
      s.locals 3 = some (.int ⟨32, true⟩ k) →
      s.mem b = some blk →
      EvE Gen.prog s eL (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (ival k))))
    (hival : ∀ k, k < 8 → -I ≤ ival k ∧ ival k ≤ I)
    (hacc : ∀ k, k ≤ 8 → -S ≤ idctAccSum ival col row k ∧
      idctAccSum ival col row k ≤ S)
    (hI64 : I ≤ 9223372036854775808)
    (hfit : S + 4096 * I * 4096 ≤ 9223372036854775807) :
    ∀ (n k : Nat) (s : State), k + n = 8 →
      s.locals 0 = some (.ptr b off) →
      s.locals 1 = some (.int ⟨32, true⟩ col) →
      s.locals 2 = some (.int ⟨32, true⟩ row) →
      s.locals 3 = some (.int ⟨32, true⟩ k) →
      s.locals 4 = some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
        (idctAccSum ival col row k))) →
      s.mem b = some blk →
      ∃ s' : State, ExS Gen.prog s
        (.loop (.ite (.bin .lt (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
          (idctAccSet eL) .brk)
          (.set 3 (.cast ⟨32, true⟩
            (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
              (.const (.int ⟨32, true⟩ 1)))))
        )
        .normal s' ∧
        s'.locals 3 = some (.int ⟨32, true⟩ 8) ∧
        s'.locals 4 = some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
          (idctAccSum ival col row 8))) ∧
        (∀ j, j ≠ 3 → j ≠ 4 → s'.locals j = s.locals j) ∧
        s'.mem = s.mem ∧ s'.ro = s.ro := by
  intro n
  induction n with
  | zero =>
    intro k s hkn l0 l1 l2 l3 l4 hmem
    have hk8 : k = 8 := by omega
    subst k
    have hcond : EvE Gen.prog s
        (.bin .lt (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
        (boolVal false) := by
      have hd : decide (((8 : Nat) : Int) < ((8 : Nat) : Int)) = false := by decide
      exact EvE.bin (EvE.var l3) (EvE.const _) (by
        rw [bin_i32_lt]
        simp only [toInt_i32_small (n := 8) (by omega), hd])
    have hb : ExS Gen.prog s
        (.ite (.bin .lt (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
          (idctAccSet eL) .brk) .brk s :=
      ExS.ite hcond (truthy_boolVal false) ExS.brk
    refine ⟨s, ExS.loop_brk hb, l3, l4, ?_, rfl, rfl⟩
    intro j h3 h4
    rfl
  | succ n ih =>
    intro k s hkn l0 l1 l2 l3 l4 hmem
    have hklt : k < 8 := by omega
    have hcond : EvE Gen.prog s
        (.bin .lt (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
        (boolVal true) := by
      have hd : decide (((k : Nat) : Int) < ((8 : Nat) : Int)) = true :=
        decide_eq_true (by omega)
      exact EvE.bin (EvE.var l3) (EvE.const _) (by
        rw [bin_i32_lt]
        simp only [toInt_i32_small (n := 8) (by omega),
          toInt_i32_small (n := k) (by omega), hd])
    have hi := hival k hklt
    have hs := hacc k (by omega)
    have hL := hload k s hklt l0 l1 l2 l3 hmem
    have hstep : ExS Gen.prog s (idctAccSet eL) .normal
        { s with locals := s.locals.upd 4 (.int ⟨64, true⟩
          (IntTy.wrap ⟨64, true⟩
            (idctAccSum ival col row k + jpegC k * ival k * jpegCos k row))) } :=
      idct_acc_step_generic l0 l1 l2 l3 l4 hL hcol hrow hklt hI64
        hi.1 hi.2 hs.1 hs.2 hfit
    have hb : ExS Gen.prog s
        (.ite (.bin .lt (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
          (idctAccSet eL) .brk) .normal
        { s with locals := s.locals.upd 4 (.int ⟨64, true⟩
          (IntTy.wrap ⟨64, true⟩
            (idctAccSum ival col row k + jpegC k * ival k * jpegCos k row))) } :=
      ExS.ite hcond (truthy_boolVal true) hstep
    let s1 : State := { s with locals := s.locals.upd 4 (.int ⟨64, true⟩
      (IntTy.wrap ⟨64, true⟩
        (idctAccSum ival col row k + jpegC k * ival k * jpegCos k row))) }
    have l1_0 : s1.locals 0 = some (.ptr b off) := by
      simpa [s1, Locals.upd_ne] using l0
    have l1_1 : s1.locals 1 = some (.int ⟨32, true⟩ col) := by
      simpa [s1, Locals.upd_ne] using l1
    have l1_2 : s1.locals 2 = some (.int ⟨32, true⟩ row) := by
      simpa [s1, Locals.upd_ne] using l2
    have l1_3 : s1.locals 3 = some (.int ⟨32, true⟩ k) := by
      simpa [s1, Locals.upd_ne] using l3
    have hsinc := idct_inc3 hklt l1_3
    let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ (k + 1)) }
    have l2_0 : s2.locals 0 = some (.ptr b off) := by
      simpa [s2, s1, Locals.upd_ne] using l1_0
    have l2_1 : s2.locals 1 = some (.int ⟨32, true⟩ col) := by
      simpa [s2, s1, Locals.upd_ne] using l1_1
    have l2_2 : s2.locals 2 = some (.int ⟨32, true⟩ row) := by
      simpa [s2, s1, Locals.upd_ne] using l1_2
    have l2_3 : s2.locals 3 = some (.int ⟨32, true⟩ (k + 1)) := by
      simpa [s2] using Locals.upd_same s1.locals 3 (.int ⟨32, true⟩ (k + 1))
    have l2_4 : s2.locals 4 = some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
        (idctAccSum ival col row (k + 1)))) := by
      have h4 : s1.locals 4 = some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
          (idctAccSum ival col row k + jpegC k * ival k * jpegCos k row))) := by
        simpa [s1] using Locals.upd_same s.locals 4 (.int ⟨64, true⟩
          (IntTy.wrap ⟨64, true⟩
            (idctAccSum ival col row k + jpegC k * ival k * jpegCos k row)))
      simpa [s2, Locals.upd_ne, idctAccSum_succ] using h4
    have hmem2 : s2.mem b = some blk := by simpa [s2, s1] using hmem
    obtain ⟨s', hloop, h3', h4', hother, hmem, hro⟩ :=
      ih (k + 1) s2 (by omega) l2_0 l2_1 l2_2 l2_3 l2_4 hmem2
    refine ⟨s', ExS.loop_next hb (Or.inl rfl) hsinc hloop, h3', h4', ?_, hmem, hro⟩
    intro j hj3 hj4
    simpa only [s2, s1, Locals.upd_ne _ _ hj3, Locals.upd_ne _ _ hj4] using
      hother j hj3 hj4

end NANO.C.Proofs
