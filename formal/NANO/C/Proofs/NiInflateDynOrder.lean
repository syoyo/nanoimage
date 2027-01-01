import NANO.C.Proofs.NiInflateDynLengths
namespace NANO.C.Proofs.Inflate.Dyn
open NANO NANO.C Zip.Native.Inflate
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def order (i : Nat) := if h : i < 19 then codeLengthOrder[i]'(by simpa using h) else 0
theorem orderLt (i : Nat) (hi : i < 19) : order i < 19 :=
  (show ∀ j : Fin 19, order j < 19 by decide +kernel) ⟨i,hi⟩

theorem orderEval (m : Mem) (i : Nat) (hi : i < 19) :
    ∃ t, ExS Gen.prog ⟨frameLocals Gen.ni_inflate_order.params [.int i32 i],m,true⟩
      Gen.ni_inflate_order.body (ret (order i)) t := by
  refine ⟨⟨frameLocals Gen.ni_inflate_order.params [.int i32 i],m,true⟩,100,
    execStmt_mono _ _ _ _ _ _ ?_⟩
  iterate 19 (cases i; · rfl
              rename_i i)
  omega

variable {q : Ctx} {s : State} {c : Cur} {p : Build.Sizes} {i : Nat}

def orderExpr : Expr := .call 63 [.cast i32 (.var 7)]
theorem orderEv (l : s.locals 7 = some (.int u64 i)) (hi : i < 19) :
    EvE Gen.prog s orderExpr (.int i32 (order i)) := by
  obtain ⟨t,h⟩ := orderEval s.mem i hi
  have cast : evalCast i32 (.int u64 i) = .ok (.int i32 i) := by
    change Res.ok (Val.int i32 (i32.wrap (Int.ofNat i))) = _
    have h : (i : Int) < 4294967296 := by omega
    simp [IntTy.wrap,i32,IntTy.modulus,Int.emod_eq_of_lt (Int.natCast_nonneg i) h]
  exact EvE.call (EvArgs.cons (EvE.cast (EvE.var l) cast) EvArgs.nil)
    (show Gen.prog 63 = some Gen.ni_inflate_order from rfl) rfl h

def next : Stmt := .set 7 (.cast u64 (.bin .add (some u64) (.cast u64 (.var 7)) (.const (.int u64 1))))
theorem nextRun (li : s.locals 7 = some (.int u64 i)) (hi : i < 19) :
    ExS Gen.prog s next .normal (set s 7 (.int u64 (i+1))) :=
  ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var li) (cast64 _ (by omega)))
    (EvE.const _) (bin_u64_add _ _ (by omega))) (cast64 _ (by omega)))

theorem clearRun (fuel i k : Nat) (f : Frame q s c) (a : Args p s)
    (li : s.locals 7 = some (.int u64 i)) (lk : s.locals 6 = some (.int u64 k))
    (endAt : fuel+i = 19) (prev : Small c i) :
    ∃ t, ExS Gen.prog s Gen.ni_inflate_dynamic_loop0 .normal t ∧
      Frame q t (fill 0 fuel i c) ∧ Args p t ∧ t.locals 6 = some (.int u64 k) ∧
      Small (fill 0 fuel i c) 19 := by
  induction fuel generalizing i c s with
  | zero =>
    have g := EvE.bin (s := s) (p := Gen.prog) (EvE.var li)
      (EvE.cast (EvE.const _) (u32_u64_cast 19 (by decide))) (bin_u64_lt i 19)
    rw [decide_eq_false (by omega : ¬ i < 19)] at g
    have eq : i = 19 := by omega
    subst i
    exact ⟨s,ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),f,a,lk,prev⟩
  | succ fuel ih =>
    have g := EvE.bin (s := s) (p := Gen.prog) (EvE.var li)
      (EvE.cast (EvE.const _) (u32_u64_cast 19 (by decide))) (bin_u64_lt i 19)
    rw [decide_eq_true (by omega : i < 19)] at g
    let u := save s q (write c i 0)
    have fv := (f.write i 0).set 7 (.int u64 (i+1)) (by decide)
    obtain ⟨t,loop,ft,at',kt,good⟩ := ih (i+1) fv ⟨a.l4,a.l5⟩ rfl lk (by omega)
      (appendSmall f i 0 (by omega) (by decide) prev)
    refine ⟨t,?_,ft,at',kt,good⟩
    exact ExS.loop_next (ExS.ite g (truthy_boolVal true)
      (place f i 0 li (by omega) (by decide) (EvE.cast (EvE.const _) rfl))) (Or.inl rfl)
      (nextRun (s := u) li (by omega)) loop

theorem ordered (f : Frame q s c) (li : s.locals 7 = some (.int u64 i))
    (hi : i < 19) (hv : c.v < 8) :
    ExS Gen.prog s (.store (.int u8) (.index (.field (.var 0) 768) orderExpr 1)
      (.cast u8 (.load (.int u32) (.field (.var 0) 4)))) .normal
      (save s q (write c (order i) c.v)) := by
  have ho := orderLt i hi
  refine ExS.store (EvE.index (addr f.l0 f.ms _ (by rw [f.size]; decide)) (orderEv li hi) ?_)
    (EvE.cast (f.value (by omega)) (u32_u8_cast _ (by omega))) f.ro
    (f.put _ _ (by omega) (by omega))
  change ptrAdd s.mem (.ptr q.sb 768) (i32.toInt (order i) * 1) = _
  rw [toInt_i32_small (by omega),Int.mul_one]
  simp [ptrAdd,f.ms,f.size,show 0 ≤ 768+(order i : Int) by omega,
    show 768+(order i : Int) ≤ 1088 by omega,show (768+(order i : Int)).toNat = 768+order i by omega]
end NANO.C.Proofs.Inflate.Dyn
