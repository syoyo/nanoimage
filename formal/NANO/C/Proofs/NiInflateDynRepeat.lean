import NANO.C.Proofs.NiInflateDynRead
namespace NANO.C.Proofs.Inflate.Dyn
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

structure Args (p : Build.Sizes) (s : State) : Prop where
  l4 : s.locals 4 = some (.int u64 p.nl)
  l5 : s.locals 5 = some (.int u64 p.nd)

def inc : Stmt := .set 7 (.cast u64 (.bin .add (some u64) (.cast u64 (.var 7))
  (.cast u64 (.cast u64 (.const (.int u32 1))))))

def dest : Expr := .index (.field (.var 0) 768) (.var 7) 1
def emit (e : Expr) : Stmt := .store (.int u8) dest e

variable {q : Ctx} {s : State} {c : Cur} {p : Build.Sizes}

theorem Args.keep (a : Args p s) {t : State} (h : ∀ j, 4 ≤ j → t.locals j = s.locals j) :
    Args p t := ⟨(h 4 (by decide)).trans a.l4,(h 5 (by decide)).trans a.l5⟩

theorem place (f : Frame q s c) (i v : Nat) (li : s.locals 7 = some (.int u64 i))
    (hi : i < 320) (hv : v < 16) {e : Expr} (val : EvE Gen.prog s e (.int u8 v)) :
    ExS Gen.prog s (emit e) .normal (save s q (write c i v)) := by
  refine ExS.store (EvE.index (addr f.l0 f.ms 768 (by rw [f.size]; decide)) (EvE.var li) ?_)
    val f.ro (f.put i v hi (by omega))
  simpa using (ptrAddN_ok (o := 768) (k := i) f.ms (by rw [f.size]; omega))

theorem advance (i : Nat) (li : s.locals 7 = some (.int u64 i)) (hi : i ≤ 320) :
    ExS Gen.prog s inc .normal (set s 7 (.int u64 (i+1))) :=
  ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var li) (cast64 _ (by omega)))
    (EvE.cast (EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide))) (cast64 1 (by decide)))
    (bin_u64_add i 1 (by omega))) (cast64 _ (by omega)))

def fill (v : Nat) : Nat → Nat → Cur → Cur
  | 0,_,c => c
  | n+1,i,c => fill v n (i+1) (write c i v)

theorem repeatRun (n i v : Nat) (f : Frame q s c) (a : Args p s)
    (li : s.locals 7 = some (.int u64 i)) (ln : s.locals 8 = some (.int u8 n))
    (lv : s.locals 9 = some (.int u8 v)) (fit : i+n ≤ 320) (sm : n < 256)
    (hv : v < 16) (prev : Small c i) :
    ∃ t, ExS Gen.prog s Gen.ni_inflate_dynamic_loop2 .normal t ∧
      Frame q t (fill v n i c) ∧ Args p t ∧ t.locals 7 = some (.int u64 (i+n)) ∧
      Small (fill v n i c) (i+n) := by
  induction n generalizing s i c with
  | zero =>
    have g := EvE.bin (s := s) (p := Gen.prog) (EvE.cast (EvE.var ln) (u8_u32_cast _ sm))
      (EvE.const _) (bin_u32_gt 0 0)
    exact ⟨s,ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),f,a,li,prev⟩
  | succ n ih =>
    have g := EvE.bin (s := s) (p := Gen.prog) (EvE.cast (EvE.var ln) (u8_u32_cast _ sm))
      (EvE.const _) (bin_u32_gt (n+1) 0)
    rw [decide_eq_true (by omega : n+1 > 0)] at g
    let u := save s q (write c i v)
    let w := set u 7 (.int u64 (i+1))
    let z := set w 8 (.int u8 n)
    have fz : Frame q z (write c i v) :=
      ((f.write i v).set 7 _ (by decide)).set 8 _ (by decide)
    have az : Args p z := ⟨a.l4,a.l5⟩
    have lw : w.locals 8 = some (.int u8 (n+1)) := ln
    have sub := EvE.bin (p := Gen.prog) (s := w)
      (EvE.cast (EvE.var lw) (gif_cast_u8_i32 _ sm)) (EvE.const _)
      (signedSub (n+1) 1 (by omega) (by omega))
    obtain ⟨t,loop,ft,at',lt,good⟩ := ih (i+1) fz az rfl rfl lv (by omega) (by omega)
      (appendSmall f i v (by omega) hv prev)
    rw [show i+1+n = i+(n+1) by omega] at lt good
    refine ⟨t,?_,ft,at',lt,good⟩
    exact ExS.loop_next (s1 := z) (ExS.ite g (truthy_boolVal true)
      (ExS.seq (place f i v li (by omega) hv (EvE.var lv))
        (ExS.seq (advance (s := u) i li (by omega))
          (ExS.set (EvE.cast sub (i32_u8_cast n (by omega))))))) (Or.inl rfl) ExS.skip loop
end NANO.C.Proofs.Inflate.Dyn
