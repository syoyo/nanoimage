import NANO.C.Proofs.NiInflateKeep
namespace NANO.C.Proofs.Inflate.Build
open NANO NANO.C
set_option maxHeartbeats 2500000

def fillLoop (n v : Nat) : Stmt :=
  .loop (.ite (.bin .lt (some u64) (.var 2) (.cast u64 (.const (.int u32 n))))
    (.store (.int u8) (.index (.field (.var 0) 768) (.var 2) 1)
      (.cast u8 (.const (.int u32 v)))) .brk)
    (.set 2 (.cast u64 (.bin .add (some u64) (.cast u64 (.var 2)) (.const (.int u64 1)))))

def fillStmt (i n v : Nat) : Stmt :=
  .seq (.set 2 (.cast u64 (.const (.int u32 i)))) (fillLoop n v)

structure FixedState (m : Mem) (sb : Nat) (s : State) (b : Block) : Prop where
  mem : s.mem = m.upd sb b
  size : b.length = 1088
  ro : s.ro = false
  l : s.locals 0 = some (.ptr sb 0)

variable {m : Mem} {sb : Nat} {s : State} {b : Block}

theorem FixedState.ms (f : FixedState m sb s b) : s.mem sb = some b := by rw [f.mem,Mem.upd_same]

def Filled (a : Nat → Nat) (i : Nat) (b : Block) : Prop := ∀ j, j < i → byteAt b (768+j) = a j

def fillBytes (v : Nat) : Nat → Nat → Block → Block
  | 0,_,b => b
  | n+1,i,b => fillBytes v n (i+1) (b.set (768+i) v.toUInt8)

theorem fillRun (a : Nat → Nat) (n v : Nat) (hn : n ≤ 320) (hv : v < 256)
    (fuel i : Nat) (endAt : fuel+i = n) (f : FixedState m sb s b)
    (li : s.locals 2 = some (.int u64 i)) (done : Filled a i b)
    (range : ∀ j, i ≤ j → j < n → a j = v) :
    ∃ t x, ExS Gen.prog s (fillLoop n v) .normal t ∧ FixedState m sb t x ∧
      Filled a n x ∧ x.take 768 = b.take 768 ∧ x = fillBytes v fuel i b := by
  induction fuel generalizing i s b with
  | zero =>
    have eq : i = n := by omega
    subst i
    have g := EvE.bin (p := Gen.prog) (s := s) (EvE.var li)
      (EvE.cast (EvE.const _) (u32_u64_cast n (by omega))) (bin_u64_lt n n)
    rw [decide_eq_false (by omega : ¬ n < n)] at g
    exact ⟨s,b,ExS.loop_brk (ExS.ite g (truthy_boolVal false) ExS.brk),f,done,rfl,rfl⟩
  | succ fuel ih =>
    have lt : i < n := by omega
    have g := EvE.bin (p := Gen.prog) (s := s) (EvE.var li)
      (EvE.cast (EvE.const _) (u32_u64_cast n (by omega))) (bin_u64_lt i n)
    rw [decide_eq_true lt] at g
    let y := b.set (768+i) v.toUInt8
    let u := {s with mem := s.mem.upd sb y}
    have size := f.size
    have fit : 768+i < b.length := by omega
    have fu : FixedState m sb (setL u 2 (.int u64 (i+1))) y := by
      refine ⟨?_,by simp [y,size],f.ro,f.l⟩
      change s.mem.upd sb y = _
      rw [f.mem]
      funext j
      by_cases eq : j = sb
      · subst j; simp
      · simp [eq]
    have dy : Filled a (i+1) y := by
      intro j hj
      by_cases e : j = i
      · subst j
        simp [y,byteAt,List.getD,List.getElem?_set_self fit,range i (by omega) lt,
          Nat.toUInt8,Nat.mod_eq_of_lt hv]
      · simpa [y,byteAt,List.getD,List.getElem?_set,Ne.symm e] using done j (by omega)
    obtain ⟨t,x,loop,ft,dx,hx,ex⟩ := ih (i+1) (by omega) fu rfl dy
      (fun j hj => range j (by omega))
    refine ⟨t,x,?_,ft,dx,hx.trans (List.take_set_of_le (by omega)),ex⟩
    refine ExS.loop_next (s1 := u) (ExS.ite g (truthy_boolVal true)
      (ExS.store (EvE.index (addr f.l f.ms 768 (by omega)) (EvE.var li) ?_)
        (EvE.cast (EvE.const _) (u32_u8_cast _ hv)) f.ro (gif_store_u8_set _ _ _ f.ms _ _ fit hv)))
      (Or.inl rfl) (ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var li) (cast64 _ (by omega)))
        (EvE.const _) (bin_u64_add i 1 (by omega))) (cast64 _ (by omega)))) loop
    simpa using (ptrAddN_ok (o := 768) (k := i) f.ms (by omega))

theorem fill (a : Nat → Nat) (i n v : Nat) (hi : i ≤ n) (hn : n ≤ 320) (hv : v < 256)
    (f : FixedState m sb s b) (done : Filled a i b)
    (range : ∀ j, i ≤ j → j < n → a j = v) :
    ∃ t x, ExS Gen.prog s (fillStmt i n v) .normal t ∧ FixedState m sb t x ∧
      Filled a n x ∧ x.take 768 = b.take 768 ∧ x = fillBytes v (n-i) i b := by
  have fu : FixedState m sb (setL s 2 (.int u64 i)) b := ⟨f.mem,f.size,f.ro,f.l⟩
  obtain ⟨t,x,loop,post⟩ := fillRun a n v hn hv (n-i) i (by omega) fu rfl done range
  exact ⟨t,x,ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast i (by omega)))) loop,post⟩
end NANO.C.Proofs.Inflate.Build
