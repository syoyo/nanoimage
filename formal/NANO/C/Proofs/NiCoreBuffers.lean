/-
  Refinement proofs for the non-protocol core helpers:
  `ni_zero_bytes`, `ni_copy_bytes`, and `ni_row_add_u8_scalar`.

  All three walk `i = 0 .. n-1` writing one byte at a time into the block at
  `dst`; the copy/row-add sources are separate blocks. The theorems track the
  destination block's first/last-`i` byte facts instead of reconstructing the
  whole list, which keeps the loop invariants small.
-/
import NANO.C.Proofs.NiPngUnfilter

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Byte-level `set` lemmas -/

private theorem byteAt_set_eq (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j = base) :
    byteAt (blk.set base v) j = v.toNat := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_pos (by omega)]
  rfl

private theorem byteAt_set_ne (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j ≠ base) :
    byteAt (blk.set base v) j = byteAt blk j := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_neg (by omega)]
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hj]

private theorem ev_cast_u64_u32_zero {s : State} :
    EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))
      (.int ⟨64, false⟩ 0) :=
  EvE.cast (EvE.const (v := .int ⟨32, false⟩ 0)) (by
    simp [evalCast, IntTy.modulus])

/-! ### `ni_zero_bytes` -/

/-- Loop invariant: the destination block has zeros in `[0, i)` and still
    matches the original block from `i` on; other blocks are untouched. -/
private def ZeroInv (m : Mem) (bd : Nat) (d : List UInt8) (i : Nat)
    (blk : List UInt8) (s : State) : Prop :=
  s.mem bd = some blk ∧ blk.length = d.length ∧
  (∀ b, b ≠ bd → s.mem b = m b) ∧
  (∀ j, j < i → byteAt blk j = 0) ∧
  (∀ j, i ≤ j → j < d.length → byteAt blk j = byteAt d j)

theorem ni_zero_bytes_loop_exs (m : Mem) (bd n : Nat) (d : List UInt8)
    (hm : m bd = some d) (hd64 : d.length < 2 ^ 64) (hn : n ≤ d.length) :
    ∀ (k i : Nat) (s : State) (blk : List UInt8), n - i = k → i ≤ n →
      s.locals 0 = some (.ptr bd 0) →
      s.locals 1 = some (.int ⟨64, false⟩ n) →
      s.locals 2 = some (.int ⟨64, false⟩ i) →
      ZeroInv m bd d i blk s → s.ro = false →
      ∃ s' blk', ExS Gen.prog s Gen.ni_zero_bytes_loop0 .normal s' ∧
        ZeroInv m bd d n blk' s' ∧
        s'.locals 2 = some (.int ⟨64, false⟩ n) ∧ s'.ro = false := by
  intro k
  induction k with
  | zero =>
      intro i s blk hk hi hl0 hl1 hl2 hinv hro
      have hieq : i = n := by omega
      subst i
      have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 2) (.var 1))
          (boolVal false) := by
        have h := ev_u64_lt (EvE.var hl2) (EvE.var hl1)
        simpa using h
      have hbody : ExS Gen.prog s
          (.ite (.bin .lt (some ⟨64, false⟩) (.var 2) (.var 1))
            (.store (.int ⟨8, false⟩) (.index (.var 0) (.var 2) 1)
              (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .brk)
          .brk s :=
        ExS.ite hcond (truthy_boolVal false) ExS.brk
      have hloop : ExS Gen.prog s Gen.ni_zero_bytes_loop0 .normal s := by
        unfold Gen.ni_zero_bytes_loop0
        exact ExS.loop_brk hbody
      exact ⟨s, blk, hloop, hinv, hl2, hro⟩
  | succ k ih =>
      intro i s blk hk hi hl0 hl1 hl2 hinv hro
      obtain ⟨hmemB, hlen, hout, hzero, htail⟩ := hinv
      have hilt : i < n := by omega
      have hiD : i < blk.length := by rw [hlen]; omega
      have hidx : EvE Gen.prog s (.index (.var 0) (.var 2) 1) (.ptr bd i) := by
        refine EvE.index (EvE.var hl0) (EvE.var hl2) ?_
        simpa using (ptrAddN_ok' hmemB (by omega : 0 + i * 1 ≤ blk.length))
      have hval : EvE Gen.prog s
          (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0))) (.int ⟨8, false⟩ 0) :=
        ev_cast_u8_u32_small (by decide) (EvE.const (v := .int ⟨32, false⟩ 0))
      have hv0 : (0 : Nat).toUInt8 = (0 : UInt8) := by
        apply UInt8.ext
        simp
      have hstore : store s.mem (.int ⟨8, false⟩) (.ptr bd i) (.int ⟨8, false⟩ 0) =
          .ok (s.mem.upd bd (blk.set i 0)) := by
        rw [store_u8_set s.mem bd i blk hmemB hiD 0 (by decide), hv0]
      have hstepStore : ExS Gen.prog s
          (.store (.int ⟨8, false⟩) (.index (.var 0) (.var 2) 1)
            (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
          { s with mem := s.mem.upd bd (blk.set i 0) } :=
        ExS.store hidx hval hro hstore
      have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 2) (.var 1))
          (boolVal true) := by
        have h := ev_u64_lt (EvE.var hl2) (EvE.var hl1)
        simpa [hilt] using h
      let blk' : List UInt8 := blk.set i 0
      let s1 : State := { s with mem := s.mem.upd bd blk' }
      have hbody : ExS Gen.prog s
          (.ite (.bin .lt (some ⟨64, false⟩) (.var 2) (.var 1))
            (.store (.int ⟨8, false⟩) (.index (.var 0) (.var 2) 1)
              (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .brk)
          .normal s1 :=
        ExS.ite hcond (truthy_boolVal true) (by simpa [s1, blk'] using hstepStore)
      have hsetExpr : EvE Gen.prog s1
          (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 2)) (.const (.int ⟨64, false⟩ 1))))
          (.int ⟨64, false⟩ (i + 1)) := by
        have hc : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.var 2)) (.int ⟨64, false⟩ i) :=
          ev_cast_u64_self (by omega) (by simp [s1, hl2])
        have ha := ev_u64_add hc (EvE.const (v := .int ⟨64, false⟩ 1)) (by omega)
        exact EvE.cast ha (by
          simp [evalCast, IntTy.u64, IntTy.modulus, IntTy.wrap]
          omega)
      have hstep : ExS Gen.prog s1
          (.set 2 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 2)) (.const (.int ⟨64, false⟩ 1)))))
          .normal { s1 with locals := s1.locals.upd 2 (.int ⟨64, false⟩ (i + 1)) } :=
        ExS.set hsetExpr
      let s2 : State := { s1 with locals := s1.locals.upd 2 (.int ⟨64, false⟩ (i + 1)) }
      have hmem2 : s2.mem bd = some blk' := by simp [s2, s1, blk']
      have hlen2 : blk'.length = d.length := by simp [blk', hlen]
      have hout2 : ∀ b, b ≠ bd → s2.mem b = m b := by
        intro b hb
        simp [s2, s1, Mem.upd, hb, hout b hb]
      have hzero2 : ∀ j, j < i + 1 → byteAt blk' j = 0 := by
        intro j hj
        by_cases hji : j = i
        · subst j
          have heq := byteAt_set_eq blk i i (0 : UInt8) hiD rfl
          simpa [blk'] using heq
        · have hjlt : j < i := by omega
          have hjB : j < blk.length := by rw [hlen]; omega
          have hne := byteAt_set_ne blk i j (0 : UInt8) hjB hji
          rw [show byteAt blk' j = byteAt blk j from hne]
          exact hzero j hjlt
      have htail2 : ∀ j, i + 1 ≤ j → j < d.length → byteAt blk' j = byteAt d j := by
        intro j hge hjd
        have hne : j ≠ i := by omega
        have hjB : j < blk.length := by rw [hlen]; exact hjd
        have hset := byteAt_set_ne blk i j (0 : UInt8) hjB hne
        rw [show byteAt blk' j = byteAt blk j from hset]
        exact htail j (by omega) hjd
      have hinv2 : ZeroInv m bd d (i + 1) blk' s2 :=
        ⟨hmem2, hlen2, hout2, hzero2, htail2⟩
      have hl0' : s2.locals 0 = some (.ptr bd 0) := by simp [s2, s1, hl0]
      have hl1' : s2.locals 1 = some (.int ⟨64, false⟩ n) := by simp [s2, s1, hl1]
      have hl2' : s2.locals 2 = some (.int ⟨64, false⟩ (i + 1)) := by simp [s2]
      have hro2 : s2.ro = false := by simp [s2, s1, hro]
      obtain ⟨s', blk'', hrec, hinv', hl2F, hroF⟩ :=
        ih (i + 1) s2 blk' (by omega) (by omega) hl0' hl1' hl2' hinv2 hro2
      refine ⟨s', blk'', ?_, hinv', hl2F, hroF⟩
      unfold Gen.ni_zero_bytes_loop0
      exact ExS.loop_next hbody (Or.inl rfl) hstep
        (by simpa [Gen.ni_zero_bytes_loop0] using hrec)

/-- `ni_zero_bytes` zeroes the first `n` bytes of the block at `dst`, leaves the
    tail unchanged, and touches no other block. -/
theorem ni_zero_bytes_exs (m : Mem) (bd n : Nat) (d : List UInt8)
    (hm : m bd = some d) (hd64 : d.length < 2 ^ 64) (hn : n ≤ d.length)
    (ro : Bool) (hro : ro = false) :
    ∃ s' blk', ExS Gen.prog
        ⟨frameLocals [0, 1] [.ptr bd 0, .int ⟨64, false⟩ n], m, ro⟩
        Gen.ni_zero_bytes.body (.ret none) s' ∧
      s'.mem bd = some blk' ∧ blk'.length = d.length ∧
      (∀ j, j < n → byteAt blk' j = 0) ∧
      (∀ j, n ≤ j → j < d.length → byteAt blk' j = byteAt d j) ∧
      (∀ b, b ≠ bd → s'.mem b = m b) ∧ s'.ro = false := by
  let s0 : State := ⟨frameLocals [0, 1] [.ptr bd 0, .int ⟨64, false⟩ n], m, ro⟩
  have h0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have h1 : s0.locals 1 = some (.int ⟨64, false⟩ n) := rfl
  let s1 : State := { s0 with locals := s0.locals.upd 2 (.int ⟨64, false⟩ 0) }
  have hset : ExS Gen.prog s0
      (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s1 :=
    ExS.set (by simpa [s1] using ev_cast_u64_u32_zero (s := s0))
  have hinv0 : ZeroInv m bd d 0 d s1 := by
    refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · simp [s1, s0, hm]
    · intro b hb; simp [s1, s0]
    · intro j hj; omega
    · intro j hj hjd; rfl
  have hro1 : s1.ro = false := by simp [s1, s0, hro]
  have hl0 : s1.locals 0 = some (.ptr bd 0) := by simp [s1, h0]
  have hl1 : s1.locals 1 = some (.int ⟨64, false⟩ n) := by simp [s1, h1]
  have hl2 : s1.locals 2 = some (.int ⟨64, false⟩ 0) := by simp [s1]
  obtain ⟨s', blk', hloop, hinv', hl2F, hroF⟩ :=
    ni_zero_bytes_loop_exs m bd n d hm hd64 hn n 0 s1 d rfl (by omega)
      hl0 hl1 hl2 hinv0 hro1
  obtain ⟨hmemF, hlenF, houtF, hzeroF, htailF⟩ := hinv'
  refine ⟨s', blk', ?_, hmemF, hlenF, hzeroF, htailF, houtF, hroF⟩
  exact ExS.seq (ExS.seq hset hloop) ExS.ret_none

/-! ### `ni_copy_bytes` -/

/-- Loop invariant: the destination block agrees with the source on `[0, i)`
    and with the original destination from `i` on. -/
private def CopyInv (m : Mem) (bd src : Nat) (d sblk : List UInt8) (i : Nat)
    (blk : List UInt8) (s : State) : Prop :=
  s.mem bd = some blk ∧ s.mem src = some sblk ∧ blk.length = d.length ∧
  (∀ b, b ≠ bd → s.mem b = m b) ∧
  (∀ j, j < i → byteAt blk j = byteAt sblk j) ∧
  (∀ j, i ≤ j → j < d.length → byteAt blk j = byteAt d j)

theorem ni_copy_bytes_loop_exs (m : Mem) (bd src n : Nat) (d sblk : List UInt8)
    (hm : m bd = some d) (hsrc : m src = some sblk) (hne : bd ≠ src)
    (hd64 : d.length < 2 ^ 64) (hnD : n ≤ d.length) (hnS : n ≤ sblk.length) :
    ∀ (k i : Nat) (s : State) (blk : List UInt8), n - i = k → i ≤ n →
      s.locals 0 = some (.ptr bd 0) →
      s.locals 1 = some (.ptr src 0) →
      s.locals 2 = some (.int ⟨64, false⟩ n) →
      s.locals 3 = some (.int ⟨64, false⟩ i) →
      CopyInv m bd src d sblk i blk s → s.ro = false →
      ∃ s' blk', ExS Gen.prog s Gen.ni_copy_bytes_loop0 .normal s' ∧
        CopyInv m bd src d sblk n blk' s' ∧
        s'.locals 3 = some (.int ⟨64, false⟩ n) ∧ s'.ro = false := by
  intro k
  induction k with
  | zero =>
      intro i s blk hk hi hl0 hl1 hl2 hl3 hinv hro
      have hieq : i = n := by omega
      subst i
      have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 2))
          (boolVal false) := by
        have h := ev_u64_lt (EvE.var hl3) (EvE.var hl2)
        simpa using h
      have hbody : ExS Gen.prog s
          (.ite (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 2))
            (.store (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)
              (.load (.int ⟨8, false⟩) (.index (.var 1) (.var 3) 1))) .brk)
          .brk s :=
        ExS.ite hcond (truthy_boolVal false) ExS.brk
      have hloop : ExS Gen.prog s Gen.ni_copy_bytes_loop0 .normal s := by
        unfold Gen.ni_copy_bytes_loop0
        exact ExS.loop_brk hbody
      exact ⟨s, blk, hloop, hinv, hl3, hro⟩
  | succ k ih =>
      intro i s blk hk hi hl0 hl1 hl2 hl3 hinv hro
      obtain ⟨hmemB, hmemS, hlen, hout, hcopy, htail⟩ := hinv
      have hilt : i < n := by omega
      have hiD : i < blk.length := by rw [hlen]; omega
      have hiS : i < sblk.length := by omega
      have hidxD : EvE Gen.prog s (.index (.var 0) (.var 3) 1) (.ptr bd i) := by
        refine EvE.index (EvE.var hl0) (EvE.var hl3) ?_
        simpa using (ptrAddN_ok' hmemB (by omega : 0 + i * 1 ≤ blk.length))
      have hidxS : EvE Gen.prog s (.index (.var 1) (.var 3) 1) (.ptr src i) := by
        refine EvE.index (EvE.var hl1) (EvE.var hl3) ?_
        simpa using (ptrAddN_ok' hmemS (by omega : 0 + i * 1 ≤ sblk.length))
      have hval : EvE Gen.prog s
          (.load (.int ⟨8, false⟩) (.index (.var 1) (.var 3) 1))
          (.int ⟨8, false⟩ (byteAt sblk i)) :=
        EvE.load hidxS (load_u8_block s.mem src i sblk hmemS hiS)
      have hstore : store s.mem (.int ⟨8, false⟩) (.ptr bd i) (.int ⟨8, false⟩ (byteAt sblk i)) =
          .ok (s.mem.upd bd (blk.set i ((byteAt sblk i).toUInt8))) :=
        store_u8_set s.mem bd i blk hmemB hiD (byteAt sblk i) (byteAt_lt sblk i)
      have hstepStore : ExS Gen.prog s
          (.store (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)
            (.load (.int ⟨8, false⟩) (.index (.var 1) (.var 3) 1))) .normal
          { s with mem := s.mem.upd bd (blk.set i ((byteAt sblk i).toUInt8)) } :=
        ExS.store hidxD hval hro hstore
      have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 2))
          (boolVal true) := by
        have h := ev_u64_lt (EvE.var hl3) (EvE.var hl2)
        simpa [hilt] using h
      let blk' : List UInt8 := blk.set i ((byteAt sblk i).toUInt8)
      let s1 : State := { s with mem := s.mem.upd bd blk' }
      have hbody : ExS Gen.prog s
          (.ite (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 2))
            (.store (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)
              (.load (.int ⟨8, false⟩) (.index (.var 1) (.var 3) 1))) .brk)
          .normal s1 :=
        ExS.ite hcond (truthy_boolVal true) (by simpa [s1, blk'] using hstepStore)
      have hsetExpr : EvE Gen.prog s1
          (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 3)) (.const (.int ⟨64, false⟩ 1))))
          (.int ⟨64, false⟩ (i + 1)) := by
        have hc : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ i) :=
          ev_cast_u64_self (by omega) (by simp [s1, hl3])
        have ha := ev_u64_add hc (EvE.const (v := .int ⟨64, false⟩ 1)) (by omega)
        exact EvE.cast ha (by
          simp [evalCast, IntTy.u64, IntTy.modulus, IntTy.wrap]
          omega)
      have hstep : ExS Gen.prog s1
          (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 3)) (.const (.int ⟨64, false⟩ 1)))))
          .normal { s1 with locals := s1.locals.upd 3 (.int ⟨64, false⟩ (i + 1)) } :=
        ExS.set hsetExpr
      let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨64, false⟩ (i + 1)) }
      have hmem2 : s2.mem bd = some blk' := by simp [s2, s1, blk']
      have hmemS2 : s2.mem src = some sblk := by
        simp [s2, s1, Mem.upd, Ne.symm hne, hmemS]
      have hlen2 : blk'.length = d.length := by simp [blk', hlen]
      have hout2 : ∀ b, b ≠ bd → s2.mem b = m b := by
        intro b hb
        simp [s2, s1, Mem.upd, hb, hout b hb]
      have hvNat : ((byteAt sblk i).toUInt8).toNat = byteAt sblk i := by
        simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (byteAt_lt sblk i)]
      have hcopy2 : ∀ j, j < i + 1 → byteAt blk' j = byteAt sblk j := by
        intro j hj
        by_cases hji : j = i
        · subst j
          have heq := byteAt_set_eq blk i i ((byteAt sblk i).toUInt8) hiD rfl
          simpa [blk', hvNat] using heq
        · have hjlt : j < i := by omega
          have hjB : j < blk.length := by rw [hlen]; omega
          have hne' := byteAt_set_ne blk i j ((byteAt sblk i).toUInt8) hjB hji
          rw [show byteAt blk' j = byteAt blk j from hne']
          exact hcopy j hjlt
      have htail2 : ∀ j, i + 1 ≤ j → j < d.length → byteAt blk' j = byteAt d j := by
        intro j hge hjd
        have hne' : j ≠ i := by omega
        have hjB : j < blk.length := by rw [hlen]; exact hjd
        have hset := byteAt_set_ne blk i j ((byteAt sblk i).toUInt8) hjB hne'
        rw [show byteAt blk' j = byteAt blk j from hset]
        exact htail j (by omega) hjd
      have hinv2 : CopyInv m bd src d sblk (i + 1) blk' s2 :=
        ⟨hmem2, hmemS2, hlen2, hout2, hcopy2, htail2⟩
      have hl0' : s2.locals 0 = some (.ptr bd 0) := by simp [s2, s1, hl0]
      have hl1' : s2.locals 1 = some (.ptr src 0) := by simp [s2, s1, hl1]
      have hl2' : s2.locals 2 = some (.int ⟨64, false⟩ n) := by simp [s2, s1, hl2]
      have hl3' : s2.locals 3 = some (.int ⟨64, false⟩ (i + 1)) := by simp [s2]
      have hro2 : s2.ro = false := by simp [s2, s1, hro]
      obtain ⟨s', blk'', hrec, hinv', hl3F, hroF⟩ :=
        ih (i + 1) s2 blk' (by omega) (by omega) hl0' hl1' hl2' hl3' hinv2 hro2
      refine ⟨s', blk'', ?_, hinv', hl3F, hroF⟩
      unfold Gen.ni_copy_bytes_loop0
      exact ExS.loop_next hbody (Or.inl rfl) hstep
        (by simpa [Gen.ni_copy_bytes_loop0] using hrec)

/-- `ni_copy_bytes` copies the first `n` bytes of `src` into `dst`, leaves the
    destination tail unchanged, and touches no other block. -/
theorem ni_copy_bytes_exs (m : Mem) (bd src n : Nat) (d sblk : List UInt8)
    (hm : m bd = some d) (hsrc : m src = some sblk) (hne : bd ≠ src)
    (hd64 : d.length < 2 ^ 64) (hnD : n ≤ d.length) (hnS : n ≤ sblk.length)
    (ro : Bool) (hro : ro = false) :
    ∃ s' blk', ExS Gen.prog
        ⟨frameLocals [0, 1, 2] [.ptr bd 0, .ptr src 0, .int ⟨64, false⟩ n], m, ro⟩
        Gen.ni_copy_bytes.body (.ret none) s' ∧
      s'.mem bd = some blk' ∧ blk'.length = d.length ∧
      (∀ j, j < n → byteAt blk' j = byteAt sblk j) ∧
      (∀ j, n ≤ j → j < d.length → byteAt blk' j = byteAt d j) ∧
      (∀ b, b ≠ bd → s'.mem b = m b) ∧ s'.ro = false := by
  let s0 : State := ⟨frameLocals [0, 1, 2] [.ptr bd 0, .ptr src 0, .int ⟨64, false⟩ n], m, ro⟩
  have h0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have h1 : s0.locals 1 = some (.ptr src 0) := rfl
  have h2 : s0.locals 2 = some (.int ⟨64, false⟩ n) := rfl
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 0) }
  have hset : ExS Gen.prog s0
      (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s1 :=
    ExS.set (by simpa [s1] using ev_cast_u64_u32_zero (s := s0))
  have hinv0 : CopyInv m bd src d sblk 0 d s1 := by
    refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
    · simp [s1, s0, hm]
    · simp [s1, s0, hsrc]
    · intro b hb; simp [s1, s0]
    · intro j hj; omega
    · intro j hj hjd; rfl
  have hro1 : s1.ro = false := by simp [s1, s0, hro]
  have hl0 : s1.locals 0 = some (.ptr bd 0) := by simp [s1, h0]
  have hl1 : s1.locals 1 = some (.ptr src 0) := by simp [s1, h1]
  have hl2 : s1.locals 2 = some (.int ⟨64, false⟩ n) := by simp [s1, h2]
  have hl3 : s1.locals 3 = some (.int ⟨64, false⟩ 0) := by simp [s1]
  obtain ⟨s', blk', hloop, hinv', hl3F, hroF⟩ :=
    ni_copy_bytes_loop_exs m bd src n d sblk hm hsrc hne hd64 hnD hnS
      n 0 s1 d rfl (by omega) hl0 hl1 hl2 hl3 hinv0 hro1
  obtain ⟨hmemF, hmemSF, hlenF, houtF, hcopyF, htailF⟩ := hinv'
  refine ⟨s', blk', ?_, hmemF, hlenF, hcopyF, htailF, houtF, hroF⟩
  exact ExS.seq (ExS.seq hset hloop) ExS.ret_none

/-! ### `ni_row_add_u8_scalar` -/

/-- Loop invariant: the destination block holds `src[i] + prev[i]` (mod 256) on
    `[0, i)` and the original destination from `i` on. -/
private def AddInv (m : Mem) (bd src prev : Nat) (d sblk pblk : List UInt8)
    (i : Nat) (blk : List UInt8) (s : State) : Prop :=
  s.mem bd = some blk ∧ s.mem src = some sblk ∧ s.mem prev = some pblk ∧
  blk.length = d.length ∧
  (∀ b, b ≠ bd → s.mem b = m b) ∧
  (∀ j, j < i → byteAt blk j = (byteAt sblk j + byteAt pblk j) % 256) ∧
  (∀ j, i ≤ j → j < d.length → byteAt blk j = byteAt d j)

theorem ni_row_add_u8_scalar_loop_exs (m : Mem) (bd src prev n : Nat)
    (d sblk pblk : List UInt8) (hm : m bd = some d) (hsrc : m src = some sblk)
    (hprev : m prev = some pblk) (hbdSrc : bd ≠ src) (hbdPrev : bd ≠ prev)
    (hd64 : d.length < 2 ^ 64) (hnD : n ≤ d.length) (hnS : n ≤ sblk.length)
    (hnP : n ≤ pblk.length) :
    ∀ (k i : Nat) (s : State) (blk : List UInt8), n - i = k → i ≤ n →
      s.locals 0 = some (.ptr bd 0) →
      s.locals 1 = some (.ptr src 0) →
      s.locals 2 = some (.ptr prev 0) →
      s.locals 3 = some (.int ⟨64, false⟩ n) →
      s.locals 4 = some (.int ⟨64, false⟩ i) →
      AddInv m bd src prev d sblk pblk i blk s → s.ro = false →
      ∃ s' blk', ExS Gen.prog s Gen.ni_row_add_u8_scalar_loop0 .normal s' ∧
        AddInv m bd src prev d sblk pblk n blk' s' ∧
        s'.locals 4 = some (.int ⟨64, false⟩ n) ∧ s'.ro = false := by
  intro k
  induction k with
  | zero =>
      intro i s blk hk hi hl0 hl1 hl2 hl3 hl4 hinv hro
      have hieq : i = n := by omega
      subst i
      have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 4) (.var 3))
          (boolVal false) := by
        have h := ev_u64_lt (EvE.var hl4) (EvE.var hl3)
        simpa using h
      have hbody : ExS Gen.prog s
          (.ite (.bin .lt (some ⟨64, false⟩) (.var 4) (.var 3))
            (.store (.int ⟨8, false⟩) (.index (.var 0) (.var 4) 1)
              (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
                (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 1) (.var 4) 1)))
                (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 2) (.var 4) 1)))))) .brk)
          .brk s :=
        ExS.ite hcond (truthy_boolVal false) ExS.brk
      have hloop : ExS Gen.prog s Gen.ni_row_add_u8_scalar_loop0 .normal s := by
        unfold Gen.ni_row_add_u8_scalar_loop0
        exact ExS.loop_brk hbody
      exact ⟨s, blk, hloop, hinv, hl4, hro⟩
  | succ k ih =>
      intro i s blk hk hi hl0 hl1 hl2 hl3 hl4 hinv hro
      obtain ⟨hmemB, hmemS, hmemP, hlen, hout, hadd, htail⟩ := hinv
      have hilt : i < n := by omega
      have hiD : i < blk.length := by rw [hlen]; omega
      have hiS : i < sblk.length := by omega
      have hiP : i < pblk.length := by omega
      have hidxD : EvE Gen.prog s (.index (.var 0) (.var 4) 1) (.ptr bd i) := by
        refine EvE.index (EvE.var hl0) (EvE.var hl4) ?_
        simpa using (ptrAddN_ok' hmemB (by omega : 0 + i * 1 ≤ blk.length))
      have hidxS : EvE Gen.prog s (.index (.var 1) (.var 4) 1) (.ptr src i) := by
        refine EvE.index (EvE.var hl1) (EvE.var hl4) ?_
        simpa using (ptrAddN_ok' hmemS (by omega : 0 + i * 1 ≤ sblk.length))
      have hidxP : EvE Gen.prog s (.index (.var 2) (.var 4) 1) (.ptr prev i) := by
        refine EvE.index (EvE.var hl2) (EvE.var hl4) ?_
        simpa using (ptrAddN_ok' hmemP (by omega : 0 + i * 1 ≤ pblk.length))
      have hloadS : EvE Gen.prog s
          (.load (.int ⟨8, false⟩) (.index (.var 1) (.var 4) 1))
          (.int ⟨8, false⟩ (byteAt sblk i)) :=
        EvE.load hidxS (load_u8_block s.mem src i sblk hmemS hiS)
      have hloadP : EvE Gen.prog s
          (.load (.int ⟨8, false⟩) (.index (.var 2) (.var 4) 1))
          (.int ⟨8, false⟩ (byteAt pblk i)) :=
        EvE.load hidxP (load_u8_block s.mem prev i pblk hmemP hiP)
      have hcs := ev_cast_i32_u8_expr (byteAt_lt sblk i) hloadS
      have hcp := ev_cast_i32_u8_expr (byteAt_lt pblk i) hloadP
      have hsum : byteAt sblk i + byteAt pblk i < 2147483648 := by
        have h1 := byteAt_lt sblk i
        have h2 := byteAt_lt pblk i
        omega
      have haddE := ev_i32_add_small hcs hcp (by omega) (by omega) hsum
      have hcv := ev_cast_i32_u8 hsum haddE
      let x : Nat := (byteAt sblk i + byteAt pblk i) % 256
      have hx : x < 256 := Nat.mod_lt _ (by decide)
      have hstore : store s.mem (.int ⟨8, false⟩) (.ptr bd i) (.int ⟨8, false⟩ x) =
          .ok (s.mem.upd bd (blk.set i x.toUInt8)) :=
        store_u8_set s.mem bd i blk hmemB hiD x hx
      have hstepStore : ExS Gen.prog s
          (.store (.int ⟨8, false⟩) (.index (.var 0) (.var 4) 1)
            (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
              (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 1) (.var 4) 1)))
              (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 2) (.var 4) 1)))))) .normal
          { s with mem := s.mem.upd bd (blk.set i x.toUInt8) } := by
        refine ExS.store hidxD ?_ hro hstore
        simpa [x] using hcv
      have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 4) (.var 3))
          (boolVal true) := by
        have h := ev_u64_lt (EvE.var hl4) (EvE.var hl3)
        simpa [hilt] using h
      let blk' : List UInt8 := blk.set i x.toUInt8
      let s1 : State := { s with mem := s.mem.upd bd blk' }
      have hbody : ExS Gen.prog s
          (.ite (.bin .lt (some ⟨64, false⟩) (.var 4) (.var 3))
            (.store (.int ⟨8, false⟩) (.index (.var 0) (.var 4) 1)
              (.cast ⟨8, false⟩ (.bin .add (some ⟨32, true⟩)
                (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 1) (.var 4) 1)))
                (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 2) (.var 4) 1)))))) .brk)
          .normal s1 :=
        ExS.ite hcond (truthy_boolVal true) (by simpa [s1, blk'] using hstepStore)
      have hsetExpr : EvE Gen.prog s1
          (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 4)) (.const (.int ⟨64, false⟩ 1))))
          (.int ⟨64, false⟩ (i + 1)) := by
        have hc : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.var 4)) (.int ⟨64, false⟩ i) :=
          ev_cast_u64_self (by omega) (by simp [s1, hl4])
        have ha := ev_u64_add hc (EvE.const (v := .int ⟨64, false⟩ 1)) (by omega)
        exact EvE.cast ha (by
          simp [evalCast, IntTy.u64, IntTy.modulus, IntTy.wrap]
          omega)
      have hstep : ExS Gen.prog s1
          (.set 4 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 4)) (.const (.int ⟨64, false⟩ 1)))))
          .normal { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ (i + 1)) } :=
        ExS.set hsetExpr
      let s2 : State := { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ (i + 1)) }
      have hmem2 : s2.mem bd = some blk' := by simp [s2, s1, blk']
      have hlen2 : blk'.length = d.length := by simp [blk', hlen]
      have hout2 : ∀ b, b ≠ bd → s2.mem b = m b := by
        intro b hb
        simp [s2, s1, Mem.upd, hb, hout b hb]
      have hmemS2 : s2.mem src = some sblk := by
        rw [hout2 src (Ne.symm hbdSrc)]
        exact hsrc
      have hmemP2 : s2.mem prev = some pblk := by
        rw [hout2 prev (Ne.symm hbdPrev)]
        exact hprev
      have hvNat : x.toUInt8.toNat = x := by
        simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hx]
      have hadd2 : ∀ j, j < i + 1 →
          byteAt blk' j = (byteAt sblk j + byteAt pblk j) % 256 := by
        intro j hj
        by_cases hji : j = i
        · subst j
          have heq := byteAt_set_eq blk i i x.toUInt8 hiD rfl
          simpa [blk', hvNat, x] using heq
        · have hjlt : j < i := by omega
          have hjB : j < blk.length := by rw [hlen]; omega
          have hne' := byteAt_set_ne blk i j x.toUInt8 hjB hji
          rw [show byteAt blk' j = byteAt blk j from hne']
          exact hadd j hjlt
      have htail2 : ∀ j, i + 1 ≤ j → j < d.length → byteAt blk' j = byteAt d j := by
        intro j hge hjd
        have hne' : j ≠ i := by omega
        have hjB : j < blk.length := by rw [hlen]; exact hjd
        have hset := byteAt_set_ne blk i j x.toUInt8 hjB hne'
        rw [show byteAt blk' j = byteAt blk j from hset]
        exact htail j (by omega) hjd
      have hinv2 : AddInv m bd src prev d sblk pblk (i + 1) blk' s2 :=
        ⟨hmem2, hmemS2, hmemP2, hlen2, hout2, hadd2, htail2⟩
      have hl0' : s2.locals 0 = some (.ptr bd 0) := by simp [s2, s1, hl0]
      have hl1' : s2.locals 1 = some (.ptr src 0) := by simp [s2, s1, hl1]
      have hl2' : s2.locals 2 = some (.ptr prev 0) := by simp [s2, s1, hl2]
      have hl3' : s2.locals 3 = some (.int ⟨64, false⟩ n) := by simp [s2, s1, hl3]
      have hl4' : s2.locals 4 = some (.int ⟨64, false⟩ (i + 1)) := by simp [s2]
      have hro2 : s2.ro = false := by simp [s2, s1, hro]
      obtain ⟨s', blk'', hrec, hinv', hl4F, hroF⟩ :=
        ih (i + 1) s2 blk' (by omega) (by omega) hl0' hl1' hl2' hl3' hl4' hinv2 hro2
      refine ⟨s', blk'', ?_, hinv', hl4F, hroF⟩
      unfold Gen.ni_row_add_u8_scalar_loop0
      exact ExS.loop_next hbody (Or.inl rfl) hstep
        (by simpa [Gen.ni_row_add_u8_scalar_loop0] using hrec)

/-- `ni_row_add_u8_scalar` writes `(uint8_t)(src[i] + prev[i])` into the first
    `n` bytes of `dst`, leaves the destination tail unchanged, and touches no
    other block. -/
theorem ni_row_add_u8_scalar_exs (m : Mem) (bd src prev n : Nat)
    (d sblk pblk : List UInt8) (hm : m bd = some d) (hsrc : m src = some sblk)
    (hprev : m prev = some pblk) (hbdSrc : bd ≠ src) (hbdPrev : bd ≠ prev)
    (hd64 : d.length < 2 ^ 64) (hnD : n ≤ d.length) (hnS : n ≤ sblk.length)
    (hnP : n ≤ pblk.length) (ro : Bool) (hro : ro = false) :
    ∃ s' blk', ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3]
          [.ptr bd 0, .ptr src 0, .ptr prev 0, .int ⟨64, false⟩ n], m, ro⟩
        Gen.ni_row_add_u8_scalar.body (.ret none) s' ∧
      s'.mem bd = some blk' ∧ blk'.length = d.length ∧
      (∀ j, j < n → byteAt blk' j = (byteAt sblk j + byteAt pblk j) % 256) ∧
      (∀ j, n ≤ j → j < d.length → byteAt blk' j = byteAt d j) ∧
      (∀ b, b ≠ bd → s'.mem b = m b) ∧ s'.ro = false := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .ptr src 0, .ptr prev 0, .int ⟨64, false⟩ n], m, ro⟩
  have h0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have h1 : s0.locals 1 = some (.ptr src 0) := rfl
  have h2 : s0.locals 2 = some (.ptr prev 0) := rfl
  have h3 : s0.locals 3 = some (.int ⟨64, false⟩ n) := rfl
  let s1 : State := { s0 with locals := s0.locals.upd 4 (.int ⟨64, false⟩ 0) }
  have hset : ExS Gen.prog s0
      (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s1 :=
    ExS.set (by simpa [s1] using ev_cast_u64_u32_zero (s := s0))
  have hinv0 : AddInv m bd src prev d sblk pblk 0 d s1 := by
    refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · simp [s1, s0, hm]
    · simp [s1, s0, hsrc]
    · simp [s1, s0, hprev]
    · intro b hb; simp [s1, s0]
    · intro j hj; omega
    · intro j hj hjd; rfl
  have hro1 : s1.ro = false := by simp [s1, s0, hro]
  have hl0 : s1.locals 0 = some (.ptr bd 0) := by simp [s1, h0]
  have hl1 : s1.locals 1 = some (.ptr src 0) := by simp [s1, h1]
  have hl2 : s1.locals 2 = some (.ptr prev 0) := by simp [s1, h2]
  have hl3 : s1.locals 3 = some (.int ⟨64, false⟩ n) := by simp [s1, h3]
  have hl4 : s1.locals 4 = some (.int ⟨64, false⟩ 0) := by simp [s1]
  obtain ⟨s', blk', hloop, hinv', hl4F, hroF⟩ :=
    ni_row_add_u8_scalar_loop_exs m bd src prev n d sblk pblk hm hsrc hprev
      hbdSrc hbdPrev hd64 hnD hnS hnP n 0 s1 d rfl (by omega)
      hl0 hl1 hl2 hl3 hl4 hinv0 hro1
  obtain ⟨hmemF, hmemSF, hmemPF, hlenF, houtF, haddF, htailF⟩ := hinv'
  refine ⟨s', blk', ?_, hmemF, hlenF, haddF, htailF, houtF, hroF⟩
  exact ExS.seq (ExS.seq hset hloop) ExS.ret_none

end NANO.C.Proofs
