import NANO.C.Proofs.NiInflateBits
import NANO.C.Proofs.NiTgaLoad

namespace NANO.C.Proofs.Inflate
open NANO NANO.C
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

/-- Table offsets relative to the scratch suffix beginning at byte 24. -/
structure Table where
  counts : Nat
  symbols : Nat
  cap : Nat

def word16 (r : Block) (base i : Nat) : Nat :=
  decodeLE ((r.drop (base+i*2)).take 2)

def symbol (d r : Block) (tab : Table) :
    Nat → Nat → Nat → Nat → Nat → Bits → Option (Nat × Nat × Bits)
  | 0, _, _, _, _, _ => none
  | fuel+1, len, code, first, index, x => do
    let (v,y) ← readBits d 1 x
    let c := code ||| v
    let count := word16 r tab.counts len
    if c - first < count then
      let idx := index + (c-first)
      if idx ≥ tab.cap then none else some (word16 r tab.symbols idx,v,y)
    else symbol d r tab fuel (len+1) (c*2) ((first+count)*2) (index+count) y

theorem one_bit {d : Block} {x y : Bits} {v : Nat}
    (pos : x.pos ≤ d.length) (cnt : x.count < 32) (buf : x.buf < 2^32)
    (h : readBits d 1 x = some (v,y)) :
    v < 2 ∧ y.pos ≤ d.length ∧ y.count < 32 ∧ y.buf < 2^32 := by
  rw [readBits] at h
  split at h
  · split at h
    · have z : x.count = 0 := by omega
      rw [readBits] at h
      simp only [z,Nat.zero_add,Nat.shiftLeft_zero,show ¬ 8 < 1 by decide,ite_false] at h
      cases h
      have bytel : byteAt d x.pos < 2^32 := by have := byteAt_lt d x.pos; omega
      have := Nat.or_lt_two_pow buf bytel
      simp only
      omega
    contradiction
  cases h
  simp only
  omega

theorem wordSmall (r : Block) (base i : Nat) : word16 r base i < 65536 := by
  unfold word16
  generalize r.drop (base+i*2) = b
  match b with
  | [] => decide
  | [a] => simp [decodeLE]; have := a.toNat_lt; omega
  | a::b::_ =>
    simp [decodeLE]
    have := a.toNat_lt
    have := b.toNat_lt
    omega

private theorem readWord {m : Mem} {sb b v y c p : Nat} {r : Block}
    (ms : m sb = some (scratch b v y c p r)) (base i : Nat)
    (fit : base+i*2+2 ≤ r.length) :
    load m (.int u16) (.ptr sb (24+base+i*2)) = .ok (.int u16 (word16 r base i)) := by
  rw [load_int_some _ _ _ _ _ ms (by have : u16.bytes = 2 := rfl; simp; omega)]
  rw [Nat.add_assoc 24,← List.drop_drop]
  rfl

theorem signed (x : Nat) (sm : x < 2147483648) :
    evalCast i32 (.int i32 x) = .ok (.int i32 x) :=
  by
    change Res.ok (Val.int i32 (i32.wrap (i32.toInt x))) = _
    rw [toInt_i32_small sm]
    have h : (x : Int) < 4294967296 := by omega
    simp [IntTy.wrap,i32,IntTy.modulus,Int.emod_eq_of_lt (Int.natCast_nonneg x) h]

private theorem ar (x : Nat) (sm : x < 2147483648) :
    arith i32 x = .ok (.int i32 x) := by
  refine (arith_i32_small (Int.natCast_nonneg x) (by omega)).trans ?_
  have h : (x : Int) < 4294967296 := by omega
  simp [IntTy.wrap,IntTy.i32,i32,IntTy.modulus,Int.emod_eq_of_lt (Int.natCast_nonneg x) h]

theorem signedAdd (x y : Nat) (sm : x+y < 2147483648) :
    evalBin .add (some i32) (.int i32 x) (.int i32 y) = .ok (.int i32 (x+y)) := by
  rw [bin_i32_add,toInt_i32_small (by omega),toInt_i32_small (by omega),← Int.natCast_add]
  exact ar (x+y) (by omega)

theorem signedSub (x y : Nat) (sm : x < 2147483648) (le : y ≤ x) :
    evalBin .sub (some i32) (.int i32 x) (.int i32 y) = .ok (.int i32 (x-y)) := by
  rw [bin_i32_sub,toInt_i32_small sm,toInt_i32_small (by omega),← Int.ofNat_sub le]
  exact ar (x-y) (by omega)

private theorem double (x : Nat) (sm : x*2 < 2147483648) :
    evalBin .shl (some i32) (.int i32 x) (.int i32 1) = .ok (.int i32 (x*2)) := by
  change (if i32.toInt x < 0 then Res.ub else arith i32 (i32.toInt x * 2)) = _
  rw [toInt_i32_small (by omega : x < 2147483648),ite_eq_right (by omega)]
  rw [show (x : Int) * 2 = ((x*2 : Nat) : Int) by omega]
  exact ar (x*2) (by omega)


private structure SymInv (pre post : Block) (s : State) (d r : Block) (tab : Table)
    (db sb len code first index value sym : Nat) (x : Bits) : Prop where
  input : s.mem db = some (pre ++ d ++ post)
  blk : s.mem sb = some (scratch x.buf value sym x.count x.pos r)
  ro : s.ro = false
  l0 : s.locals 0 = some (.ptr sb 0)
  l1 : s.locals 1 = some (.ptr db pre.length)
  l2 : s.locals 2 = some (.int u64 d.length)
  l3 : s.locals 3 = some (.ptr sb (24+tab.counts))
  l4 : s.locals 4 = some (.ptr sb (24+tab.symbols))
  l5 : s.locals 5 = some (.int u64 tab.cap)
  l6 : s.locals 6 = some (.ptr sb 8)
  l8 : s.locals 8 = some (.int i32 code)
  l9 : s.locals 9 = some (.int i32 first)
  l10 : s.locals 10 = some (.int i32 index)
  l11 : s.locals 11 = some (.int u32 len)
  pos : x.pos ≤ d.length
  cnt : x.count < 32
  buf : x.buf < 2^32
  lower : first ≤ code
  bound : code < 2^len
  base : index ≤ len*65536

private def symRet (n : Nat) : Outcome := .ret (some (.int i32 n))

private theorem symLoop (pre post : Block) (d r : Block) (tab : Table) (db sb sym : Nat)
    (ne : db ≠ sb) (sz : d.length < 2^64)
    (tc : tab.counts+32 ≤ r.length) (ts : tab.symbols+tab.cap*2 ≤ r.length)
    (fuel len code first index value : Nat) (x : Bits) (s : State)
    (steps : fuel+len = 16) (live : 1 ≤ len)
    (iv : SymInv pre post s d r tab db sb len code first index value sym x) :
    ∃ t o, ExS Gen.prog s Gen.ni_inflate_decode_loop0 o t ∧
      match symbol d r tab fuel len code first index x with
      | none => o = .normal ∨ o = symRet 0
      | some (z,v,y) => o = symRet 1 ∧
        t.mem = s.mem.upd sb (scratch y.buf v z y.count y.pos r) := by
  induction fuel generalizing len code first index value x s with
  | zero =>
    have guard := EvE.bin (s := s) (p := Gen.prog) (EvE.var iv.l11) (EvE.const _) (bin_u32_le len 15)
    rw [decide_eq_false (by omega : ¬len ≤ 15)] at guard
    exact ⟨s,.normal,ExS.loop_brk (ExS.ite guard (truthy_boolVal false) ExS.brk),Or.inl rfl⟩
  | succ fuel ih =>
    have le : len ≤ 15 := by omega
    have guard := EvE.bin (s := s) (p := Gen.prog) (EvE.var iv.l11) (EvE.const _) (bin_u32_le len 15)
    rw [decide_eq_true le] at guard
    obtain ⟨u,ok,run,res⟩ := ni_inflate_bits_exs pre post s.mem db sb d 1 value sym r x iv.input iv.blk ne
      sz (by decide) iv.pos iv.cnt iv.buf
    have args : EvArgs Gen.prog s [.var 0,.var 1,.var 2,.const (.int u32 1),.field (.var 0) 4]
        [.ptr sb 0,.ptr db pre.length,.int u64 d.length,.int u32 1,.ptr sb 4] :=
      EvArgs.cons (EvE.var iv.l0) (EvArgs.cons (EvE.var iv.l1)
        (EvArgs.cons (EvE.var iv.l2) (EvArgs.cons (EvE.const _)
          (EvArgs.cons (addr iv.l0 iv.blk 4 (by simp; omega)) EvArgs.nil))))
    have call := ExS.call_dst (d := 7) args
      (show Gen.prog 54 = some Gen.ni_inflate_bits from rfl) rfl
      (by rw [iv.ro]; exact run : ExS Gen.prog
        ⟨frameLocals Gen.ni_inflate_bits.params
          [.ptr sb 0,.ptr db pre.length,.int u64 d.length,.int u32 1,.ptr sb 4],s.mem,s.ro⟩
        Gen.ni_inflate_bits.body (.ret (some (.int i32 ok))) u)
    rw [symbol]
    cases eq : readBits d 1 x with
    | none =>
      rw [eq] at res
      change ok = 0 at res
      subst ok
      let a := {s with mem := u.mem,locals := s.locals.upd 7 (.int i32 0)}
      have nope : EvE Gen.prog a (.un .lnot i32 (.var 7)) (boolVal true) :=
        EvE.un (EvE.var (show a.locals 7 = some (.int i32 0) from rfl)) rfl
      exact ⟨a,symRet 0,ExS.loop_ret (ExS.ite guard (truthy_boolVal true)
        (ExS.seq call (ExS.seq_ret (ExS.ite nope (truthy_boolVal true)
          (ExS.ret (EvE.const _)))))),Or.inr rfl⟩
    | some pair =>
      obtain ⟨v,y⟩ := pair
      rw [eq] at res
      obtain ⟨rfl,mu⟩ := res
      obtain ⟨hv,yp,yc,yb⟩ := one_bit iv.pos iv.cnt iv.buf eq
      let a := {s with mem := u.mem,locals := s.locals.upd 7 (.int i32 1)}
      have keep : EvE Gen.prog a (.un .lnot i32 (.var 7)) (boolVal false) :=
        EvE.un (EvE.var (show a.locals 7 = some (.int i32 1) from rfl)) rfl
      have ma : a.mem sb = some (scratch y.buf v sym y.count y.pos r) := by
        simp only [a,mu,Mem.upd_same]
      have la : a.locals 0 = some (.ptr sb 0) := by simpa [a,Locals.upd] using iv.l0
      have loadV := EvE.load (addr (s := a) la ma 4 (by simp; omega))
        (ld32 ma 4 v (by simp; omega) rfl (by omega))
      have cv : evalCast i32 (.int u32 v) = .ok (.int i32 v) := by
        simp [evalCast,i32,IntTy.modulus,Nat.mod_eq_of_lt (by omega : v < 4294967296)]
      let c := code ||| v
      let count := word16 r tab.counts len
      have cnt := wordSmall r tab.counts len
      have bnd := iv.bound
      have lower := iv.lower
      have base := iv.base
      have pw : 2^len ≤ 2^15 := Nat.pow_le_pow_right (by decide) le
      have hc : c < 2^len := Nat.or_lt_two_pow bnd
        (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide : 2 > 0) live))
      have fc : first ≤ c := Nat.le_trans lower (Nat.left_le_or ..)
      have l8 : a.locals 8 = some (.int i32 code) := by simpa [a,Locals.upd] using iv.l8
      have bor : evalBin .bor (some i32) (.int i32 code) (.int i32 v) = .ok (.int i32 c) := rfl
      have enew := EvE.cast (p := Gen.prog) (s := a)
        (EvE.bin (EvE.cast (EvE.var l8) (signed code (by omega)))
          (EvE.cast (EvE.cast loadV cv) (signed v (by omega))) bor) (signed c (by omega))
      let b := {a with locals := a.locals.upd 8 (.int i32 c)}
      let g := {b with locals := b.locals.upd 12 (.int i32 count)}
      have ct : EvE Gen.prog b (.cast i32 (.load (.int u16) (.index (.var 3) (.var 11) 2)))
          (.int i32 count) := by
        have l3 : b.locals 3 = some (.ptr sb (24+tab.counts)) := by simpa [b,a,Locals.upd] using iv.l3
        have l11 : b.locals 11 = some (.int u32 len) := by simpa [b,a,Locals.upd] using iv.l11
        exact EvE.cast (EvE.load (EvE.index (EvE.var l3) (EvE.var l11) (ptrAddN_ok ma (by simp; omega)))
          (readWord ma tab.counts len (by omega))) (gif_cast_u16_i32 _ cnt)
      have l9 : g.locals 9 = some (.int i32 first) := by simpa [g,b,a,Locals.upd] using iv.l9
      have l10 : g.locals 10 = some (.int i32 index) := by simpa [g,b,a,Locals.upd] using iv.l10
      have l12 : g.locals 12 = some (.int i32 count) := rfl
      have diff := EvE.bin (p := Gen.prog) (s := g) (EvE.var (show g.locals 8 =
        some (.int i32 c) from rfl)) (EvE.var l9) (signedSub c first (by omega) fc)
      have cmp : evalBin .lt (some i32) (.int i32 (c-first)) (.int i32 count) =
          .ok (boolVal (decide (c-first < count))) := by
        rw [bin_i32_lt,toInt_i32_small (by omega),toInt_i32_small (by omega)]
        simp
      have test := EvE.bin diff (EvE.var l12) cmp
      simp only [Bind.bind,Option.bind]
      by_cases hit : c-first < count
      · rw [ite_eq_left hit]
        rw [decide_eq_true hit] at test
        let j := index + (c-first)
        have add := EvE.bin (EvE.var l10) diff (signedAdd index (c-first) (by omega))
        let h := {g with locals := g.locals.upd 13 (.int i32 j)}
        have l5 : h.locals 5 = some (.int u64 tab.cap) := by simpa [h,g,b,a,Locals.upd] using iv.l5
        have l13 : h.locals 13 = some (.int i32 j) := rfl
        have limit := EvE.bin (s := h) (p := Gen.prog)
          (EvE.cast (EvE.var l13) (i32_u64_cast_small j (by omega))) (EvE.var l5) (bin_u64_ge j tab.cap)
        by_cases over : j ≥ tab.cap
        · rw [ite_eq_left over]
          rw [decide_eq_true over] at limit
          refine ⟨h,symRet 0,?_,Or.inr rfl⟩
          exact ExS.loop_ret (ExS.ite guard (truthy_boolVal true) (ExS.seq call
            (ExS.seq (ExS.ite keep (truthy_boolVal false) ExS.skip)
            (ExS.seq (ExS.set enew) (ExS.seq (ExS.set ct) (ExS.seq_ret
            (ExS.ite test (truthy_boolVal true) (ExS.seq (ExS.set add) (ExS.seq_ret
              (ExS.ite limit (truthy_boolVal true) (ExS.ret (EvE.const _))))))))))))
        rw [ite_eq_right over]
        rw [decide_eq_false over] at limit
        let z := word16 r tab.symbols j
        have l4 : h.locals 4 = some (.ptr sb (24+tab.symbols)) := by
          simpa [h,g,b,a,Locals.upd] using iv.l4
        have l6 : h.locals 6 = some (.ptr sb 8) := by simpa [h,g,b,a,Locals.upd] using iv.l6
        have ptr : EvE Gen.prog h (.index (.var 4) (.var 13) 2) (.ptr sb (24+tab.symbols+j*2)) := by
          refine EvE.index (EvE.var l4) (EvE.var l13) ?_
          change ptrAdd a.mem (.ptr sb (24+tab.symbols)) (i32.toInt j * 2) = _
          rw [toInt_i32_small (by omega : j < 2147483648)]
          have fit : 24+tab.symbols+j*2 ≤ (scratch y.buf v sym y.count y.pos r).length := by
            rw [scratch_len]; omega
          simp only [ptrAdd,ma]
          rw [ite_eq_left (by omega)]
          congr 2
        have vr := EvE.cast (EvE.load ptr (readWord ma tab.symbols j (by omega)))
          (gif_cast_u16_i32 _ (wordSmall ..))
        let final := scratch y.buf v z y.count y.pos r
        have st : store h.mem (.int i32) (.ptr sb 8) (.int i32 z) = .ok (s.mem.upd sb final) := by
          have fit : 8+4 ≤ (scratch y.buf v sym y.count y.pos r).length := by simp; omega
          change store a.mem _ _ _ = _
          simp only [store,ite_true,writeBytes,ma,encodeLE_length,show i32.bytes = 4 from rfl,ite_eq_left fit]
          change Res.ok (u.mem.upd sb final) = _
          rw [mu]
          congr 1
          funext k
          by_cases q : k = sb
          · subst k; simp
          · simp [q]
        refine ⟨{h with mem := s.mem.upd sb final},symRet 1,?_,rfl,rfl⟩
        exact ExS.loop_ret (ExS.ite guard (truthy_boolVal true) (ExS.seq call
          (ExS.seq (ExS.ite keep (truthy_boolVal false) ExS.skip)
          (ExS.seq (ExS.set enew) (ExS.seq (ExS.set ct) (ExS.seq_ret
          (ExS.ite test (truthy_boolVal true) (ExS.seq (ExS.set add)
            (ExS.seq (ExS.ite limit (truthy_boolVal false) ExS.skip)
            (ExS.seq (ExS.store (EvE.var l6) vr iv.ro st) (ExS.ret (EvE.const _))))))))))))
      rw [ite_eq_right hit]
      rw [decide_eq_false hit] at test
      let h := {g with locals := g.locals.upd 10 (.int i32 (index+count))}
      let j := {h with locals := h.locals.upd 9 (.int i32 ((first+count)*2))}
      let k := {j with locals := j.locals.upd 8 (.int i32 (c*2))}
      let w := {k with locals := k.locals.upd 11 (.int u32 (len+1))}
      have next : SymInv pre post w d r tab db sb (len+1) (c*2) ((first+count)*2) (index+count) v sym y := by
        refine ⟨?_,ma,iv.ro,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl,yp,yc,yb,by omega,?_,by omega⟩
        · change u.mem db = _
          rw [mu,Mem.upd_ne _ _ ne,iv.input]
        all_goals first | rw [Nat.pow_succ]; omega | simp [w,k,j,h,g,b,a,Locals.upd,iv.l0,iv.l1,iv.l2,iv.l3,iv.l4,iv.l5,iv.l6]
      obtain ⟨t,o,loop,result⟩ := ih _ _ _ _ _ _ _ (by omega) (by omega) next
      refine ⟨t,o,?_,?_⟩
      · refine ExS.loop_next (s1 := k) (s2 := w) (ExS.ite guard (truthy_boolVal true)
          (ExS.seq call (ExS.seq (ExS.ite keep (truthy_boolVal false) ExS.skip)
          (ExS.seq (ExS.set enew) (ExS.seq (ExS.set ct)
          (ExS.seq (ExS.ite test (truthy_boolVal false) ExS.skip) ?_)))))) (Or.inl rfl) ?_ loop
        · have h9 : h.locals 9 = some (.int i32 first) := by simpa [h,Locals.upd] using l9
          have h12 : h.locals 12 = some (.int i32 count) := rfl
          have j8 : j.locals 8 = some (.int i32 c) := rfl
          exact ExS.seq (ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var l10) (signed _ (by omega)))
            (EvE.cast (EvE.var l12) (signed _ (by omega))) (signedAdd _ _ (by omega))) (signed _ (by omega))))
            (ExS.seq (ExS.set (EvE.bin (EvE.bin (EvE.var h9) (EvE.var h12) (signedAdd _ _ (by omega)))
              (EvE.const _) (double _ (by omega))))
              (ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var j8) (signed _ (by omega)))
                (EvE.const _) (double _ (by omega))) (signed _ (by omega)))))
        · have k11 : k.locals 11 = some (.int u32 len) := by simpa [k,j,h,g,b,a,Locals.upd] using iv.l11
          exact ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var k11) (u32_u32_cast _ (by omega)))
            (EvE.const _) (bin_u32_add len 1 (by omega))) (u32_u32_cast _ (by omega)))
      · have same : ∀ blk, w.mem.upd sb blk = s.mem.upd sb blk := by
          intro blk
          change u.mem.upd sb blk = _
          rw [mu]
          funext i
          by_cases e : i = sb
          · subst i; simp
          · simp [e]
        simp only [same] at result
        exact result


/-- The tables are subranges of the bit reader's own scratch storage.
    The output symbol is written at byte 8. No well-formedness premise
    on the contents of the tables is required for execution. -/
theorem ni_inflate_decode_exs (pre post : Block) (d r : Block) (tab : Table) (db sb value sym : Nat)
    (m : Mem) (x : Bits) (ne : db ≠ sb) (sz : d.length < 2^64)
    (tc : tab.counts+32 ≤ r.length) (ts : tab.symbols+tab.cap*2 ≤ r.length)
    (input : m db = some (pre ++ d ++ post))
    (blk : m sb = some (scratch x.buf value sym x.count x.pos r))
    (pos : x.pos ≤ d.length) (cnt : x.count < 32) (buf : x.buf < 2^32) :
    ∃ t code, ExS Gen.prog
      ⟨frameLocals Gen.ni_inflate_decode.params
        [.ptr sb 0,.ptr db pre.length,.int u64 d.length,.ptr sb (24+tab.counts),
         .ptr sb (24+tab.symbols),.int u64 tab.cap,.ptr sb 8],m,false⟩
      Gen.ni_inflate_decode.body (.ret (some (.int i32 code))) t ∧
      match symbol d r tab 15 1 0 0 0 x with
      | none => code = 0
      | some (z,v,y) => code = 1 ∧
          t.mem = m.upd sb (scratch y.buf v z y.count y.pos r) := by
  let l := frameLocals Gen.ni_inflate_decode.params
    [.ptr sb 0,.ptr db pre.length,.int u64 d.length,.ptr sb (24+tab.counts),
      .ptr sb (24+tab.symbols),.int u64 tab.cap,.ptr sb 8]
  let s : State := ⟨((((l.upd 8 (.int i32 0)).upd 9 (.int i32 0)).upd 10 (.int i32 0)).upd 11
    (.int u32 1)),m,false⟩
  have init : SymInv pre post s d r tab db sb 1 0 0 0 value sym x :=
    ⟨input,blk,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,pos,cnt,buf,
      by decide,by decide,by decide⟩
  obtain ⟨t,o,loop,res⟩ := symLoop pre post d r tab db sb sym ne sz tc ts 15 1 0 0 0 value x s rfl
    (by decide) init
  cases eq : symbol d r tab 15 1 0 0 0 x with
  | none =>
    rw [eq] at res
    refine ⟨t,0,?_,rfl⟩
    rcases res with rfl|rfl
    · exact ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.set (EvE.const _))
        (ExS.seq (ExS.set (EvE.const _))
          (ExS.seq (ExS.seq (ExS.set (EvE.const _)) loop) (ExS.ret (EvE.const _)))))
    · exact ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.set (EvE.const _))
        (ExS.seq (ExS.set (EvE.const _)) (ExS.seq_ret (ExS.seq (ExS.set (EvE.const _)) loop))))
  | some pair =>
    obtain ⟨z,v,y⟩ := pair
    rw [eq] at res
    obtain ⟨rfl,mem⟩ := res
    refine ⟨t,1,?_,rfl,mem⟩
    exact ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.set (EvE.const _))
      (ExS.seq (ExS.set (EvE.const _)) (ExS.seq_ret (ExS.seq (ExS.set (EvE.const _)) loop))))

end NANO.C.Proofs.Inflate
