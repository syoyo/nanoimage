import NANO.C.Proofs.NiAdler

namespace NANO.C.Proofs.Inflate
open NANO NANO.C
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

def zHeader (d : Block) : Prop :=
  6 ≤ d.length ∧ byteAt d 0 &&& 15 = 8 ∧ byteAt d 0 / 16 ≤ 7 ∧
    (byteAt d 0 * 256 + byteAt d 1) % 31 = 0 ∧ byteAt d 1 &&& 32 = 0

def trailer (d : Block) : Nat :=
  ((byteAt d (d.length-4) * 2^24) % 2^32 ||| (byteAt d (d.length-3) * 2^16) % 2^32 |||
    (byteAt d (d.length-2) * 2^8) % 2^32 ||| byteAt d (d.length-1))

def checksum (p : Block) := (Adler32.Native.adler32 1 (NiZlib.listToByteArray p)).toNat

def zStatus (d p : Block) (raw : Nat) : Nat :=
  if d.length < 6 then 1 else
  if byteAt d 0 &&& 15 ≠ 8 ∨ byteAt d 0 / 16 > 7 then 3 else
  if (byteAt d 0 * 256 + byteAt d 1) % 31 ≠ 0 then 3 else
  if byteAt d 1 &&& 32 ≠ 0 then 3 else
  if raw ≠ 0 then raw else
  if checksum p ≠ trailer d then 4 else 0

private theorem pos {s : State} {bd : Nat} {d : Block}
    (m : s.mem bd = some d) (l : s.locals 0 = some (.ptr bd 0))
    (i : Nat) (hi : i ≤ d.length) (small : i < 2147483648) :
    EvE Gen.prog s (.index (.var 0) (.const (.int i32 i)) 1) (.ptr bd i) := by
  refine EvE.index (EvE.var l) (EvE.const _) ?_
  simp [i32,ptrAdd,m,toInt_i32_small small,hi]

private def lastByte (k : Nat) : Expr :=
  .cast u32 (.load (.int u8) (.index (.var 0)
    (.bin .sub (some u64) (.var 1) (.cast u64 (.const (.int u32 k)))) 1))

private theorem lastEv {s : State} {bd : Nat} {d : Block}
    (m : s.mem bd = some d) (l : s.locals 0 = some (.ptr bd 0))
    (n : s.locals 1 = some (.int u64 d.length)) (big : 6 ≤ d.length)
    (k : Nat) (hk : 0 < k) (kle : k ≤ 4) :
    EvE Gen.prog s (lastByte k) (.int u32 (byteAt d (d.length-k))) := by
  have idx := EvE.bin (p := Gen.prog) (s := s) (EvE.var n)
    (EvE.cast (EvE.const _) (u32_u64_cast k (by omega))) (bin_u64_sub d.length k (by omega))
  exact EvE.cast (EvE.load (EvE.index (EvE.var l) idx (ptrAddN_ok m (by omega)))
    (load_byte_at _ _ _ m _ (by omega))) (gif_cast_u8_u32 _ (byteAt_lt ..))

private def trailerExpr : Expr :=
  .bin .bor (some u32) (.bin .bor (some u32) (.bin .bor (some u32)
    (.bin .shl (some u32) (lastByte 4) (.const (.int u32 24)))
    (.bin .shl (some u32) (lastByte 3) (.const (.int u32 16))))
    (.bin .shl (some u32) (lastByte 2) (.const (.int u32 8)))) (lastByte 1)

private theorem trailerEv {s : State} {bd : Nat} {d : Block}
    (m : s.mem bd = some d) (l : s.locals 0 = some (.ptr bd 0))
    (n : s.locals 1 = some (.int u64 d.length)) (big : 6 ≤ d.length) :
    EvE Gen.prog s trailerExpr (.int u32 (trailer d)) := by
  have x := lastEv m l n big
  exact EvE.bin (EvE.bin (EvE.bin
    (EvE.bin (x 4 (by decide) (by decide)) (EvE.const _) (gif_bin_u32_shl _ 24 (by decide)))
    (EvE.bin (x 3 (by decide) (by decide)) (EvE.const _) (gif_bin_u32_shl _ 16 (by decide))) rfl)
    (EvE.bin (x 2 (by decide) (by decide)) (EvE.const _) (gif_bin_u32_shl _ 8 (by decide))) rfl)
    (x 1 (by decide) (by decide)) rfl

private theorem shr4 (x : Nat) (small : x < 256) :
    evalBin .shr (some i32) (.int i32 x) (.int u32 4) = .ok (.int i32 (x / 16)) := by
  exact bin_shr_i32 (x := x) (k := 4) (by omega) (by decide)

private def methodExpr : Expr :=
  .lor (.bin .ne (some u32) (.bin .band (some u32) (.cast u32 (.var 6)) (.const (.int u32 15)))
    (.const (.int u32 8)))
    (.bin .gt (some u32) (.cast u32 (.bin .shr (some i32) (.cast i32 (.var 6)) (.const (.int u32 4))))
      (.const (.int u32 7)))

private theorem methodEv {s : State} {x : Nat} (l : s.locals 6 = some (.int u8 x))
    (small : x < 256) :
    EvE Gen.prog s methodExpr (boolVal (decide (x &&& 15 ≠ 8 ∨ x / 16 > 7))) := by
  have a := EvE.bin (p := Gen.prog) (s := s)
    (EvE.bin (EvE.cast (EvE.var l) (gif_cast_u8_u32 _ small)) (EvE.const _) (bin_u32_band x 15))
    (EvE.const _) (bin_u32_ne _ 8)
  by_cases bad : x &&& 15 ≠ 8
  · rw [decide_eq_true bad] at a
    rw [decide_eq_true (Or.inl bad : x &&& 15 ≠ 8 ∨ x / 16 > 7)]
    exact EvE.lor_true a (truthy_boolVal true)
  rw [decide_eq_false bad] at a
  have eq : decide (x &&& 15 ≠ 8 ∨ x / 16 > 7) = decide (x / 16 > 7) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,or_iff_right bad]
  rw [eq]
  exact EvE.lor_false a (truthy_boolVal false)
    (EvE.bin (EvE.cast (EvE.bin (EvE.cast (EvE.var l) (gif_cast_u8_i32 _ small))
      (EvE.const _) (shr4 x small)) (cast_u32_i32 _ (by omega)))
      (EvE.const _) (bin_u32_gt _ 7)) (truthy_boolVal _)


private def checkExpr : Expr :=
  .bin .ne (some u32) (.bin .mod (some u32)
    (.bin .add (some u32) (.bin .shl (some u32) (.cast u32 (.var 6)) (.const (.int u32 8)))
      (.cast u32 (.var 7))) (.const (.int u32 31))) (.const (.int u32 0))

private theorem checkEv {s : State} {x y : Nat}
    (lx : s.locals 6 = some (.int u8 x)) (ly : s.locals 7 = some (.int u8 y))
    (hx : x < 256) (hy : y < 256) :
    EvE Gen.prog s checkExpr (boolVal (decide ((x*256+y)%31 ≠ 0))) := by
  have shift := gif_bin_u32_shl x 8 (by decide)
  rw [Nat.mod_eq_of_lt (by omega : x * 2^8 < 4294967296)] at shift
  have sum := EvE.bin (p := Gen.prog) (s := s)
    (EvE.bin (EvE.cast (EvE.var lx) (gif_cast_u8_u32 x hx)) (EvE.const _) shift)
    (EvE.cast (EvE.var ly) (gif_cast_u8_u32 y hy)) (gif_bin_u32_add (x*256) y (by omega))
  exact EvE.bin (EvE.bin sum (EvE.const _) (show evalBin .mod (some u32) (.int u32 (x*256+y))
    (.int u32 31) = .ok (.int u32 ((x*256+y)%31)) from rfl)) (EvE.const _) (bin_u32_ne _ 0)

def streamState (m : Mem) (bd start n out cap word work : Nat) : State :=
  ⟨frameLocals [0,1,2,3,4,5]
    [.ptr bd start,.int u64 n,.ptr out 0,.int u64 cap,.ptr word 0,.ptr work 0],m,false⟩

/-- The raw payload is a bounded subrange of the same input block.
    An invalid zlib header never requires a DEFLATE execution. -/
theorem ni_inflate_zlib_exs (m : Mem) (bd out cap word work : Nat) (d p : Block) (code : Nat) (P : Mem → Prop)
    (md : m bd = some d) (sz : d.length < 2^64)
    (raw : zHeader d → ∃ v, ExS Gen.prog (streamState m bd 2 (d.length-6) out cap word work)
      Gen.ni_inflate_raw.body (.ret (some (.int i32 code))) v ∧ code < 2^31 ∧
      (code = 0 → v.mem bd = some d ∧ (∃ tail, v.mem out = some (p ++ tail)) ∧
        p.length < 2^64 ∧ load v.mem (.int u64) (.ptr word 0) = .ok (.int u64 p.length) ∧ P v.mem)) :
    ∃ t, ExS Gen.prog (streamState m bd 0 d.length out cap word work)
      Gen.ni_inflate_zlib.body (.ret (some (.int i32 (zStatus d p code)))) t ∧
      (¬ zHeader d → t.mem = m) ∧
      (zStatus d p code = 0 → (∃ tail, t.mem out = some (p ++ tail)) ∧
        load t.mem (.int u64) (.ptr word 0) = .ok (.int u64 p.length) ∧ P t.mem) := by
  let s := streamState m bd 0 d.length out cap word work
  have l0 : s.locals 0 = some (.ptr bd 0) := rfl
  have l1 : s.locals 1 = some (.int u64 d.length) := rfl
  have guard := EvE.bin (p := Gen.prog) (s := s) (EvE.var l1)
    (EvE.cast (EvE.const _) (u32_u64_cast 6 (by decide))) (bin_u64_lt d.length 6)
  unfold zStatus
  by_cases short : d.length < 6
  · rw [ite_eq_left short]
    rw [decide_eq_true short] at guard
    exact ⟨s,ExS.seq_ret (ExS.ite guard (truthy_boolVal true) (ExS.ret (EvE.const _))),
      fun _ => rfl,by intro eq; contradiction⟩
  rw [ite_eq_right short]
  rw [decide_eq_false short] at guard
  let x := byteAt d 0
  let y := byteAt d 1
  let a := {s with locals := s.locals.upd 6 (.int u8 x)}
  let b := {a with locals := a.locals.upd 7 (.int u8 y)}
  have first := EvE.load (pos (s := s) md l0 0 (by omega) (by decide)) (load_byte_at _ _ _ md 0 (by omega))
  have second := EvE.load (pos (s := a) md rfl 1 (by omega) (by decide)) (load_byte_at _ _ _ md 1 (by omega))
  have lx : b.locals 6 = some (.int u8 x) := rfl
  have ly : b.locals 7 = some (.int u8 y) := rfl
  have meth := methodEv (s := b) lx (byteAt_lt ..)
  have check := checkEv (s := b) lx ly (byteAt_lt ..) (byteAt_lt ..)
  have dict := EvE.bin (p := Gen.prog) (s := b)
    (EvE.bin (EvE.cast (EvE.var ly) (gif_cast_u8_u32 y (byteAt_lt ..)))
      (EvE.const _) (bin_u32_band y 32)) (EvE.const _) (bin_u32_ne _ 0)
  by_cases bad : x &&& 15 ≠ 8 ∨ x / 16 > 7
  · rw [ite_eq_left bad]
    rw [decide_eq_true bad] at meth
    refine ⟨b,?_,fun _ => rfl,by intro eq; contradiction⟩
    exact ExS.seq (ExS.ite guard (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.set first) (ExS.seq (ExS.set second)
        (ExS.seq_ret (ExS.ite meth (truthy_boolVal true) (ExS.ret (EvE.const _))))))
  rw [ite_eq_right bad]
  rw [decide_eq_false bad] at meth
  by_cases invalid : (x*256+y)%31 ≠ 0
  · rw [ite_eq_left invalid]
    rw [decide_eq_true invalid] at check
    refine ⟨b,?_,fun _ => rfl,by intro eq; contradiction⟩
    exact ExS.seq (ExS.ite guard (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.set first) (ExS.seq (ExS.set second)
        (ExS.seq (ExS.ite meth (truthy_boolVal false) ExS.skip)
          (ExS.seq_ret (ExS.ite check (truthy_boolVal true) (ExS.ret (EvE.const _)))))))
  rw [ite_eq_right invalid]
  rw [decide_eq_false invalid] at check
  by_cases preset : y &&& 32 ≠ 0
  · rw [ite_eq_left preset]
    rw [decide_eq_true preset] at dict
    refine ⟨b,?_,fun _ => rfl,by intro eq; contradiction⟩
    exact ExS.seq (ExS.ite guard (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.set first) (ExS.seq (ExS.set second)
        (ExS.seq (ExS.ite meth (truthy_boolVal false) ExS.skip)
          (ExS.seq (ExS.ite check (truthy_boolVal false) ExS.skip)
            (ExS.seq_ret (ExS.ite dict (truthy_boolVal true) (ExS.ret (EvE.const _))))))))
  rw [ite_eq_right preset]
  rw [decide_eq_false preset] at dict
  have header : zHeader d := by
    change 6 ≤ d.length ∧ x &&& 15 = 8 ∧ x / 16 ≤ 7 ∧ (x*256+y)%31 = 0 ∧ y &&& 32 = 0
    omega
  obtain ⟨v,run,small,ok⟩ := raw header
  have args : EvArgs Gen.prog b
      [.index (.var 0) (.const (.int i32 2)) 1,
       .bin .sub (some u64) (.var 1) (.cast u64 (.const (.int u32 6))),
       .var 2,.var 3,.var 4,.var 5]
      [.ptr bd 2,.int u64 (d.length-6),.ptr out 0,.int u64 cap,.ptr word 0,.ptr work 0] := by
    refine EvArgs.cons (pos md rfl 2 (by omega) (by decide)) (EvArgs.cons
      (EvE.bin (EvE.var rfl) (EvE.cast (EvE.const _) (u32_u64_cast 6 (by decide)))
        (bin_u64_sub d.length 6 (by omega))) ?_)
    repeat' first | exact EvArgs.nil | refine EvArgs.cons (EvE.var rfl) ?_
  have call := ExS.call_dst (d := 9) args (show Gen.prog 66 = some Gen.ni_inflate_raw from rfl) rfl run
  let c := {b with mem := v.mem,locals := b.locals.upd 9 (.int i32 code)}
  have loc : c.locals 9 = some (.int i32 code) := rfl
  have test := EvE.bin (p := Gen.prog) (s := c) (EvE.var loc) (EvE.const _) (bin_i32_ne code 0)
  by_cases fail : code ≠ 0
  · rw [ite_eq_left fail]
    have nz : i32.toInt code ≠ i32.toInt 0 := by
      rw [toInt_i32_small small,toInt_i32_small (by decide : 0 < 2147483648)]
      omega
    rw [decide_eq_true nz] at test
    refine ⟨c,?_,fun h => absurd header h,fun e => absurd e fail⟩
    exact ExS.seq (ExS.ite guard (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.set first) (ExS.seq (ExS.set second)
        (ExS.seq (ExS.ite meth (truthy_boolVal false) ExS.skip)
          (ExS.seq (ExS.ite check (truthy_boolVal false) ExS.skip)
            (ExS.seq (ExS.ite dict (truthy_boolVal false) ExS.skip)
              (ExS.seq call (ExS.seq_ret (ExS.ite test (truthy_boolVal true) (ExS.ret (EvE.var loc))))))))))
  rw [ite_eq_right fail]
  have zero : code = 0 := by omega
  rw [decide_eq_false (by simp [zero] : ¬ i32.toInt code ≠ i32.toInt 0)] at test
  obtain ⟨input,⟨tail,output⟩,len,wordVal,post⟩ := ok zero
  let z := {c with locals := c.locals.upd 8 (.int u32 (trailer d))}
  have tr := trailerEv (s := c) input rfl rfl (by omega)
  obtain ⟨u,adler,_⟩ := Adler.ni_adler32_prefix v.mem out p tail true output len
  have aa : EvArgs Gen.prog z [.var 2,.load (.int u64) (.var 4)] [.ptr out 0,.int u64 p.length] :=
    EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.load (EvE.var rfl) wordVal) EvArgs.nil)
  have verify := EvE.bin (EvE.call aa (show Gen.prog 67 = some Gen.ni_adler32 from rfl) rfl adler)
    (EvE.var (show z.locals 8 = some (.int u32 (trailer d)) from rfl))
    (bin_u32_ne (checksum p) (trailer d))
  refine ⟨z,?_,fun h => absurd header h,fun _ => ⟨⟨tail,output⟩,wordVal,post⟩⟩
  refine ExS.seq (ExS.ite guard (truthy_boolVal false) ExS.skip)
    (ExS.seq (ExS.set first) (ExS.seq (ExS.set second)
      (ExS.seq (ExS.ite meth (truthy_boolVal false) ExS.skip)
        (ExS.seq (ExS.ite check (truthy_boolVal false) ExS.skip)
          (ExS.seq (ExS.ite dict (truthy_boolVal false) ExS.skip)
            (ExS.seq call (ExS.seq (ExS.ite test (truthy_boolVal false) ExS.skip)
              (ExS.seq (ExS.set tr) ?_))))))))
  split
  · rename_i mismatch
    rw [decide_eq_true mismatch] at verify
    exact ExS.seq_ret (ExS.ite verify (truthy_boolVal true) (ExS.ret (EvE.const _)))
  · rename_i matchAdler
    rw [decide_eq_false matchAdler] at verify
    exact ExS.seq (ExS.ite verify (truthy_boolVal false) ExS.skip) (ExS.ret (EvE.const _))

end NANO.C.Proofs.Inflate
