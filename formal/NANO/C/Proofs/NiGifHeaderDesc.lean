/-
  GIF header image-descriptor prefix: the two `ni_read_u16le` calls, the
  packed-flags byte, and the `off += 9` advance.
-/
import NANO.C.Proofs.NiGifHeader
import NANO.C.Mono
import NANO.Gif

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- The 40-byte `ni_gif_info` block written by `ni_gif_header`. -/
def gifInfoBlock (h : GifInfo) : List UInt8 :=
  encodeLE 8 h.outputSize ++ encodeLE 8 h.colorOffset ++
    encodeLE 8 h.colorEntries ++ encodeLE 8 h.dataOffset ++
    encodeLE 2 h.width ++ encodeLE 2 h.height ++
    [h.minCodeSize.toUInt8, h.transparentIndex.toUInt8,
      h.hasTransparent.toUInt8, h.interlaced.toUInt8]

/-- Push a continuation into the rightmost slot of a sequence tree. -/
def seqPush : Stmt → Stmt → Stmt
  | .seq a b, k => .seq a (seqPush b k)
  | a, k => .seq a k

/-- Descriptor prefix of `ni_gif_header_loop1`. -/
def gifDescPrefix : Stmt :=
  (.seq (.set 20 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9)))) (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 8)))) .skip) (.seq (.call (some 17) 0 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1)]) (.seq (.call (some 18) 0 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1)]) (.seq (.set 19 (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) 1))) (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9))))))))))))


/-! ### Generic field stores for a 40-byte `ni_gif_info` block -/

private theorem store_gif_u64 (m : Mem) (ob : Nat) (obl : List UInt8) (hm : m ob = some obl)
    (off v : Nat) (hoff : off + 8 ≤ obl.length) (hv : v < 18446744073709551616) :
    store m (.int ⟨64, false⟩) (.ptr ob off) (.int ⟨64, false⟩ v) =
      .ok (m.upd ob (obl.take off ++ encodeLE 8 v ++ obl.drop (off + 8))) := by
  have hbytes : IntTy.bytes ⟨64, false⟩ = 8 := rfl
  have hlen : (encodeLE 8 v).length = 8 := encodeLE_length 8 v
  simp only [store, writeBytes, hm, hbytes, hlen]
  rw [ite_true, if_pos hoff]

private theorem store_gif_u16 (m : Mem) (ob : Nat) (obl : List UInt8) (hm : m ob = some obl)
    (off v : Nat) (hoff : off + 2 ≤ obl.length) (hv : v < 65536) :
    store m (.int ⟨16, false⟩) (.ptr ob off) (.int ⟨16, false⟩ v) =
      .ok (m.upd ob (obl.take off ++ encodeLE 2 v ++ obl.drop (off + 2))) := by
  have hbytes : IntTy.bytes ⟨16, false⟩ = 2 := rfl
  have hlen : (encodeLE 2 v).length = 2 := encodeLE_length 2 v
  simp only [store, writeBytes, hm, hbytes, hlen]
  rw [ite_true, if_pos hoff]

private theorem store_gif_u8 (m : Mem) (ob : Nat) (obl : List UInt8) (hm : m ob = some obl)
    (off v : Nat) (hoff : off + 1 ≤ obl.length) (hv : v < 256) :
    store m (.int ⟨8, false⟩) (.ptr ob off) (.int ⟨8, false⟩ v) =
      .ok (m.upd ob (obl.take off ++ encodeLE 1 v ++ obl.drop (off + 1))) := by
  have hbytes : IntTy.bytes ⟨8, false⟩ = 1 := rfl
  have hlen : (encodeLE 1 v).length = 1 := encodeLE_length 1 v
  simp only [store, writeBytes, hm, hbytes, hlen]
  rw [ite_true, if_pos hoff]

def gifDescStores : Stmt :=
  (.seq (.store (.int ⟨64, false⟩) (.field (.var 2) 0) (.bin .mul (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 17)) (.cast ⟨64, false⟩ (.var 18))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))) (.seq (.store (.int ⟨64, false⟩) (.field (.var 2) 8) (.var 21)) (.seq (.store (.int ⟨64, false⟩) (.field (.var 2) 16) (.var 22)) (.seq (.store (.int ⟨64, false⟩) (.field (.var 2) 24) (.bin .add (some ⟨64, false⟩) (.var 23) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))) (.seq (.store (.int ⟨16, false⟩) (.field (.var 2) 32) (.var 17)) (.seq (.store (.int ⟨16, false⟩) (.field (.var 2) 34) (.var 18)) (.seq (.store (.int ⟨8, false⟩) (.field (.var 2) 36) (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 23) 1))) (.seq (.store (.int ⟨8, false⟩) (.field (.var 2) 37) (.var 6)) (.seq (.store (.int ⟨8, false⟩) (.field (.var 2) 38) (.cast ⟨8, false⟩ (.var 7))) (.seq (.store (.int ⟨8, false⟩) (.field (.var 2) 39) (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19)) (.const (.int ⟨32, false⟩ 64))) (.const (.int ⟨32, false⟩ 0))))) (.ret (some (.const (.int ⟨32, true⟩ 0))))))))))))))


/-! ### Memory-independent expressions -/

private def Pure : Expr → Prop
  | .var _ => True
  | .const _ => True
  | .bin _ _ a b => Pure a ∧ Pure b
  | .un _ _ a => Pure a
  | .cast _ a => Pure a
  | .land a b => Pure a ∧ Pure b
  | .lor a b => Pure a ∧ Pure b
  | _ => False

private theorem evalExpr_pure (p : Prog) : ∀ (e : Expr) (n : Nat), Pure e → ∀ {s s' : State},
    s'.locals = s.locals → evalExpr p n s' e = evalExpr p n s e
  | .const _, n, _, _, _, _ => by cases n <;> rfl
  | .var i, n, _, _, _, hlo => by
      cases n with
      | zero => rfl
      | succ n => simp [evalExpr, congrFun hlo i]
  | .bin op t a b, n, hp, s, s', hlo => by
      cases n with
      | zero => rfl
      | succ n => simp [evalExpr, evalExpr_pure p a n hp.1 hlo,
          evalExpr_pure p b n hp.2 hlo]
  | .un op t a, n, hp, s, s', hlo => by
      cases n with
      | zero => rfl
      | succ n => simp [evalExpr, evalExpr_pure p a n hp hlo]
  | .cast t a, n, hp, s, s', hlo => by
      cases n with
      | zero => rfl
      | succ n => simp [evalExpr, evalExpr_pure p a n hp hlo]
  | .land a b, n, hp, s, s', hlo => by
      cases n with
      | zero => rfl
      | succ n => simp [evalExpr, evalExpr_pure p a n hp.1 hlo,
          evalExpr_pure p b n hp.2 hlo]
  | .lor a b, n, hp, s, s', hlo => by
      cases n with
      | zero => rfl
      | succ n => simp [evalExpr, evalExpr_pure p a n hp.1 hlo,
          evalExpr_pure p b n hp.2 hlo]
  | .load _ _, _, hp, _, _, _ => by simp [Pure] at hp
  | .index _ _ _, _, hp, _, _, _ => by simp [Pure] at hp
  | .field _ _, _, hp, _, _, _ => by simp [Pure] at hp
  | .cond _ _ _, _, hp, _, _, _ => by simp [Pure] at hp
  | .call _ _, _, hp, _, _, _ => by simp [Pure] at hp
  | .memcmp _ _ _, _, hp, _, _, _ => by simp [Pure] at hp
  | .strlen _, _, hp, _, _, _ => by simp [Pure] at hp

private theorem EvE_pure {e v} (hp : Pure e) (h : EvE p s e v) (hlo : s'.locals = s.locals) :
    EvE p s' e v := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun n hn => by rw [evalExpr_pure p e n hp hlo, hK n hn]⟩


private theorem splice_len8 (blk : List UInt8) (o v : Nat) (ho : o + 8 ≤ blk.length) :
    (blk.take o ++ encodeLE 8 v ++ blk.drop (o + 8)).length = blk.length := by
  simp [List.length_append, List.length_take, List.length_drop, encodeLE_length]
  omega

private theorem splice_len2 (blk : List UInt8) (o v : Nat) (ho : o + 2 ≤ blk.length) :
    (blk.take o ++ encodeLE 2 v ++ blk.drop (o + 2)).length = blk.length := by
  simp [List.length_append, List.length_take, List.length_drop, encodeLE_length]
  omega

private theorem splice_len1 (blk : List UInt8) (o v : Nat) (ho : o + 1 ≤ blk.length) :
    (blk.take o ++ encodeLE 1 v ++ blk.drop (o + 1)).length = blk.length := by
  simp [List.length_append, List.length_take, List.length_drop, encodeLE_length]
  omega


private theorem gif_bin_u32_add (n k : Nat) (h : n + k < 4294967296) :
    evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ n) (.int ⟨32, false⟩ k)
      = .ok (.int ⟨32, false⟩ (n + k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, arith, IntTy.modulus,
    Nat.mod_eq_of_lt h]

private theorem bin_u64_ne (n k : Nat) :
    evalBin .ne (some ⟨64, false⟩) (.int ⟨64, false⟩ n) (.int ⟨64, false⟩ k)
      = .ok (boolVal (decide (n ≠ k))) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, boolVal]

private theorem bin_u64_shl_one (k : Nat) (hk : k < 64) :
    evalBin .shl (some ⟨64, false⟩) (.int ⟨64, false⟩ 1) (.int ⟨32, false⟩ k)
      = .ok (.int ⟨64, false⟩ (2 ^ k)) := by
  have hpow : 2 ^ k < 18446744073709551616 := by
    have h2 : 2 ^ 64 = 18446744073709551616 := by decide
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
    simpa [h2] using this
  have hlt : (k : Int) < 64 := by exact_mod_cast hk
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, IntTy.toInt,
    hk, hlt, Nat.mod_eq_of_lt hpow, guard, C.guard]


private theorem u16_u32_cast (n : Nat) (h : n < 4294967296) :
    evalCast ⟨32, false⟩ (.int ⟨16, false⟩ n) = .ok (.int ⟨32, false⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h]

def gifDescGates : Stmt :=
  (.seq (.ite (.lor (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17)) (.const (.int ⟨32, false⟩ 0))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 18)) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 8)))) .skip) (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19)) (.const (.int ⟨32, false⟩ 128))) (.const (.int ⟨32, false⟩ 0))) (.set 20 (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))) (.bin .add (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19)) (.const (.int ⟨32, false⟩ 7))) (.const (.int ⟨32, false⟩ 1))))) .skip) (.seq (.ite (.bin .ne (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.bin .mul (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))) (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip) (.seq (.set 21 (.var 3)) (.seq (.set 22 (.var 20)) (.set 23 (.bin .add (some ⟨64, false⟩) (.var 3) (.bin .mul (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))))))) (.seq (.set 21 (.var 4)) (.seq (.set 22 (.var 5)) (.set 23 (.var 3))))) (.seq (.ite (.bin .eq (some ⟨64, false⟩) (.var 22) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 10)))) .skip) (.ite (.bin .ge (some ⟨64, false⟩) (.var 23) (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip)))))

def gifDescBody : Stmt :=
  seqPush gifDescPrefix (seqPush gifDescGates gifDescStores)
theorem ni_gif_header_desc_gates_exs
    (bd info size off gctOff gctEntries iw ih packed lEntries : Nat)
    (d : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hmemInfo : s.mem info = some infoBlk)
    (hd : d.length < 18446744073709551616) (hinfoLen : infoBlk.length = 40)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl2 : s.locals 2 = some (.ptr info 0))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hl4 : s.locals 4 = some (.int ⟨64, false⟩ gctOff))
    (hl5 : s.locals 5 = some (.int ⟨64, false⟩ gctEntries))
    (hl17 : s.locals 17 = some (.int ⟨16, false⟩ iw))
    (hl18 : s.locals 18 = some (.int ⟨16, false⟩ ih))
    (hl19 : s.locals 19 = some (.int ⟨8, false⟩ packed))
    (hl20 : s.locals 20 = some (.int ⟨64, false⟩ 0))
    (hiw0 : iw ≠ 0) (hih0 : ih ≠ 0) (hiw : iw < 65536) (hih : ih < 65536)
    (hpacked : packed < 256)
    (hle : lEntries = if packed &&& 128 ≠ 0 then 2 ^ ((packed &&& 7) + 1) else 0)
    (hcOff : cOff = if lEntries = 0 then gctOff else off)
    (hcEnt : cEntries = if lEntries = 0 then gctEntries else lEntries)
    (hafter : after = if lEntries = 0 then off else off + lEntries * 3)
    (hcent0 : cEntries ≠ 0) (hafterLt : after < size)
    (hlocal : packed &&& 128 ≠ 0 → off + lEntries * 3 ≤ size)
    (hoff64 : off < 18446744073709551616)
    (hl3_64 : lEntries * 3 < 18446744073709551616)
    (hoffl64 : off + lEntries * 3 < 18446744073709551616)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s gifDescGates .normal s' ∧
      s'.locals 21 = some (.int ⟨64, false⟩ cOff) ∧
      s'.locals 22 = some (.int ⟨64, false⟩ cEntries) ∧
      s'.locals 23 = some (.int ⟨64, false⟩ after) ∧
      (∀ (i : Nat) (u : Val), i ≠ 20 → i ≠ 21 → i ≠ 22 → i ≠ 23 →
        s.locals i = some u → s'.locals i = some u) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      (∀ (k : Stmt) (r : Outcome) (s'' : State),
        ExS Gen.prog s' k r s'' → ExS Gen.prog s (seqPush gifDescGates k) r s'') := by
  -- dimension gate is false
  have hc17 : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 17)) (.int ⟨32, false⟩ iw) :=
    EvE.cast (EvE.var hl17) (u16_u32_cast iw (Nat.lt_trans hiw (by decide)))
  have hc18 : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 18)) (.int ⟨32, false⟩ ih) :=
    EvE.cast (EvE.var hl18) (u16_u32_cast ih (Nat.lt_trans hih (by decide)))
  have heq17 : EvE Gen.prog s
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal false) :=
    EvE.bin hc17 (EvE.const _) (by
      rw [bin_u32_eq]; simp [boolVal, IntTy.i32,
        decide_eq_false (by omega : ¬ iw = 0)])
  have heq18 : EvE Gen.prog s
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 18)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal false) :=
    EvE.bin hc18 (EvE.const _) (by
      rw [bin_u32_eq]; simp [boolVal, IntTy.i32,
        decide_eq_false (by omega : ¬ ih = 0)])
  have hdimsF : EvE Gen.prog s
      (.lor
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17)) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 18)) (.const (.int ⟨32, false⟩ 0))))
      (boolVal false) :=
    EvE.lor_false heq17 (truthy_boolVal false) heq18 (truthy_boolVal false)
  have hdims : ExS Gen.prog s
      (.ite (.lor
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17)) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 18)) (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 8)))) .skip) .normal s :=
    ExS.ite hdimsF (truthy_boolVal false) ExS.skip
  -- packed flag
  have hcastP : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 19)) (.int ⟨32, false⟩ packed) :=
    EvE.cast (EvE.var hl19) (by
      have hp : packed < 4294967296 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hp])
  have hband : EvE Gen.prog s
      (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
        (.const (.int ⟨32, false⟩ 128)))
      (.int ⟨32, false⟩ (packed &&& 128)) :=
    EvE.bin hcastP (EvE.const _) (bin_u32_band packed 128)
  by_cases hmsb : packed &&& 128 ≠ 0
  · -- local color table
    have hmsbT : (packed &&& 128) ≠ 0 := hmsb
    have hneT : EvE Gen.prog s
        (.bin .ne (some ⟨32, false⟩)
          (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 128)))
          (.const (.int ⟨32, false⟩ 0))) (boolVal true) :=
      EvE.bin hband (EvE.const _) (by
        rw [bin_u32_ne]
        simp [boolVal, IntTy.i32, decide_eq_true hmsbT])
    -- shift amount
    have hband7 : EvE Gen.prog s
        (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
          (.const (.int ⟨32, false⟩ 7))) (.int ⟨32, false⟩ (packed &&& 7)) :=
      EvE.bin hcastP (EvE.const _) (bin_u32_band packed 7)
    have hadd1 : EvE Gen.prog s
        (.bin .add (some ⟨32, false⟩)
          (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 7)))
          (.const (.int ⟨32, false⟩ 1)))
        (.int ⟨32, false⟩ ((packed &&& 7) + 1)) :=
      EvE.bin hband7 (EvE.const _) (gif_bin_u32_add (packed &&& 7) 1 (by have := Nat.and_le_right (n := packed) (m := 7); omega))
    have hshl : EvE Gen.prog s
        (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
          (.bin .add (some ⟨32, false⟩)
            (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
              (.const (.int ⟨32, false⟩ 7)))
            (.const (.int ⟨32, false⟩ 1))))
        (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) :=
      EvE.bin (EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))) hadd1
        (bin_u64_shl_one ((packed &&& 7) + 1) (by have := Nat.and_le_right (n := packed) (m := 7); omega))
    have hset20 : ExS Gen.prog s
        (.set 20 (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
          (.bin .add (some ⟨32, false⟩)
            (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
              (.const (.int ⟨32, false⟩ 7)))
            (.const (.int ⟨32, false⟩ 1))))) .normal
        { s with locals := s.locals.upd 20 (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) } :=
      ExS.set (v := .int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) hshl
    let sL : State := { s with locals := s.locals.upd 20 (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) }
    have hleL : lEntries = 2 ^ ((packed &&& 7) + 1) := by simpa [hmsb] using hle
    have hl20L : sL.locals 20 = some (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) := by simp [sL]
    have hleL0 : lEntries ≠ 0 := by
      rw [hleL]
      exact (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide : 0 < 2)))
    have hne20T : EvE Gen.prog sL
        (.bin .ne (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
        (boolVal true) :=
      EvE.bin (EvE.var hl20L)
        (EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega)))
        (by rw [bin_u64_ne]; simp [boolVal, decide_eq_true hleL0])
    have hl3L : sL.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [sL] using hl3
    have hl1L : sL.locals 1 = some (.int ⟨64, false⟩ size) := by simpa [sL] using hl1
    have hbound : off + lEntries * 3 ≤ size := by
      simpa [hleL] using hlocal hmsb
    have hmul : EvE Gen.prog sL
        (.bin .mul (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
        (.int ⟨64, false⟩ (lEntries * 3)) :=
      EvE.bin (EvE.var (v := .int ⟨64, false⟩ lEntries) (by rw [hleL]; exact hl20L))
        (EvE.cast (EvE.const _) (u32_u64_cast 3 (by omega)))
        (by
          have : lEntries * 3 < 18446744073709551616 := by
            rw [hleL]
            have hk : (packed &&& 7) + 1 ≤ 8 := by
              have := Nat.and_le_right (n := packed) (m := 7); omega
            have hp : 2 ^ ((packed &&& 7) + 1) ≤ 256 := by
              have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
              simpa using this
            omega
          exact bin_u64_mul lEntries 3 this)
    have hadd : EvE Gen.prog sL
        (.bin .add (some ⟨64, false⟩) (.var 3)
          (.bin .mul (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
        (.int ⟨64, false⟩ (off + lEntries * 3)) :=
      EvE.bin (EvE.var hl3L) hmul (by
        have := hoffl64; exact bin_u64_add off (lEntries * 3) (by simpa [hleL] using this))
    have hgtF : EvE Gen.prog sL
        (.bin .gt (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.var 3)
            (.bin .mul (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
          (.var 1)) (boolVal false) :=
      EvE.bin hadd (EvE.var hl1L) (by
        rw [bin_u64_gt]
        simp [boolVal, decide_eq_false (by omega : ¬ off + lEntries * 3 > size)])
    have hgate9 : ExS Gen.prog sL
        (.ite (.bin .gt (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.var 3)
            (.bin .mul (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
          (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip) .normal sL :=
      ExS.ite hgtF (truthy_boolVal false) ExS.skip
    have hset21 : ExS Gen.prog sL (.set 21 (.var 3)) .normal
        { sL with locals := sL.locals.upd 21 (.int ⟨64, false⟩ off) } :=
      ExS.set (v := .int ⟨64, false⟩ off) (EvE.var hl3L)
    let s21 : State := { sL with locals := sL.locals.upd 21 (.int ⟨64, false⟩ off) }
    have hl20_21 : s21.locals 20 = some (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) :=
      locals_upd_extract 21 (.int ⟨64, false⟩ off) 20 (by decide) hl20L
    have hset22 : ExS Gen.prog s21 (.set 22 (.var 20)) .normal
        { s21 with locals := s21.locals.upd 22 (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) } :=
      ExS.set (v := .int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) (EvE.var hl20_21)
    let s22 : State := { s21 with locals := s21.locals.upd 22 (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) }
    have hl3_22 : s22.locals 3 = some (.int ⟨64, false⟩ off) :=
      locals_upd_extract 22 (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) 3 (by decide) (locals_upd_extract 21 (.int ⟨64, false⟩ off) 3 (by decide) hl3L)
    have hl20_22 : s22.locals 20 = some (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) :=
      locals_upd_extract 22 (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) 20 (by decide) hl20_21
    have hmul22 : EvE Gen.prog s22
        (.bin .mul (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
        (.int ⟨64, false⟩ (lEntries * 3)) :=
      EvE.bin (EvE.var (v := .int ⟨64, false⟩ lEntries) (by rw [hleL]; exact hl20_22))
        (EvE.cast (EvE.const _) (u32_u64_cast 3 (by omega)))
        (by
          have : lEntries * 3 < 18446744073709551616 := by
            rw [hleL]; have hk : (packed &&& 7) + 1 ≤ 8 := by
              have := Nat.and_le_right (n := packed) (m := 7); omega
            have hp : 2 ^ ((packed &&& 7) + 1) ≤ 256 := by
              have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
              simpa using this
            omega
          exact bin_u64_mul lEntries 3 this)
    have hadd22 : EvE Gen.prog s22
        (.bin .add (some ⟨64, false⟩) (.var 3)
          (.bin .mul (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
        (.int ⟨64, false⟩ (off + lEntries * 3)) :=
      EvE.bin (EvE.var hl3_22) hmul22 (by
        exact bin_u64_add off (lEntries * 3) (by simpa [hleL] using hoffl64))
    have hset23 : ExS Gen.prog s22
        (.set 23 (.bin .add (some ⟨64, false⟩) (.var 3)
          (.bin .mul (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))))
        .normal { s22 with locals := s22.locals.upd 23 (.int ⟨64, false⟩ (off + lEntries * 3)) } :=
      ExS.set (v := .int ⟨64, false⟩ (off + lEntries * 3)) hadd22
    let s23 : State := { s22 with locals := s22.locals.upd 23 (.int ⟨64, false⟩ (off + lEntries * 3)) }
    have hl22_23 : s23.locals 22 = some (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) :=
      locals_upd_extract 23 (.int ⟨64, false⟩ (off + lEntries * 3)) 22 (by decide)
        (by simp [s23, s22])
    have hpowne : 2 ^ ((packed &&& 7) + 1) ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide : 0 < 2))
    have hne22F : EvE Gen.prog s23
        (.bin .eq (some ⟨64, false⟩) (.var 22) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
        (boolVal false) :=
      EvE.bin (EvE.var (v := .int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) hl22_23)
        (EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega)))
        (by
          show evalBin .eq (some ⟨64, false⟩) (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1)))
            (.int ⟨64, false⟩ 0) = .ok (boolVal false)
          rw [bin_u64_eq]
          simp [boolVal, IntTy.i32, decide_eq_false hpowne])
    have hgate22 : ExS Gen.prog s23
        (.ite (.bin .eq (some ⟨64, false⟩) (.var 22) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
          (.ret (some (.const (.int ⟨32, true⟩ 10)))) .skip) .normal s23 :=
      ExS.ite hne22F (truthy_boolVal false) ExS.skip
    have hl23_23 : s23.locals 23 = some (.int ⟨64, false⟩ (off + lEntries * 3)) := by simp [s23]
    have hl1_23 : s23.locals 1 = some (.int ⟨64, false⟩ size) :=
      locals_upd_extract 23 (.int ⟨64, false⟩ (off + lEntries * 3)) 1 (by decide)
        (locals_upd_extract 22 (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) 1 (by decide)
          (locals_upd_extract 21 (.int ⟨64, false⟩ off) 1 (by decide) hl1L))
    have hl21_21 : s21.locals 21 = some (.int ⟨64, false⟩ off) := by simp [s21]
    have hl21_22 : s22.locals 21 = some (.int ⟨64, false⟩ off) :=
      locals_upd_extract 22 (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) 21 (by decide) hl21_21
    have hl21_23 : s23.locals 21 = some (.int ⟨64, false⟩ off) :=
      locals_upd_extract 23 (.int ⟨64, false⟩ (off + lEntries * 3)) 21 (by decide) hl21_22
    have hoffAfter : off + lEntries * 3 < size := by
      rw [hafter] at hafterLt
      simpa [hleL0] using hafterLt
    have hgeF : EvE Gen.prog s23
        (.bin .ge (some ⟨64, false⟩) (.var 23) (.var 1)) (boolVal false) :=
      EvE.bin (EvE.var hl23_23) (EvE.var hl1_23)
        (bin_u64_ge_false (off + lEntries * 3) size hoffAfter)
    have hgate23 : ExS Gen.prog s23
        (.ite (.bin .ge (some ⟨64, false⟩) (.var 23) (.var 1))
          (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) .normal s23 :=
      ExS.ite hgeF (truthy_boolVal false) ExS.skip
    have hcOffL : cOff = off := by rw [hcOff]; simp [hleL0]
    have hcEntL : cEntries = 2 ^ ((packed &&& 7) + 1) := by
      rw [hcEnt]; simp [hleL0]; exact hleL
    have hafterL : after = off + lEntries * 3 := by rw [hafter]; simp [hleL0]
    refine ⟨s23, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold gifDescGates
      exact ExS.seq hdims (ExS.seq (ExS.ite hneT (truthy_boolVal true) hset20)
        (ExS.seq (ExS.ite hne20T (truthy_boolVal true)
          (ExS.seq hgate9 (ExS.seq hset21 (ExS.seq hset22 hset23))))
          (ExS.seq hgate22 hgate23)))
    · rw [hcOffL]; exact hl21_23
    · rw [hcEntL]; exact hl22_23
    · rw [hafterL]; exact hl23_23
    · intro i u h20 h21 h22 h23 hu
      have hbase : sL.locals i = some u := by
        dsimp [sL]
        rw [Locals.upd_ne _ _ h20]
        exact hu
      exact locals_upd_extract 23 (.int ⟨64, false⟩ (off + lEntries * 3)) i h23
        (locals_upd_extract 22 (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) i h22
          (locals_upd_extract 21 (.int ⟨64, false⟩ off) i h21 hbase))
    · rfl
    · simp [s23, s22, s21, sL, hro]
    · intro k r s'' hk
      dsimp [gifDescGates, seqPush]
      exact ExS.seq hdims (ExS.seq (ExS.ite hneT (truthy_boolVal true) hset20)
        (ExS.seq (ExS.ite hne20T (truthy_boolVal true)
          (ExS.seq hgate9 (ExS.seq hset21 (ExS.seq hset22 hset23))))
          (ExS.seq hgate22 (ExS.seq hgate23 hk))))
  · -- no local color table
    have hmsbF : (packed &&& 128) = 0 := by omega
    have hneF : EvE Gen.prog s
        (.bin .ne (some ⟨32, false⟩)
          (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 128)))
          (.const (.int ⟨32, false⟩ 0))) (boolVal false) :=
      EvE.bin hband (EvE.const _) (by
        rw [bin_u32_ne]
        simp [boolVal, IntTy.i32,
          decide_eq_false (by omega : ¬ (packed &&& 128) ≠ 0)])
    let sL : State := s
    have hleF : lEntries = 0 := by simpa [hmsb] using hle
    have hne20F : EvE Gen.prog s
        (.bin .ne (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
        (boolVal false) :=
      EvE.bin (EvE.var hl20)
        (EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega)))
        (by rw [bin_u64_ne]; simp [boolVal, decide_eq_false (by omega)])
    have hset21 : ExS Gen.prog s (.set 21 (.var 4)) .normal
        { s with locals := s.locals.upd 21 (.int ⟨64, false⟩ gctOff) } :=
      ExS.set (v := .int ⟨64, false⟩ gctOff) (EvE.var hl4)
    let s21 : State := { s with locals := s.locals.upd 21 (.int ⟨64, false⟩ gctOff) }
    have hset22 : ExS Gen.prog s21 (.set 22 (.var 5)) .normal
        { s21 with locals := s21.locals.upd 22 (.int ⟨64, false⟩ gctEntries) } :=
      ExS.set (v := .int ⟨64, false⟩ gctEntries)
        (EvE.var (locals_upd_extract 21 (.int ⟨64, false⟩ gctOff) 5 (by decide) hl5))
    let s22 : State := { s21 with locals := s21.locals.upd 22 (.int ⟨64, false⟩ gctEntries) }
    have hset23 : ExS Gen.prog s22 (.set 23 (.var 3)) .normal
        { s22 with locals := s22.locals.upd 23 (.int ⟨64, false⟩ off) } :=
      ExS.set (v := .int ⟨64, false⟩ off)
        (EvE.var (locals_upd_extract 22 (.int ⟨64, false⟩ (2 ^ ((packed &&& 7) + 1))) 3 (by decide)
          (locals_upd_extract 21 (.int ⟨64, false⟩ gctOff) 3 (by decide) hl3)))
    let s23 : State := { s22 with locals := s22.locals.upd 23 (.int ⟨64, false⟩ off) }
    have hcentG : gctEntries ≠ 0 := by
      rw [hleF] at hcEnt
      simpa [hcEnt] using hcent0
    have hl22_23 : s23.locals 22 = some (.int ⟨64, false⟩ gctEntries) := by
      simp [s23, s22, s21]
    have hpowne : 2 ^ ((packed &&& 7) + 1) ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide : 0 < 2))
    have hne22F : EvE Gen.prog s23
        (.bin .eq (some ⟨64, false⟩) (.var 22) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
        (boolVal false) :=
      EvE.bin (EvE.var hl22_23)
        (EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega)))
        (by rw [bin_u64_eq]; simp [boolVal, IntTy.i32,
          decide_eq_false (by omega : ¬ gctEntries = 0)])
    have hgate22 : ExS Gen.prog s23
        (.ite (.bin .eq (some ⟨64, false⟩) (.var 22) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
          (.ret (some (.const (.int ⟨32, true⟩ 10)))) .skip) .normal s23 :=
      ExS.ite hne22F (truthy_boolVal false) ExS.skip
    have hl23_23 : s23.locals 23 = some (.int ⟨64, false⟩ off) := by simp [s23, s22, s21]
    have hl1_23 : s23.locals 1 = some (.int ⟨64, false⟩ size) :=
      locals_upd_extract 23 (.int ⟨64, false⟩ off) 1 (by decide)
        (locals_upd_extract 22 (.int ⟨64, false⟩ gctEntries) 1 (by decide)
          (locals_upd_extract 21 (.int ⟨64, false⟩ gctOff) 1 (by decide) hl1))
    have hoffLt : off < size := by
      simpa [hleF, hafter] using hafterLt
    have hgeF : EvE Gen.prog s23
        (.bin .ge (some ⟨64, false⟩) (.var 23) (.var 1)) (boolVal false) :=
      EvE.bin (EvE.var hl23_23) (EvE.var hl1_23)
        (bin_u64_ge_false off size hoffLt)
    have hgate23 : ExS Gen.prog s23
        (.ite (.bin .ge (some ⟨64, false⟩) (.var 23) (.var 1))
          (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) .normal s23 :=
      ExS.ite hgeF (truthy_boolVal false) ExS.skip
    refine ⟨s23, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [gifDescGates]
      exact ExS.seq hdims (ExS.seq (ExS.ite hneF (truthy_boolVal false) ExS.skip)
        (ExS.seq (ExS.ite hne20F (truthy_boolVal false)
          (ExS.seq hset21 (ExS.seq hset22 hset23)))
          (ExS.seq hgate22 hgate23)))
    · rw [hleF] at hcOff; simp [s23, s22, s21, hleF]; exact hcOff.symm ▸ rfl
    · rw [hleF] at hcEnt; simpa [s23, s22, s21, hleF] using hcEnt.symm
    · simpa [s23, s22, s21, hleF, hafter] using rfl
    · intro i u h20 h21 h22 h23 hu
      exact locals_upd_extract 23 (.int ⟨64, false⟩ off) i h23
        (locals_upd_extract 22 (.int ⟨64, false⟩ gctEntries) i h22
          (locals_upd_extract 21 (.int ⟨64, false⟩ gctOff) i h21 hu))
    · rfl
    · simp [s23, s22, s21, hro]
    · intro k r s'' hk
      dsimp [gifDescGates, seqPush]
      exact ExS.seq hdims (ExS.seq (ExS.ite hneF (truthy_boolVal false) ExS.skip)
        (ExS.seq (ExS.ite hne20F (truthy_boolVal false)
          (ExS.seq hset21 (ExS.seq hset22 hset23)))
          (ExS.seq hgate22 (ExS.seq hgate23 hk))))


theorem ni_gif_header_desc_stores_exs
    (bd info size iw ih off tIdx hasT packed cOff cEntries after : Nat)
    (d infoBlk : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hmemInfo : s.mem info = some infoBlk)
    (hinfoLen : infoBlk.length = 40) (hne : bd ≠ info)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl2 : s.locals 2 = some (.ptr info 0))
    (hl6 : s.locals 6 = some (.int ⟨8, false⟩ tIdx))
    (hl7 : s.locals 7 = some (.int ⟨32, true⟩ hasT))
    (hl17 : s.locals 17 = some (.int ⟨16, false⟩ iw))
    (hl18 : s.locals 18 = some (.int ⟨16, false⟩ ih))
    (hl19 : s.locals 19 = some (.int ⟨8, false⟩ packed))
    (hl21 : s.locals 21 = some (.int ⟨64, false⟩ cOff))
    (hl22 : s.locals 22 = some (.int ⟨64, false⟩ cEntries))
    (hl23 : s.locals 23 = some (.int ⟨64, false⟩ after))
    (hsize : size ≤ d.length) (hafter : after < size)
    (hiw : iw < 65536) (hih : ih < 65536) (hprod : iw * ih < 18446744073709551616)
    (hv0 : iw * ih * 4 < 18446744073709551616)
    (hafter1 : after + 1 < 18446744073709551616)
    (hcOff : cOff < 18446744073709551616) (hcEnt : cEntries < 18446744073709551616)
    (htIdx : tIdx < 256)
    (hhasT : hasT = 0 ∨ hasT = 1) (hpacked : packed < 256)
    (hro : s.ro = false) :
    ∃ s' blk, ExS Gen.prog s gifDescStores (.ret (some (.int ⟨32, true⟩ 0))) s' ∧
      s'.mem info = some blk ∧ blk.length = 40 ∧ s'.mem bd = some d ∧ s'.ro = false ∧
      s'.mem = s.mem.upd info blk ∧ blk = gifInfoBlock ⟨iw,ih,iw*ih*4,cOff,cEntries,
        byteAt d after,after+1,tIdx,hasT,if packed &&& 64 ≠ 0 then 1 else 0⟩ := by
  -- pure value evaluations at `s`
  have hc17 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 17)) (.int ⟨64, false⟩ iw) :=
    EvE.cast (EvE.var hl17) (u16_u64_cast iw hiw)
  have hc18 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 18)) (.int ⟨64, false⟩ ih) :=
    EvE.cast (EvE.var hl18) (u16_u64_cast ih hih)
  have hmul1 : EvE Gen.prog s
      (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 17)) (.cast ⟨64, false⟩ (.var 18)))
      (.int ⟨64, false⟩ (iw * ih)) :=
    EvE.bin hc17 hc18 (bin_u64_mul iw ih hprod)
  have hc4 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))
      (.int ⟨64, false⟩ 4) :=
    EvE.cast (EvE.const _) (u32_u64_cast 4 (by omega))
  have hval0 : EvE Gen.prog s
      (.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 17)) (.cast ⟨64, false⟩ (.var 18)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
      (.int ⟨64, false⟩ (iw * ih * 4)) :=
    EvE.bin hmul1 hc4 (bin_u64_mul (iw * ih) 4 hv0)
  have hval24 : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 23) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨64, false⟩ (after + 1)) :=
    EvE.bin (EvE.var hl23) (EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega)))
      (bin_u64_add after 1 hafter1)
  have hcastP : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 19)) (.int ⟨32, false⟩ packed) :=
    EvE.cast (EvE.var hl19) (by
      have hp32 : packed < 4294967296 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hp32])
  have hband : EvE Gen.prog s
      (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
        (.const (.int ⟨32, false⟩ 64)))
      (.int ⟨32, false⟩ (packed &&& 64)) :=
    EvE.bin hcastP (EvE.const _) (bin_u32_band packed 64)
  have hneE : EvE Gen.prog s
      (.bin .ne (some ⟨32, false⟩)
        (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
          (.const (.int ⟨32, false⟩ 64)))
        (.const (.int ⟨32, false⟩ 0)))
      (.int ⟨32, true⟩ (if (packed &&& 64) ≠ 0 then 1 else 0)) :=
    EvE.bin hband (EvE.const _) (by
      rw [bin_u32_ne]
      simp [boolVal, IntTy.i32])
  have hval39 : EvE Gen.prog s
      (.cast ⟨8, false⟩
        (.bin .ne (some ⟨32, false⟩)
          (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 64)))
          (.const (.int ⟨32, false⟩ 0))))
      (.int ⟨8, false⟩ (if (packed &&& 64) ≠ 0 then 1 else 0)) :=
    EvE.cast hneE (by
      by_cases h : (packed &&& 64) ≠ 0 <;>
        simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus, h])
  have hval38 : EvE Gen.prog s (.cast ⟨8, false⟩ (.var 7)) (.int ⟨8, false⟩ hasT) :=
    EvE.cast (EvE.var hl7) (by
      rcases hhasT with h | h <;>
        simp [h, evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus])
  have hidx : EvE Gen.prog s (.index (.var 0) (.var 23) 1) (.ptr bd after) :=
    EvE.index (EvE.var hl0) (EvE.var hl23)
      (by simpa using ptrAddN_ok hmemBd (by omega : 0 + after * 1 ≤ d.length))
  have hval36 : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 23) 1))
      (.int ⟨8, false⟩ (byteAt d after)) :=
    EvE.load hidx (by
      simpa using load_byte_at s.mem bd d hmemBd after (by omega))
  -- blocks and stores
  let blk1 := infoBlk.take 0 ++ encodeLE 8 (iw * ih * 4) ++ infoBlk.drop 8
  let s1 : State := { s with mem := s.mem.upd info blk1 }
  have hlen1 : blk1.length = 40 := by
    have : blk1.length = infoBlk.length := splice_len8 infoBlk 0 (iw * ih * 4) (by omega)
    omega
  have hm1 : s1.mem info = some blk1 := by simp [s1, Mem.upd]
  have hp0 : EvE Gen.prog s (.field (.var 2) 0) (.ptr info 0) :=
    EvE.field (EvE.var hl2) (by simpa using ptrAddN_ok hmemInfo (by omega))
  have hs0 : ExS Gen.prog s (.store (.int ⟨64, false⟩) (.field (.var 2) 0)
      (.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 17)) (.cast ⟨64, false⟩ (.var 18)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))) .normal s1 := by
    refine ExS.store hp0 hval0 hro ?_
    show store s.mem (.int ⟨64, false⟩) (.ptr info 0) (.int ⟨64, false⟩ (iw * ih * 4))
      = .ok (s.mem.upd info blk1)
    exact store_gif_u64 s.mem info infoBlk hmemInfo 0 (iw * ih * 4) (by omega) hv0
  -- store at 8
  let blk2 := blk1.take 8 ++ encodeLE 8 cOff ++ blk1.drop 16
  let s2 : State := { s1 with mem := s1.mem.upd info blk2 }
  have hlen2 : blk2.length = 40 := by
    have : blk2.length = blk1.length := splice_len8 blk1 8 cOff (by omega)
    omega
  have hm2 : s2.mem info = some blk2 := by simp [s2, Mem.upd]
  have hp8 : EvE Gen.prog s1 (.field (.var 2) 8) (.ptr info 8) :=
    EvE.field (EvE.var (by simpa [s1] using hl2))
      (by simpa using ptrAddN_ok hm1 (by omega))
  have hv8 : EvE Gen.prog s1 (.var 21) (.int ⟨64, false⟩ cOff) :=
    EvE_pure (e := .var 21) trivial (EvE.var hl21) rfl
  have hs1 : ExS Gen.prog s1 (.store (.int ⟨64, false⟩) (.field (.var 2) 8) (.var 21))
      .normal s2 := by
    refine ExS.store hp8 hv8 (by simp [s1, hro]) ?_
    show store s1.mem (.int ⟨64, false⟩) (.ptr info 8) (.int ⟨64, false⟩ cOff)
      = .ok (s1.mem.upd info blk2)
    exact store_gif_u64 s1.mem info blk1 hm1 8 cOff (by omega) hcOff
  -- store at 16
  let blk3 := blk2.take 16 ++ encodeLE 8 cEntries ++ blk2.drop 24
  let s3 : State := { s2 with mem := s2.mem.upd info blk3 }
  have hlen3 : blk3.length = 40 := by
    have : blk3.length = blk2.length := splice_len8 blk2 16 cEntries (by omega)
    omega
  have hm3 : s3.mem info = some blk3 := by simp [s3, Mem.upd]
  have hp16 : EvE Gen.prog s2 (.field (.var 2) 16) (.ptr info 16) :=
    EvE.field (EvE.var (by simpa [s2] using hl2))
      (by simpa using ptrAddN_ok hm2 (by omega))
  have hv16 : EvE Gen.prog s2 (.var 22) (.int ⟨64, false⟩ cEntries) :=
    EvE_pure (e := .var 22) trivial (EvE.var hl22) rfl
  have hs2 : ExS Gen.prog s2 (.store (.int ⟨64, false⟩) (.field (.var 2) 16) (.var 22))
      .normal s3 := by
    refine ExS.store hp16 hv16 (by simp [s2, s1, hro]) ?_
    show store s2.mem (.int ⟨64, false⟩) (.ptr info 16) (.int ⟨64, false⟩ cEntries)
      = .ok (s2.mem.upd info blk3)
    exact store_gif_u64 s2.mem info blk2 hm2 16 cEntries (by omega) hcEnt
  -- store at 24
  let blk4 := blk3.take 24 ++ encodeLE 8 (after + 1) ++ blk3.drop 32
  let s4 : State := { s3 with mem := s3.mem.upd info blk4 }
  have hlen4 : blk4.length = 40 := by
    have : blk4.length = blk3.length := splice_len8 blk3 24 (after + 1) (by omega)
    omega
  have hm4 : s4.mem info = some blk4 := by simp [s4, Mem.upd]
  have hp24 : EvE Gen.prog s3 (.field (.var 2) 24) (.ptr info 24) :=
    EvE.field (EvE.var (by simpa [s3] using hl2))
      (by simpa using ptrAddN_ok hm3 (by omega))
  have hv24 : EvE Gen.prog s3
      (.bin .add (some ⟨64, false⟩) (.var 23) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨64, false⟩ (after + 1)) :=
    EvE_pure (e := .bin .add (some ⟨64, false⟩) (.var 23)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (by simp [Pure]) hval24 rfl
  have hs3 : ExS Gen.prog s3 (.store (.int ⟨64, false⟩) (.field (.var 2) 24)
      (.bin .add (some ⟨64, false⟩) (.var 23) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))
      .normal s4 := by
    refine ExS.store hp24 hv24 (by simp [s3, s2, s1, hro]) ?_
    show store s3.mem (.int ⟨64, false⟩) (.ptr info 24) (.int ⟨64, false⟩ (after + 1))
      = .ok (s3.mem.upd info blk4)
    exact store_gif_u64 s3.mem info blk3 hm3 24 (after + 1) (by omega) hafter1
  -- store at 32 (u16 width)
  let blk5 := blk4.take 32 ++ encodeLE 2 iw ++ blk4.drop 34
  let s5 : State := { s4 with mem := s4.mem.upd info blk5 }
  have hlen5 : blk5.length = 40 := by
    have : blk5.length = blk4.length := splice_len2 blk4 32 iw (by omega)
    omega
  have hm5 : s5.mem info = some blk5 := by simp [s5, Mem.upd]
  have hp32 : EvE Gen.prog s4 (.field (.var 2) 32) (.ptr info 32) :=
    EvE.field (EvE.var (by simpa [s4] using hl2))
      (by simpa using ptrAddN_ok hm4 (by omega))
  have hv32 : EvE Gen.prog s4 (.var 17) (.int ⟨16, false⟩ iw) :=
    EvE_pure (e := .var 17) trivial (EvE.var hl17) rfl
  have hs4 : ExS Gen.prog s4 (.store (.int ⟨16, false⟩) (.field (.var 2) 32) (.var 17))
      .normal s5 := by
    refine ExS.store hp32 hv32 (by simp [s4, s3, s2, s1, hro]) ?_
    show store s4.mem (.int ⟨16, false⟩) (.ptr info 32) (.int ⟨16, false⟩ iw)
      = .ok (s4.mem.upd info blk5)
    exact store_gif_u16 s4.mem info blk4 hm4 32 iw (by omega) hiw
  -- store at 34 (u16 height)
  let blk6 := blk5.take 34 ++ encodeLE 2 ih ++ blk5.drop 36
  let s6 : State := { s5 with mem := s5.mem.upd info blk6 }
  have hlen6 : blk6.length = 40 := by
    have : blk6.length = blk5.length := splice_len2 blk5 34 ih (by omega)
    omega
  have hm6 : s6.mem info = some blk6 := by simp [s6, Mem.upd]
  have hp34 : EvE Gen.prog s5 (.field (.var 2) 34) (.ptr info 34) :=
    EvE.field (EvE.var (by simpa [s5] using hl2))
      (by simpa using ptrAddN_ok hm5 (by omega))
  have hv34 : EvE Gen.prog s5 (.var 18) (.int ⟨16, false⟩ ih) :=
    EvE_pure (e := .var 18) trivial (EvE.var hl18) rfl
  have hs5 : ExS Gen.prog s5 (.store (.int ⟨16, false⟩) (.field (.var 2) 34) (.var 18))
      .normal s6 := by
    refine ExS.store hp34 hv34 (by simp [s5, s4, s3, s2, s1, hro]) ?_
    show store s5.mem (.int ⟨16, false⟩) (.ptr info 34) (.int ⟨16, false⟩ ih)
      = .ok (s5.mem.upd info blk6)
    exact store_gif_u16 s5.mem info blk5 hm5 34 ih (by omega) hih
  -- store at 36 (min code size)
  let blk7 := blk6.take 36 ++ encodeLE 1 (byteAt d after) ++ blk6.drop 37
  let s7 : State := { s6 with mem := s6.mem.upd info blk7 }
  have hlen7 : blk7.length = 40 := by
    have : blk7.length = blk6.length := splice_len1 blk6 36 (byteAt d after) (by omega)
    omega
  have hm7 : s7.mem info = some blk7 := by simp [s7, Mem.upd]
  have hp36 : EvE Gen.prog s6 (.field (.var 2) 36) (.ptr info 36) :=
    EvE.field (EvE.var (by simpa [s6] using hl2))
      (by simpa using ptrAddN_ok hm6 (by omega))
  have hv36 : EvE Gen.prog s6 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 23) 1))
      (.int ⟨8, false⟩ (byteAt d after)) := by
    have hbd6 : s6.mem bd = some d := by
      simp [s6, s5, s4, s3, s2, s1, Mem.upd, hne, (Ne.symm hne), hmemBd]
    have hidx6 : EvE Gen.prog s6 (.index (.var 0) (.var 23) 1) (.ptr bd after) :=
      EvE.index (EvE.var (by simpa [s6] using hl0)) (EvE.var (by simpa [s6] using hl23))
        (by simpa using ptrAddN_ok hbd6 (by omega : 0 + after * 1 ≤ d.length))
    exact EvE.load hidx6 (by simpa using load_byte_at s6.mem bd d hbd6 after (by omega))
  have hs6 : ExS Gen.prog s6 (.store (.int ⟨8, false⟩) (.field (.var 2) 36)
      (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 23) 1))) .normal s7 := by
    refine ExS.store hp36 hv36 (by simp [s6, s5, s4, s3, s2, s1, hro]) ?_
    show store s6.mem (.int ⟨8, false⟩) (.ptr info 36) (.int ⟨8, false⟩ (byteAt d after))
      = .ok (s6.mem.upd info blk7)
    exact store_gif_u8 s6.mem info blk6 hm6 36 (byteAt d after) (by omega) (byteAt_lt d after)
  -- store at 37 (transparent index)
  let blk8 := blk7.take 37 ++ encodeLE 1 tIdx ++ blk7.drop 38
  let s8 : State := { s7 with mem := s7.mem.upd info blk8 }
  have hlen8 : blk8.length = 40 := by
    have : blk8.length = blk7.length := splice_len1 blk7 37 tIdx (by omega)
    omega
  have hm8 : s8.mem info = some blk8 := by simp [s8, Mem.upd]
  have hp37 : EvE Gen.prog s7 (.field (.var 2) 37) (.ptr info 37) :=
    EvE.field (EvE.var (by simpa [s7] using hl2))
      (by simpa using ptrAddN_ok hm7 (by omega))
  have hv37 : EvE Gen.prog s7 (.var 6) (.int ⟨8, false⟩ tIdx) :=
    EvE_pure (e := .var 6) trivial (EvE.var hl6) rfl
  have hs7 : ExS Gen.prog s7 (.store (.int ⟨8, false⟩) (.field (.var 2) 37) (.var 6))
      .normal s8 := by
    refine ExS.store hp37 hv37 (by simp [s7, s6, s5, s4, s3, s2, s1, hro]) ?_
    show store s7.mem (.int ⟨8, false⟩) (.ptr info 37) (.int ⟨8, false⟩ tIdx)
      = .ok (s7.mem.upd info blk8)
    exact store_gif_u8 s7.mem info blk7 hm7 37 tIdx (by omega) htIdx
  -- store at 38 (has transparent)
  let blk9 := blk8.take 38 ++ encodeLE 1 hasT ++ blk8.drop 39
  let s9 : State := { s8 with mem := s8.mem.upd info blk9 }
  have hlen9 : blk9.length = 40 := by
    have : blk9.length = blk8.length := splice_len1 blk8 38 hasT (by omega)
    omega
  have hm9 : s9.mem info = some blk9 := by simp [s9, Mem.upd]
  have hp38 : EvE Gen.prog s8 (.field (.var 2) 38) (.ptr info 38) :=
    EvE.field (EvE.var (by simpa [s8] using hl2))
      (by simpa using ptrAddN_ok hm8 (by omega))
  have hv38 : EvE Gen.prog s8 (.cast ⟨8, false⟩ (.var 7)) (.int ⟨8, false⟩ hasT) :=
    EvE_pure (e := .cast ⟨8, false⟩ (.var 7)) (by trivial) hval38 rfl
  have hs8 : ExS Gen.prog s8 (.store (.int ⟨8, false⟩) (.field (.var 2) 38)
      (.cast ⟨8, false⟩ (.var 7))) .normal s9 := by
    refine ExS.store hp38 hv38 (by simp [s8, s7, s6, s5, s4, s3, s2, s1, hro]) ?_
    show store s8.mem (.int ⟨8, false⟩) (.ptr info 38) (.int ⟨8, false⟩ hasT)
      = .ok (s8.mem.upd info blk9)
    have hT : hasT < 256 := by rcases hhasT with h | h <;> omega
    exact store_gif_u8 s8.mem info blk8 hm8 38 hasT (by omega) hT
  -- store at 39 (interlaced)
  let v39 := if (packed &&& 64) ≠ 0 then 1 else 0
  let blk10 := blk9.take 39 ++ encodeLE 1 v39 ++ blk9.drop 40
  let s10 : State := { s9 with mem := s9.mem.upd info blk10 }
  have hlen10 : blk10.length = 40 := by
    have : blk10.length = blk9.length := splice_len1 blk9 39 v39 (by omega)
    omega
  have hm10 : s10.mem info = some blk10 := by simp [s10, Mem.upd]
  have hp39 : EvE Gen.prog s9 (.field (.var 2) 39) (.ptr info 39) :=
    EvE.field (EvE.var (by simpa [s9] using hl2))
      (by simpa using ptrAddN_ok hm9 (by omega))
  have hv39 : EvE Gen.prog s9
      (.cast ⟨8, false⟩
        (.bin .ne (some ⟨32, false⟩)
          (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 64)))
          (.const (.int ⟨32, false⟩ 0)))) (.int ⟨8, false⟩ v39) :=
    EvE_pure (e := .cast ⟨8, false⟩ (.bin .ne (some ⟨32, false⟩)
      (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
        (.const (.int ⟨32, false⟩ 64))) (.const (.int ⟨32, false⟩ 0))))
      (by simp [Pure]) hval39 rfl
  have hs9 : ExS Gen.prog s9 (.store (.int ⟨8, false⟩) (.field (.var 2) 39)
      (.cast ⟨8, false⟩
        (.bin .ne (some ⟨32, false⟩)
          (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 64)))
          (.const (.int ⟨32, false⟩ 0))))) .normal s10 := by
    refine ExS.store hp39 hv39 (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hro]) ?_
    show store s9.mem (.int ⟨8, false⟩) (.ptr info 39) (.int ⟨8, false⟩ v39)
      = .ok (s9.mem.upd info blk10)
    have hv39lt : v39 < 256 := by
      dsimp [v39]; split <;> omega
    exact store_gif_u8 s9.mem info blk9 hm9 39 v39 (by omega) hv39lt
  have hret : ExS Gen.prog s10 (.ret (some (.const (.int ⟨32, true⟩ 0))))
      (.ret (some (.int ⟨32, true⟩ 0))) s10 :=
    ExS.ret (EvE.const (v := .int ⟨32, true⟩ 0))
  have hchain : ExS Gen.prog s gifDescStores (.ret (some (.int ⟨32, true⟩ 0))) s10 := by
    dsimp [gifDescStores]
    exact ExS.seq hs0 (ExS.seq hs1 (ExS.seq hs2 (ExS.seq hs3 (ExS.seq hs4
      (ExS.seq hs5 (ExS.seq hs6 (ExS.seq hs7 (ExS.seq hs8 (ExS.seq hs9 hret)))))))))
  have hbd10 : s10.mem bd = some d := by
    simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Mem.upd, hne, (Ne.symm hne), hmemBd]
  refine ⟨s10, blk10, hchain, hm10, hlen10, hbd10, hro, ?_, ?_⟩
  · funext j
    by_cases eq : j = info
    · subst j
      rw [hm10, Mem.upd_same]
    · simp only [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,Mem.upd_ne _ _ eq]
  · have end9 : blk9.drop 40 = [] := List.drop_eq_nil_of_le (by omega)
    have byte (v : Nat) (small : v < 256) : encodeLE 1 v = [v.toUInt8] := by
      simp [encodeLE,Nat.mod_eq_of_lt small]
    have top (pre rest : Block) (n : Nat) (eq : pre.length = n) :
        (pre ++ rest).take n = pre := by subst n; rw [List.take_left]
    unfold blk10
    rw [end9,List.append_nil]
    unfold blk9
    rw [top _ _ 39 (by simp only [List.length_append,List.length_take,encodeLE_length,hlen8]; decide)]
    unfold blk8
    rw [top _ _ 38 (by simp only [List.length_append,List.length_take,encodeLE_length,hlen7]; decide)]
    unfold blk7
    rw [top _ _ 37 (by simp only [List.length_append,List.length_take,encodeLE_length,hlen6]; decide)]
    unfold blk6
    rw [top _ _ 36 (by simp only [List.length_append,List.length_take,encodeLE_length,hlen5]; decide)]
    unfold blk5
    rw [top _ _ 34 (by simp only [List.length_append,List.length_take,encodeLE_length,hlen4]; decide)]
    unfold blk4
    rw [top _ _ 32 (by simp only [List.length_append,List.length_take,encodeLE_length,hlen3]; decide)]
    unfold blk3
    rw [top _ _ 24 (by simp only [List.length_append,List.length_take,encodeLE_length,hlen2]; decide)]
    unfold blk2
    rw [top _ _ 16 (by simp only [List.length_append,List.length_take,encodeLE_length,hlen1]; decide)]
    unfold blk1
    rw [List.take_zero,List.nil_append,top _ _ 8 (encodeLE_length ..)]
    rw [byte v39 (by unfold v39; split <;> decide),byte hasT (by omega),
      byte tIdx htIdx,byte _ (byteAt_lt d after)]
    simp only [gifInfoBlock,List.append_assoc,List.cons_append,List.nil_append]
    rfl

theorem ni_gif_header_desc_tail_exs
    (bd info size off gctOff gctEntries iw ih packed lEntries
      tIdx hasT cOff cEntries after : Nat)
    (d infoBlk : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hmemInfo : s.mem info = some infoBlk)
    (hinfoLen : infoBlk.length = 40) (hne : bd ≠ info)
    (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl2 : s.locals 2 = some (.ptr info 0))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hl4 : s.locals 4 = some (.int ⟨64, false⟩ gctOff))
    (hl5 : s.locals 5 = some (.int ⟨64, false⟩ gctEntries))
    (hl6 : s.locals 6 = some (.int ⟨8, false⟩ tIdx))
    (hl7 : s.locals 7 = some (.int ⟨32, true⟩ hasT))
    (hl17 : s.locals 17 = some (.int ⟨16, false⟩ iw))
    (hl18 : s.locals 18 = some (.int ⟨16, false⟩ ih))
    (hl19 : s.locals 19 = some (.int ⟨8, false⟩ packed))
    (hl20 : s.locals 20 = some (.int ⟨64, false⟩ 0))
    (hiw0 : iw ≠ 0) (hih0 : ih ≠ 0) (hiw : iw < 65536) (hih : ih < 65536)
    (hprod : iw * ih < 18446744073709551616)
    (hv0 : iw * ih * 4 < 18446744073709551616)
    (hafter1 : after + 1 < 18446744073709551616)
    (hcOff64 : cOff < 18446744073709551616) (hcEnt64 : cEntries < 18446744073709551616)
    (htIdx : tIdx < 256) (hhasT : hasT = 0 ∨ hasT = 1) (hpacked : packed < 256)
    (hsize : size ≤ d.length) (hafterLt : after < size)
    (hle : lEntries = if packed &&& 128 ≠ 0 then 2 ^ ((packed &&& 7) + 1) else 0)
    (hcOff : cOff = if lEntries = 0 then gctOff else off)
    (hcEnt : cEntries = if lEntries = 0 then gctEntries else lEntries)
    (hafter : after = if lEntries = 0 then off else off + lEntries * 3)
    (hcent0 : cEntries ≠ 0)
    (hlocal : packed &&& 128 ≠ 0 → off + lEntries * 3 ≤ size)
    (hoff64 : off < 18446744073709551616)
    (hl3_64 : lEntries * 3 < 18446744073709551616)
    (hoffl64 : off + lEntries * 3 < 18446744073709551616)
    (hro : s.ro = false) :
    ∃ s' blk, ExS Gen.prog s (.seq gifDescGates gifDescStores)
        (.ret (some (.int ⟨32, true⟩ 0))) s' ∧
      s'.mem info = some blk ∧ blk.length = 40 ∧ s'.mem bd = some d ∧ s'.ro = false ∧
      s'.mem = s.mem.upd info blk ∧ blk = gifInfoBlock ⟨iw,ih,iw*ih*4,cOff,cEntries,
        byteAt d after,after+1,tIdx,hasT,if packed &&& 64 ≠ 0 then 1 else 0⟩ := by
  obtain ⟨sG, hg, hl21G, hl22G, hl23G, hframe, hmemG, hroG, hcpsG⟩ :=
    ni_gif_header_desc_gates_exs bd info size off gctOff gctEntries iw ih packed lEntries
      d s hmemBd hmemInfo hd hinfoLen hl0 hl1 hl2 hl3 hl4 hl5 hl17 hl18 hl19 hl20
      hiw0 hih0 hiw hih hpacked hle hcOff hcEnt hafter hcent0 hafterLt hlocal hoff64
      hl3_64 hoffl64 hro
  have hframe0 := hframe 0 (.ptr bd 0) (by decide) (by decide) (by decide) (by decide) hl0
  have hframe1 := hframe 1 (.int ⟨64, false⟩ size) (by decide) (by decide) (by decide) (by decide) hl1
  have hframe2 := hframe 2 (.ptr info 0) (by decide) (by decide) (by decide) (by decide) hl2
  have hframe3 := hframe 3 (.int ⟨64, false⟩ off) (by decide) (by decide) (by decide) (by decide) hl3
  have hframe6 := hframe 6 (.int ⟨8, false⟩ tIdx) (by decide) (by decide) (by decide) (by decide) hl6
  have hframe7 := hframe 7 (.int ⟨32, true⟩ hasT) (by decide) (by decide) (by decide) (by decide) hl7
  have hframe17 := hframe 17 (.int ⟨16, false⟩ iw) (by decide) (by decide) (by decide) (by decide) hl17
  have hframe18 := hframe 18 (.int ⟨16, false⟩ ih) (by decide) (by decide) (by decide) (by decide) hl18
  have hframe19 := hframe 19 (.int ⟨8, false⟩ packed) (by decide) (by decide) (by decide) (by decide) hl19
  have hmemBdG : sG.mem bd = some d := by rw [hmemG]; exact hmemBd
  have hmemInfoG : sG.mem info = some infoBlk := by rw [hmemG]; exact hmemInfo
  obtain ⟨s', blk, hst, hblk, hlen, hbd, hro', frameEq,blockEq⟩ :=
    ni_gif_header_desc_stores_exs bd info size iw ih off tIdx hasT packed cOff cEntries after
      d infoBlk sG hmemBdG hmemInfoG hinfoLen hne hframe0 hframe1 hframe2 hframe6 hframe7
      hframe17 hframe18 hframe19 hl21G hl22G hl23G hsize hafterLt hiw hih hprod hv0
      hafter1 hcOff64 hcEnt64 htIdx hhasT hpacked hroG
  exact ⟨s', blk, ExS.seq hg hst, hblk, hlen, hbd, hro', by rw [frameEq,hmemG],blockEq⟩


theorem ni_gif_header_desc_prefix_exs
    (bd : Nat) (d : List UInt8) (hd : d.length < 2 ^ 64) (size off : Nat)
    (s : State) (hmem : s.mem bd = some d)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hsize : off + 9 ≤ size) (hsl : size ≤ d.length)
    (hros : s.ro = false) :
    ∃ s', ExS Gen.prog s gifDescPrefix .normal s' ∧
      s'.locals 0 = some (.ptr bd 0) ∧
      s'.locals 1 = some (.int ⟨64, false⟩ size) ∧
      s'.locals 3 = some (.int ⟨64, false⟩ (off + 9)) ∧
      s'.locals 17 = some (.int ⟨16, false⟩ (rd16le d (off + 4))) ∧
      s'.locals 18 = some (.int ⟨16, false⟩ (rd16le d (off + 6))) ∧
      s'.locals 19 = some (.int ⟨8, false⟩ (byteAt d (off + 8))) ∧
      s'.locals 20 = some (.int ⟨64, false⟩ 0) ∧
      (∀ (i : Nat) (u : Val), i ≠ 3 → i ≠ 17 → i ≠ 18 → i ≠ 19 → i ≠ 20 →
        s.locals i = some u → s'.locals i = some u) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      (∀ (k : Stmt) (r : Outcome) (s'' : State),
        ExS Gen.prog s' k r s'' → ExS Gen.prog s (seqPush gifDescPrefix k) r s'') := by
  have hlen9 : off + 9 < 2 ^ 64 := by omega
  have hpow : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hoff64 : off < 18446744073709551616 := by
    have h : off + 9 < 18446744073709551616 := by simpa [hpow] using hlen9
    omega
  have hlt : off + 9 ≤ d.length := by omega
  have hbd : s.mem bd = some d := hmem
  -- set 20
  have hset20 : ExS Gen.prog s
      (.set 20 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
      .normal { s with locals := s.locals.upd 20 (.int ⟨64, false⟩ 0) } :=
    ExS.set (p := Gen.prog) (i := 20) (e := .cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))
      (v := .int ⟨64, false⟩ 0)
      (EvE.cast (EvE.const (v := .int ⟨32, false⟩ 0)) (u32_u64_cast 0 (by omega)))
  let s1 : State := { s with locals := s.locals.upd 20 (.int ⟨64, false⟩ 0) }
  have hl0_1 : s1.locals 0 = some (.ptr bd 0) := locals_upd_extract 20 (.int ⟨64, false⟩ 0) 0 (by decide) hl0
  have hl1_1 : s1.locals 1 = some (.int ⟨64, false⟩ size) := locals_upd_extract 20 (.int ⟨64, false⟩ 0) 1 (by decide) hl1
  have hl3_1 : s1.locals 3 = some (.int ⟨64, false⟩ off) := locals_upd_extract 20 (.int ⟨64, false⟩ 0) 3 (by decide) hl3
  -- size gate skipped
  have hgtF : EvE Gen.prog s1
      (.bin .gt (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.var 3)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9)))) (.var 1)) (boolVal false) := by
    have hc9 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9)))
        (.int ⟨64, false⟩ 9) :=
      EvE.cast (EvE.const _) (u32_u64_cast 9 (by omega))
    have hadd : EvE Gen.prog s1
        (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9))))
        (.int ⟨64, false⟩ (off + 9)) :=
      EvE.bin (EvE.var hl3_1) hc9 (bin_u64_add off 9 (by omega))
    exact EvE.bin hadd (EvE.var hl1_1) (by rw [bin_u64_gt]; simp [decide_eq_false (by omega : ¬ off + 9 > size)])
  have hskip : ExS Gen.prog s1
      (.ite (.bin .gt (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.var 3)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9)))) (.var 1))
        (.ret (some (.const (.int ⟨32, true⟩ 8)))) .skip) .normal s1 :=
    ExS.ite hgtF (truthy_boolVal false) ExS.skip
  -- read_u16le at off + 4
  have hPtr4 : EvE Gen.prog s1 (.index (.var 0)
      (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1) (.ptr bd (off + 4)) := by
    refine EvE.index (i := off + 4) (t := ⟨64, false⟩) (EvE.var hl0_1) ?_ ?_
    · exact EvE.bin (EvE.var hl3_1)
        (EvE.cast (EvE.const _) (u32_u64_cast 4 (by omega)))
        (bin_u64_add off 4 (by omega))
    · simpa using (ptrAddN_ok hbd (by omega : 0 + (off + 4) * 1 ≤ d.length))
  have hArgs17 : EvArgs Gen.prog s1
      [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1)] [.ptr bd (off + 4)] :=
    EvArgs.cons hPtr4 EvArgs.nil
  let sP4 : State := ⟨frameLocals [0] [.ptr bd (off + 4)], s1.mem, s1.ro⟩
  have hbody17 : ExS Gen.prog sP4 Gen.ni_read_u16le.body
      (.ret (some (.int ⟨16, false⟩ (rd16le d (off + 4))))) sP4 := by
    simpa [sP4, Gen.ni_read_u16le] using
      ni_read_u16le_exs s1.mem bd d (by simpa [s1] using hbd) (off + 4) (by omega) hd s1.ro
  have hcall17 : ExS Gen.prog s1
      (.call (some 17) 0 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1)]) .normal
      { s1 with locals := s1.locals.upd 17 (.int ⟨16, false⟩ (rd16le d (off + 4))), mem := sP4.mem, ro := sP4.ro } :=
    ExS.call_dst hArgs17 rfl rfl hbody17
  let s2 : State := { s1 with locals := s1.locals.upd 17 (.int ⟨16, false⟩ (rd16le d (off + 4))) }
  have hl0_2 : s2.locals 0 = some (.ptr bd 0) := locals_upd_extract 17 (.int ⟨16, false⟩ (rd16le d (off + 4))) 0 (by decide) hl0_1
  have hl1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) := locals_upd_extract 17 (.int ⟨16, false⟩ (rd16le d (off + 4))) 1 (by decide) hl1_1
  have hl3_2 : s2.locals 3 = some (.int ⟨64, false⟩ off) := locals_upd_extract 17 (.int ⟨16, false⟩ (rd16le d (off + 4))) 3 (by decide) hl3_1
  have hl17 : s2.locals 17 = some (.int ⟨16, false⟩ (rd16le d (off + 4))) := by simp [s2]
  -- read_u16le at off + 6
  have hPtr6 : EvE Gen.prog s2 (.index (.var 0)
      (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1) (.ptr bd (off + 6)) := by
    refine EvE.index (i := off + 6) (t := ⟨64, false⟩) (EvE.var hl0_2) ?_ ?_
    · exact EvE.bin (EvE.var hl3_2)
        (EvE.cast (EvE.const _) (u32_u64_cast 6 (by omega)))
        (bin_u64_add off 6 (by omega))
    · simpa using (ptrAddN_ok hbd (by omega : 0 + (off + 6) * 1 ≤ d.length))
  have hArgs18 : EvArgs Gen.prog s2
      [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1)] [.ptr bd (off + 6)] :=
    EvArgs.cons hPtr6 EvArgs.nil
  let sP6 : State := ⟨frameLocals [0] [.ptr bd (off + 6)], s2.mem, s2.ro⟩
  have hbody18 : ExS Gen.prog sP6 Gen.ni_read_u16le.body
      (.ret (some (.int ⟨16, false⟩ (rd16le d (off + 6))))) sP6 := by
    simpa [sP6, Gen.ni_read_u16le] using
      ni_read_u16le_exs s2.mem bd d (by simpa [s2] using hbd) (off + 6) (by omega) hd s2.ro
  have hcall18 : ExS Gen.prog s2
      (.call (some 18) 0 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1)]) .normal
      { s2 with locals := s2.locals.upd 18 (.int ⟨16, false⟩ (rd16le d (off + 6))), mem := sP6.mem, ro := sP6.ro } :=
    ExS.call_dst hArgs18 rfl rfl hbody18
  let s3 : State := { s2 with locals := s2.locals.upd 18 (.int ⟨16, false⟩ (rd16le d (off + 6))) }
  have hl0_3 : s3.locals 0 = some (.ptr bd 0) := locals_upd_extract 18 (.int ⟨16, false⟩ (rd16le d (off + 6))) 0 (by decide) hl0_2
  have hl1_3 : s3.locals 1 = some (.int ⟨64, false⟩ size) := locals_upd_extract 18 (.int ⟨16, false⟩ (rd16le d (off + 6))) 1 (by decide) hl1_2
  have hl3_3 : s3.locals 3 = some (.int ⟨64, false⟩ off) := locals_upd_extract 18 (.int ⟨16, false⟩ (rd16le d (off + 6))) 3 (by decide) hl3_2
  have hl17_3 : s3.locals 17 = some (.int ⟨16, false⟩ (rd16le d (off + 4))) :=
    locals_upd_extract 18 (.int ⟨16, false⟩ (rd16le d (off + 6))) 17 (by decide) hl17
  have hl18_3 : s3.locals 18 = some (.int ⟨16, false⟩ (rd16le d (off + 6))) := by simp [s3]
  -- set 19: packed = d[off+8]
  have hPtr8 : EvE Gen.prog s3 (.index (.var 0)
      (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) 1) (.ptr bd (off + 8)) := by
    refine EvE.index (i := off + 8) (t := ⟨64, false⟩) (EvE.var hl0_3) ?_ ?_
    · exact EvE.bin (EvE.var hl3_3)
        (EvE.cast (EvE.const _) (u32_u64_cast 8 (by omega)))
        (bin_u64_add off 8 (by omega))
    · simpa using (ptrAddN_ok hbd (by omega : 0 + (off + 8) * 1 ≤ d.length))
  have hLoad8 : EvE Gen.prog s3
      (.load (.int ⟨8, false⟩) (.index (.var 0)
        (.bin .add (some ⟨64, false⟩) (.var 3)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) 1))
      (.int ⟨8, false⟩ (byteAt d (off + 8))) :=
    EvE.load hPtr8 (by simpa using load_byte_at s3.mem bd d (by simpa [s3] using hbd) (off + 8) (by omega))
  have hset19 : ExS Gen.prog s3
      (.set 19 (.load (.int ⟨8, false⟩) (.index (.var 0)
        (.bin .add (some ⟨64, false⟩) (.var 3)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) 1))) .normal
      { s3 with locals := s3.locals.upd 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) } :=
    ExS.set hLoad8
  let s4 : State := { s3 with locals := s3.locals.upd 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) }
  have hl0_4 : s4.locals 0 = some (.ptr bd 0) := locals_upd_extract 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) 0 (by decide) hl0_3
  have hl1_4 : s4.locals 1 = some (.int ⟨64, false⟩ size) := locals_upd_extract 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) 1 (by decide) hl1_3
  have hl3_4 : s4.locals 3 = some (.int ⟨64, false⟩ off) := locals_upd_extract 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) 3 (by decide) hl3_3
  have hl17_4 : s4.locals 17 = some (.int ⟨16, false⟩ (rd16le d (off + 4))) :=
    locals_upd_extract 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) 17 (by decide) hl17_3
  have hl18_4 : s4.locals 18 = some (.int ⟨16, false⟩ (rd16le d (off + 6))) :=
    locals_upd_extract 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) 18 (by decide) hl18_3
  have hl19_4 : s4.locals 19 = some (.int ⟨8, false⟩ (byteAt d (off + 8))) := by simp [s4]
  -- set 3: off += 9
  have hAdd9 : EvE Gen.prog s4
      (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 3))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9))))))
      (.int ⟨64, false⟩ (off + 9)) := by
    have hc3 : EvE Gen.prog s4 (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ off) :=
      EvE.cast (EvE.var hl3_4) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff64])
    have hc9 : EvE Gen.prog s4
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9))))
        (.int ⟨64, false⟩ 9) := by
      have h1 : EvE Gen.prog s4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9)))
          (.int ⟨64, false⟩ 9) := EvE.cast (EvE.const _) (u32_u64_cast 9 (by omega))
      exact EvE.cast h1 (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega)])
    have hoff9 : off + 9 < 18446744073709551616 := by simpa [hpow] using hlen9
    exact EvE.cast (EvE.bin hc3 hc9 (bin_u64_add off 9 hlen9))
      (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff9])
  have hset3 : ExS Gen.prog s4
      (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 3))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9))))))) .normal
      { s4 with locals := s4.locals.upd 3 (.int ⟨64, false⟩ (off + 9)) } :=
    ExS.set (v := .int ⟨64, false⟩ (off + 9)) hAdd9
  let s5 : State := { locals := s4.locals.upd 3 (.int ⟨64, false⟩ (off + 9)), mem := s4.mem, ro := s4.ro }
  have hmem5 : s5.mem = s.mem := rfl
  have hro5 : s5.ro = false := by simp [s5, s4, s3, s2, s1, hros]
  refine ⟨s5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem5, hro5, ?_⟩
  · dsimp [gifDescPrefix]
    exact ExS.seq hset20 (ExS.seq hskip (ExS.seq hcall17 (ExS.seq hcall18
      (ExS.seq hset19 (by simpa [s5] using hset3)))))
  · exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 9)) 0 (by decide) hl0_4
  · exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 9)) 1 (by decide) hl1_4
  · simp [s5]
  · exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 9)) 17 (by decide) hl17_4
  · exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 9)) 18 (by decide) hl18_4
  · exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 9)) 19 (by decide) hl19_4
  · exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 9)) 20 (by decide)
      (locals_upd_extract 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) 20 (by decide)
        (locals_upd_extract 18 (.int ⟨16, false⟩ (rd16le d (off + 6))) 20 (by decide)
          (locals_upd_extract 17 (.int ⟨16, false⟩ (rd16le d (off + 4))) 20 (by decide)
            (by
              show (s.locals.upd 20 (.int ⟨64, false⟩ 0)) 20 = some (.int ⟨64, false⟩ 0)
              simp [Locals.upd_same]))))
  · intro i u h3 h17 h18 h19 h20 hu
    have hbase : s1.locals i = some u := by
      dsimp [s1]
      rw [Locals.upd_ne _ _ h20]
      exact hu
    exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 9)) i h3
      (locals_upd_extract 19 (.int ⟨8, false⟩ (byteAt d (off + 8))) i h19
        (locals_upd_extract 18 (.int ⟨16, false⟩ (rd16le d (off + 6))) i h18
          (locals_upd_extract 17 (.int ⟨16, false⟩ (rd16le d (off + 4))) i h17 hbase)))

  · intro k r s'' hk
    dsimp [gifDescPrefix, seqPush]
    exact ExS.seq hset20 (ExS.seq hskip (ExS.seq hcall17 (ExS.seq hcall18
      (ExS.seq hset19 (ExS.seq (by simpa [s5] using hset3) hk)))))



def gifLoop0Body : Stmt :=
  (.ite (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1)) (.seq (.set 16 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))))) (.seq (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 16)) (.const (.int ⟨32, false⟩ 0))) (.seq (.set 15 (.const (.int ⟨32, true⟩ 1))) .brk) .skip) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.var 16))) (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip) (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 16)))))))))) .brk)

def gifGceBody : Stmt :=
  (.seq (.ite (.lor (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) (.var 1)) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) (.const (.int ⟨32, false⟩ 4)))) (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip) (.seq (.set 7 (.bin .ne (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1))) (.const (.int ⟨32, false⟩ 1))) (.const (.int ⟨32, false⟩ 0)))) (.seq (.set 6 (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5))))))) (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip) (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))))))))))


private theorem gif_u8_u32_cast (n : Nat) (h : n < 4294967296) :
    evalCast ⟨32, false⟩ (.int ⟨8, false⟩ n) = .ok (.int ⟨32, false⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h]


private theorem ExS.seq_cont {p : Prog} {s : State} {a b : Stmt} {s1 : State}
    (ha : ExS p s a .cont s1) : ExS p s (.seq a b) .cont s1 := by
  obtain ⟨K, hK⟩ := ha
  refine ⟨K + 1, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [execStmt, hK m (by omega)]

private theorem ExS.cont {p : Prog} {s : State} : ExS p s .cont .cont s := by
  refine ⟨1, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n => simp [execStmt]





theorem ni_gif_loop0_body_zero_exs
    (bd size off : Nat) (d : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hlt : off < size) (hsize : size ≤ d.length) (hzero : byteAt d off = 0)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s gifLoop0Body .brk s' ∧
      s'.locals 3 = some (.int ⟨64, false⟩ (off + 1)) ∧
      s'.locals 15 = some (.int ⟨32, true⟩ 1) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      (∀ (i : Nat) (u : Val), i ≠ 3 → i ≠ 15 → i ≠ 16 →
        s.locals i = some u → s'.locals i = some u) := by
  have hoff1 : off + 1 < 18446744073709551616 := by omega
  have hoff : off < 18446744073709551616 := Nat.lt_of_le_of_lt (Nat.le_add_right off 1) hoff1
  have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1))
      (boolVal true) :=
    EvE.bin (EvE.var hl3) (EvE.var hl1)
      (by rw [bin_u64_lt]; simp [decide_eq_true hlt])
  have hidx : EvE Gen.prog s (.index (.var 0) (.var 3) 1) (.ptr bd off) :=
    EvE.index (EvE.var hl0) (EvE.var hl3)
      (by simpa using ptrAddN_ok hmemBd (by omega : 0 + off * 1 ≤ d.length))
  have hload : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
      (.int ⟨8, false⟩ 0) :=
    EvE.load hidx (by simpa [hzero] using load_byte_at s.mem bd d hmemBd off (by omega))
  have hset16 : ExS Gen.prog s (.set 16 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
      .normal { s with locals := s.locals.upd 16 (.int ⟨8, false⟩ 0) } :=
    ExS.set (v := .int ⟨8, false⟩ 0) hload
  let s1 : State := { s with locals := s.locals.upd 16 (.int ⟨8, false⟩ 0) }
  have hl3_1 : s1.locals 3 = some (.int ⟨64, false⟩ off) :=
    locals_upd_extract 16 (.int ⟨8, false⟩ 0) 3 (by decide) hl3
  have hset3 : ExS Gen.prog s1 (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1))))))) .normal
      { s1 with locals := s1.locals.upd 3 (.int ⟨64, false⟩ (off + 1)) } := by
    have hc3 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ off) :=
      EvE.cast (EvE.var hl3_1) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff])
    have hc1 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1)))) (.int ⟨64, false⟩ 1) := by
      have h : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨64, false⟩ 1) := EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
      exact EvE.cast h (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega)])
    exact ExS.set (v := .int ⟨64, false⟩ (off + 1))
      (EvE.cast (EvE.bin hc3 hc1 (bin_u64_add off 1 hoff1))
        (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff1]))
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨64, false⟩ (off + 1)) }
  have hl16_2 : s2.locals 16 = some (.int ⟨8, false⟩ 0) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 16 (by decide) (by simp [s2, s1])
  have hc16 : EvE Gen.prog s2 (.cast ⟨32, false⟩ (.var 16)) (.int ⟨32, false⟩ 0) :=
    EvE.cast (EvE.var hl16_2) (by simp [evalCast, IntTy.modulus])
  have hzeroT : EvE Gen.prog s2
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 16)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal true) :=
    EvE.bin hc16 (EvE.const _) (by rw [bin_u32_eq]; simp [boolVal, IntTy.i32])
  have hset15 : ExS Gen.prog s2 (.set 15 (.const (.int ⟨32, true⟩ 1))) .normal
      { s2 with locals := s2.locals.upd 15 (.int ⟨32, true⟩ 1) } :=
    ExS.set (v := .int ⟨32, true⟩ 1) (EvE.const _)
  let s3 : State := { s2 with locals := s2.locals.upd 15 (.int ⟨32, true⟩ 1) }
  have hbrk : ExS Gen.prog s3 .brk .brk s3 := ExS.brk
  have hzeroBranch : ExS Gen.prog s2
      (.seq (.set 15 (.const (.int ⟨32, true⟩ 1))) .brk) .brk s3 :=
    ExS.seq hset15 hbrk
  have hite : ExS Gen.prog s2
      (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 16))
        (.const (.int ⟨32, false⟩ 0)))
        (.seq (.set 15 (.const (.int ⟨32, true⟩ 1))) .brk) .skip) .brk s3 :=
    ExS.ite hzeroT (truthy_boolVal true) hzeroBranch
  have hbody : ExS Gen.prog s gifLoop0Body .brk s3 := by
    dsimp [gifLoop0Body]
    exact ExS.ite hcond (truthy_boolVal true)
      (ExS.seq hset16 (ExS.seq hset3 (ExS.seq_brk hite)))
  refine ⟨s3, hbody, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s3, s2, s1]
  · simp [s3]
  · rfl
  · simp [s3, s2, s1, hro]
  · intro i u h3 h15 h16 hu
    exact locals_upd_extract 15 (.int ⟨32, true⟩ 1) i h15
      (locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) i h3
        (locals_upd_extract 16 (.int ⟨8, false⟩ 0) i h16 hu))


theorem ni_gif_loop0_body_nonzero_exs
    (bd size off len : Nat) (d : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hlt : off < size) (hsize : size ≤ d.length)
    (hlen : byteAt d off = len) (hne : len ≠ 0)
    (hbound : off + 1 + len ≤ size) (hlenlt : len < 256)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s gifLoop0Body .normal s' ∧
      s'.locals 3 = some (.int ⟨64, false⟩ (off + 1 + len)) ∧
      s'.locals 16 = some (.int ⟨8, false⟩ len) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      (∀ (i : Nat) (u : Val), i ≠ 3 → i ≠ 16 →
        s.locals i = some u → s'.locals i = some u) := by
  have hoff1 : off + 1 < 18446744073709551616 := by omega
  have hofflen : off + 1 + len < 18446744073709551616 := by
    have : off + 1 + len ≤ d.length := by omega
    omega
  have hcond : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1))
      (boolVal true) :=
    EvE.bin (EvE.var hl3) (EvE.var hl1)
      (by rw [bin_u64_lt]; simp [decide_eq_true hlt])
  have hidx : EvE Gen.prog s (.index (.var 0) (.var 3) 1) (.ptr bd off) :=
    EvE.index (EvE.var hl0) (EvE.var hl3)
      (by simpa using ptrAddN_ok hmemBd (by omega : 0 + off * 1 ≤ d.length))
  have hload : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
      (.int ⟨8, false⟩ len) :=
    EvE.load hidx (by simpa [hlen] using load_byte_at s.mem bd d hmemBd off (by omega))
  have hset16 : ExS Gen.prog s (.set 16 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
      .normal { s with locals := s.locals.upd 16 (.int ⟨8, false⟩ len) } :=
    ExS.set (v := .int ⟨8, false⟩ len) hload
  let s1 : State := { s with locals := s.locals.upd 16 (.int ⟨8, false⟩ len) }
  have hl3_1 : s1.locals 3 = some (.int ⟨64, false⟩ off) :=
    locals_upd_extract 16 (.int ⟨8, false⟩ len) 3 (by decide) hl3
  have hl0_1 : s1.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 16 (.int ⟨8, false⟩ len) 0 (by decide) hl0
  have hset3 : ExS Gen.prog s1 (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1))))))) .normal
      { s1 with locals := s1.locals.upd 3 (.int ⟨64, false⟩ (off + 1)) } := by
    have hoff : off < 18446744073709551616 := Nat.lt_of_le_of_lt (Nat.le_add_right off 1) hoff1
    have hc3 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ off) :=
      EvE.cast (EvE.var hl3_1) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff])
    have hc1 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1)))) (.int ⟨64, false⟩ 1) := by
      have h : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨64, false⟩ 1) := EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
      exact EvE.cast h (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega)])
    exact ExS.set (v := .int ⟨64, false⟩ (off + 1))
      (EvE.cast (EvE.bin hc3 hc1 (bin_u64_add off 1 hoff1))
        (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff1]))
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨64, false⟩ (off + 1)) }
  have hl16_2 : s2.locals 16 = some (.int ⟨8, false⟩ len) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 16 (by decide) (by simp [s2, s1])
  have hl3_2 : s2.locals 3 = some (.int ⟨64, false⟩ (off + 1)) := by simp [s2]
  have hl0_2 : s2.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 0 (by decide) hl0_1
  have hc16 : EvE Gen.prog s2 (.cast ⟨32, false⟩ (.var 16)) (.int ⟨32, false⟩ len) :=
    EvE.cast (EvE.var hl16_2) (by
      have h : len < 4294967296 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h])
  have hneF : EvE Gen.prog s2
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 16)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal false) :=
    EvE.bin hc16 (EvE.const _) (by
      rw [bin_u32_eq]; simp [boolVal, IntTy.i32, decide_eq_false (by omega : ¬ len = 0)])
  have hite : ExS Gen.prog s2
      (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 16))
        (.const (.int ⟨32, false⟩ 0)))
        (.seq (.set 15 (.const (.int ⟨32, true⟩ 1))) .brk) .skip) .normal s2 :=
    ExS.ite hneF (truthy_boolVal false) ExS.skip
  -- length gate
  have hc3b : EvE Gen.prog s2 (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ (off + 1)) :=
    EvE.cast (EvE.var hl3_2) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff1])
  have hc16u : EvE Gen.prog s2 (.cast ⟨64, false⟩ (.var 16)) (.int ⟨64, false⟩ len) := by
    have h64 : evalCast ⟨64, false⟩ (.int ⟨8, false⟩ len) = .ok (.int ⟨64, false⟩ len) := by
      have h : len < 18446744073709551616 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h]
    exact EvE.cast (EvE.var hl16_2) h64
  have hadd : EvE Gen.prog s2
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.var 16)))
      (.int ⟨64, false⟩ (off + 1 + len)) :=
    EvE.bin (EvE.var hl3_2) hc16u (bin_u64_add (off + 1) len (by omega))
  have hl1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 1 (by decide)
      (locals_upd_extract 16 (.int ⟨8, false⟩ len) 1 (by decide) hl1)
  have hgtF : EvE Gen.prog s2
      (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.var 16))) (.var 1)) (boolVal false) :=
    EvE.bin hadd (EvE.var hl1_2) (by
      rw [bin_u64_gt]; simp [boolVal, decide_eq_false (by omega : ¬ off + 1 + len > size)])
  have hgate : ExS Gen.prog s2
      (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.var 16))) (.var 1))
        (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip) .normal s2 :=
    ExS.ite hgtF (truthy_boolVal false) ExS.skip
  have hc16u2 : EvE Gen.prog s2 (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 16)))
      (.int ⟨64, false⟩ len) :=
    EvE.cast hc16u (by
      have h : len < 18446744073709551616 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h])
  have haddc : EvE Gen.prog s2
      (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 16))))
      (.int ⟨64, false⟩ (off + 1 + len)) :=
    EvE.bin hc3b hc16u2 (bin_u64_add (off + 1) len (by omega))
  have hset3b : ExS Gen.prog s2 (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 16)))))) .normal
      { s2 with locals := s2.locals.upd 3 (.int ⟨64, false⟩ (off + 1 + len)) } :=
    ExS.set (v := .int ⟨64, false⟩ (off + 1 + len))
      (EvE.cast haddc (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hofflen]))
  let s3 : State := { s2 with locals := s2.locals.upd 3 (.int ⟨64, false⟩ (off + 1 + len)) }
  have hbody : ExS Gen.prog s gifLoop0Body .normal s3 := by
    dsimp [gifLoop0Body]
    exact ExS.ite hcond (truthy_boolVal true)
      (ExS.seq hset16 (ExS.seq hset3 (ExS.seq hite (ExS.seq hgate (by simpa [s3] using hset3b)))))
  refine ⟨s3, hbody, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s3]
  · simp [s3, s2, s1]
  · rfl
  · simp [s3, s2, s1, hro]
  · intro i u h3 h16 hu
    exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1 + len)) i h3
      (locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) i h3
        (locals_upd_extract 16 (.int ⟨8, false⟩ len) i h16 hu))


theorem ni_gif_header_loop0_exs :
    ∀ (n bd info size off gctOff gctEntries tIdx hasT : Nat) (d : List UInt8) (s : State),
    s.mem bd = some d → d.length < 18446744073709551616 → size ≤ d.length →
    s.locals 0 = some (.ptr bd 0) →
    s.locals 1 = some (.int ⟨64, false⟩ size) →
    s.locals 2 = some (.ptr info 0) →
    s.locals 3 = some (.int ⟨64, false⟩ off) →
    s.locals 4 = some (.int ⟨64, false⟩ gctOff) →
    s.locals 5 = some (.int ⟨64, false⟩ gctEntries) →
    s.locals 6 = some (.int ⟨8, false⟩ tIdx) →
    s.locals 7 = some (.int ⟨32, true⟩ hasT) → s.ro = false →
    ∀ o, gifSkipSubblocks n d size off = some o →
    ∃ s', ExS Gen.prog s Gen.ni_gif_header_loop0 .normal s' ∧
      s'.locals 3 = some (.int ⟨64, false⟩ o) ∧
      s'.locals 15 = some (.int ⟨32, true⟩ 1) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 4 = s.locals 4 ∧
      s'.locals 5 = s.locals 5 ∧ s'.locals 6 = s.locals 6 ∧
      s'.locals 7 = s.locals 7
  | 0, bd, info, size, off, gctOff, gctEntries, tIdx, hasT, d, s,
      hm, hd, hsize, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hro, o, hspec => by
      simp [gifSkipSubblocks] at hspec
  | n + 1, bd, info, size, off, gctOff, gctEntries, tIdx, hasT, d, s,
      hm, hd, hsize, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hro, o, hspec => by
      simp only [gifSkipSubblocks] at hspec
      by_cases hlt : off < size
      · rw [if_pos hlt] at hspec
        by_cases hz : byteAt d off = 0
        · rw [if_pos hz] at hspec
          have ho : off + 1 = o := Option.some.inj hspec
          obtain ⟨s', hbody, h3, h15, hmem, hro', hframeZ⟩ :=
            ni_gif_loop0_body_zero_exs bd size off d s hm hd hl0 hl1 hl3 hlt hsize hz hro
          have hloop : ExS Gen.prog s Gen.ni_gif_header_loop0 .normal s' := by
            dsimp [Gen.ni_gif_header_loop0]
            exact ExS.loop_brk hbody
          exact ⟨s', hloop, by rw [← ho]; exact h3, h15, hmem, hro',
            by rw [hl0]; exact hframeZ 0 (.ptr bd 0) (by decide) (by decide) (by decide) hl0,
            by rw [hl1]; exact hframeZ 1 (.int ⟨64, false⟩ size) (by decide) (by decide) (by decide) hl1,
            by rw [hl2]; exact hframeZ 2 (.ptr info 0) (by decide) (by decide) (by decide) hl2,
            by rw [hl4]; exact hframeZ 4 (.int ⟨64, false⟩ gctOff) (by decide) (by decide) (by decide) hl4,
            by rw [hl5]; exact hframeZ 5 (.int ⟨64, false⟩ gctEntries) (by decide) (by decide) (by decide) hl5,
            by rw [hl6]; exact hframeZ 6 (.int ⟨8, false⟩ tIdx) (by decide) (by decide) (by decide) hl6,
            by rw [hl7]; exact hframeZ 7 (.int ⟨32, true⟩ hasT) (by decide) (by decide) (by decide) hl7⟩
        · rw [if_neg hz] at hspec
          by_cases hble : off + 1 + byteAt d off ≤ size
          · rw [if_pos hble] at hspec
            have hrec : gifSkipSubblocks n d size (off + 1 + byteAt d off) = some o := hspec
            have hlenlt : byteAt d off < 256 := byteAt_lt d off
            obtain ⟨s', hbody, h3, h16, hmem, hro', hframe⟩ :=
              ni_gif_loop0_body_nonzero_exs bd size off (byteAt d off) d s hm hd hl0 hl1 hl3
                hlt hsize rfl hz hble hlenlt hro
            have hl0' : s'.locals 0 = some (.ptr bd 0) :=
              hframe 0 (.ptr bd 0) (by decide) (by decide) hl0
            have hl1' : s'.locals 1 = some (.int ⟨64, false⟩ size) :=
              hframe 1 (.int ⟨64, false⟩ size) (by decide) (by decide) hl1
            have hl2' : s'.locals 2 = some (.ptr info 0) :=
              hframe 2 (.ptr info 0) (by decide) (by decide) hl2
            have hl4' : s'.locals 4 = some (.int ⟨64, false⟩ gctOff) :=
              hframe 4 (.int ⟨64, false⟩ gctOff) (by decide) (by decide) hl4
            have hl5' : s'.locals 5 = some (.int ⟨64, false⟩ gctEntries) :=
              hframe 5 (.int ⟨64, false⟩ gctEntries) (by decide) (by decide) hl5
            have hmem' : s'.mem bd = some d := by rw [hmem]; exact hm
            obtain ⟨s'', hloop, h3'', h15'', hmem'', hro'', hf0, hf1, hf2, hf4, hf5, hf6, hf7⟩ :=
              ni_gif_header_loop0_exs n bd info size (off + 1 + byteAt d off) gctOff gctEntries
                tIdx hasT d s' hmem' hd hsize hl0' hl1' hl2' h3 hl4' hl5'
                (hframe 6 (.int ⟨8, false⟩ tIdx) (by decide) (by decide) hl6)
                (hframe 7 (.int ⟨32, true⟩ hasT) (by decide) (by decide) hl7) hro' o hrec
            have hstep : ExS Gen.prog s' .skip .normal s' := ExS.skip
            have hloop0 : ExS Gen.prog s Gen.ni_gif_header_loop0 .normal s'' := by
              dsimp [Gen.ni_gif_header_loop0]
              exact ExS.loop_next hbody (Or.inl rfl) hstep hloop
            exact ⟨s'', hloop0, h3'', h15'', by rw [hmem'', hmem], hro'',
              by rw [hf0, hl0]; exact hframe 0 (.ptr bd 0) (by decide) (by decide) hl0,
              by rw [hf1, hl1]; exact hframe 1 (.int ⟨64, false⟩ size) (by decide) (by decide) hl1,
              by rw [hf2, hl2]; exact hframe 2 (.ptr info 0) (by decide) (by decide) hl2,
              by rw [hf4, hl4]; exact hframe 4 (.int ⟨64, false⟩ gctOff) (by decide) (by decide) hl4,
              by rw [hf5, hl5]; exact hframe 5 (.int ⟨64, false⟩ gctEntries) (by decide) (by decide) hl5,
              by rw [hf6, hl6]; exact hframe 6 (.int ⟨8, false⟩ tIdx) (by decide) (by decide) hl6,
              by rw [hf7, hl7]; exact hframe 7 (.int ⟨32, true⟩ hasT) (by decide) (by decide) hl7⟩
          · rw [if_neg hble] at hspec
            exact absurd hspec (by simp)
      · rw [if_neg hlt] at hspec
        exact absurd hspec (by simp)

def gifExtTail : Stmt :=
  (.seq (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.const (.int ⟨32, false⟩ 249))) (.seq (.ite (.lor (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) (.var 1)) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) (.const (.int ⟨32, false⟩ 4)))) (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip) (.seq (.set 7 (.bin .ne (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1))) (.const (.int ⟨32, false⟩ 1))) (.const (.int ⟨32, false⟩ 0)))) (.seq (.set 6 (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5))))))) (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip) (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))))))))) (.seq (.set 15 (.const (.int ⟨32, true⟩ 0))) (.seq Gen.ni_gif_header_loop0 (.ite (.bin .eq (some ⟨32, true⟩) (.var 15) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip)))) .cont)

def gifExtBranch : Stmt :=
  (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip) (.seq (.set 14 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))))) (.seq (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.const (.int ⟨32, false⟩ 249))) (.seq (.ite (.lor (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) (.var 1)) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) (.const (.int ⟨32, false⟩ 4)))) (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip) (.seq (.set 7 (.bin .ne (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1))) (.const (.int ⟨32, false⟩ 1))) (.const (.int ⟨32, false⟩ 0)))) (.seq (.set 6 (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5))))))) (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip) (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))))))))) (.seq (.set 15 (.const (.int ⟨32, true⟩ 0))) (.seq Gen.ni_gif_header_loop0 (.ite (.bin .eq (some ⟨32, true⟩) (.var 15) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip)))) .cont))))

def gifHeadPre : Stmt :=
  .seq (.set 13 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
    (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
          (.const (.int ⟨32, false⟩ 1)))))))
      (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13))
        (.const (.int ⟨32, false⟩ 59))) (.ret (some (.const (.int ⟨32, true⟩ 20)))) .skip))

theorem ni_gif_head_pre_exs
    (bd size off : Nat) (d : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hlt : off < size) (hsize : size ≤ d.length)
    (hbyte : byteAt d off = 0x21) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s gifHeadPre .normal s' ∧
      s'.locals 3 = some (.int ⟨64, false⟩ (off + 1)) ∧
      s'.locals 13 = some (.int ⟨8, false⟩ 0x21) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      (∀ (i : Nat) (u : Val), i ≠ 3 → i ≠ 13 →
        s.locals i = some u → s'.locals i = some u) ∧
      (∀ (k : Stmt) (r : Outcome) (s'' : State),
        ExS Gen.prog s' k r s'' → ExS Gen.prog s (seqPush gifHeadPre k) r s'') := by
  have hoff1 : off + 1 < 18446744073709551616 := by omega
  have hoff : off < 18446744073709551616 := Nat.lt_of_le_of_lt (Nat.le_add_right off 1) hoff1
  have hidx : EvE Gen.prog s (.index (.var 0) (.var 3) 1) (.ptr bd off) :=
    EvE.index (EvE.var hl0) (EvE.var hl3)
      (by simpa using ptrAddN_ok hmemBd (by omega : 0 + off * 1 ≤ d.length))
  have hload : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
      (.int ⟨8, false⟩ 0x21) :=
    EvE.load hidx (by simpa [hbyte] using load_byte_at s.mem bd d hmemBd off (by omega))
  have hset13 : ExS Gen.prog s (.set 13 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
      .normal { s with locals := s.locals.upd 13 (.int ⟨8, false⟩ 0x21) } :=
    ExS.set (v := .int ⟨8, false⟩ 0x21) hload
  let s1 : State := { s with locals := s.locals.upd 13 (.int ⟨8, false⟩ 0x21) }
  have hl3_1 : s1.locals 3 = some (.int ⟨64, false⟩ off) :=
    locals_upd_extract 13 (.int ⟨8, false⟩ 0x21) 3 (by decide) hl3
  have hset3 : ExS Gen.prog s1 (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1))))))) .normal
      { s1 with locals := s1.locals.upd 3 (.int ⟨64, false⟩ (off + 1)) } := by
    have hc3 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ off) :=
      EvE.cast (EvE.var hl3_1) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff])
    have hc1 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1)))) (.int ⟨64, false⟩ 1) := by
      have h : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨64, false⟩ 1) := EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
      exact EvE.cast h (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega)])
    exact ExS.set (v := .int ⟨64, false⟩ (off + 1))
      (EvE.cast (EvE.bin hc3 hc1 (bin_u64_add off 1 hoff1))
        (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff1]))
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨64, false⟩ (off + 1)) }
  have hl13_2 : s2.locals 13 = some (.int ⟨8, false⟩ 0x21) := by simp [s2, s1]
  have hc13 : EvE Gen.prog s2 (.cast ⟨32, false⟩ (.var 13)) (.int ⟨32, false⟩ 0x21) :=
    EvE.cast (EvE.var hl13_2) (by
      have h : 0x21 < 4294967296 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h])
  have heq59 : EvE Gen.prog s2
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13)) (.const (.int ⟨32, false⟩ 59)))
      (boolVal false) :=
    EvE.bin hc13 (EvE.const _) (by
      rw [bin_u32_eq]; simp [boolVal, IntTy.i32,
        decide_eq_false (by decide : ¬ 0x21 = 59)])
  have hite : ExS Gen.prog s2
      (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13))
        (.const (.int ⟨32, false⟩ 59))) (.ret (some (.const (.int ⟨32, true⟩ 20)))) .skip)
      .normal s2 :=
    ExS.ite heq59 (truthy_boolVal false) ExS.skip
  refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [gifHeadPre]
    exact ExS.seq hset13 (ExS.seq hset3 hite)
  · simp [s2]
  · simp [s2, s1]
  · rfl
  · simp [s2, s1, hro]
  · intro i u h3 h13 hu
    exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) i h3
      (locals_upd_extract 13 (.int ⟨8, false⟩ 0x21) i h13 hu)
  · intro k r s'' hk
    dsimp [gifHeadPre, seqPush]
    exact ExS.seq hset13 (ExS.seq hset3 (ExS.seq hite hk))

theorem ni_gif_loop_head21_exs
    (bd size off : Nat) (d : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hlt : off < size) (hlt2 : off + 1 < size) (hsize : size ≤ d.length)
    (hbyte : byteAt d off = 0x21) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.seq (.set 13 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
          (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
              (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
                (.const (.int ⟨32, false⟩ 1)))))))
            (.seq (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13))
                (.const (.int ⟨32, false⟩ 59))) (.ret (some (.const (.int ⟨32, true⟩ 20)))) .skip)
              (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 1))
                  (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip)
                (.seq (.set 14 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
                  (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
                    (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
                      (.const (.int ⟨32, false⟩ 1)))))))))))) .normal s' ∧
      s'.locals 3 = some (.int ⟨64, false⟩ (off + 2)) ∧
      s'.locals 13 = some (.int ⟨8, false⟩ 0x21) ∧
      s'.locals 14 = some (.int ⟨8, false⟩ (byteAt d (off + 1))) ∧
      s'.mem = s.mem ∧ s'.ro = false := by
  have hoff1 : off + 1 < 18446744073709551616 := by omega
  have hoff2 : off + 2 < 18446744073709551616 := by omega
  have hoff : off < 18446744073709551616 := Nat.lt_of_le_of_lt (Nat.le_add_right off 2) hoff2
  have hidx0 : EvE Gen.prog s (.index (.var 0) (.var 3) 1) (.ptr bd off) :=
    EvE.index (EvE.var hl0) (EvE.var hl3)
      (by simpa using ptrAddN_ok hmemBd (by omega : 0 + off * 1 ≤ d.length))
  have hload0 : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
      (.int ⟨8, false⟩ 0x21) :=
    EvE.load hidx0 (by simpa [hbyte] using load_byte_at s.mem bd d hmemBd off (by omega))
  have hset13 : ExS Gen.prog s (.set 13 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
      .normal { s with locals := s.locals.upd 13 (.int ⟨8, false⟩ 0x21) } :=
    ExS.set (v := .int ⟨8, false⟩ 0x21) hload0
  let s1 : State := { s with locals := s.locals.upd 13 (.int ⟨8, false⟩ 0x21) }
  have hl3_1 : s1.locals 3 = some (.int ⟨64, false⟩ off) :=
    locals_upd_extract 13 (.int ⟨8, false⟩ 0x21) 3 (by decide) hl3
  have hl0_1 : s1.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 13 (.int ⟨8, false⟩ 0x21) 0 (by decide) hl0
  have hset3 : ExS Gen.prog s1 (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1))))))) .normal
      { s1 with locals := s1.locals.upd 3 (.int ⟨64, false⟩ (off + 1)) } := by
    have hc3 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ off) :=
      EvE.cast (EvE.var hl3_1) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff])
    have hc1 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1)))) (.int ⟨64, false⟩ 1) := by
      have h : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨64, false⟩ 1) := EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
      exact EvE.cast h (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega)])
    exact ExS.set (v := .int ⟨64, false⟩ (off + 1))
      (EvE.cast (EvE.bin hc3 hc1 (bin_u64_add off 1 hoff1))
        (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff1]))
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨64, false⟩ (off + 1)) }
  have hl13_2 : s2.locals 13 = some (.int ⟨8, false⟩ 0x21) := by simp [s2, s1]
  have hl3_2 : s2.locals 3 = some (.int ⟨64, false⟩ (off + 1)) := by simp [s2]
  have hl0_2 : s2.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 0 (by decide) hl0_1
  have hl1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) := by
    have := locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 1 (by decide)
      (locals_upd_extract 13 (.int ⟨8, false⟩ 0x21) 1 (by decide) hl1)
    simpa [s2, s1] using this
  have hc13 : EvE Gen.prog s2 (.cast ⟨32, false⟩ (.var 13)) (.int ⟨32, false⟩ 0x21) :=
    EvE.cast (EvE.var hl13_2) (by
      have h : 0x21 < 4294967296 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h])
  have heq59 : EvE Gen.prog s2
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13)) (.const (.int ⟨32, false⟩ 59)))
      (boolVal false) :=
    EvE.bin hc13 (EvE.const _) (by
      rw [bin_u32_eq]; simp [boolVal, IntTy.i32,
        decide_eq_false (by decide : ¬ 0x21 = 59)])
  have hite59 : ExS Gen.prog s2
      (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13))
        (.const (.int ⟨32, false⟩ 59))) (.ret (some (.const (.int ⟨32, true⟩ 20)))) .skip)
      .normal s2 :=
    ExS.ite heq59 (truthy_boolVal false) ExS.skip
  have hgeF : EvE Gen.prog s2 (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 1))
      (boolVal false) :=
    EvE.bin (EvE.var hl3_2) (EvE.var hl1_2)
      (bin_u64_ge_false (off + 1) size hlt2)
  have hgate : ExS Gen.prog s2
      (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 1))
        (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip) .normal s2 :=
    ExS.ite hgeF (truthy_boolVal false) ExS.skip
  have hidx1 : EvE Gen.prog s2 (.index (.var 0) (.var 3) 1) (.ptr bd (off + 1)) :=
    EvE.index (EvE.var hl0_2) (EvE.var hl3_2)
      (by simpa using ptrAddN_ok (by simpa [s2, s1] using hmemBd) (by omega : 0 + (off + 1) * 1 ≤ d.length))
  have hload1 : EvE Gen.prog s2 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
      (.int ⟨8, false⟩ (byteAt d (off + 1))) :=
    EvE.load hidx1 (by simpa using load_byte_at s2.mem bd d (by simpa [s2, s1] using hmemBd) (off + 1) (by omega))
  have hset14 : ExS Gen.prog s2 (.set 14 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
      .normal { s2 with locals := s2.locals.upd 14 (.int ⟨8, false⟩ (byteAt d (off + 1))) } :=
    ExS.set (v := .int ⟨8, false⟩ (byteAt d (off + 1))) hload1
  let s3 : State := { s2 with locals := s2.locals.upd 14 (.int ⟨8, false⟩ (byteAt d (off + 1))) }
  have hl3_3 : s3.locals 3 = some (.int ⟨64, false⟩ (off + 1)) :=
    locals_upd_extract 14 (.int ⟨8, false⟩ (byteAt d (off + 1))) 3 (by decide) hl3_2
  have hset3b : ExS Gen.prog s3 (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1))))))) .normal
      { s3 with locals := s3.locals.upd 3 (.int ⟨64, false⟩ (off + 2)) } := by
    have hc3 : EvE Gen.prog s3 (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ (off + 1)) :=
      EvE.cast (EvE.var hl3_3) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff1])
    have hc1 : EvE Gen.prog s3 (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1)))) (.int ⟨64, false⟩ 1) := by
      have h : EvE Gen.prog s3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨64, false⟩ 1) := EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
      exact EvE.cast h (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega)])
    exact ExS.set (v := .int ⟨64, false⟩ (off + 2))
      (EvE.cast (EvE.bin hc3 hc1 (bin_u64_add (off + 1) 1 hoff2))
        (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff2]))
  let s4 : State := { s3 with locals := s3.locals.upd 3 (.int ⟨64, false⟩ (off + 2)) }
  refine ⟨s4, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · exact ExS.seq hset13 (ExS.seq hset3 (ExS.seq hite59 (ExS.seq hgate (ExS.seq hset14 hset3b))))
  · simp [s4, s3, s2, s1]
  · simp [s4, s3, s2, s1]
  · simp [s4, s3, s2, s1]
  · simp [s4, s3, s2, s1, hro]

theorem ni_gif_gce_exs
    (bd size off : Nat) (d : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (h6 : off + 6 ≤ size) (hsize : size ≤ d.length)
    (h4 : byteAt d off = 4) (h0 : byteAt d (off + 5) = 0)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s gifGceBody .normal s' ∧
      s'.locals 3 = some (.int ⟨64, false⟩ (off + 6)) ∧
      s'.locals 6 = some (.int ⟨8, false⟩ (byteAt d (off + 4))) ∧
      s'.locals 7 = some (.int ⟨32, true⟩
        (if (byteAt d (off + 1)) &&& 1 ≠ 0 then 1 else 0)) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      (∀ (i : Nat) (u : Val), i ≠ 3 → i ≠ 6 → i ≠ 7 →
        s.locals i = some u → s'.locals i = some u) := by
  have hoff6 : off + 6 < 18446744073709551616 := by omega
  -- first gate skipped
  have hidx0 : EvE Gen.prog s (.index (.var 0) (.var 3) 1) (.ptr bd off) :=
    EvE.index (EvE.var hl0) (EvE.var hl3)
      (by simpa using ptrAddN_ok hmemBd (by omega : 0 + off * 1 ≤ d.length))
  have hload0 : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
      (.int ⟨8, false⟩ 4) :=
    EvE.load hidx0 (by simpa [h4] using load_byte_at s.mem bd d hmemBd off (by omega))
  have hcast0 : EvE Gen.prog s (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
      (.index (.var 0) (.var 3) 1))) (.int ⟨32, false⟩ 4) :=
    EvE.cast hload0 (by
      have : 4 < 4294967296 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt this])
  have hgtF : EvE Gen.prog s
      (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) (.var 1)) (boolVal false) := by
    have hadd : EvE Gen.prog s
        (.bin .add (some ⟨64, false⟩) (.var 3)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) (.int ⟨64, false⟩ (off + 6)) :=
      EvE.bin (EvE.var hl3) (EvE.cast (EvE.const _) (u32_u64_cast 6 (by omega)))
        (bin_u64_add off 6 hoff6)
    exact EvE.bin hadd (EvE.var hl1)
      (by rw [bin_u64_gt]; simp [boolVal, decide_eq_false (by omega : ¬ off + 6 > size)])
  have hneF : EvE Gen.prog s
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.var 3) 1))) (.const (.int ⟨32, false⟩ 4))) (boolVal false) :=
    EvE.bin hcast0 (EvE.const _) (by
      rw [bin_u32_ne]
      simp [boolVal, IntTy.i32])
  have hgate : ExS Gen.prog s
      (.ite (.lor (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) (.var 1))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.var 3) 1))) (.const (.int ⟨32, false⟩ 4))))
        (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip) .normal s :=
    ExS.ite (EvE.lor_false hgtF (truthy_boolVal false) hneF (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  -- set 7
  have hidx1 : EvE Gen.prog s
      (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1) (.ptr bd (off + 1)) := by
    refine EvE.index (i := off + 1) (t := ⟨64, false⟩) (EvE.var hl0) ?_ ?_
    · exact EvE.bin (EvE.var hl3) (EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega)))
        (bin_u64_add off 1 (by omega))
    · simpa using ptrAddN_ok hmemBd (by omega : 0 + (off + 1) * 1 ≤ d.length)
  have hload1 : EvE Gen.prog s (.load (.int ⟨8, false⟩)
      (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1))
      (.int ⟨8, false⟩ (byteAt d (off + 1))) :=
    EvE.load hidx1 (by simpa using load_byte_at s.mem bd d hmemBd (off + 1) (by omega))
  have hcast1 : EvE Gen.prog s (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
      (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1)))
      (.int ⟨32, false⟩ (byteAt d (off + 1))) :=
    EvE.cast hload1 (by
      have := byteAt_lt d (off + 1); have h : byteAt d (off + 1) < 4294967296 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h])
  have hband1 : EvE Gen.prog s
      (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1)))
        (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (byteAt d (off + 1) &&& 1)) :=
    EvE.bin hcast1 (EvE.const _) (bin_u32_band _ _)
  have hne1 : EvE Gen.prog s
      (.bin .ne (some ⟨32, false⟩)
        (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1)))
          (.const (.int ⟨32, false⟩ 1)))
        (.const (.int ⟨32, false⟩ 0)))
      (.int ⟨32, true⟩ (if (byteAt d (off + 1)) &&& 1 ≠ 0 then 1 else 0)) :=
    EvE.bin hband1 (EvE.const _) (by
      rw [bin_u32_ne]; simp [boolVal, IntTy.i32])
  have hset7 : ExS Gen.prog s
      (.set 7 (.bin .ne (some ⟨32, false⟩)
        (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1)))
          (.const (.int ⟨32, false⟩ 1)))
        (.const (.int ⟨32, false⟩ 0)))) .normal
      { s with locals := s.locals.upd 7 (.int ⟨32, true⟩
          (if (byteAt d (off + 1)) &&& 1 ≠ 0 then 1 else 0)) } :=
    ExS.set (v := .int ⟨32, true⟩ (if (byteAt d (off + 1)) &&& 1 ≠ 0 then 1 else 0)) hne1
  let s1 : State := { s with locals := s.locals.upd 7 (.int ⟨32, true⟩
    (if (byteAt d (off + 1)) &&& 1 ≠ 0 then 1 else 0)) }
  have hl3_1 : s1.locals 3 = some (.int ⟨64, false⟩ off) :=
    locals_upd_extract 7 (.int ⟨32, true⟩ (if (byteAt d (off + 1)) &&& 1 ≠ 0 then 1 else 0)) 3 (by decide) hl3
  have hl0_1 : s1.locals 0 = some (.ptr bd 0) := locals_upd_extract 7 (.int ⟨32, true⟩ (if (byteAt d (off + 1)) &&& 1 ≠ 0 then 1 else 0)) 0 (by decide) hl0
  -- set 6
  have hidx4 : EvE Gen.prog s1 (.index (.var 0)
      (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1) (.ptr bd (off + 4)) := by
    refine EvE.index (i := off + 4) (t := ⟨64, false⟩) (EvE.var hl0_1) ?_ ?_
    · exact EvE.bin (EvE.var hl3_1) (EvE.cast (EvE.const _) (u32_u64_cast 4 (by omega)))
        (bin_u64_add off 4 (by omega))
    · simpa using ptrAddN_ok hmemBd (by omega : 0 + (off + 4) * 1 ≤ d.length)
  have hload4 : EvE Gen.prog s1 (.load (.int ⟨8, false⟩)
      (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))
      (.int ⟨8, false⟩ (byteAt d (off + 4))) :=
    EvE.load hidx4 (by simpa using load_byte_at s1.mem bd d (by simpa [s1] using hmemBd) (off + 4) (by omega))
  have hset6 : ExS Gen.prog s1 (.set 6 (.load (.int ⟨8, false⟩)
      (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) .normal
      { s1 with locals := s1.locals.upd 6 (.int ⟨8, false⟩ (byteAt d (off + 4))) } :=
    ExS.set (v := .int ⟨8, false⟩ (byteAt d (off + 4))) hload4
  let s2 : State := { s1 with locals := s1.locals.upd 6 (.int ⟨8, false⟩ (byteAt d (off + 4))) }
  have hl0_2 : s2.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 6 (.int ⟨8, false⟩ (byteAt d (off + 4))) 0 (by decide) hl0_1
  have hl3_2 : s2.locals 3 = some (.int ⟨64, false⟩ off) :=
    locals_upd_extract 6 (.int ⟨8, false⟩ (byteAt d (off + 4))) 3 (by decide) hl3_1
  have hl7_2 : s2.locals 7 = some (.int ⟨32, true⟩
      (if (byteAt d (off + 1)) &&& 1 ≠ 0 then 1 else 0)) := by simp [s2, s1]
  have hoff : off < 18446744073709551616 := Nat.lt_of_le_of_lt (Nat.le_add_right off 6) hoff6
  have hoff5 : off + 5 < 18446744073709551616 := Nat.lt_of_le_of_lt (by omega) hoff6
  -- set 3 = off + 5
  have hset3a : ExS Gen.prog s2 (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 5))))))) .normal
      { s2 with locals := s2.locals.upd 3 (.int ⟨64, false⟩ (off + 5)) } := by
    have hc3 : EvE Gen.prog s2 (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ off) :=
      EvE.cast (EvE.var hl3_2) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff])
    have hc5 : EvE Gen.prog s2 (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 5)))) (.int ⟨64, false⟩ 5) := by
      have h : EvE Gen.prog s2 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))
          (.int ⟨64, false⟩ 5) :=
        EvE.cast (EvE.const (v := .int ⟨32, false⟩ 5)) (u32_u64_cast 5 (by omega))
      exact EvE.cast h (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega)])
    exact ExS.set (v := .int ⟨64, false⟩ (off + 5))
      (EvE.cast (EvE.bin hc3 hc5 (bin_u64_add off 5 (by omega)))
        (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff5]))
  let s3 : State := { s2 with locals := s2.locals.upd 3 (.int ⟨64, false⟩ (off + 5)) }
  have hl3_3 : s3.locals 3 = some (.int ⟨64, false⟩ (off + 5)) := by simp [s3]
  have hl0_3 : s3.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 5)) 0 (by decide) hl0_2
  -- zero gate skipped
  have hidxz : EvE Gen.prog s3 (.index (.var 0) (.var 3) 1) (.ptr bd (off + 5)) :=
    EvE.index (EvE.var hl0_3) (EvE.var hl3_3)
      (by simpa using ptrAddN_ok (by simpa [s3, s2, s1] using hmemBd) (by omega : 0 + (off + 5) * 1 ≤ d.length))
  have hloadz : EvE Gen.prog s3 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
      (.int ⟨8, false⟩ 0) :=
    EvE.load hidxz (by simpa [h0] using load_byte_at s3.mem bd d (by simpa [s3, s2, s1] using hmemBd) (off + 5) (by omega))
  have hcastz : EvE Gen.prog s3 (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
      (.index (.var 0) (.var 3) 1))) (.int ⟨32, false⟩ 0) :=
    EvE.cast hloadz (by simp [evalCast, IntTy.modulus])
  have hnez : EvE Gen.prog s3
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.var 3) 1))) (.const (.int ⟨32, false⟩ 0))) (boolVal false) :=
    EvE.bin hcastz (EvE.const _) (by
      rw [bin_u32_ne]; simp [boolVal, IntTy.i32])
  have hgatez : ExS Gen.prog s3
      (.ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.var 3) 1))) (.const (.int ⟨32, false⟩ 0)))
        (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip) .normal s3 :=
    ExS.ite hnez (truthy_boolVal false) ExS.skip
  -- set 3 = off + 6
  have hset3b : ExS Gen.prog s3 (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1))))))) .normal
      { s3 with locals := s3.locals.upd 3 (.int ⟨64, false⟩ (off + 6)) } := by
    have hc3 : EvE Gen.prog s3 (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ (off + 5)) :=
      EvE.cast (EvE.var hl3_3) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff5])
    have hc1 : EvE Gen.prog s3 (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1)))) (.int ⟨64, false⟩ 1) := by
      have h : EvE Gen.prog s3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨64, false⟩ 1) :=
        EvE.cast (EvE.const (v := .int ⟨32, false⟩ 1)) (u32_u64_cast 1 (by omega))
      exact EvE.cast h (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega)])
    exact ExS.set (v := .int ⟨64, false⟩ (off + 6))
      (EvE.cast (EvE.bin hc3 hc1 (bin_u64_add (off + 5) 1 (by omega)))
        (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff6]))
  let s4 : State := { s3 with locals := s3.locals.upd 3 (.int ⟨64, false⟩ (off + 6)) }
  refine ⟨s4, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · dsimp [gifGceBody]
    exact ExS.seq hgate (ExS.seq hset7 (ExS.seq hset6 (ExS.seq hset3a
      (ExS.seq hgatez hset3b))))
  · simp [s4, s3]
  · simp [s4, s3, s2]
  · simp [s4, s3, s2, s1]
  · simp [s4, s3, s2, s1, hro]
  · intro i u h3 h6 h7 hu
    exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 6)) i h3
      (locals_upd_extract 3 (.int ⟨64, false⟩ (off + 5)) i h3
        (locals_upd_extract 6 (.int ⟨8, false⟩ (byteAt d (off + 4))) i h6
          (locals_upd_extract 7 (.int ⟨32, true⟩
            (if (byteAt d (off + 1)) &&& 1 ≠ 0 then 1 else 0)) i h7 hu)))

def gifLoopHead : Stmt :=
  .seq (.set 13 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))))) (.seq (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13)) (.const (.int ⟨32, false⟩ 59))) (.ret (some (.const (.int ⟨32, true⟩ 20)))) .skip) (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13)) (.const (.int ⟨32, false⟩ 33))) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip) (.seq (.set 14 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))))) (.seq (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.const (.int ⟨32, false⟩ 249))) (.seq (.ite (.lor (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) (.var 1)) (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) (.const (.int ⟨32, false⟩ 4)))) (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip) (.seq (.set 7 (.bin .ne (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) 1))) (.const (.int ⟨32, false⟩ 1))) (.const (.int ⟨32, false⟩ 0)))) (.seq (.set 6 (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1))) (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5))))))) (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) (.const (.int ⟨32, false⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip) (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))))))))) (.seq (.set 15 (.const (.int ⟨32, true⟩ 0))) (.seq Gen.ni_gif_header_loop0 (.ite (.bin .eq (some ⟨32, true⟩) (.var 15) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip)))) .cont)))) .skip)))

def gifLoopBranch : Stmt :=
  (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13)) (.const (.int ⟨32, false⟩ 44))) (.seq (.set 20 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9)))) (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 8)))) .skip) (.seq (.call (some 17) 0 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) 1)]) (.seq (.call (some 18) 0 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 6)))) 1)]) (.seq (.set 19 (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))) 1))) (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 9))))))) (.seq (.ite (.lor (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17)) (.const (.int ⟨32, false⟩ 0))) (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 18)) (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 8)))) .skip) (.seq (.ite (.bin .ne (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19)) (.const (.int ⟨32, false⟩ 128))) (.const (.int ⟨32, false⟩ 0))) (.set 20 (.bin .shl (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))) (.bin .add (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19)) (.const (.int ⟨32, false⟩ 7))) (.const (.int ⟨32, false⟩ 1))))) .skip) (.seq (.ite (.bin .ne (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 3) (.bin .mul (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))) (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip) (.seq (.set 21 (.var 3)) (.seq (.set 22 (.var 20)) (.set 23 (.bin .add (some ⟨64, false⟩) (.var 3) (.bin .mul (some ⟨64, false⟩) (.var 20) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))))))) (.seq (.set 21 (.var 4)) (.seq (.set 22 (.var 5)) (.set 23 (.var 3))))) (.seq (.ite (.bin .eq (some ⟨64, false⟩) (.var 22) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 10)))) .skip) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 23) (.var 1)) (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) (.seq (.store (.int ⟨64, false⟩) (.field (.var 2) 0) (.bin .mul (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 17)) (.cast ⟨64, false⟩ (.var 18))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))) (.seq (.store (.int ⟨64, false⟩) (.field (.var 2) 8) (.var 21)) (.seq (.store (.int ⟨64, false⟩) (.field (.var 2) 16) (.var 22)) (.seq (.store (.int ⟨64, false⟩) (.field (.var 2) 24) (.bin .add (some ⟨64, false⟩) (.var 23) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))) (.seq (.store (.int ⟨16, false⟩) (.field (.var 2) 32) (.var 17)) (.seq (.store (.int ⟨16, false⟩) (.field (.var 2) 34) (.var 18)) (.seq (.store (.int ⟨8, false⟩) (.field (.var 2) 36) (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 23) 1))) (.seq (.store (.int ⟨8, false⟩) (.field (.var 2) 37) (.var 6)) (.seq (.store (.int ⟨8, false⟩) (.field (.var 2) 38) (.cast ⟨8, false⟩ (.var 7))) (.seq (.store (.int ⟨8, false⟩) (.field (.var 2) 39) (.cast ⟨8, false⟩ (.bin .ne (some ⟨32, false⟩) (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19)) (.const (.int ⟨32, false⟩ 64))) (.const (.int ⟨32, false⟩ 0))))) (.ret (some (.const (.int ⟨32, true⟩ 0))))))))))))))))))))))))) .skip)

def gifLoopTail : Stmt :=
  .seq gifLoopBranch (.ret (some (.const (.int ⟨32, true⟩ 19))))

def gifLoopBodyStmt : Stmt :=
  .seq gifLoopHead (.seq gifLoopBranch (.ret (some (.const (.int ⟨32, true⟩ 19)))))


theorem ni_gif_loop_head_exs
    (bd size off : Nat) (d : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hlt : off < size) (hsize : size ≤ d.length)
    (hbyte : byteAt d off = 0x2c) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s gifLoopHead .normal s' ∧
      s'.locals 3 = some (.int ⟨64, false⟩ (off + 1)) ∧
      s'.locals 13 = some (.int ⟨8, false⟩ 0x2c) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      (∀ (i : Nat) (u : Val), i ≠ 3 → i ≠ 13 →
        s.locals i = some u → s'.locals i = some u) := by
  have hidx : EvE Gen.prog s (.index (.var 0) (.var 3) 1) (.ptr bd off) :=
    EvE.index (EvE.var hl0) (EvE.var hl3)
      (by simpa using ptrAddN_ok hmemBd (by omega : 0 + off * 1 ≤ d.length))
  have hload : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
      (.int ⟨8, false⟩ 0x2c) :=
    EvE.load hidx (by simpa [hbyte] using load_byte_at s.mem bd d hmemBd off (by omega))
  have hset13 : ExS Gen.prog s (.set 13 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
      .normal { s with locals := s.locals.upd 13 (.int ⟨8, false⟩ 0x2c) } :=
    ExS.set (v := .int ⟨8, false⟩ 0x2c) hload
  let s13 : State := { s with locals := s.locals.upd 13 (.int ⟨8, false⟩ 0x2c) }
  have hl13_13 : s13.locals 13 = some (.int ⟨8, false⟩ 0x2c) := by
    show (s.locals.upd 13 (.int ⟨8, false⟩ 0x2c)) 13 = some (.int ⟨8, false⟩ 0x2c)
    simp [Locals.upd_same]
  have hl3_13 : s13.locals 3 = some (.int ⟨64, false⟩ off) :=
    locals_upd_extract 13 (.int ⟨8, false⟩ 0x2c) 3 (by decide) hl3
  have hl1_13 : s13.locals 1 = some (.int ⟨64, false⟩ size) :=
    locals_upd_extract 13 (.int ⟨8, false⟩ 0x2c) 1 (by decide) hl1
  have hset3 : ExS Gen.prog s13
      (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))))) .normal
      { s13 with locals := s13.locals.upd 3 (.int ⟨64, false⟩ (off + 1)) } := by
    have hoff64 : off < 18446744073709551616 :=
      Nat.lt_of_lt_of_le hlt (Nat.le_trans hsize (Nat.le_of_lt hd))
    have hc3 : EvE Gen.prog s13 (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ off) :=
      EvE.cast (EvE.var hl3_13) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff64])
    have hc1 : EvE Gen.prog s13
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
        (.int ⟨64, false⟩ 1) := by
      have h1 : EvE Gen.prog s13 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨64, false⟩ 1) := EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
      exact EvE.cast h1 (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega)])
    have hoff1 : off + 1 < 18446744073709551616 := by omega
    exact ExS.set (v := .int ⟨64, false⟩ (off + 1))
      (EvE.cast (EvE.bin hc3 hc1 (bin_u64_add off 1 hoff1))
        (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff1]))
  let s3 : State := { s13 with locals := s13.locals.upd 3 (.int ⟨64, false⟩ (off + 1)) }
  have hl13_3 : s3.locals 13 = some (.int ⟨8, false⟩ 0x2c) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 13 (by decide) hl13_13
  have hl1_3 : s3.locals 1 = some (.int ⟨64, false⟩ size) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 1 (by decide) hl1_13
  have hc13 : EvE Gen.prog s3 (.cast ⟨32, false⟩ (.var 13)) (.int ⟨32, false⟩ 0x2c) :=
    EvE.cast (EvE.var hl13_3) (by
      have h : 0x2c < 4294967296 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h])
  have hc13b : EvE Gen.prog s3 (.cast ⟨32, false⟩ (.var 13)) (.int ⟨32, false⟩ 0x2c) := hc13
  have heq59 : EvE Gen.prog s3
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13)) (.const (.int ⟨32, false⟩ 59)))
      (boolVal false) :=
    EvE.bin hc13 (EvE.const _) (by
      rw [bin_u32_eq]
      simp [boolVal, IntTy.i32, decide_eq_false (by decide : ¬ 0x2c = 59)])
  have hite59 : ExS Gen.prog s3
      (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13))
        (.const (.int ⟨32, false⟩ 59))) (.ret (some (.const (.int ⟨32, true⟩ 20)))) .skip)
      .normal s3 :=
    ExS.ite heq59 (truthy_boolVal false) ExS.skip
  have heq33 : EvE Gen.prog s3
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13)) (.const (.int ⟨32, false⟩ 33)))
      (boolVal false) :=
    EvE.bin hc13b (EvE.const _) (by
      rw [bin_u32_eq]
      simp [boolVal, IntTy.i32, decide_eq_false (by decide : ¬ 0x2c = 33)])
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [gifLoopHead]
    exact ExS.seq hset13 (ExS.seq hset3 (ExS.seq hite59
      (ExS.ite heq33 (truthy_boolVal false) ExS.skip)))
  · simp [s3]
  · exact hl13_3
  · rfl
  · simp [s3, s13, hro]
  · intro i u h3 h13 hu
    have hbase : s13.locals i = some u :=
      locals_upd_extract 13 (.int ⟨8, false⟩ 0x2c) i h13 hu
    exact locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) i h3 hbase


theorem ni_gif_loop_branch_exs (s s' : State)
    (hintro : s.locals 13 = some (.int ⟨8, false⟩ 0x2c))
    (hbody : ExS Gen.prog s gifDescBody (.ret (some (.int ⟨32, true⟩ 0))) s')
    (hro : s.ro = false) :
    ExS Gen.prog s gifLoopBranch (.ret (some (.int ⟨32, true⟩ 0))) s' := by
  have hc13 : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 13)) (.int ⟨32, false⟩ 0x2c) :=
    EvE.cast (EvE.var hintro) (by
      have h : 0x2c < 4294967296 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h])
  have hcond : EvE Gen.prog s
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13))
        (.const (.int ⟨32, false⟩ 44))) (boolVal true) :=
    EvE.bin hc13 (EvE.const _) (by
      rw [bin_u32_eq]
      simp [boolVal, IntTy.i32, decide_eq_true (by decide : 0x2c = 44)])
  dsimp [gifLoopBranch]
  refine ExS.ite hcond (truthy_boolVal true) ?_
  simpa [gifDescBody, seqPush, gifDescPrefix, gifDescGates, gifDescStores] using hbody


theorem ni_gif_loop_body_desc_exs (s s3 s' : State)
    (hhead : ExS Gen.prog s gifLoopHead .normal s3)
    (hintro : s3.locals 13 = some (.int ⟨8, false⟩ 0x2c))
    (hbody : ExS Gen.prog s3 gifDescBody (.ret (some (.int ⟨32, true⟩ 0))) s')
    (hro : s3.ro = false) :
    ExS Gen.prog s gifLoopBodyStmt (.ret (some (.int ⟨32, true⟩ 0))) s' := by
  have hbranch := ni_gif_loop_branch_exs s3 s' hintro hbody hro
  dsimp [gifLoopBodyStmt]
  exact ExS.seq hhead (ExS.seq_ret hbranch)


theorem ni_gif_header_desc_body_exs
    (bd info size off0 gctOff gctEntries iw ih packed lEntries
      tIdx hasT cOff cEntries after : Nat)
    (d infoBlk : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hmemInfo : s.mem info = some infoBlk)
    (hinfoLen : infoBlk.length = 40) (hne : bd ≠ info)
    (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl2 : s.locals 2 = some (.ptr info 0))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off0))
    (hl4 : s.locals 4 = some (.int ⟨64, false⟩ gctOff))
    (hl5 : s.locals 5 = some (.int ⟨64, false⟩ gctEntries))
    (hl6 : s.locals 6 = some (.int ⟨8, false⟩ tIdx))
    (hl7 : s.locals 7 = some (.int ⟨32, true⟩ hasT))
    (hsize0 : off0 + 9 ≤ size) (hsl : size ≤ d.length)
    (hiwv : iw = rd16le d (off0 + 4)) (hihv : ih = rd16le d (off0 + 6))
    (hpackv : packed = byteAt d (off0 + 8))
    (hiw0 : iw ≠ 0) (hih0 : ih ≠ 0) (hiw : iw < 65536) (hih : ih < 65536)
    (hprod : iw * ih < 18446744073709551616)
    (hv0 : iw * ih * 4 < 18446744073709551616)
    (hafter1 : after + 1 < 18446744073709551616)
    (hcOff64 : cOff < 18446744073709551616) (hcEnt64 : cEntries < 18446744073709551616)
    (htIdx : tIdx < 256) (hhasT : hasT = 0 ∨ hasT = 1) (hpacked : packed < 256)
    (hsize : size ≤ d.length) (hafterLt : after < size)
    (hle : lEntries = if packed &&& 128 ≠ 0 then 2 ^ ((packed &&& 7) + 1) else 0)
    (hcOff : cOff = if lEntries = 0 then gctOff else off0 + 9)
    (hcEnt : cEntries = if lEntries = 0 then gctEntries else lEntries)
    (hafter : after = if lEntries = 0 then off0 + 9 else (off0 + 9) + lEntries * 3)
    (hcent0 : cEntries ≠ 0)
    (hlocal : packed &&& 128 ≠ 0 → (off0 + 9) + lEntries * 3 ≤ size)
    (hoff64 : off0 + 9 < 18446744073709551616)
    (hl3_64 : lEntries * 3 < 18446744073709551616)
    (hoffl64 : (off0 + 9) + lEntries * 3 < 18446744073709551616)
    (hro : s.ro = false) :
    ∃ s' blk, ExS Gen.prog s gifDescBody (.ret (some (.int ⟨32, true⟩ 0))) s' ∧
      s'.mem info = some blk ∧ blk.length = 40 ∧ s'.mem bd = some d ∧ s'.ro = false ∧
      s'.mem = s.mem.upd info blk ∧ blk = gifInfoBlock ⟨iw,ih,iw*ih*4,cOff,cEntries,
        byteAt d after,after+1,tIdx,hasT,if packed &&& 64 ≠ 0 then 1 else 0⟩ := by
  obtain ⟨s5, hpre, hl0_5, hl1_5, hl3_5, hl17_5, hl18_5, hl19_5, hl20_5,
      hframeP, hmem5, hro5, hcps⟩ :=
    ni_gif_header_desc_prefix_exs bd d hd size off0 s hmemBd hl0 hl1 hl3 hsize0 hsl hro
  have hl2_5 := hframeP 2 (.ptr info 0) (by decide) (by decide) (by decide) (by decide) (by decide) hl2
  have hl4_5 := hframeP 4 (.int ⟨64, false⟩ gctOff) (by decide) (by decide) (by decide) (by decide) (by decide) hl4
  have hl5_5 := hframeP 5 (.int ⟨64, false⟩ gctEntries) (by decide) (by decide) (by decide) (by decide) (by decide) hl5
  have hl6_5 := hframeP 6 (.int ⟨8, false⟩ tIdx) (by decide) (by decide) (by decide) (by decide) (by decide) hl6
  have hl7_5 := hframeP 7 (.int ⟨32, true⟩ hasT) (by decide) (by decide) (by decide) (by decide) (by decide) hl7
  have hmemBd5 : s5.mem bd = some d := by rw [hmem5]; exact hmemBd
  have hmemInfo5 : s5.mem info = some infoBlk := by rw [hmem5]; exact hmemInfo
  obtain ⟨sG, hg, hl21G, hl22G, hl23G, hframeG, hmemG, hroG, hcpsG⟩ :=
    ni_gif_header_desc_gates_exs bd info size (off0 + 9) gctOff gctEntries iw ih packed
      lEntries d s5 hmemBd5 hmemInfo5 hd hinfoLen hl0_5 hl1_5 hl2_5 hl3_5 hl4_5 hl5_5
      (by rw [hiwv]; exact hl17_5) (by rw [hihv]; exact hl18_5)
      (by rw [hpackv]; exact hl19_5) hl20_5 hiw0 hih0 hiw hih hpacked
      hle hcOff hcEnt hafter hcent0 hafterLt hlocal hoff64 hl3_64 hoffl64 hro5
  have hframe0 := hframeG 0 (.ptr bd 0) (by decide) (by decide) (by decide) (by decide) hl0_5
  have hframe1 := hframeG 1 (.int ⟨64, false⟩ size) (by decide) (by decide) (by decide) (by decide) hl1_5
  have hframe2 := hframeG 2 (.ptr info 0) (by decide) (by decide) (by decide) (by decide) hl2_5
  have hframe3 := hframeG 3 (.int ⟨64, false⟩ (off0 + 9)) (by decide) (by decide) (by decide) (by decide) hl3_5
  have hframe6 := hframeG 6 (.int ⟨8, false⟩ tIdx) (by decide) (by decide) (by decide) (by decide) hl6_5
  have hframe7 := hframeG 7 (.int ⟨32, true⟩ hasT) (by decide) (by decide) (by decide) (by decide) hl7_5
  have hframe17 := hframeG 17 (.int ⟨16, false⟩ iw) (by decide) (by decide) (by decide) (by decide) (by rw [hiwv]; exact hl17_5)
  have hframe18 := hframeG 18 (.int ⟨16, false⟩ ih) (by decide) (by decide) (by decide) (by decide) (by rw [hihv]; exact hl18_5)
  have hframe19 := hframeG 19 (.int ⟨8, false⟩ packed) (by decide) (by decide) (by decide) (by decide) (by rw [hpackv]; exact hl19_5)
  have hmemBdG : sG.mem bd = some d := by rw [hmemG]; exact hmemBd5
  have hmemInfoG : sG.mem info = some infoBlk := by rw [hmemG]; exact hmemInfo5
  obtain ⟨s', blk, hstore, hblk, hlen, hbd, hro', frameEq,blockEq⟩ :=
    ni_gif_header_desc_stores_exs bd info size iw ih (off0 + 9) tIdx hasT packed cOff cEntries after
      d infoBlk sG hmemBdG hmemInfoG hinfoLen hne hframe0 hframe1 hframe2 hframe6 hframe7
      hframe17 hframe18 hframe19 hl21G hl22G hl23G hsize hafterLt hiw hih hprod hv0
      hafter1 hcOff64 hcEnt64 htIdx hhasT hpacked hroG
  refine ⟨s', blk, ?_, hblk, hlen, hbd, hro', by rw [frameEq,hmemG,hmem5],blockEq⟩
  have hgatePush : ExS Gen.prog s5 (seqPush gifDescGates gifDescStores)
      (.ret (some (.int ⟨32, true⟩ 0))) s' :=
    hcpsG gifDescStores (.ret (some (.int ⟨32, true⟩ 0))) s' hstore
  dsimp [gifDescBody]
  exact hcps (seqPush gifDescGates gifDescStores) (.ret (some (.int ⟨32, true⟩ 0))) s' hgatePush
theorem ni_gif_loop_desc_step_exs
    (bd info size off gctOff gctEntries iw ih packed lEntries
      tIdx hasT cOff cEntries after : Nat)
    (d infoBlk : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hmemInfo : s.mem info = some infoBlk)
    (hinfoLen : infoBlk.length = 40) (hne : bd ≠ info)
    (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl2 : s.locals 2 = some (.ptr info 0))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hl4 : s.locals 4 = some (.int ⟨64, false⟩ gctOff))
    (hl5 : s.locals 5 = some (.int ⟨64, false⟩ gctEntries))
    (hl6 : s.locals 6 = some (.int ⟨8, false⟩ tIdx))
    (hl7 : s.locals 7 = some (.int ⟨32, true⟩ hasT))
    (hlt : off < size) (hsize : size ≤ d.length) (hbyte : byteAt d off = 0x2c)
    (hiwv : iw = rd16le d ((off + 1) + 4)) (hihv : ih = rd16le d ((off + 1) + 6))
    (hpackv : packed = byteAt d ((off + 1) + 8))
    (hsize0 : (off + 1) + 9 ≤ size)
    (hiw0 : iw ≠ 0) (hih0 : ih ≠ 0) (hiw : iw < 65536) (hih : ih < 65536)
    (hprod : iw * ih < 18446744073709551616)
    (hv0 : iw * ih * 4 < 18446744073709551616)
    (hafter1 : after + 1 < 18446744073709551616)
    (hcOff64 : cOff < 18446744073709551616) (hcEnt64 : cEntries < 18446744073709551616)
    (htIdx : tIdx < 256) (hhasT : hasT = 0 ∨ hasT = 1) (hpacked : packed < 256)
    (hafterLt : after < size)
    (hle : lEntries = if packed &&& 128 ≠ 0 then 2 ^ ((packed &&& 7) + 1) else 0)
    (hcOff : cOff = if lEntries = 0 then gctOff else off + 1 + 9)
    (hcEnt : cEntries = if lEntries = 0 then gctEntries else lEntries)
    (hafter : after = if lEntries = 0 then off + 1 + 9 else (off + 1 + 9) + lEntries * 3)
    (hcent0 : cEntries ≠ 0)
    (hlocal : packed &&& 128 ≠ 0 → (off + 1 + 9) + lEntries * 3 ≤ size)
    (hoff64 : off + 1 + 9 < 18446744073709551616)
    (hl3_64 : lEntries * 3 < 18446744073709551616)
    (hoffl64 : (off + 1 + 9) + lEntries * 3 < 18446744073709551616)
    (hro : s.ro = false) :
    ∃ s' blk, ExS Gen.prog s gifLoopBodyStmt
        (.ret (some (.int ⟨32, true⟩ 0))) s' ∧
      s'.mem info = some blk ∧ blk.length = 40 ∧ s'.mem bd = some d ∧ s'.ro = false ∧
      s'.mem = s.mem.upd info blk ∧ blk = gifInfoBlock ⟨iw,ih,iw*ih*4,cOff,cEntries,
        byteAt d after,after+1,tIdx,hasT,if packed &&& 64 ≠ 0 then 1 else 0⟩ := by
  obtain ⟨s3, hhead, hl3_3, hl13_3, hmem3, hro3, hframe3⟩ :=
    ni_gif_loop_head_exs bd size off d s hmemBd hd hl0 hl1 hl3 hlt hsize hbyte hro
  have hl0_3 : s3.locals 0 = some (.ptr bd 0) :=
    hframe3 0 (.ptr bd 0) (by decide) (by decide) hl0
  have hl1_3 : s3.locals 1 = some (.int ⟨64, false⟩ size) :=
    hframe3 1 (.int ⟨64, false⟩ size) (by decide) (by decide) hl1
  have hl2_3 : s3.locals 2 = some (.ptr info 0) :=
    hframe3 2 (.ptr info 0) (by decide) (by decide) hl2
  have hl4_3 : s3.locals 4 = some (.int ⟨64, false⟩ gctOff) :=
    hframe3 4 (.int ⟨64, false⟩ gctOff) (by decide) (by decide) hl4
  have hl5_3 : s3.locals 5 = some (.int ⟨64, false⟩ gctEntries) :=
    hframe3 5 (.int ⟨64, false⟩ gctEntries) (by decide) (by decide) hl5
  have hl6_3 : s3.locals 6 = some (.int ⟨8, false⟩ tIdx) :=
    hframe3 6 (.int ⟨8, false⟩ tIdx) (by decide) (by decide) hl6
  have hl7_3 : s3.locals 7 = some (.int ⟨32, true⟩ hasT) :=
    hframe3 7 (.int ⟨32, true⟩ hasT) (by decide) (by decide) hl7
  have hmemBd3 : s3.mem bd = some d := by rw [hmem3]; exact hmemBd
  have hmemInfo3 : s3.mem info = some infoBlk := by rw [hmem3]; exact hmemInfo
  obtain ⟨s', blk, hbody, hblk, hlen, hbd, hro', frameEq,blockEq⟩ :=
    ni_gif_header_desc_body_exs bd info size (off + 1) gctOff gctEntries iw ih packed
      lEntries tIdx hasT cOff cEntries after d infoBlk s3 hmemBd3 hmemInfo3 hinfoLen hne hd
      hl0_3 hl1_3 hl2_3 hl3_3 hl4_3 hl5_3 hl6_3 hl7_3 hsize0 hsize
      hiwv hihv hpackv hiw0 hih0 hiw hih hprod hv0 hafter1 hcOff64 hcEnt64 htIdx hhasT
      hpacked hsize hafterLt hle hcOff hcEnt hafter hcent0 hlocal hoff64 hl3_64 hoffl64 hro3
  exact ⟨s', blk, ni_gif_loop_body_desc_exs s s3 s' hhead hl13_3 hbody hro3, hblk, hlen, hbd, hro', by rw [frameEq,hmem3],blockEq⟩

theorem ni_gif_ext_tail_gce_exs
    (bd info size off gctOff gctEntries : Nat) (d : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl2 : s.locals 2 = some (.ptr info 0))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hl4 : s.locals 4 = some (.int ⟨64, false⟩ gctOff))
    (hl5 : s.locals 5 = some (.int ⟨64, false⟩ gctEntries))
    (hl14 : s.locals 14 = some (.int ⟨8, false⟩ 0xf9))
    (h4 : byteAt d off = 4) (h7 : off + 6 ≤ size)
    (h0 : byteAt d (off + 5) = 0) (hsize : size ≤ d.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s gifExtTail .cont s' ∧
      s'.locals 3 = some (.int ⟨64, false⟩ (off + 6)) ∧
      s'.locals 6 = some (.int ⟨8, false⟩ (byteAt d (off + 4))) ∧
      s'.locals 7 = some (.int ⟨32, true⟩
        (if (byteAt d (off + 1)) &&& 1 ≠ 0 then 1 else 0)) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 4 = s.locals 4 ∧
      s'.locals 5 = s.locals 5 := by
  have hc14 : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 14)) (.int ⟨32, false⟩ 0xf9) :=
    EvE.cast (EvE.var hl14) (by
      have h : 0xf9 < 4294967296 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h])
  have heq : EvE Gen.prog s
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.const (.int ⟨32, false⟩ 249)))
      (boolVal true) :=
    EvE.bin hc14 (EvE.const _) (by
      rw [bin_u32_eq]; simp [boolVal, IntTy.i32, decide_eq_true (by decide : 0xf9 = 249)])
  obtain ⟨sG, hgce, h3G, h6G, h7G, hmemG, hroG, hframeG⟩ :=
    ni_gif_gce_exs bd size off d s hmemBd hd hl0 hl1 hl3 h7 hsize h4 h0 hro
  dsimp [gifGceBody] at hgce
  have hcont : ExS Gen.prog sG .cont .cont sG := ExS.cont
  refine ⟨sG, ?_, h3G, h6G, h7G, hmemG, hroG,
    by rw [hl0]; exact hframeG 0 (.ptr bd 0) (by decide) (by decide) (by decide) hl0,
    by rw [hl1]; exact hframeG 1 (.int ⟨64, false⟩ size) (by decide) (by decide) (by decide) hl1,
    by rw [hl2]; exact hframeG 2 (.ptr info 0) (by decide) (by decide) (by decide) hl2,
    by rw [hl4]; exact hframeG 4 (.int ⟨64, false⟩ gctOff) (by decide) (by decide) (by decide) hl4,
    by rw [hl5]; exact hframeG 5 (.int ⟨64, false⟩ gctEntries) (by decide) (by decide) (by decide) hl5⟩
  dsimp [gifExtTail]
  exact ExS.seq (ExS.ite heq (truthy_boolVal true) hgce) hcont

theorem ni_gif_ext_gce_exs
    (bd info size off gctOff gctEntries : Nat) (d : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl2 : s.locals 2 = some (.ptr info 0))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hl4 : s.locals 4 = some (.int ⟨64, false⟩ gctOff))
    (hl5 : s.locals 5 = some (.int ⟨64, false⟩ gctEntries))
    (hlt : off < size) (hsize : size ≤ d.length)
    (hlabel : byteAt d off = 0xf9)
    (h4 : byteAt d (off + 1) = 4)
    (h7 : off + 1 + 6 ≤ size) (h0 : byteAt d (off + 6) = 0)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s gifExtBranch .cont s' ∧
      s'.locals 3 = some (.int ⟨64, false⟩ (off + 7)) ∧
      s'.locals 6 = some (.int ⟨8, false⟩ (byteAt d (off + 5))) ∧
      s'.locals 7 = some (.int ⟨32, true⟩
        (if (byteAt d (off + 2)) &&& 1 ≠ 0 then 1 else 0)) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 4 = s.locals 4 ∧
      s'.locals 5 = s.locals 5 := by
  have hoff1 : off + 1 < 18446744073709551616 := by omega
  have hgeF : EvE Gen.prog s (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 1))
      (boolVal false) :=
    EvE.bin (EvE.var hl3) (EvE.var hl1) (bin_u64_ge_false off size hlt)
  have hgate : ExS Gen.prog s
      (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 1))
        (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip) .normal s :=
    ExS.ite hgeF (truthy_boolVal false) ExS.skip
  have hidx : EvE Gen.prog s (.index (.var 0) (.var 3) 1) (.ptr bd off) :=
    EvE.index (EvE.var hl0) (EvE.var hl3)
      (by simpa using ptrAddN_ok hmemBd (by omega : 0 + off * 1 ≤ d.length))
  have hload : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
      (.int ⟨8, false⟩ 0xf9) :=
    EvE.load hidx (by simpa [hlabel] using load_byte_at s.mem bd d hmemBd off (by omega))
  have hset14 : ExS Gen.prog s (.set 14 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
      .normal { s with locals := s.locals.upd 14 (.int ⟨8, false⟩ 0xf9) } :=
    ExS.set (v := .int ⟨8, false⟩ 0xf9) hload
  let s1 : State := { s with locals := s.locals.upd 14 (.int ⟨8, false⟩ 0xf9) }
  have hl3_1 : s1.locals 3 = some (.int ⟨64, false⟩ off) :=
    locals_upd_extract 14 (.int ⟨8, false⟩ 0xf9) 3 (by decide) hl3
  have hl0_1 : s1.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 14 (.int ⟨8, false⟩ 0xf9) 0 (by decide) hl0
  have hl1_1 : s1.locals 1 = some (.int ⟨64, false⟩ size) :=
    locals_upd_extract 14 (.int ⟨8, false⟩ 0xf9) 1 (by decide) hl1
  have hset3 : ExS Gen.prog s1 (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1))))))) .normal
      { s1 with locals := s1.locals.upd 3 (.int ⟨64, false⟩ (off + 1)) } := by
    have hoff : off < 18446744073709551616 := by omega
    have hc3 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ off) :=
      EvE.cast (EvE.var hl3_1) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff])
    have hc1 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1)))) (.int ⟨64, false⟩ 1) := by
      have h : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨64, false⟩ 1) := EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
      exact EvE.cast h (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega)])
    exact ExS.set (v := .int ⟨64, false⟩ (off + 1))
      (EvE.cast (EvE.bin hc3 hc1 (bin_u64_add off 1 hoff1))
        (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff1]))
  let s2 : State := ⟨s1.locals.upd 3 (.int ⟨64, false⟩ (off + 1)), s1.mem, s1.ro⟩
  have hl0_2 : s2.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 0 (by decide) hl0_1
  have hl1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 1 (by decide) hl1_1
  have hl3_2 : s2.locals 3 = some (.int ⟨64, false⟩ (off + 1)) := by simp [s2]
  have hl14_2 : s2.locals 14 = some (.int ⟨8, false⟩ 0xf9) := by simp [s2, s1]
  have hl2_2 : s2.locals 2 = some (.ptr info 0) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 2 (by decide) (locals_upd_extract 14 (.int ⟨8, false⟩ 0xf9) 2 (by decide) hl2)
  have hl4_2 : s2.locals 4 = some (.int ⟨64, false⟩ gctOff) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 4 (by decide) (locals_upd_extract 14 (.int ⟨8, false⟩ 0xf9) 4 (by decide) hl4)
  have hl5_2 : s2.locals 5 = some (.int ⟨64, false⟩ gctEntries) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 5 (by decide) (locals_upd_extract 14 (.int ⟨8, false⟩ 0xf9) 5 (by decide) hl5)
  have h0' : byteAt d ((off + 1) + 5) = 0 := by
    simpa [(by omega : off + 1 + 5 = off + 6)] using h0
  obtain ⟨s', htail, h3', h6', h7', hmem', hro', hf0', hf1', hf2', hf4', hf5'⟩ :=
    ni_gif_ext_tail_gce_exs bd info size (off + 1) gctOff gctEntries d s2 (by simpa [s2, s1] using hmemBd) hd
      hl0_2 hl1_2 hl2_2 hl3_2 hl4_2 hl5_2 hl14_2 h4 (by simpa [(by omega : off + 1 + 6 = off + 1 + 6)] using h7)
      h0' hsize (by simp [s2, s1, hro])
  exact ⟨s', by
    dsimp [gifExtBranch]
    exact ExS.seq hgate (ExS.seq hset14 (ExS.seq hset3 htail)),
    by simpa [(by omega : off + 1 + 6 = off + 7)] using h3',
    by simpa [(by omega : off + 1 + 4 = off + 5)] using h6',
    by simpa [(by omega : off + 1 + 1 = off + 2)] using h7',
    hmem', hro', hf0', hf1', hf2', hf4', hf5'⟩

theorem ni_gif_ext_tail_sub_exs
    (bd info size off o gctOff gctEntries tIdx hasT : Nat) (d : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl2 : s.locals 2 = some (.ptr info 0))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hl4 : s.locals 4 = some (.int ⟨64, false⟩ gctOff))
    (hl5 : s.locals 5 = some (.int ⟨64, false⟩ gctEntries))
    (hl6 : s.locals 6 = some (.int ⟨8, false⟩ tIdx))
    (hl7 : s.locals 7 = some (.int ⟨32, true⟩ hasT))
    (hl14 : s.locals 14 = some (.int ⟨8, false⟩ (byteAt d (off - 1))))
    (hne : byteAt d (off - 1) ≠ 0xf9)
    (hskip : gifSkipSubblocks size d size off = some o) (hsize : size ≤ d.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s gifExtTail .cont s' ∧
      s'.locals 3 = some (.int ⟨64, false⟩ o) ∧
      s'.locals 15 = some (.int ⟨32, true⟩ 1) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 4 = s.locals 4 ∧
      s'.locals 5 = s.locals 5 ∧ s'.locals 6 = s.locals 6 ∧
      s'.locals 7 = s.locals 7 := by
  have hc14 : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 14))
      (.int ⟨32, false⟩ (byteAt d (off - 1))) :=
    EvE.cast (EvE.var hl14) (by
      have := byteAt_lt d (off - 1); have h : byteAt d (off - 1) < 4294967296 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h])
  have hneF : EvE Gen.prog s
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 14)) (.const (.int ⟨32, false⟩ 249)))
      (boolVal false) :=
    EvE.bin hc14 (EvE.const _) (by
      rw [bin_u32_eq]; simp [boolVal, IntTy.i32,
        decide_eq_false (by omega : ¬ byteAt d (off - 1) = 249)])
  have hset15 : ExS Gen.prog s (.set 15 (.const (.int ⟨32, true⟩ 0))) .normal
      { s with locals := s.locals.upd 15 (.int ⟨32, true⟩ 0) } :=
    ExS.set (v := .int ⟨32, true⟩ 0) (EvE.const _)
  let s1 : State := { s with locals := s.locals.upd 15 (.int ⟨32, true⟩ 0) }
  have hl0_1 : s1.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 15 (.int ⟨32, true⟩ 0) 0 (by decide) hl0
  have hl1_1 : s1.locals 1 = some (.int ⟨64, false⟩ size) :=
    locals_upd_extract 15 (.int ⟨32, true⟩ 0) 1 (by decide) hl1
  have hl2_1 : s1.locals 2 = some (.ptr info 0) :=
    locals_upd_extract 15 (.int ⟨32, true⟩ 0) 2 (by decide) hl2
  have hl3_1 : s1.locals 3 = some (.int ⟨64, false⟩ off) :=
    locals_upd_extract 15 (.int ⟨32, true⟩ 0) 3 (by decide) hl3
  have hl4_1 : s1.locals 4 = some (.int ⟨64, false⟩ gctOff) :=
    locals_upd_extract 15 (.int ⟨32, true⟩ 0) 4 (by decide) hl4
  have hl5_1 : s1.locals 5 = some (.int ⟨64, false⟩ gctEntries) :=
    locals_upd_extract 15 (.int ⟨32, true⟩ 0) 5 (by decide) hl5
  have hl6_1 : s1.locals 6 = some (.int ⟨8, false⟩ tIdx) :=
    locals_upd_extract 15 (.int ⟨32, true⟩ 0) 6 (by decide) hl6
  have hl7_1 : s1.locals 7 = some (.int ⟨32, true⟩ hasT) :=
    locals_upd_extract 15 (.int ⟨32, true⟩ 0) 7 (by decide) hl7
  obtain ⟨s2, hloop0, h3_2, h15_2, hmem2, hro2, hf0, hf1, hf2, hf4, hf5, hf6, hf7⟩ :=
    ni_gif_header_loop0_exs size bd info size off gctOff gctEntries tIdx hasT d s1
      (by simpa [s1] using hmemBd) hd hsize hl0_1 hl1_1 hl2_1 hl3_1 hl4_1 hl5_1
      hl6_1 hl7_1 (by simp [s1, hro]) o hskip
  have hc15 : EvE Gen.prog s2 (.var 15) (.int ⟨32, true⟩ 1) := EvE.var h15_2
  have hdoneF : EvE Gen.prog s2
      (.bin .eq (some ⟨32, true⟩) (.var 15) (.const (.int ⟨32, true⟩ 0)))
      (boolVal false) :=
    EvE.bin hc15 (EvE.const _) (by
      rw [bin_i32_eq]; simp [boolVal, IntTy.toInt, IntTy.modulus,
        decide_eq_false (by decide : ¬ IntTy.toInt ⟨32, true⟩ 1 = IntTy.toInt ⟨32, true⟩ 0)])
  have hiteDone : ExS Gen.prog s2
      (.ite (.bin .eq (some ⟨32, true⟩) (.var 15)
        (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip)
      .normal s2 :=
    ExS.ite hdoneF (truthy_boolVal false) ExS.skip
  have helse : ExS Gen.prog s
      (.seq (.set 15 (.const (.int ⟨32, true⟩ 0)))
        (.seq Gen.ni_gif_header_loop0
          (.ite (.bin .eq (some ⟨32, true⟩) (.var 15)
            (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip)))
      .normal s2 :=
    ExS.seq hset15 (ExS.seq hloop0 hiteDone)
  have hcont : ExS Gen.prog s2 .cont .cont s2 := ExS.cont
  refine ⟨s2, ?_, h3_2, h15_2, by rw [hmem2], hro2,
    by rw [hf0, hl0]; exact (locals_upd_extract 15 (.int ⟨32, true⟩ 0) 0 (by decide) hl0),
    by rw [hf1, hl1]; exact (locals_upd_extract 15 (.int ⟨32, true⟩ 0) 1 (by decide) hl1),
    by rw [hf2, hl2]; exact (locals_upd_extract 15 (.int ⟨32, true⟩ 0) 2 (by decide) hl2),
    by rw [hf4, hl4]; exact (locals_upd_extract 15 (.int ⟨32, true⟩ 0) 4 (by decide) hl4),
    by rw [hf5, hl5]; exact (locals_upd_extract 15 (.int ⟨32, true⟩ 0) 5 (by decide) hl5),
    by rw [hf6, hl6]; exact (locals_upd_extract 15 (.int ⟨32, true⟩ 0) 6 (by decide) hl6),
    by rw [hf7, hl7]; exact (locals_upd_extract 15 (.int ⟨32, true⟩ 0) 7 (by decide) hl7)⟩
  dsimp [gifExtTail]
  exact ExS.seq (ExS.ite hneF (truthy_boolVal false) (by simpa using helse)) hcont

theorem ni_gif_ext_sub_exs
    (bd info size off o gctOff gctEntries tIdx hasT : Nat) (d : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl2 : s.locals 2 = some (.ptr info 0))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hl4 : s.locals 4 = some (.int ⟨64, false⟩ gctOff))
    (hl5 : s.locals 5 = some (.int ⟨64, false⟩ gctEntries))
    (hl6 : s.locals 6 = some (.int ⟨8, false⟩ tIdx))
    (hl7 : s.locals 7 = some (.int ⟨32, true⟩ hasT))
    (hlt : off < size) (hsize : size ≤ d.length)
    (hne : byteAt d off ≠ 0xf9)
    (hskip : gifSkipSubblocks size d size (off + 1) = some o)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s gifExtBranch .cont s' ∧
      s'.locals 3 = some (.int ⟨64, false⟩ o) ∧
      s'.locals 15 = some (.int ⟨32, true⟩ 1) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 4 = s.locals 4 ∧
      s'.locals 5 = s.locals 5 ∧ s'.locals 6 = s.locals 6 ∧
      s'.locals 7 = s.locals 7 := by
  have hoff1 : off + 1 < 18446744073709551616 := by omega
  have hoff : off < 18446744073709551616 := by omega
  have hgeF : EvE Gen.prog s (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 1))
      (boolVal false) :=
    EvE.bin (EvE.var hl3) (EvE.var hl1) (bin_u64_ge_false off size hlt)
  have hgate : ExS Gen.prog s
      (.ite (.bin .ge (some ⟨64, false⟩) (.var 3) (.var 1))
        (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip) .normal s :=
    ExS.ite hgeF (truthy_boolVal false) ExS.skip
  have hidx : EvE Gen.prog s (.index (.var 0) (.var 3) 1) (.ptr bd off) :=
    EvE.index (EvE.var hl0) (EvE.var hl3)
      (by simpa using ptrAddN_ok hmemBd (by omega : 0 + off * 1 ≤ d.length))
  have hload : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
      (.int ⟨8, false⟩ (byteAt d off)) :=
    EvE.load hidx (by simpa using load_byte_at s.mem bd d hmemBd off (by omega))
  have hset14 : ExS Gen.prog s (.set 14 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
      .normal { s with locals := s.locals.upd 14 (.int ⟨8, false⟩ (byteAt d off)) } :=
    ExS.set (v := .int ⟨8, false⟩ (byteAt d off)) hload
  let s1 : State := { s with locals := s.locals.upd 14 (.int ⟨8, false⟩ (byteAt d off)) }
  have hl3_1 : s1.locals 3 = some (.int ⟨64, false⟩ off) :=
    locals_upd_extract 14 (.int ⟨8, false⟩ (byteAt d off)) 3 (by decide) hl3
  have hl0_1 : s1.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 14 (.int ⟨8, false⟩ (byteAt d off)) 0 (by decide) hl0
  have hl1_1 : s1.locals 1 = some (.int ⟨64, false⟩ size) :=
    locals_upd_extract 14 (.int ⟨8, false⟩ (byteAt d off)) 1 (by decide) hl1
  have hset3 : ExS Gen.prog s1 (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1))))))) .normal
      { s1 with locals := s1.locals.upd 3 (.int ⟨64, false⟩ (off + 1)) } := by
    have hc3 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.var 3)) (.int ⟨64, false⟩ off) :=
      EvE.cast (EvE.var hl3_1) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff])
    have hc1 : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.cast ⟨64, false⟩
        (.const (.int ⟨32, false⟩ 1)))) (.int ⟨64, false⟩ 1) := by
      have h : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨64, false⟩ 1) := EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
      exact EvE.cast h (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega)])
    exact ExS.set (v := .int ⟨64, false⟩ (off + 1))
      (EvE.cast (EvE.bin hc3 hc1 (bin_u64_add off 1 hoff1))
        (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hoff1]))
  let s2 : State := ⟨s1.locals.upd 3 (.int ⟨64, false⟩ (off + 1)), s1.mem, s1.ro⟩
  have hl0_2 : s2.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 0 (by decide) hl0_1
  have hl1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 1 (by decide) hl1_1
  have hl3_2 : s2.locals 3 = some (.int ⟨64, false⟩ (off + 1)) := by simp [s2]
  have hl2_2 : s2.locals 2 = some (.ptr info 0) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 2 (by decide) (locals_upd_extract 14 (.int ⟨8, false⟩ (byteAt d off)) 2 (by decide) hl2)
  have hl4_2 : s2.locals 4 = some (.int ⟨64, false⟩ gctOff) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 4 (by decide) (locals_upd_extract 14 (.int ⟨8, false⟩ (byteAt d off)) 4 (by decide) hl4)
  have hl5_2 : s2.locals 5 = some (.int ⟨64, false⟩ gctEntries) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 5 (by decide) (locals_upd_extract 14 (.int ⟨8, false⟩ (byteAt d off)) 5 (by decide) hl5)
  have hl6_2 : s2.locals 6 = some (.int ⟨8, false⟩ tIdx) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 6 (by decide) (locals_upd_extract 14 (.int ⟨8, false⟩ (byteAt d off)) 6 (by decide) hl6)
  have hl7_2 : s2.locals 7 = some (.int ⟨32, true⟩ hasT) :=
    locals_upd_extract 3 (.int ⟨64, false⟩ (off + 1)) 7 (by decide) (locals_upd_extract 14 (.int ⟨8, false⟩ (byteAt d off)) 7 (by decide) hl7)
  have hl14_2 : s2.locals 14 = some (.int ⟨8, false⟩ (byteAt d off)) := by simp [s2, s1]
  obtain ⟨s', htail, h3', h15', hmem', hro', hf0', hf1', hf2', hf4', hf5', hf6', hf7'⟩ :=
    ni_gif_ext_tail_sub_exs bd info size (off + 1) o gctOff gctEntries tIdx hasT d s2 (by simpa [s2, s1] using hmemBd) hd
      hl0_2 hl1_2 hl2_2 hl3_2 hl4_2 hl5_2 hl6_2 hl7_2 (by simpa [(by omega : off + 1 - 1 = off)] using hl14_2) hne
      (by simpa [(by omega : off + 1 = off + 1)] using hskip) hsize (by simp [s2, s1, hro])
  exact ⟨s', by
    dsimp [gifExtBranch]
    exact ExS.seq hgate (ExS.seq hset14 (ExS.seq hset3 htail)),
    h3', h15', hmem', hro', hf0', hf1', hf2', hf4', hf5', hf6', hf7'⟩



theorem ni_gif_loop_gce_step_exs
    (bd info size off gctOff gctEntries : Nat) (d : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl2 : s.locals 2 = some (.ptr info 0))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hl4 : s.locals 4 = some (.int ⟨64, false⟩ gctOff))
    (hl5 : s.locals 5 = some (.int ⟨64, false⟩ gctEntries))
    (hlt : off < size) (hlt2 : off + 1 < size) (hsize : size ≤ d.length)
    (hintro : byteAt d off = 0x21)
    (hlabel : byteAt d (off + 1) = 0xf9)
    (h4 : byteAt d (off + 2) = 4)
    (h7 : off + 1 + 7 ≤ size) (h0 : byteAt d (off + 7) = 0)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s gifLoopBodyStmt .cont s' ∧
      s'.locals 3 = some (.int ⟨64, false⟩ (off + 8)) ∧
      s'.locals 6 = some (.int ⟨8, false⟩ (byteAt d (off + 6))) ∧
      s'.locals 7 = some (.int ⟨32, true⟩
        (if (byteAt d (off + 3)) &&& 1 ≠ 0 then 1 else 0)) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 4 = s.locals 4 ∧
      s'.locals 5 = s.locals 5 := by
  obtain ⟨s2, hhead, hl3_2, hl13_2, hmem2, hro2, hframe, hcps⟩ :=
    ni_gif_head_pre_exs bd size off d s hmemBd hd hl0 hl1 hl3 hlt hsize hintro hro
  have hl0_2 : s2.locals 0 = some (.ptr bd 0) := hframe 0 (.ptr bd 0) (by decide) (by decide) hl0
  have hl1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) :=
    hframe 1 (.int ⟨64, false⟩ size) (by decide) (by decide) hl1
  have hl2_2 : s2.locals 2 = some (.ptr info 0) :=
    hframe 2 (.ptr info 0) (by decide) (by decide) hl2
  have hl4_2 : s2.locals 4 = some (.int ⟨64, false⟩ gctOff) :=
    hframe 4 (.int ⟨64, false⟩ gctOff) (by decide) (by decide) hl4
  have hl5_2 : s2.locals 5 = some (.int ⟨64, false⟩ gctEntries) :=
    hframe 5 (.int ⟨64, false⟩ gctEntries) (by decide) (by decide) hl5
  have hmemBd2 : s2.mem bd = some d := by rw [hmem2]; exact hmemBd
  have h4' : byteAt d ((off + 1) + 1) = 4 := by
    simpa [(by omega : off + 1 + 1 = off + 2)] using h4
  have h7' : (off + 1) + 1 + 6 ≤ size := by
    simpa [(by omega : off + 1 + 1 + 6 = off + 8)] using h7
  have h0' : byteAt d ((off + 1) + 6) = 0 := by
    simpa [(by omega : off + 1 + 6 = off + 7)] using h0
  obtain ⟨s3, hbranch, h3', h6', h7b, hmem3, hro3, hf0, hf1, hf2, hf4, hf5⟩ :=
    ni_gif_ext_gce_exs bd info size (off + 1) gctOff gctEntries d s2 hmemBd2 hd hl0_2 hl1_2 hl2_2 hl3_2 hl4_2 hl5_2 hlt2 hsize
      hlabel h4' h7' h0' hro2
  have hc13 : EvE Gen.prog s2 (.cast ⟨32, false⟩ (.var 13)) (.int ⟨32, false⟩ 0x21) :=
    EvE.cast (EvE.var hl13_2) (by
      have h : 0x21 < 4294967296 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h])
  have heq : EvE Gen.prog s2
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13)) (.const (.int ⟨32, false⟩ 33)))
      (boolVal true) :=
    EvE.bin hc13 (EvE.const _) (by
      rw [bin_u32_eq]; simp [boolVal, IntTy.i32, decide_eq_true (by decide : 0x21 = 33)])
  dsimp [gifExtBranch] at hbranch
  have hite : ExS Gen.prog s2
      (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13))
        (.const (.int ⟨32, false⟩ 33))) gifExtBranch .skip) .cont s3 :=
    ExS.ite heq (truthy_boolVal true) hbranch
  dsimp [gifExtBranch] at hite
  have hhead3 := hcps _ .cont s3 hite
  have hbody : ExS Gen.prog s gifLoopBodyStmt .cont s3 := by
    simpa [gifLoopBodyStmt, gifLoopTail, gifLoopHead, gifHeadPre, seqPush]
      using ExS.seq_cont hhead3
  exact ⟨s3, hbody,
    by simpa [(by omega : off + 1 + 7 = off + 8)] using h3',
    by simpa [(by omega : off + 1 + 5 = off + 6)] using h6',
    by simpa [(by omega : off + 1 + 2 = off + 3)] using h7b,
    by rw [hmem3, hmem2], hro3,
    by rw [hf0]; rw [hl0]; exact hframe 0 (.ptr bd 0) (by decide) (by decide) hl0,
    by rw [hf1]; rw [hl1]; exact hframe 1 (.int ⟨64, false⟩ size) (by decide) (by decide) hl1,
    by rw [hf2]; rw [hl2]; exact hframe 2 (.ptr info 0) (by decide) (by decide) hl2,
    by rw [hf4]; rw [hl4]; exact hframe 4 (.int ⟨64, false⟩ gctOff) (by decide) (by decide) hl4,
    by rw [hf5]; rw [hl5]; exact hframe 5 (.int ⟨64, false⟩ gctEntries) (by decide) (by decide) hl5⟩


theorem ni_gif_loop_sub_step_exs
    (bd info size off o gctOff gctEntries tIdx hasT : Nat) (d : List UInt8) (s : State)
    (hmemBd : s.mem bd = some d) (hd : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl2 : s.locals 2 = some (.ptr info 0))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hl4 : s.locals 4 = some (.int ⟨64, false⟩ gctOff))
    (hl5 : s.locals 5 = some (.int ⟨64, false⟩ gctEntries))
    (hl6 : s.locals 6 = some (.int ⟨8, false⟩ tIdx))
    (hl7 : s.locals 7 = some (.int ⟨32, true⟩ hasT))
    (hlt : off < size) (hlt2 : off + 1 < size) (hsize : size ≤ d.length)
    (hintro : byteAt d off = 0x21)
    (hne : byteAt d (off + 1) ≠ 0xf9)
    (hskip : gifSkipSubblocks size d size (off + 2) = some o)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s gifLoopBodyStmt .cont s' ∧
      s'.locals 3 = some (.int ⟨64, false⟩ o) ∧
      s'.locals 15 = some (.int ⟨32, true⟩ 1) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 4 = s.locals 4 ∧
      s'.locals 5 = s.locals 5 ∧ s'.locals 6 = s.locals 6 ∧
      s'.locals 7 = s.locals 7 := by
  obtain ⟨s2, hhead, hl3_2, hl13_2, hmem2, hro2, hframe, hcps⟩ :=
    ni_gif_head_pre_exs bd size off d s hmemBd hd hl0 hl1 hl3 hlt hsize hintro hro
  have hl0_2 : s2.locals 0 = some (.ptr bd 0) := hframe 0 (.ptr bd 0) (by decide) (by decide) hl0
  have hl1_2 : s2.locals 1 = some (.int ⟨64, false⟩ size) :=
    hframe 1 (.int ⟨64, false⟩ size) (by decide) (by decide) hl1
  have hl2_2 : s2.locals 2 = some (.ptr info 0) :=
    hframe 2 (.ptr info 0) (by decide) (by decide) hl2
  have hl4_2 : s2.locals 4 = some (.int ⟨64, false⟩ gctOff) :=
    hframe 4 (.int ⟨64, false⟩ gctOff) (by decide) (by decide) hl4
  have hl5_2 : s2.locals 5 = some (.int ⟨64, false⟩ gctEntries) :=
    hframe 5 (.int ⟨64, false⟩ gctEntries) (by decide) (by decide) hl5
  have hl6_2 : s2.locals 6 = some (.int ⟨8, false⟩ tIdx) :=
    hframe 6 (.int ⟨8, false⟩ tIdx) (by decide) (by decide) hl6
  have hl7_2 : s2.locals 7 = some (.int ⟨32, true⟩ hasT) :=
    hframe 7 (.int ⟨32, true⟩ hasT) (by decide) (by decide) hl7
  have hmemBd2 : s2.mem bd = some d := by rw [hmem2]; exact hmemBd
  obtain ⟨s3, hbranch, h3', h15', hmem3, hro3, hf0, hf1, hf2, hf4, hf5, hf6, hf7⟩ :=
    ni_gif_ext_sub_exs bd info size (off + 1) o gctOff gctEntries tIdx hasT d s2 hmemBd2 hd hl0_2 hl1_2 hl2_2 hl3_2 hl4_2 hl5_2 hl6_2 hl7_2 hlt2 hsize
      (by simpa [(by omega : off + 1 = off + 1)] using hne)
      (by simpa [(by omega : off + 1 + 1 = off + 2)] using hskip) hro2
  have hc13 : EvE Gen.prog s2 (.cast ⟨32, false⟩ (.var 13)) (.int ⟨32, false⟩ 0x21) :=
    EvE.cast (EvE.var hl13_2) (by
      have h : 0x21 < 4294967296 := by omega
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h])
  have heq : EvE Gen.prog s2
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13)) (.const (.int ⟨32, false⟩ 33)))
      (boolVal true) :=
    EvE.bin hc13 (EvE.const _) (by
      rw [bin_u32_eq]; simp [boolVal, IntTy.i32, decide_eq_true (by decide : 0x21 = 33)])
  dsimp [gifExtBranch] at hbranch
  have hite : ExS Gen.prog s2
      (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 13))
        (.const (.int ⟨32, false⟩ 33))) gifExtBranch .skip) .cont s3 :=
    ExS.ite heq (truthy_boolVal true) hbranch
  dsimp [gifExtBranch] at hite
  have hhead3 := hcps _ .cont s3 hite
  have hbody : ExS Gen.prog s gifLoopBodyStmt .cont s3 := by
    simpa [gifLoopBodyStmt, gifLoopTail, gifLoopHead, gifHeadPre, seqPush]
      using ExS.seq_cont hhead3
  exact ⟨s3, hbody, h3', h15', by rw [hmem3, hmem2], hro3,
    by rw [hf0]; rw [hl0]; exact hframe 0 (.ptr bd 0) (by decide) (by decide) hl0,
    by rw [hf1]; rw [hl1]; exact hframe 1 (.int ⟨64, false⟩ size) (by decide) (by decide) hl1,
    by rw [hf2]; rw [hl2]; exact hframe 2 (.ptr info 0) (by decide) (by decide) hl2,
    by rw [hf4]; rw [hl4]; exact hframe 4 (.int ⟨64, false⟩ gctOff) (by decide) (by decide) hl4,
    by rw [hf5]; rw [hl5]; exact hframe 5 (.int ⟨64, false⟩ gctEntries) (by decide) (by decide) hl5,
    by rw [hf6]; rw [hl6]; exact hframe 6 (.int ⟨8, false⟩ tIdx) (by decide) (by decide) hl6,
    by rw [hf7]; rw [hl7]; exact hframe 7 (.int ⟨32, true⟩ hasT) (by decide) (by decide) hl7⟩


theorem ni_gif_loop_desc_spec_exs
    (n bd info size gctOff gctEntries tIdx hasT off : Nat)
    (d infoBlk : List UInt8) (s : State) (g : GifInfo)
    (hmemBd : s.mem bd = some d) (hmemInfo : s.mem info = some infoBlk)
    (hinfoLen : infoBlk.length = 40) (hne : bd ≠ info)
    (hd : d.length < 18446744073709551616) (hsize : size ≤ d.length)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (hl2 : s.locals 2 = some (.ptr info 0))
    (hl3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hl4 : s.locals 4 = some (.int ⟨64, false⟩ gctOff))
    (hl5 : s.locals 5 = some (.int ⟨64, false⟩ gctEntries))
    (hl6 : s.locals 6 = some (.int ⟨8, false⟩ tIdx))
    (hl7 : s.locals 7 = some (.int ⟨32, true⟩ hasT))
    (hhasT : hasT = 0 ∨ hasT = 1) (htIdx : tIdx < 256)
    (hro : s.ro = false) (hgOff : gctOff < 18446744073709551616)
    (hgEnt : gctEntries < 18446744073709551616)
    (hlt : off < size) (h2c : byteAt d off = 0x2c)
    (hspec : gifFindImage (n + 1) d size gctOff gctEntries tIdx hasT off = .ok g) :
    ∃ s' blk, ExS Gen.prog s gifLoopBodyStmt
        (.ret (some (.int ⟨32, true⟩ 0))) s' ∧
      s'.mem info = some blk ∧ blk.length = 40 ∧ s'.mem bd = some d ∧ s'.ro = false ∧
      s'.mem = s.mem.upd info blk ∧ blk = gifInfoBlock g := by
  simp [gifFindImage, hlt, h2c] at hspec
  by_cases h10 : off + 10 ≤ size
  · simp [h10] at hspec
    by_cases hdims : rd16le d (off + 5) = 0 ∨ rd16le d (off + 7) = 0
    · simp [hdims] at hspec
    · simp [hdims] at hspec
      by_cases hltbl : gifTableEntries (byteAt d (off + 9)) ≠ 0 ∧
          off + 10 + gifTableEntries (byteAt d (off + 9)) * 3 > size
      · simp [hltbl] at hspec
      · simp [hltbl] at hspec
        by_cases hcent : (if gifTableEntries (byteAt d (off + 9)) = 0 then gctEntries
            else gifTableEntries (byteAt d (off + 9))) = 0
        · simp [hcent] at hspec
        · simp [hcent] at hspec
          by_cases hafter : (if gifTableEntries (byteAt d (off + 9)) = 0 then off + 10
              else off + 10 + gifTableEntries (byteAt d (off + 9)) * 3) ≥ size
          · simp [hafter] at hspec
          · let lEntries := gifTableEntries (byteAt d (off + 9))
            have hiw0 : rd16le d (off + 5) ≠ 0 := by intro h; exact hdims (Or.inl h)
            have hih0 : rd16le d (off + 7) ≠ 0 := by intro h; exact hdims (Or.inr h)
            have hiwle : rd16le d (off + 5) ≤ 65535 := by have := rd16le_lt d (off + 5); omega
            have hihle : rd16le d (off + 7) ≤ 65535 := by have := rd16le_lt d (off + 7); omega
            have hprod : rd16le d (off + 5) * rd16le d (off + 7) < 18446744073709551616 := by
              have hle : rd16le d (off + 5) * rd16le d (off + 7) ≤ 65535 * 65535 :=
                Nat.mul_le_mul hiwle hihle
              have : (65535 : Nat) * 65535 < 18446744073709551616 := by decide
              omega
            have hv0 : rd16le d (off + 5) * rd16le d (off + 7) * 4 < 18446744073709551616 := by
              have hle : rd16le d (off + 5) * rd16le d (off + 7) * 4 ≤ 65535 * 65535 * 4 := by
                exact Nat.mul_le_mul (Nat.mul_le_mul hiwle hihle) (by omega : 4 ≤ 4)
              have : (65535 : Nat) * 65535 * 4 < 18446744073709551616 := by decide
              omega
            have hle256 : lEntries ≤ 256 := by
              dsimp [lEntries, gifTableEntries]
              by_cases hm : byteAt d (off + 9) &&& 128 ≠ 0
              · simp [hm]
                have hk : (byteAt d (off + 9) &&& 7) + 1 ≤ 8 := by
                  have := Nat.and_le_right (n := byteAt d (off + 9)) (m := 7); omega
                have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
                simpa using this
              · simp [hm]
            have hcOff64 : (if lEntries = 0 then gctOff else off + 10) < 18446744073709551616 := by
              by_cases hz : lEntries = 0
              · simp [hz]; exact hgOff
              · simp [hz]; omega
            have hcEnt64 : (if lEntries = 0 then gctEntries else lEntries) < 18446744073709551616 := by
              by_cases hz : lEntries = 0
              · simp [hz]; exact hgEnt
              · simp [hz]; omega
            have hafterLt : (if lEntries = 0 then off + 10
                else off + 10 + lEntries * 3) < size := by
              have := Nat.lt_of_not_le hafter
              simpa using this
            have hcent0 : (if lEntries = 0 then gctEntries else lEntries) ≠ 0 := hcent
            have hlocal : byteAt d (off + 9) &&& 128 ≠ 0 →
                (off + 1 + 9) + lEntries * 3 ≤ size := by
              intro hm
              by_cases hle : (off + 1 + 9) + lEntries * 3 ≤ size
              · exact hle
              · exfalso
                have hlnz : lEntries ≠ 0 := by
                  dsimp [lEntries, gifTableEntries]
                  simp [hm]
                exact hltbl ⟨by simpa [lEntries] using hlnz, by omega⟩
            have hoff64 : off + 1 + 9 < 18446744073709551616 := by omega
            have hl3_64 : lEntries * 3 < 18446744073709551616 := by omega
            have hoffl64 : (off + 1 + 9) + lEntries * 3 < 18446744073709551616 := by omega
            simp [hafter] at hspec
            subst g
            simpa only [ne_eq, ite_not] using ni_gif_loop_desc_step_exs bd info size off gctOff gctEntries
              (rd16le d (off + 5)) (rd16le d (off + 7)) (byteAt d (off + 9)) lEntries
              tIdx hasT (if lEntries = 0 then gctOff else off + 10)
              (if lEntries = 0 then gctEntries else lEntries)
              (if lEntries = 0 then off + 10 else off + 10 + lEntries * 3)
              d infoBlk s hmemBd hmemInfo hinfoLen hne hd hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7
              hlt hsize h2c
              (by simpa [(by omega : off + 1 + 4 = off + 5)])
              (by simpa [(by omega : off + 1 + 6 = off + 7)])
              (by simpa [(by omega : off + 1 + 8 = off + 9)])
              (by simpa [(by omega : off + 1 + 9 = off + 10)] using h10)
              hiw0 hih0 (by have := rd16le_lt d (off + 5); exact this) (by have := rd16le_lt d (off + 7); exact this) hprod hv0
              (by omega) hcOff64 hcEnt64 htIdx hhasT (by exact byteAt_lt d (off + 9))
              hafterLt rfl rfl rfl rfl hcent0
              (by simpa [(by omega : off + 1 + 9 = off + 10)] using hlocal)
              hoff64 hl3_64 hoffl64 hro

  · simp [h10] at hspec

theorem ExS_seqPush_of_seq {p : Prog} {s : State} (a b : Stmt)
    {r : Outcome} {s' : State}
    (h : ExS p s (.seq a b) r s') :
    ExS p s (seqPush a b) r s' := by
  induction a generalizing s r s' with
  | seq x y _ ihy =>
      have hassoc : ExS p s (.seq x (.seq y b)) r s' := ExS.seq_assoc h
      exact ExS.seq_congr_right (fun _ _ _ h1 => ihy h1) hassoc
  | skip | set _ _ | store _ _ _ | ite _ _ _ | loop _ _ | brk | cont | ret _ | call _ _ _ | eval _ =>
      exact h

end NANO.C.Proofs
