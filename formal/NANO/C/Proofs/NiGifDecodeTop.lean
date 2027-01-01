/-
  Top-level refinement for `ni_gif_decode_into` (GIF LZW decoder, fid 28):
  the outer LZW code loop (`loop4`) and the function prologue/epilogue.

  Loop 4 is refined against `NANO.gifLzwLoop`; the top theorem composes the
  prologue with `NANO.gifDecodeInto`.
-/
import NANO.C.Proofs.NiGifDecodeLoops

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ## Small evaluation helpers -/

private theorem cast_u32_u16_small (n : Nat) (h : n < 65536) :
    evalCast ⟨16, false⟩ (.int ⟨32, false⟩ n) = .ok (.int ⟨16, false⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h]

private theorem cast_u8_u8_small (n : Nat) (h : n < 256) :
    evalCast ⟨8, false⟩ (.int ⟨8, false⟩ n) = .ok (.int ⟨8, false⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h]

private theorem gif_bin_u32_sub_small (n k : Nat) (hk : k ≤ n) (hn : n < 4294967296) :
    evalBin .sub (some ⟨32, false⟩) (.int ⟨32, false⟩ n) (.int ⟨32, false⟩ k) =
      .ok (.int ⟨32, false⟩ (n - k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus,
    if_pos hk, Nat.mod_eq_of_lt (by omega)]

private theorem gif_bin_u32_band (n k : Nat) :
    evalBin .band (some ⟨32, false⟩) (.int ⟨32, false⟩ n) (.int ⟨32, false⟩ k) =
      .ok (.int ⟨32, false⟩ (n &&& k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus]

private theorem gif_bin_u32_shr (n k : Nat) (hk : k < 32) (h : n < 4294967296) :
    evalBin .shr (some ⟨32, false⟩) (.int ⟨32, false⟩ n) (.int ⟨32, false⟩ k) =
      .ok (.int ⟨32, false⟩ (n / 2 ^ k)) := by
  have hk0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  have hki : (k : Int) < 32 := by exact_mod_cast hk
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, IntTy.toInt,
    C.guard, IntTy.signed, IntTy.width, IntTy.wrap, hk0, hki, Int.ofNat_lt,
    Nat.mod_eq_of_lt h]

private theorem gif_bin_u64_mod (n k : Nat) (hk : k ≠ 0) :
    evalBin .mod (some ⟨64, false⟩) (.int ⟨64, false⟩ n) (.int ⟨64, false⟩ k) =
      .ok (.int ⟨64, false⟩ (n % k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, hk]

private theorem gif_bin_i32_eq_zero (n : Nat) (hn : n < 2147483648) :
    evalBin .eq (some ⟨32, true⟩) (.int ⟨32, true⟩ n) (.int ⟨32, true⟩ 0) =
      .ok (boolVal (decide (n = 0))) := by
  rw [bin_i32_eq, gif_i32_toInt_small n hn, gif_i32_toInt_small 0 (by omega)]
  simp

private theorem gif_bin_i32_ne_zero (n : Nat) (hn : n < 2147483648) :
    evalBin .ne (some ⟨32, true⟩) (.int ⟨32, true⟩ n) (.int ⟨32, true⟩ 0) =
      .ok (boolVal (decide (n ≠ 0))) := by
  rw [bin_i32_ne, gif_i32_toInt_small n hn, gif_i32_toInt_small 0 (by omega)]
  simp

private theorem gif_cast_u16_u8 (n : Nat) :
    evalCast ⟨8, false⟩ (.int ⟨16, false⟩ n) = .ok (.int ⟨8, false⟩ (n % 256)) := by
  simp [evalCast, IntTy.modulus]

private theorem gif_cast_i32_u16_small (n : Nat) (h : n < 65536) :
    evalCast ⟨16, false⟩ (.int ⟨32, true⟩ n) = .ok (.int ⟨16, false⟩ n) := by
  simp [evalCast, gif_i32_toInt_small n (by omega), IntTy.wrap, IntTy.modulus]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast n

private theorem gif_bin_i32_gt_small (n k : Nat) (hn : n < 2147483648)
    (hk : k < 2147483648) :
    evalBin .gt (some ⟨32, true⟩) (.int ⟨32, true⟩ n) (.int ⟨32, true⟩ k) =
      .ok (boolVal (decide (n > k))) := by
  rw [bin_i32_gt, gif_i32_toInt_small n hn, gif_i32_toInt_small k hk]
  simp [Int.ofNat_lt]

private theorem gif_bin_u32_lt_bool (n k : Nat) :
    evalBin .lt (some ⟨32, false⟩) (.int ⟨32, false⟩ n) (.int ⟨32, false⟩ k) =
      .ok (boolVal (decide (n < k))) := by
  exact bin_u32_lt n k

private theorem gif_cast_u16_u32_small (n : Nat) (h : n < 65536) :
    evalCast ⟨32, false⟩ (.int ⟨16, false⟩ n) = .ok (.int ⟨32, false⟩ n) :=
  gif_cast_u16_u32 n h

private theorem gif_cast_u32_u32 (n : Nat) (h : n < 4294967296) :
    evalCast ⟨32, false⟩ (.int ⟨32, false⟩ n) = .ok (.int ⟨32, false⟩ n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h]

private theorem EvE.land_boolVal {p : Prog} {s : State} {a b : Expr} {x y : Bool}
    (ha : EvE p s a (boolVal x)) (hb : EvE p s b (boolVal y)) :
    EvE p s (.land a b) (boolVal (x && y)) := by
  cases x with
  | false =>
      rw [show (false && y) = false from rfl]
      exact EvE.land_false ha (truthy_boolVal false)
  | true =>
      cases y with
      | false =>
          rw [show (true && false) = false from rfl]
          exact EvE.land_true ha (truthy_boolVal true) hb (truthy_boolVal false)
      | true =>
          rw [show (true && true) = true from rfl]
          exact EvE.land_true ha (truthy_boolVal true) hb (truthy_boolVal true)

private theorem EvE.lor_boolVal {p : Prog} {s : State} {a b : Expr} {x y : Bool}
    (ha : EvE p s a (boolVal x)) (hb : EvE p s b (boolVal y)) :
    EvE p s (.lor a b) (boolVal (x || y)) := by
  cases x with
  | true =>
      rw [show (true || y) = true from rfl]
      exact EvE.lor_true ha (truthy_boolVal true)
  | false =>
      cases y with
      | false =>
          rw [show (false || false) = false from rfl]
          exact EvE.lor_false ha (truthy_boolVal false)
            hb (truthy_boolVal false)
      | true =>
          rw [show (false || true) = true from rfl]
          exact EvE.lor_false ha (truthy_boolVal false)
            hb (truthy_boolVal true)

/-! ## Spec lemmas for `gifLzwLoop` -/

private theorem gifReadCode_some (data : List UInt8) (bp cs code bp' : Nat)
    (h : gifReadCode data bp cs = some (code, bp')) :
    cs ≠ 0 ∧ cs ≤ 12 ∧ bp + cs ≤ data.length * 8 ∧ bp' = bp + cs ∧
      code = ((byteAt data (bp / 8) + byteAt data (bp / 8 + 1) * 256 +
        byteAt data (bp / 8 + 2) * 65536) / 2 ^ (bp % 8)) % 2 ^ cs := by
  unfold gifReadCode at h
  by_cases hbad : cs = 0 ∨ cs > 12
  · simp [hbad] at h
  · by_cases htrunc : bp + cs > data.length * 8
    · simp [hbad, htrunc] at h
    · have hle : bp + cs ≤ data.length * 8 := by omega
      simp only [hbad, htrunc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      refine ⟨?_, ?_, hle, h.2.symm, h.1.symm⟩
      · omega
      · omega

private theorem gifWalk_ok_of_chain
    (pref : List Nat) (suffix : List UInt8) (nextCode cle fuel code : Nat)
    (stk : List UInt8)
    (hcode : code < nextCode)
    (hplen : pref.length = nextCode)
    (hchain : ∀ j, cle ≤ j → j < pref.length → pref.getD j 0 < j)
    (hfuelPos : 1 ≤ fuel)
    (hfuel : code < cle ∨ code - cle + 2 ≤ fuel)
    (hbudget : stk.length + (code - cle + 1) ≤ 4094) :
    ∃ stk' base, gifWalk pref suffix nextCode cle fuel code stk = .ok (stk', base) ∧
      stk'.length ≤ stk.length + (code - cle + 1) ∧ base < cle := by
  induction fuel generalizing code stk with
  | zero => omega
  | succ fuel ih =>
      by_cases hlt : code < cle
      · refine ⟨stk, code, ?_, ?_, hlt⟩
        · simp [gifWalk, show ¬ (cle ≤ code) from by omega]
        · simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)]
      · have hge : cle ≤ code := by omega
        have hfuelPos' : 1 ≤ fuel := by omega
        have hstk_lt : stk.length < 4096 := by omega
        have hguard : ¬ (nextCode ≤ code ∨ 4096 ≤ stk.length) := by omega
        have hpcode : pref.getD code 0 < code := hchain code hge (by rw [hplen]; exact hcode)
        have hcode' : pref.getD code 0 < nextCode := by omega
        by_cases hpcl : pref.getD code 0 < cle
        · have hwalk :
              gifWalk pref suffix nextCode cle fuel (pref.getD code 0)
                (suffix.getD code 0 :: stk) =
                .ok (suffix.getD code 0 :: stk, pref.getD code 0) := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0) with ⟨f, rfl⟩
            have hnot : ¬ (cle ≤ pref.getD code 0) := by omega
            simp only [gifWalk]
            rw [if_neg hnot]
          refine ⟨suffix.getD code 0 :: stk, pref.getD code 0, ?_, ?_, hpcl⟩
          · simp only [gifWalk]
            rw [if_pos hge, if_neg hguard]
            exact hwalk
          · simp only [List.length_cons]
            omega
        · have hpge : cle ≤ pref.getD code 0 := by omega
          have hfuel' : pref.getD code 0 < cle ∨ pref.getD code 0 - cle + 2 ≤ fuel := by
            right
            omega
          have hstep : pref.getD code 0 - cle + 1 ≤ code - cle := by omega
          have hbudget' : (suffix.getD code 0 :: stk).length +
              (pref.getD code 0 - cle + 1) ≤ 4094 := by
            simp only [List.length_cons]
            omega
          obtain ⟨stk', base, hwalk, hlen, hbase⟩ :=
            ih (pref.getD code 0) (suffix.getD code 0 :: stk)
              hcode' hfuelPos' hfuel' hbudget'
          refine ⟨stk', base, ?_, ?_, hbase⟩
          · simp only [gifWalk]
            rw [if_pos hge, if_neg hguard]
            exact hwalk
          · simp only [List.length_cons] at hlen
            omega

private theorem gifWalk_ok_bounded
    (pref : List Nat) (suffix : List UInt8) (nextCode cle fuel code : Nat)
    (stk : List UInt8)
    (hcode : code < nextCode)
    (hplen : pref.length = nextCode)
    (hchain : ∀ j, cle ≤ j → j < pref.length → pref.getD j 0 < j)
    (hfuelPos : 1 ≤ fuel)
    (hfuel : code < cle ∨ code - cle + 2 ≤ fuel)
    (hstkLe : stk.length ≤ 1)
    (hcle4 : 4 ≤ cle)
    (hnextle : nextCode ≤ 4096) :
    ∃ stk' base, gifWalk pref suffix nextCode cle fuel code stk = .ok (stk', base) ∧
      base < cle ∧ stk'.length < 4096 := by
  have hbudget : stk.length + (code - cle + 1) ≤ 4094 := by
    have hcode_le : code ≤ 4095 := by omega
    omega
  obtain ⟨stk', base, hwalk, hlen, hbase⟩ :=
    gifWalk_ok_of_chain pref suffix nextCode cle fuel code stk
      hcode hplen hchain hfuelPos hfuel hbudget
  refine ⟨stk', base, hwalk, hbase, ?_⟩
  have hstk_le : stk'.length ≤ 4094 := by
    have hcode_le : code ≤ 4095 := by omega
    omega
  omega

theorem gifLzwLoop_prefix (data : List UInt8) (mcs cle endc outSize : Nat) :
    ∀ (fuel : Nat) (st : GifLzwSt) (out : List Nat),
      gifLzwLoop data mcs cle endc outSize fuel st = .ok out →
      ∃ tail, out = st.out ++ tail := by
  intro fuel
  induction fuel with
  | zero =>
      intro st out h
      simp [gifLzwLoop] at h
  | succ fuel ih =>
      intro st out h
      by_cases hlen : st.out.length < outSize
      · cases hread : gifReadCode data st.bitPos st.codeSize with
        | none =>
            simp [gifLzwLoop, hlen, hread] at h
        | some p =>
            obtain ⟨code, bp⟩ := p
            by_cases hcle : code = cle
            · simp [gifLzwLoop, hlen, hread, hcle] at h
              obtain ⟨tail, ht⟩ := ih _ out h
              exact ⟨tail, by simpa using ht⟩
            · have hne : ¬ (st.out.length = outSize) := by omega
              by_cases hend : code = endc
              · subst code
                simp [gifLzwLoop, hlen, hread, hcle, hne] at h
              · by_cases hbad : code > st.nextCode ∨
                    (code = st.nextCode ∧ st.haveOld = false)
                · simp [gifLzwLoop, hlen, hread, hcle, hend, hbad] at h
                · let stack0 : List UInt8 := if code = st.nextCode then [st.firstChar] else []
                  let code0 : Nat := if code = st.nextCode then st.oldCode else code
                  cases hwalk : gifWalk st.dictPrefix st.dictSuffix st.nextCode cle
                      (data.length * 8 + outSize + 1) code0 stack0 with
                  | error e =>
                      simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, stack0, code0, hwalk] at h
                  | ok res =>
                      obtain ⟨stk, base⟩ := res
                      by_cases hstk : 4096 ≤ stk.length
                      · simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, stack0, code0,
                          hwalk, hstk] at h
                      · let firstChar' : UInt8 := UInt8.ofNat base
                        let full : List UInt8 := firstChar' :: stk
                        by_cases hcap : outSize < st.out.length + (stk.length + 1)
                        · simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, stack0, code0,
                            hwalk, hstk, hcap] at h
                        · simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, stack0, code0,
                            hwalk, hstk, hcap] at h
                          by_cases hgrowth : st.haveOld = true ∧ st.nextCode < 4096
                          · simp [hgrowth] at h
                            obtain ⟨tail, ht⟩ := ih _ out h
                            refine ⟨full.map (fun b => b.toNat) ++ tail, ?_⟩
                            rw [ht]
                            simp [firstChar', full, List.append_assoc]
                          · simp [hgrowth] at h
                            obtain ⟨tail, ht⟩ := ih _ out h
                            refine ⟨full.map (fun b => b.toNat) ++ tail, ?_⟩
                            rw [ht]
                            simp [firstChar', full, List.append_assoc]
      · have heq : st.out = out := by
          simpa [gifLzwLoop, hlen] using h
        exact ⟨[], by rw [← heq]; simp⟩

theorem gifLzwLoop_ok_ge_outSize (data : List UInt8) (mcs cle endc outSize : Nat) :
    ∀ (fuel : Nat) (st : GifLzwSt) (out : List Nat),
      gifLzwLoop data mcs cle endc outSize fuel st = .ok out →
      outSize ≤ out.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro st out h
      simp [gifLzwLoop] at h
  | succ fuel ih =>
      intro st out h
      by_cases hlen : st.out.length < outSize
      · cases hread : gifReadCode data st.bitPos st.codeSize with
        | none => simp [gifLzwLoop, hlen, hread] at h
        | some p =>
            obtain ⟨code, bp⟩ := p
            by_cases hcle : code = cle
            · simp [gifLzwLoop, hlen, hread, hcle] at h
              exact ih _ out h
            · have hne : ¬ (st.out.length = outSize) := by omega
              by_cases hend : code = endc
              · subst code
                simp [gifLzwLoop, hlen, hread, hcle, hne] at h
              · by_cases hbad : code > st.nextCode ∨
                    (code = st.nextCode ∧ st.haveOld = false)
                · simp [gifLzwLoop, hlen, hread, hcle, hend, hbad] at h
                · let stack0 : List UInt8 := if code = st.nextCode then [st.firstChar] else []
                  let code0 : Nat := if code = st.nextCode then st.oldCode else code
                  cases hwalk : gifWalk st.dictPrefix st.dictSuffix st.nextCode cle
                      (data.length * 8 + outSize + 1) code0 stack0 with
                  | error e =>
                      simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, stack0, code0, hwalk] at h
                  | ok res =>
                      obtain ⟨stk, base⟩ := res
                      by_cases hstk : 4096 ≤ stk.length
                      · simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, stack0, code0,
                          hwalk, hstk] at h
                      · let firstChar' : UInt8 := UInt8.ofNat base
                        let full : List UInt8 := firstChar' :: stk
                        by_cases hcap : outSize < st.out.length + (stk.length + 1)
                        · simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, stack0, code0,
                            hwalk, hstk, hcap] at h
                        · simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, stack0, code0,
                            hwalk, hstk, hcap] at h
                          by_cases hgrowth : st.haveOld = true ∧ st.nextCode < 4096
                          · simp [hgrowth] at h
                            exact ih _ out h
                          · simp [hgrowth] at h
                            exact ih _ out h
      · have heq : st.out = out := by
          simpa [gifLzwLoop, hlen] using h
        rw [← heq]
        omega

theorem gifLzwLoop_ok_le_outSize (data : List UInt8) (mcs cle endc outSize : Nat) :
    ∀ (fuel : Nat) (st : GifLzwSt) (out : List Nat),
      st.out.length ≤ outSize →
      gifLzwLoop data mcs cle endc outSize fuel st = .ok out →
      out.length ≤ outSize := by
  intro fuel
  induction fuel with
  | zero =>
      intro st out hle h
      simp [gifLzwLoop] at h
  | succ fuel ih =>
      intro st out hle h
      by_cases hlen : st.out.length < outSize
      · cases hread : gifReadCode data st.bitPos st.codeSize with
        | none => simp [gifLzwLoop, hlen, hread] at h
        | some p =>
            obtain ⟨code, bp⟩ := p
            by_cases hcle : code = cle
            · simp [gifLzwLoop, hlen, hread, hcle] at h
              refine ih _ out ?_ h
              simpa using hle
            · have hne : ¬ (st.out.length = outSize) := by omega
              by_cases hend : code = endc
              · subst code
                simp [gifLzwLoop, hlen, hread, hcle, hne] at h
              · by_cases hbad : code > st.nextCode ∨
                    (code = st.nextCode ∧ st.haveOld = false)
                · simp [gifLzwLoop, hlen, hread, hcle, hend, hbad] at h
                · let stack0 : List UInt8 := if code = st.nextCode then [st.firstChar] else []
                  let code0 : Nat := if code = st.nextCode then st.oldCode else code
                  cases hwalk : gifWalk st.dictPrefix st.dictSuffix st.nextCode cle
                      (data.length * 8 + outSize + 1) code0 stack0 with
                  | error e =>
                      simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, stack0, code0, hwalk] at h
                  | ok res =>
                      obtain ⟨stk, base⟩ := res
                      by_cases hstk : 4096 ≤ stk.length
                      · simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, stack0, code0,
                          hwalk, hstk] at h
                      · let firstChar' : UInt8 := UInt8.ofNat base
                        let full : List UInt8 := firstChar' :: stk
                        by_cases hcap : outSize < st.out.length + (stk.length + 1)
                        · simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, stack0, code0,
                            hwalk, hstk, hcap] at h
                        · have hcaple : st.out.length + (stk.length + 1) ≤ outSize := by omega
                          simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, stack0, code0,
                            hwalk, hstk, hcap] at h
                          by_cases hgrowth : st.haveOld = true ∧ st.nextCode < 4096
                          · simp [hgrowth] at h
                            refine ih _ out ?_ h
                            simp [List.length_append]
                            omega
                          · simp [hgrowth] at h
                            refine ih _ out ?_ h
                            simp [List.length_append]
                            omega
      · have heq : st.out = out := by
          simpa [gifLzwLoop, hlen] using h
        rw [← heq]; omega

/-! ## Prefix and suffix memory under `take` -/

theorem gifPrefixMem_take (blk : List UInt8) (vals : List Nat) (k : Nat)
    (hm : GifPrefixMem blk vals) :
    GifPrefixMem blk (vals.take k) := by
  refine ⟨hm.1, by
    rw [List.length_take]
    exact Nat.le_trans (Nat.min_le_right k vals.length) hm.2.1, ?_⟩
  intro j hj
  have hjk : j < k := by simp at hj; omega
  have hjl : j < vals.length := by simp at hj; omega
  have hget : (vals.take k).getD j 0 = vals.getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_take]
    simp [hjk]
  refine ⟨by rw [hget]; exact (hm.2.2 j hjl).1, by rw [hget]; exact (hm.2.2 j hjl).2⟩

theorem gifSuffixMem_take (blk : List UInt8) (vals : List UInt8) (k : Nat)
    (hm : GifSuffixMem blk vals) :
    GifSuffixMem blk (vals.take k) := by
  refine ⟨hm.1, by
    rw [List.length_take]
    exact Nat.le_trans (Nat.min_le_right k vals.length) hm.2.1, ?_⟩
  intro j hj
  have hjk : j < k := by simp at hj; omega
  have hjl : j < vals.length := by simp at hj; omega
  have hget : (vals.take k).getD j 0 = vals.getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_take]
    simp [hjk]
  rw [hget]
  exact hm.2.2 j hjl

/-- The seven memory blocks used by the GIF decoder are pairwise distinct. -/
structure GifBasesDistinct (a b c d e f : Nat) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  ae : a ≠ e
  af : a ≠ f
  bc : b ≠ c
  bd : b ≠ d
  be : b ≠ e
  bf : b ≠ f
  cd : c ≠ d
  ce : c ≠ e
  cf : c ≠ f
  de : d ≠ e
  df : d ≠ f
  ef : e ≠ f

/-! ## Loop-4 invariant and generated-statement projections -/

/-- State invariant for one iteration of the outer LZW code loop. -/
structure GifLoopInv (h : GifInfo) (d data : List UInt8)
    (db dataB outp dpp dsp stp : Nat) (m0 : Mem) (mcs cle endc : Nat)
    (outb pblk sblk stkblk : List UInt8) (st : GifLzwSt) (s : State) : Prop where
  mDB : s.mem db = some d
  mData : s.mem dataB = some data
  mOut : s.mem outp = some outb
  mP : s.mem dpp = some pblk
  mS : s.mem dsp = some sblk
  mStk : s.mem stp = some stkblk
  memOther : ∀ j, j ≠ db → j ≠ dataB → j ≠ outp → j ≠ dpp → j ≠ dsp → j ≠ stp →
    s.mem j = m0 j
  houtb : outb = gifPixels d h st.out
  hpm : GifPrefixMem pblk st.dictPrefix
  hsm : GifSuffixMem sblk st.dictSuffix
  hstk : GifStackMem stkblk []
  hplen : st.dictPrefix.length = st.nextCode
  hslen : st.dictSuffix.length = st.nextCode
  hchain : ∀ j, cle ≤ j → j < st.dictPrefix.length → st.dictPrefix.getD j 0 < j
  hro : s.ro = false
  l0 : s.locals 0 = some (.ptr db 0)
  l1 : s.locals 1 = some (.ptr dataB 0)
  l2 : s.locals 2 = some (.int ⟨64, false⟩ data.length)
  l4 : s.locals 4 = some (.ptr outp 0)
  l6 : s.locals 6 = some (.ptr dpp 0)
  l7 : s.locals 7 = some (.ptr dsp 0)
  l8 : s.locals 8 = some (.ptr stp 0)
  l9 : s.locals 9 = some (.int ⟨64, false⟩ st.out.length)
  l10 : s.locals 10 = some (.int ⟨64, false⟩ st.bitPos)
  l11 : s.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height))
  l12 : s.locals 12 = some (.int ⟨64, false⟩ h.colorOffset)
  l13 : s.locals 13 = some (.int ⟨64, false⟩ h.colorEntries)
  l14 : s.locals 14 = some (.int ⟨32, false⟩ h.width)
  l15 : s.locals 15 = some (.int ⟨32, false⟩ h.height)
  l16 : s.locals 16 = some (.int ⟨32, false⟩
    (gifCursorRunS h st.out.length ⟨0, 0, 0⟩).2.x)
  l17 : s.locals 17 = some (.int ⟨32, false⟩
    (gifCursorRunS h st.out.length ⟨0, 0, 0⟩).2.y)
  l18 : s.locals 18 = some (.int ⟨32, false⟩
    (gifCursorRunS h st.out.length ⟨0, 0, 0⟩).2.pass)
  l19 : s.locals 19 = some (.int ⟨8, false⟩ mcs)
  l20 : s.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex)
  l21 : s.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent)
  l22 : s.locals 22 = some (.int ⟨32, true⟩ h.interlaced)
  l23 : s.locals 23 = some (.int ⟨16, false⟩ cle)
  l24 : s.locals 24 = some (.int ⟨16, false⟩ endc)
  l25 : s.locals 25 = some (.int ⟨16, false⟩ st.nextCode)
  l26 : s.locals 26 = some (.int ⟨16, false⟩ st.oldCode)
  l27 : s.locals 27 = some (.int ⟨8, false⟩ st.firstChar.toNat)
  l28 : s.locals 28 = some (.int ⟨32, false⟩ st.codeSize)
  l29 : s.locals 29 = some (.int ⟨32, true⟩ (if st.haveOld then 1 else 0))
  houtle : st.out.length ≤ h.width * h.height
  hnextle : st.nextCode ≤ 4096
  hnextge : endc + 1 ≤ st.nextCode
  hnextbit : st.nextCode ≤ endc + 1 + st.bitPos
  hcodePos : 0 < st.codeSize
  hcodeGe : 3 ≤ st.codeSize
  hcodeLe : st.codeSize ≤ 12
  holdLt : st.haveOld → st.oldCode < st.nextCode
  hold64 : st.oldCode < 65536
  hbitLe : st.bitPos ≤ data.length * 8

/-! ### Projections of the generated loop-4 statement -/

def gifLoop4Body : Stmt :=
  match Gen.ni_gif_decode_into_loop4 with
  | .loop b _ => b
  | _ => .skip

def stmtHd (s : Stmt) : Stmt :=
  match s with | .seq a _ => a | _ => .skip

def stmtTl (s : Stmt) : Stmt :=
  match s with | .seq _ b => b | _ => .skip

def iteCond (s : Stmt) : Expr :=
  match s with | .ite c _ _ => c | _ => .const .null

def iteThen (s : Stmt) : Stmt :=
  match s with | .ite _ a _ => a | _ => .skip

def iteElse (s : Stmt) : Stmt :=
  match s with | .ite _ _ b => b | _ => .skip

def gifLoop4T0 : Stmt := iteThen gifLoop4Body
def gifLoop4T1 : Stmt := stmtTl gifLoop4T0
def gifLoop4T2 : Stmt := stmtTl gifLoop4T1
def gifLoop4T3 : Stmt := stmtTl gifLoop4T2
def gifLoop4T4 : Stmt := stmtTl gifLoop4T3
def gifLoop4T5 : Stmt := stmtTl gifLoop4T4
def gifLoop4T6 : Stmt := stmtTl gifLoop4T5
def gifLoop4T7 : Stmt := stmtTl gifLoop4T6
def gifLoop4T8 : Stmt := stmtTl gifLoop4T7
def gifLoop4T9 : Stmt := stmtTl gifLoop4T8
def gifLoop4T10 : Stmt := stmtTl gifLoop4T9
def gifLoop4T11 : Stmt := stmtTl gifLoop4T10
def gifLoop4T12 : Stmt := stmtTl gifLoop4T11
def gifLoop4T13 : Stmt := stmtTl gifLoop4T12
def gifLoop4T14 : Stmt := stmtTl gifLoop4T13
def gifLoop4T15 : Stmt := stmtTl gifLoop4T14
def gifLoop4T16 : Stmt := stmtTl gifLoop4T15
def gifLoop4T17 : Stmt := stmtTl gifLoop4T16
def gifLoop4T18 : Stmt := stmtTl gifLoop4T17
def gifLoop4T19 : Stmt := stmtTl gifLoop4T18

def gifNextFirst (base : Nat) : UInt8 := UInt8.ofNat base

def gifNextFull (stk : List UInt8) (base : Nat) : List UInt8 :=
  gifNextFirst base :: stk

def gifNextOut (st : GifLzwSt) (stk : List UInt8) (base : Nat) : List Nat :=
  st.out ++ (gifNextFull stk base).map (fun b => b.toNat)

def gifNextSt (st : GifLzwSt) (code bp : Nat) (stk : List UInt8) (base : Nat) :
    GifLzwSt :=
  let fc := gifNextFirst base
  let outN := gifNextOut st stk base
  if st.haveOld ∧ st.nextCode < 4096 then
    { bitPos := bp, codeSize := if st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12 then st.codeSize + 1 else st.codeSize, dictPrefix := st.dictPrefix ++ [st.oldCode], dictSuffix := st.dictSuffix ++ [fc], oldCode := code, firstChar := fc, nextCode := st.nextCode + 1, haveOld := true, out := outN }
  else
    { bitPos := bp, codeSize := st.codeSize, dictPrefix := st.dictPrefix, dictSuffix := st.dictSuffix, oldCode := code, firstChar := fc, nextCode := st.nextCode, haveOld := true, out := outN }

def stmtPrefix : Nat → Stmt → Stmt → Stmt
  | 0, _, k => k
  | n + 1, .seq a b, k => .seq a (stmtPrefix n b k)
  | _, s, _ => s

def stmtTail : Nat → Stmt → Stmt
  | 0, s => s
  | n + 1, .seq _ b => stmtTail n b
  | _, s => s

private theorem stmtPrefix_stmtTail (n : Nat) (s : Stmt) :
    stmtPrefix n s (stmtTail n s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      cases s with
      | seq a b => simp [stmtPrefix, stmtTail, ih b]
      | _ => rfl

private theorem list_exists_of_all_eq_false {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.all p = false → ∃ x ∈ l, p x = false
  | [], h => by simp at h
  | x :: xs, h => by
      by_cases hx : p x = true
      · simp [hx] at h
        obtain ⟨y, hy, hp⟩ := h
        exact ⟨y, by simp [hy], hp⟩
      · have hxf : p x = false := by
          cases hp : p x with
          | false => rfl
          | true => exact absurd hp hx
        exact ⟨x, by simp, hxf⟩

def gifDecodePrefix (k : Stmt) : Stmt := stmtPrefix 24 Gen.ni_gif_decode_into.body k
def gifDecodeTail : Stmt := stmtTail 24 Gen.ni_gif_decode_into.body

private theorem gifDecode_body_eq :
    gifDecodePrefix gifDecodeTail = Gen.ni_gif_decode_into.body :=
  stmtPrefix_stmtTail 24 Gen.ni_gif_decode_into.body

private theorem gifNextSt_bitPos (st : GifLzwSt) (code bp : Nat)
    (stk : List UInt8) (base : Nat) :
    (gifNextSt st code bp stk base).bitPos = bp := by
  unfold gifNextSt
  split <;> rfl

private theorem gifNextSt_nextCode_le (st : GifLzwSt) (code bp : Nat)
    (stk : List UInt8) (base : Nat) :
    (gifNextSt st code bp stk base).nextCode ≤ st.nextCode + 1 := by
  by_cases hg : st.haveOld = true ∧ st.nextCode < 4096
  · simp [gifNextSt, hg]
  · simp [gifNextSt, hg]

private theorem gifNextSt_codeSize_ge (st : GifLzwSt) (code bp : Nat)
    (stk : List UInt8) (base : Nat) (hge : 3 ≤ st.codeSize) :
    3 ≤ (gifNextSt st code bp stk base).codeSize := by
  by_cases hg : st.haveOld = true ∧ st.nextCode < 4096
  · simp [gifNextSt, hg]
    split <;> omega
  · simp [gifNextSt, hg, hge]

def gifLoop4R0 : Stmt := iteThen (stmtHd gifLoop4T3)
def gifLoop4R1 : Stmt := stmtTl gifLoop4R0
def gifLoop4R2 : Stmt := stmtTl gifLoop4R1
def gifLoop4R3 : Stmt := stmtTl gifLoop4R2
def gifLoop4R4 : Stmt := stmtTl gifLoop4R3
def gifLoop4R5 : Stmt := stmtTl gifLoop4R4

def gifLoop4Clear0 : Stmt := iteThen (stmtHd gifLoop4T6)
def gifLoop4Clear1 : Stmt := stmtTl gifLoop4Clear0
def gifLoop4Clear2 : Stmt := stmtTl gifLoop4Clear1

def gifLoop4Next0 : Stmt := iteThen (stmtHd gifLoop4T10)
def gifLoop4Next1 : Stmt := stmtTl gifLoop4Next0
def gifLoop4Next2 : Stmt := stmtTl gifLoop4Next1

def gifLoop4Grow0 : Stmt := iteThen (stmtHd gifLoop4T17)
def gifLoop4Grow1 : Stmt := stmtTl gifLoop4Grow0
def gifLoop4Grow2 : Stmt := stmtTl gifLoop4Grow1
def gifLoop4Grow3 : Stmt := stmtTl gifLoop4Grow2

theorem gifDecodeLoop4_eq :
    Gen.ni_gif_decode_into_loop4 = .loop gifLoop4Body .skip := rfl

theorem gifLoop4Body_eq :
    gifLoop4Body =
      .ite (iteCond gifLoop4Body) (iteThen gifLoop4Body) (iteElse gifLoop4Body) := rfl

private theorem gifLoop4_guard_evE (s : State) (k N : Nat)
    (hl9 : s.locals 9 = some (.int ⟨64, false⟩ k))
    (hl11 : s.locals 11 = some (.int ⟨64, false⟩ N)) :
    EvE Gen.prog s (iteCond gifLoop4Body) (boolVal (decide (k < N))) := by
  change EvE Gen.prog s
    (.bin .lt (some ⟨64, false⟩) (.var 9) (.var 11)) (boolVal (decide (k < N)))
  exact EvE.bin (EvE.var hl9) (EvE.var hl11) (bin_u64_lt k N)

private theorem gifLoop4_readGuard_evE (s : State) (data : List UInt8) (cs bitPos : Nat)
    (hl28 : s.locals 28 = some (.int ⟨32, false⟩ cs))
    (hl10 : s.locals 10 = some (.int ⟨64, false⟩ bitPos))
    (hl2 : s.locals 2 = some (.int ⟨64, false⟩ data.length))
    (hcs0 : 0 < cs) (hcs12 : cs ≤ 12)
    (hbit : bitPos + cs ≤ data.length * 8)
    (hdata : data.length * 8 + 16 < 18446744073709551616) :
    EvE Gen.prog s (iteCond (stmtHd gifLoop4T3)) (boolVal true) := by
  change EvE Gen.prog s
    (.land
      (.land
        (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0)))
        (.bin .le (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 12))))
      (.bin .le (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.var 10) (.cast ⟨64, false⟩ (.var 28)))
        (.bin .mul (some ⟨64, false⟩) (.var 2)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))))
    (boolVal true)
  have h28 : EvE Gen.prog s (.var 28) (.int ⟨32, false⟩ cs) := EvE.var hl28
  have hne : EvE Gen.prog s
      (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0)))
      (boolVal true) := by
    have h := EvE.bin h28 (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 0))
      (bin_u32_ne cs 0)
    have hd : decide (cs ≠ 0) = true := decide_eq_true (by omega)
    simpa [hd] using h
  have hle12 : EvE Gen.prog s
      (.bin .le (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 12)))
      (boolVal true) := by
    have h := EvE.bin h28 (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 12))
      (bin_u32_le cs 12)
    have hd : decide (cs ≤ 12) = true := decide_eq_true hcs12
    simpa [hd] using h
  have hland1 : EvE Gen.prog s
      (.land
        (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0)))
        (.bin .le (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 12))))
      (boolVal true) :=
    EvE.land_true hne (truthy_boolVal true) hle12 (truthy_boolVal true)
  have hcast28 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 28))
      (.int ⟨64, false⟩ cs) :=
    EvE.cast h28 (u32_u64_cast cs (by omega))
  have h10 : EvE Gen.prog s (.var 10) (.int ⟨64, false⟩ bitPos) := EvE.var hl10
  have hadd : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 10) (.cast ⟨64, false⟩ (.var 28)))
      (.int ⟨64, false⟩ (bitPos + cs)) :=
    EvE.bin h10 hcast28 (bin_u64_add bitPos cs (by omega))
  have hc8 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))
      (.int ⟨64, false⟩ 8) :=
    EvE.cast (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 8))
      (u32_u64_cast 8 (by omega))
  have h2 : EvE Gen.prog s (.var 2) (.int ⟨64, false⟩ data.length) := EvE.var hl2
  have hmul : EvE Gen.prog s
      (.bin .mul (some ⟨64, false⟩) (.var 2)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
      (.int ⟨64, false⟩ (data.length * 8)) :=
    EvE.bin h2 hc8 (bin_u64_mul data.length 8 (by omega))
  have hle : EvE Gen.prog s
      (.bin .le (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.var 10) (.cast ⟨64, false⟩ (.var 28)))
        (.bin .mul (some ⟨64, false⟩) (.var 2)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
      (boolVal true) := by
    have h := EvE.bin hadd hmul (bin_u64_le (bitPos + cs) (data.length * 8))
    have hd : decide (bitPos + cs ≤ data.length * 8) = true := decide_eq_true hbit
    simpa [hd] using h
  exact EvE.land_true hland1 (truthy_boolVal true) hle (truthy_boolVal true)

def gifLoop4HeadPrefix : Stmt :=
  .seq (stmtHd gifLoop4T0)
  (.seq (stmtHd gifLoop4T1)
  (.seq (stmtHd gifLoop4T2)
  (.seq (stmtHd gifLoop4T3)
  (.seq (stmtHd gifLoop4T4) (stmtHd gifLoop4T5)))))

private theorem ExS_cont_top {p : Prog} {s : State} :
    ExS p s .cont .cont s := by
  refine ⟨1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [execStmt]

private theorem ExS_seq_cont_top {p : Prog} {s s1 : State} {a b : Stmt}
    (ha : ExS p s a .cont s1) :
    ExS p s (.seq a b) .cont s1 := by
  obtain ⟨K, hK⟩ := ha
  refine ⟨K + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [execStmt, hK m (by omega)]

private theorem gif_bin_i32_add_small (n k : Nat) (h : n + k < 2147483648) :
    evalBin .add (some ⟨32, true⟩) (.int ⟨32, true⟩ n) (.int ⟨32, true⟩ k) =
      .ok (.int ⟨32, true⟩ (n + k)) := by
  rw [bin_i32_add, gif_i32_toInt_small n (by omega),
    gif_i32_toInt_small k (by omega)]
  have hz : ((n : Int) + (k : Int)) = ((n + k : Nat) : Int) := by omega
  rw [hz]
  change arith IntTy.i32 ((n + k : Nat) : Int) = .ok (.int IntTy.i32 (n + k))
  rw [arith_i32_small (by omega) (by omega)]
  have hwrap : IntTy.i32.wrap ((n + k : Nat) : Int) = n + k := by
    show (((n + k : Nat) : Int) % (4294967296 : Int)).toNat = n + k
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    exact Int.toNat_natCast (n + k)
  rw [hwrap]

private theorem gifLoop4_exit_exs (s : State) (k N : Nat)
    (hl9 : s.locals 9 = some (.int ⟨64, false⟩ k))
    (hl11 : s.locals 11 = some (.int ⟨64, false⟩ N))
    (hge : N ≤ k) :
    ExS Gen.prog s Gen.ni_gif_decode_into_loop4 .normal s := by
  have hcond := gifLoop4_guard_evE s k N hl9 hl11
  have hfalse : decide (k < N) = false := decide_eq_false (by omega)
  rw [hfalse] at hcond
  have hbody : ExS Gen.prog s gifLoop4Body .brk s := by
    change ExS Gen.prog s
      (.ite (iteCond gifLoop4Body) (iteThen gifLoop4Body) (iteElse gifLoop4Body))
      .brk s
    refine ExS.ite hcond (truthy_boolVal false) ?_
    change ExS Gen.prog s (iteElse gifLoop4Body) .brk s
    exact ExS.brk
  rw [gifDecodeLoop4_eq]
  exact ExS.loop_brk hbody

private theorem gifLoop4_guard_true_evE (s : State) (k N : Nat)
    (hl9 : s.locals 9 = some (.int ⟨64, false⟩ k))
    (hl11 : s.locals 11 = some (.int ⟨64, false⟩ N))
    (hlt : k < N) :
    EvE Gen.prog s (iteCond gifLoop4Body) (boolVal true) := by
  have hg := gifLoop4_guard_evE s k N hl9 hl11
  simpa [show decide (k < N) = true from decide_eq_true hlt] using hg

private theorem gifLoop4_body_of_T0 (s sFin : State) (r : Outcome) (k N : Nat)
    (hl9 : s.locals 9 = some (.int ⟨64, false⟩ k))
    (hl11 : s.locals 11 = some (.int ⟨64, false⟩ N))
    (hlt : k < N)
    (h : ExS Gen.prog s gifLoop4T0 r sFin) :
    ExS Gen.prog s gifLoop4Body r sFin := by
  have hg := gifLoop4_guard_true_evE s k N hl9 hl11 hlt
  change ExS Gen.prog s
    (.ite (iteCond gifLoop4Body) (iteThen gifLoop4Body) (iteElse gifLoop4Body)) r sFin
  refine ExS.ite hg (truthy_boolVal true) ?_
  change ExS Gen.prog s gifLoop4T0 r sFin
  exact h

private theorem gifLoop4_readFail_exs
    (h : GifInfo) (d data : List UInt8)
    (db dataB outp dpp dsp stp mcs cle endc outSize : Nat)
    (m0 : Mem) (outb pblk sblk stkblk : List UInt8) (st : GifLzwSt) (s : State)
    (houtN : outSize = h.width * h.height)
    (hdataSafe : data.length * 8 + 16 < 18446744073709551616)
    (inv : GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
      outb pblk sblk stkblk st s)
    (hlen : st.out.length < outSize)
    (hread : gifReadCode data st.bitPos st.codeSize = none) :
    ∃ sFin, ExS Gen.prog s Gen.ni_gif_decode_into_loop4
      (.ret (some (.int ⟨32, true⟩ 12))) sFin := by
  let s1 : State := { s with locals := s.locals.upd 30 (.int ⟨16, false⟩ 0) }
  have h0 : ExS Gen.prog s (stmtHd gifLoop4T0) .normal s1 := by
    change ExS Gen.prog s
      (.set 30 (.cast ⟨16, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s1
    exact ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 0))
      (cast_u32_u16_small 0 (by decide)))
  let s2 : State := { s1 with locals := s1.locals.upd 32 (.int ⟨64, false⟩ 0) }
  have h1 : ExS Gen.prog s1 (stmtHd gifLoop4T1) .normal s2 := by
    change ExS Gen.prog s1
      (.set 32 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s2
    exact ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s1) (.int ⟨32, false⟩ 0))
      (u32_u64_cast 0 (by omega)))
  let s3 : State := { s2 with locals := s2.locals.upd 33 (.int ⟨32, true⟩ 0) }
  have h2 : ExS Gen.prog s2 (stmtHd gifLoop4T2) .normal s3 := by
    change ExS Gen.prog s2
      (.set 33 (.const (.int ⟨32, true⟩ 0))) .normal s3
    exact ExS.set (EvE.const (p := Gen.prog) (s := s2) (.int ⟨32, true⟩ 0))
  have h28_3 : s3.locals 28 = some (.int ⟨32, false⟩ st.codeSize) := by
    simpa [s3, s2, s1, Locals.upd] using inv.l28
  have h10_3 : s3.locals 10 = some (.int ⟨64, false⟩ st.bitPos) := by
    simpa [s3, s2, s1, Locals.upd] using inv.l10
  have h2_3 : s3.locals 2 = some (.int ⟨64, false⟩ data.length) := by
    simpa [s3, s2, s1, Locals.upd] using inv.l2
  have hgt : st.bitPos + st.codeSize > data.length * 8 := by
    by_cases hle : st.bitPos + st.codeSize ≤ data.length * 8
    · exfalso
      have hbad : ¬ (st.codeSize = 0 ∨ st.codeSize > 12) := by
        have hp := inv.hcodePos
        have hl := inv.hcodeLe
        omega
      unfold gifReadCode at hread
      simp [hbad, hle] at hread
    · omega
  have hleFalse : ¬ (st.bitPos + st.codeSize ≤ data.length * 8) := by omega
  have hne0 : EvE Gen.prog s3
      (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0)))
      (boolVal true) := by
    have h := EvE.bin (EvE.var (p := Gen.prog) h28_3)
      (EvE.const (p := Gen.prog) (s := s3) (.int ⟨32, false⟩ 0))
      (bin_u32_ne st.codeSize 0)
    have hd : decide (st.codeSize ≠ 0) = true := decide_eq_true (by have := inv.hcodePos; omega)
    simpa [hd] using h
  have hle12 : EvE Gen.prog s3
      (.bin .le (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 12)))
      (boolVal true) := by
    have h := EvE.bin (EvE.var (p := Gen.prog) h28_3)
      (EvE.const (p := Gen.prog) (s := s3) (.int ⟨32, false⟩ 12))
      (bin_u32_le st.codeSize 12)
    have hd : decide (st.codeSize ≤ 12) = true := decide_eq_true inv.hcodeLe
    simpa [hd] using h
  have hland1 : EvE Gen.prog s3
      (.land
        (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0)))
        (.bin .le (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 12))))
      (boolVal true) :=
    EvE.land_true hne0 (truthy_boolVal true) hle12 (truthy_boolVal true)
  have hcast28 : EvE Gen.prog s3 (.cast ⟨64, false⟩ (.var 28))
      (.int ⟨64, false⟩ st.codeSize) :=
    EvE.cast (EvE.var (p := Gen.prog) h28_3)
      (u32_u64_cast st.codeSize (by have := inv.hcodeLe; omega))
  have hadd : EvE Gen.prog s3
      (.bin .add (some ⟨64, false⟩) (.var 10) (.cast ⟨64, false⟩ (.var 28)))
      (.int ⟨64, false⟩ (st.bitPos + st.codeSize)) := by
    have h10 := EvE.var (p := Gen.prog) h10_3
    have hc := EvE.cast (EvE.const (p := Gen.prog) (s := s3) (.int ⟨32, false⟩ 8))
      (u32_u64_cast 8 (by omega))
    exact EvE.bin h10 hcast28 (bin_u64_add st.bitPos st.codeSize (by have hb := inv.hbitLe; have hc := inv.hcodeLe; omega))
  have hc8 : EvE Gen.prog s3
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))) (.int ⟨64, false⟩ 8) :=
    EvE.cast (EvE.const (p := Gen.prog) (s := s3) (.int ⟨32, false⟩ 8))
      (u32_u64_cast 8 (by omega))
  have hmul : EvE Gen.prog s3
      (.bin .mul (some ⟨64, false⟩) (.var 2)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
      (.int ⟨64, false⟩ (data.length * 8)) :=
    EvE.bin (EvE.var (p := Gen.prog) h2_3) hc8
      (bin_u64_mul data.length 8 (by omega))
  have hleEv : EvE Gen.prog s3
      (.bin .le (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.var 10) (.cast ⟨64, false⟩ (.var 28)))
        (.bin .mul (some ⟨64, false⟩) (.var 2)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
      (boolVal false) := by
    have h := EvE.bin hadd hmul (bin_u64_le (st.bitPos + st.codeSize) (data.length * 8))
    have hd : decide (st.bitPos + st.codeSize ≤ data.length * 8) = false :=
      decide_eq_false hleFalse
    simpa [hd] using h
  have hguardF : EvE Gen.prog s3 (iteCond (stmtHd gifLoop4T3)) (boolVal false) := by
    change EvE Gen.prog s3
      (.land
        (.land
          (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 0)))
          (.bin .le (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 12))))
        (.bin .le (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.var 10) (.cast ⟨64, false⟩ (.var 28)))
          (.bin .mul (some ⟨64, false⟩) (.var 2)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))))
      (boolVal false)
    exact EvE.land_true hland1 (truthy_boolVal true) hleEv (truthy_boolVal false)
  have hH3 : ExS Gen.prog s3 (stmtHd gifLoop4T3) .normal s3 := by
    change ExS Gen.prog s3 (stmtHd gifLoop4T3) .normal s3
    change ExS Gen.prog s3
      (.ite (iteCond (stmtHd gifLoop4T3)) (iteThen (stmtHd gifLoop4T3))
        (iteElse (stmtHd gifLoop4T3))) .normal s3
    exact ExS.ite hguardF (truthy_boolVal false) ExS.skip
  have h33_3 : s3.locals 33 = some (.int ⟨32, true⟩ 0) := by
    simpa [s3] using (Locals.upd_same s2.locals 33 (.int ⟨32, true⟩ 0))
  have hH4eq : EvE Gen.prog s3
      (.bin .eq (some ⟨32, true⟩) (.var 33) (.const (.int ⟨32, true⟩ 0)))
      (boolVal true) := by
    have h := EvE.bin (EvE.var (p := Gen.prog) h33_3)
      (EvE.const (p := Gen.prog) (s := s3) (.int ⟨32, true⟩ 0))
      (gif_bin_i32_eq_small 0 0 (by decide) (by decide))
    simpa using h
  have hH4 : ExS Gen.prog s3 (stmtHd gifLoop4T4)
      (.ret (some (.int ⟨32, true⟩ 12))) s3 := by
    have hret : ExS Gen.prog s3 (.ret (some (.const (.int ⟨32, true⟩ 12))))
        (.ret (some (.int ⟨32, true⟩ 12))) s3 :=
      ExS.ret (EvE.const (p := Gen.prog) (s := s3) (.int ⟨32, true⟩ 12))
    exact ExS.ite hH4eq (truthy_boolVal true) hret
  have hT4ret : ExS Gen.prog s3 gifLoop4T4
      (.ret (some (.int ⟨32, true⟩ 12))) s3 := ExS.seq_ret hH4
  have hT3ret : ExS Gen.prog s3 gifLoop4T3
      (.ret (some (.int ⟨32, true⟩ 12))) s3 := ExS.seq hH3 hT4ret
  have hT2ret : ExS Gen.prog s2 gifLoop4T2
      (.ret (some (.int ⟨32, true⟩ 12))) s3 := ExS.seq h2 hT3ret
  have hT1ret : ExS Gen.prog s1 gifLoop4T1
      (.ret (some (.int ⟨32, true⟩ 12))) s3 := ExS.seq h1 hT2ret
  have hT0ret : ExS Gen.prog s gifLoop4T0
      (.ret (some (.int ⟨32, true⟩ 12))) s3 := ExS.seq h0 hT1ret
  have hguardBody : EvE Gen.prog s (iteCond gifLoop4Body) (boolVal true) := by
    have hg := gifLoop4_guard_evE s st.out.length (h.width * h.height) inv.l9 inv.l11
    have hlt : st.out.length < h.width * h.height := by omega
    simpa [show decide (st.out.length < h.width * h.height) = true from
      decide_eq_true hlt] using hg
  have hbody : ExS Gen.prog s gifLoop4Body
      (.ret (some (.int ⟨32, true⟩ 12))) s3 := by
    change ExS Gen.prog s
      (.ite (iteCond gifLoop4Body) (iteThen gifLoop4Body) (iteElse gifLoop4Body))
      (.ret (some (.int ⟨32, true⟩ 12))) s3
    refine ExS.ite hguardBody (truthy_boolVal true) ?_
    exact hT0ret
  refine ⟨s3, ?_⟩
  rw [gifDecodeLoop4_eq]
  exact ExS.loop_ret hbody

private theorem gifLoop4_stop_exs
    (h : GifInfo) (d data : List UInt8)
    (db dataB outp dpp dsp stp mcs cle endc outSize : Nat)
    (m0 : Mem) (outb pblk sblk stkblk : List UInt8) (st : GifLzwSt) (s : State)
    (inv : GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
      outb pblk sblk stkblk st s)
    (hmcs2 : 2 ≤ mcs) (hmcs8 : mcs ≤ 8)
    (hcleEq : cle = 2 ^ mcs) (hendcEq : endc = cle + 1)
    (sRead : State) (code bp : Nat)
    (hfrR : ∀ j, j ≠ 10 → j ≠ 30 → j ≠ 32 → j ≠ 33 → j ≠ 34 → j ≠ 35 →
      j ≠ 36 → j ≠ 37 → sRead.locals j = s.locals j)
    (hl30R : sRead.locals 30 = some (.int ⟨16, false⟩ code))
    (hread : gifReadCode data st.bitPos st.codeSize = some (code, bp))
    (hcodeNeCle : code ≠ cle) :
    (code = endc → ExS Gen.prog sRead gifLoop4T6 .brk sRead) ∧
    (∀ _hne : code ≠ endc,
      (code > st.nextCode ∨ (code = st.nextCode ∧ st.haveOld = false)) →
      ∃ sFin, ExS Gen.prog sRead gifLoop4T6
        (.ret (some (.int ⟨32, true⟩ 14))) sFin) := by
  have hrd := gifReadCode_some data st.bitPos st.codeSize code bp hread
  rcases hrd with ⟨hcs0ne, hcs12, hbitLe, hbpEq, hcodeMod⟩
  have hcle_le256 : cle ≤ 256 := by
    rw [hcleEq]
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmcs8
    simpa using hp
  have hcleLt : cle < 65536 := by omega
  have hendcLt : endc < 65536 := by omega
  have hnextLt : st.nextCode < 65536 := by have := inv.hnextle; omega
  have hcodeLt4096 : code < 4096 := by
    have hmod : code < 2 ^ st.codeSize := by
      rw [hcodeMod]
      exact Nat.mod_lt _ (Nat.two_pow_pos st.codeSize)
    have hle : 2 ^ st.codeSize ≤ 4096 := by
      have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) inv.hcodeLe
      simpa using hp
    omega
  have hcodeLt : code < 65536 := by omega
  have h23R : sRead.locals 23 = some (.int ⟨16, false⟩ cle) :=
    (hfrR 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans inv.l23
  have h24R : sRead.locals 24 = some (.int ⟨16, false⟩ endc) :=
    (hfrR 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans inv.l24
  have h25R : sRead.locals 25 = some (.int ⟨16, false⟩ st.nextCode) :=
    (hfrR 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans inv.l25
  have h29R : sRead.locals 29 =
      some (.int ⟨32, true⟩ (if st.haveOld then 1 else 0)) :=
    (hfrR 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans inv.l29
  -- H6: clear-code test false
  have hH6 : ExS Gen.prog sRead (stmtHd gifLoop4T6) .normal sRead := by
    have h30c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 30))
        (.int ⟨32, true⟩ code) :=
      EvE.cast (EvE.var (p := Gen.prog) hl30R) (gif_cast_u16_i32 code hcodeLt)
    have h23c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 23))
        (.int ⟨32, true⟩ cle) :=
      EvE.cast (EvE.var (p := Gen.prog) h23R) (gif_cast_u16_i32 cle hcleLt)
    have hc := EvE.bin h30c h23c (gif_bin_i32_eq_small code cle (by omega) (by omega))
    have hd : decide (code = cle) = false := decide_eq_false hcodeNeCle
    have hcond : EvE Gen.prog sRead
        (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
          (.cast ⟨32, true⟩ (.var 23))) (boolVal false) := by
      simpa [hd] using hc
    refine ExS.ite hcond (truthy_boolVal false) ?_
    exact ExS.skip
  refine ⟨?_, ?_⟩
  · intro hcodeEqEnd
    have hH7 : ExS Gen.prog sRead (stmtHd gifLoop4T7) .brk sRead := by
      have h30c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 30))
          (.int ⟨32, true⟩ code) :=
        EvE.cast (EvE.var (p := Gen.prog) hl30R) (gif_cast_u16_i32 code hcodeLt)
      have h24c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 24))
          (.int ⟨32, true⟩ endc) :=
        EvE.cast (EvE.var (p := Gen.prog) h24R) (gif_cast_u16_i32 endc hendcLt)
      have hc := EvE.bin h30c h24c (gif_bin_i32_eq_small code endc (by omega) (by omega))
      have hd : decide (code = endc) = true := decide_eq_true hcodeEqEnd
      have hcond : EvE Gen.prog sRead
          (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
            (.cast ⟨32, true⟩ (.var 24))) (boolVal true) := by
        simpa [hd] using hc
      refine ExS.ite hcond (truthy_boolVal true) ?_
      exact ExS.brk
    have hT7 : ExS Gen.prog sRead gifLoop4T7 .brk sRead := ExS.seq_brk hH7
    exact ExS.seq hH6 hT7
  · intro hneEnd hbad
    have hH7 : ExS Gen.prog sRead (stmtHd gifLoop4T7) .normal sRead := by
      have h30c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 30))
          (.int ⟨32, true⟩ code) :=
        EvE.cast (EvE.var (p := Gen.prog) hl30R) (gif_cast_u16_i32 code hcodeLt)
      have h24c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 24))
          (.int ⟨32, true⟩ endc) :=
        EvE.cast (EvE.var (p := Gen.prog) h24R) (gif_cast_u16_i32 endc hendcLt)
      have hc := EvE.bin h30c h24c (gif_bin_i32_eq_small code endc (by omega) (by omega))
      have hd : decide (code = endc) = false := decide_eq_false hneEnd
      have hcond : EvE Gen.prog sRead
          (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
            (.cast ⟨32, true⟩ (.var 24))) (boolVal false) := by
        simpa [hd] using hc
      refine ExS.ite hcond (truthy_boolVal false) ?_
      exact ExS.skip
    have hH8 : ExS Gen.prog sRead (stmtHd gifLoop4T8)
        (.ret (some (.int ⟨32, true⟩ 14))) sRead := by
      have h30c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 30))
          (.int ⟨32, true⟩ code) :=
        EvE.cast (EvE.var (p := Gen.prog) hl30R) (gif_cast_u16_i32 code hcodeLt)
      have h25c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 25))
          (.int ⟨32, true⟩ st.nextCode) :=
        EvE.cast (EvE.var (p := Gen.prog) h25R) (gif_cast_u16_i32 st.nextCode hnextLt)
      have hgt := EvE.bin h30c h25c
        (gif_bin_i32_gt_small code st.nextCode (by omega) (by omega))
      have heq := EvE.bin h30c h25c
        (gif_bin_i32_eq_small code st.nextCode (by omega) (by omega))
      have h29eq : EvE Gen.prog sRead
          (.bin .eq (some ⟨32, true⟩) (.var 29) (.const (.int ⟨32, true⟩ 0)))
          (boolVal (decide (st.haveOld = false))) := by
        by_cases hho : st.haveOld
        · have h29 : sRead.locals 29 = some (.int ⟨32, true⟩ 1) := by
            simpa [hho] using h29R
          have he := EvE.bin (EvE.var (p := Gen.prog) h29)
            (EvE.const (p := Gen.prog) (s := sRead) (.int ⟨32, true⟩ 0))
            (gif_bin_i32_eq_small 1 0 (by decide) (by decide))
          simpa [hho] using he
        · have h29 : sRead.locals 29 = some (.int ⟨32, true⟩ 0) := by
            simpa [hho] using h29R
          have he := EvE.bin (EvE.var (p := Gen.prog) h29)
            (EvE.const (p := Gen.prog) (s := sRead) (.int ⟨32, true⟩ 0))
            (gif_bin_i32_eq_small 0 0 (by decide) (by decide))
          simpa [hho] using he
      have hcondV : EvE Gen.prog sRead
          (.lor
            (.bin .gt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
              (.cast ⟨32, true⟩ (.var 25)))
            (.land
              (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
                (.cast ⟨32, true⟩ (.var 25)))
              (.bin .eq (some ⟨32, true⟩) (.var 29)
                (.const (.int ⟨32, true⟩ 0)))))
          (boolVal (decide (st.nextCode < code) ||
            (decide (code = st.nextCode) && !st.haveOld))) := by
        simpa using EvE.lor_boolVal hgt (EvE.land_boolVal heq h29eq)
      have hbv : (decide (st.nextCode < code) ||
          (decide (code = st.nextCode) && !st.haveOld)) = true := by
        rcases hbad with h1 | h2
        · have hlt : st.nextCode < code := by omega
          simp [hlt]
        · have hce : code = st.nextCode := h2.1
          have hho : st.haveOld = false := h2.2
          simp [hce, hho]
      have hcond : EvE Gen.prog sRead
          (.lor
            (.bin .gt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
              (.cast ⟨32, true⟩ (.var 25)))
            (.land
              (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
                (.cast ⟨32, true⟩ (.var 25)))
              (.bin .eq (some ⟨32, true⟩) (.var 29)
                (.const (.int ⟨32, true⟩ 0))))) (boolVal true) := by
        simpa [hbv] using hcondV
      have hret : ExS Gen.prog sRead
          (.ret (some (.const (.int ⟨32, true⟩ 14))))
          (.ret (some (.int ⟨32, true⟩ 14))) sRead :=
        ExS.ret (EvE.const (p := Gen.prog) (s := sRead) (.int ⟨32, true⟩ 14))
      exact ExS.ite hcond (truthy_boolVal true) hret
    have hT8 : ExS Gen.prog sRead gifLoop4T8
        (.ret (some (.int ⟨32, true⟩ 14))) sRead := ExS.seq_ret hH8
    have hT7 : ExS Gen.prog sRead gifLoop4T7
        (.ret (some (.int ⟨32, true⟩ 14))) sRead := ExS.seq hH7 hT8
    have hT6 : ExS Gen.prog sRead gifLoop4T6
        (.ret (some (.int ⟨32, true⟩ 14))) sRead := ExS.seq hH6 hT7
    exact ⟨sRead, hT6⟩

private theorem gifLoop4_head_exs
    (h : GifInfo) (d data : List UInt8)
    (db dataB outp dpp dsp stp mcs cle endc outSize : Nat)
    (hw : 0 < h.width)
    (houtSize : h.outputSize = 4 * (h.width * h.height))
    (houtN : outSize = h.width * h.height)
    (hinter : h.interlaced = 0 ∨ h.interlaced = 1)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1)
    (htrans : h.transparentIndex < 256)
    (hwidth : h.width < 65536) (hheight : h.height < 65536)
    (hcol64 : h.colorOffset + h.colorEntries * 3 < 18446744073709551616)
    (hcolpal : h.colorOffset + h.colorEntries * 3 ≤ d.length)
    (hdataSafe : data.length * 8 + 16 < 18446744073709551616)
    (hne : GifBasesDistinct db dataB outp dpp dsp stp)
    (hmcs2 : 2 ≤ mcs) (hmcs8 : mcs ≤ 8)
    (hcleEq : cle = 2 ^ mcs) (hendcEq : endc = cle + 1)
    (m0 : Mem)
    (outb pblk sblk stkblk : List UInt8) (st : GifLzwSt) (s : State)
    (inv : GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
      outb pblk sblk stkblk st s)
    (code bp : Nat)
    (hread : gifReadCode data st.bitPos st.codeSize = some (code, bp))
    (rest : Stmt) (r : Outcome) (P : State → Prop)
    (hrest : ∀ (sRead : State),
      sRead.mem = s.mem → sRead.ro = s.ro →
      sRead.locals 10 = some (.int ⟨64, false⟩ bp) →
      sRead.locals 30 = some (.int ⟨16, false⟩ code) →
      sRead.locals 32 = some (.int ⟨64, false⟩ 0) →
      (∀ j, j ≠ 10 → j ≠ 30 → j ≠ 32 → j ≠ 33 → j ≠ 34 → j ≠ 35 →
        j ≠ 36 → j ≠ 37 → sRead.locals j = s.locals j) →
      ∃ sFin, ExS Gen.prog sRead rest r sFin ∧ P sFin) :
    ∃ sFin, ExS Gen.prog s (seqPush gifLoop4HeadPrefix rest) r sFin ∧ P sFin := by
  have hrd := gifReadCode_some data st.bitPos st.codeSize code bp hread
  rcases hrd with ⟨hcs0ne, hcs12, hbitLe, hbpEq, hcodeEq⟩
  have hcs0 : 0 < st.codeSize := inv.hcodePos
  have hbitSum : st.bitPos + st.codeSize ≤ data.length * 8 := by
    have := hbitLe
    have hcodeLe := inv.hcodeLe
    -- hbitLe is about the pre-read bit position
    exact this
  -- set 30 = 0 (u16)
  let s1 : State := { s with locals := s.locals.upd 30 (.int ⟨16, false⟩ 0) }
  have h0 : ExS Gen.prog s (stmtHd gifLoop4T0) .normal s1 := by
    change ExS Gen.prog s
      (.set 30 (.cast ⟨16, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s1
    exact ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s) (.int ⟨32, false⟩ 0))
      (cast_u32_u16_small 0 (by decide)))
  -- set 32 = 0 (u64)
  let s2 : State := { s1 with locals := s1.locals.upd 32 (.int ⟨64, false⟩ 0) }
  have h1 : ExS Gen.prog s1 (stmtHd gifLoop4T1) .normal s2 := by
    change ExS Gen.prog s1
      (.set 32 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s2
    exact ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s1) (.int ⟨32, false⟩ 0))
      (u32_u64_cast 0 (by omega)))
  -- set 33 = 0 (i32)
  let s3 : State := { s2 with locals := s2.locals.upd 33 (.int ⟨32, true⟩ 0) }
  have h2 : ExS Gen.prog s2 (stmtHd gifLoop4T2) .normal s3 := by
    change ExS Gen.prog s2
      (.set 33 (.const (.int ⟨32, true⟩ 0))) .normal s3
    exact ExS.set (EvE.const (p := Gen.prog) (s := s2) (.int ⟨32, true⟩ 0))
  -- facts at s3
  have h28_3 : s3.locals 28 = some (.int ⟨32, false⟩ st.codeSize) := by
    simpa [s3, s2, s1, Locals.upd] using inv.l28
  have h10_3 : s3.locals 10 = some (.int ⟨64, false⟩ st.bitPos) := by
    simpa [s3, s2, s1, Locals.upd] using inv.l10
  have h2_3 : s3.locals 2 = some (.int ⟨64, false⟩ data.length) := by
    simpa [s3, s2, s1, Locals.upd] using inv.l2
  have hguard := gifLoop4_readGuard_evE s3 data st.codeSize st.bitPos
    h28_3 h10_3 h2_3 hcs0 inv.hcodeLe hbitSum hdataSafe
  -- read-guard true branch
  -- set 34 = bitPos / 8
  let s4 : State :=
    { s3 with locals := s3.locals.upd 34 (.int ⟨64, false⟩ (st.bitPos / 8)) }
  have hset34 : ExS Gen.prog s3
      (.set 34 (.bin .div (some ⟨64, false⟩) (.var 10)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) .normal s4 := by
    have hdiv : EvE Gen.prog s3
        (.bin .div (some ⟨64, false⟩) (.var 10)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
        (.int ⟨64, false⟩ (st.bitPos / 8)) := by
      apply EvE.bin (EvE.var h10_3)
      · exact EvE.cast (EvE.const (p := Gen.prog) (s := s3) (.int ⟨32, false⟩ 8))
          (u32_u64_cast 8 (by omega))
      · exact bin_u64_div st.bitPos 8 (by decide)
    exact ExS.set hdiv
  have h10_4 : s4.locals 10 = some (.int ⟨64, false⟩ st.bitPos) := by
    simpa [s4, s3, s2, s1, Locals.upd] using inv.l10
  have h28_4 : s4.locals 28 = some (.int ⟨32, false⟩ st.codeSize) := by
    simpa [s4, s3, s2, s1, Locals.upd] using inv.l28
  -- set 35 = bitPos % 8 (cast to u32)
  let s5 : State :=
    { s4 with locals := s4.locals.upd 35 (.int ⟨32, false⟩ (st.bitPos % 8)) }
  have hset35 : ExS Gen.prog s4
      (.set 35 (.cast ⟨32, false⟩
        (.bin .mod (some ⟨64, false⟩) (.var 10)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))) .normal s5 := by
    have hmod : EvE Gen.prog s4
        (.bin .mod (some ⟨64, false⟩) (.var 10)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
        (.int ⟨64, false⟩ (st.bitPos % 8)) := by
      apply EvE.bin (EvE.var h10_4)
      · exact EvE.cast (EvE.const (p := Gen.prog) (s := s4) (.int ⟨32, false⟩ 8))
          (u32_u64_cast 8 (by omega))
      · exact gif_bin_u64_mod st.bitPos 8 (by decide)
    have hcast : EvE Gen.prog s4
        (.cast ⟨32, false⟩
          (.bin .mod (some ⟨64, false⟩) (.var 10)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
        (.int ⟨32, false⟩ (st.bitPos % 8)) :=
      EvE.cast hmod (u64_u32_trunc_cast (st.bitPos % 8) (by omega))
    exact ExS.set hcast
  have h10_5 : s5.locals 10 = some (.int ⟨64, false⟩ st.bitPos) := by
    simpa [s5, s4, s3, s2, s1, Locals.upd] using inv.l10
  -- set 36 = 0 (u32)
  let s6 : State := { s5 with locals := s5.locals.upd 36 (.int ⟨32, false⟩ 0) }
  have hset36 : ExS Gen.prog s5
      (.set 36 (.const (.int ⟨32, false⟩ 0))) .normal s6 := by
    exact ExS.set (EvE.const (p := Gen.prog) (s := s5) (.int ⟨32, false⟩ 0))
  -- set 37 = 0, then loop0
  let s7 : State := { s6 with locals := s6.locals.upd 37 (.int ⟨32, false⟩ 0) }
  have hloc1_7 : s7.locals 1 = some (.ptr dataB 0) := by
    simpa [s7, s6, s5, s4, s3, s2, s1, Locals.upd] using inv.l1
  have hloc2_7 : s7.locals 2 = some (.int ⟨64, false⟩ data.length) := by
    simpa [s7, s6, s5, s4, s3, s2, s1, Locals.upd] using inv.l2
  have hloc34_7 : s7.locals 34 = some (.int ⟨64, false⟩ (st.bitPos / 8)) := by
    simpa [s7, s6, s5, s4, s3, s2, s1, Locals.upd] using
      (Locals.upd_same s3.locals 34 (.int ⟨64, false⟩ (st.bitPos / 8)))
  have hloc36_7 : s7.locals 36 = some (.int ⟨32, false⟩ 0) := by
    simpa [s7, s6, s5, s4, s3, s2, s1, Locals.upd] using
      (Locals.upd_same s5.locals 36 (.int ⟨32, false⟩ 0))
  have hloc37_7 : s7.locals 37 = some (.int ⟨32, false⟩ 0) := by
    simpa [s7] using (Locals.upd_same s6.locals 37 (.int ⟨32, false⟩ 0))
  have hset37 : ExS Gen.prog s6
      (.set 37 (.const (.int ⟨32, false⟩ 0))) .normal s7 := by
    exact ExS.set (EvE.const (p := Gen.prog) (s := s6) (.int ⟨32, false⟩ 0))
  have hloop0 := ni_gif_decode_into_loop0_exs dataB data.length (st.bitPos / 8) 0 0
    data s7 (by omega) inv.mData rfl (by omega) (by omega)
    hloc1_7 hloc2_7 hloc34_7 hloc36_7 hloc37_7 rfl
  obtain ⟨sL0, hloopEx, h36L0, hmemL0, hroL0, hfrL0⟩ := hloop0
  -- set 30 = code from bits/shift/code_size
  let bits0 : Nat := gifBitsPrefix data (st.bitPos / 8) 3
  have hbits0 : bits0 = byteAt data (st.bitPos / 8) +
      byteAt data (st.bitPos / 8 + 1) * 256 +
      byteAt data (st.bitPos / 8 + 2) * 65536 := gifBitsPrefix_three data (st.bitPos / 8)
  have hbits0Lt : bits0 < 4294967296 := by
    rw [hbits0]
    have hb0 := byteAt_lt data (st.bitPos / 8)
    have hb1 := byteAt_lt data (st.bitPos / 8 + 1)
    have hb2 := byteAt_lt data (st.bitPos / 8 + 2)
    omega
  have h35_L0 : sL0.locals 35 = some (.int ⟨32, false⟩ (st.bitPos % 8)) := by
    have hfr := hfrL0 35 (by decide) (by decide)
    simpa [s7, s6, s5, s4, s3, s2, s1, Locals.upd] using hfr
  have h28_L0 : sL0.locals 28 = some (.int ⟨32, false⟩ st.codeSize) := by
    have hfr := hfrL0 28 (by decide) (by decide)
    have h7 : s7.locals 28 = some (.int ⟨32, false⟩ st.codeSize) := by
      simpa [s7, s6, s5, s4, s3, s2, s1, Locals.upd] using inv.l28
    exact hfr.trans h7
  have hshiftLt : st.bitPos % 8 < 8 := Nat.mod_lt _ (by decide)
  have h2cs_le : 2 ^ st.codeSize ≤ 4096 := by
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) inv.hcodeLe
    simpa using hp
  let shifted : Nat := bits0 / 2 ^ (st.bitPos % 8)
  let mask : Nat := 2 ^ st.codeSize - 1
  have hshrEv : EvE Gen.prog sL0
      (.bin .shr (some ⟨32, false⟩) (.var 36) (.var 35))
      (.int ⟨32, false⟩ shifted) := by
    have h36 : EvE Gen.prog sL0 (.var 36) (.int ⟨32, false⟩ bits0) := EvE.var h36L0
    have h35 : EvE Gen.prog sL0 (.var 35) (.int ⟨32, false⟩ (st.bitPos % 8)) := EvE.var h35_L0
    exact EvE.bin h36 h35 (gif_bin_u32_shr bits0 (st.bitPos % 8) (by omega) hbits0Lt)
  have hmaskPowEv : EvE Gen.prog sL0
      (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 28))
      (.int ⟨32, false⟩ (2 ^ st.codeSize)) := by
    have h28 : EvE Gen.prog sL0 (.var 28) (.int ⟨32, false⟩ st.codeSize) := EvE.var h28_L0
    have hshl := EvE.bin (EvE.const (p := Gen.prog) (s := sL0) (.int ⟨32, false⟩ 1)) h28
      (gif_bin_u32_shl 1 st.codeSize (by omega))
    have hlt : 2 ^ st.codeSize < 4294967296 := by omega
    simpa [Nat.one_mul, Nat.mod_eq_of_lt hlt] using hshl
  have hmaskSubEv : EvE Gen.prog sL0
      (.bin .sub (some ⟨32, false⟩)
        (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 28))
        (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ mask) := by
    exact EvE.bin hmaskPowEv (EvE.const (p := Gen.prog) (s := sL0) (.int ⟨32, false⟩ 1))
      (gif_bin_u32_sub_small (2 ^ st.codeSize) 1 (by have := Nat.two_pow_pos st.codeSize; omega)
        (by omega))
  have hmaskEv : EvE Gen.prog sL0
      (.bin .band (some ⟨32, false⟩)
        (.bin .shr (some ⟨32, false⟩) (.var 36) (.var 35))
        (.bin .sub (some ⟨32, false⟩)
          (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 28))
          (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨32, false⟩ (shifted &&& mask)) := by
    exact EvE.bin hshrEv hmaskSubEv (gif_bin_u32_band shifted mask)
  have hcodeMask : shifted &&& mask = code := by
    have hand := Nat.and_two_pow_sub_one_eq_mod
      ((byteAt data (st.bitPos / 8) + byteAt data (st.bitPos / 8 + 1) * 256 +
        byteAt data (st.bitPos / 8 + 2) * 65536) / 2 ^ (st.bitPos % 8))
      st.codeSize
    rw [hcodeEq, ← hand]
    simp [shifted, mask, hbits0]
  have hcodeLt : code < 65536 := by
    have hmod := Nat.mod_lt shifted (Nat.two_pow_pos st.codeSize)
    have hcodeMod : code = shifted % 2 ^ st.codeSize := by
      rw [← hcodeMask]
      exact Nat.and_two_pow_sub_one_eq_mod shifted st.codeSize
    have hle : code < 2 ^ st.codeSize := by rw [hcodeMod]; exact hmod
    omega
  let s8 : State :=
    { sL0 with locals := sL0.locals.upd 30 (.int ⟨16, false⟩ code) }
  have hset30 : ExS Gen.prog sL0
      (.set 30 (.cast ⟨16, false⟩
        (.bin .band (some ⟨32, false⟩)
          (.bin .shr (some ⟨32, false⟩) (.var 36) (.var 35))
          (.bin .sub (some ⟨32, false⟩)
            (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 28))
            (.const (.int ⟨32, false⟩ 1)))))) .normal s8 := by
    have hbandCode : EvE Gen.prog sL0
        (.bin .band (some ⟨32, false⟩)
          (.bin .shr (some ⟨32, false⟩) (.var 36) (.var 35))
          (.bin .sub (some ⟨32, false⟩)
            (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 28))
            (.const (.int ⟨32, false⟩ 1))))
        (.int ⟨32, false⟩ code) := by
      have h := hmaskEv
      rw [hcodeMask] at h
      exact h
    have hcastCode := EvE.cast hbandCode (cast_u32_u16_small code hcodeLt)
    exact ExS.set hcastCode
  -- set 33 = 1
  let s9 : State := { s8 with locals := s8.locals.upd 33 (.int ⟨32, true⟩ 1) }
  have hset33 : ExS Gen.prog s8
      (.set 33 (.const (.int ⟨32, true⟩ 1))) .normal s9 := by
    exact ExS.set (EvE.const (p := Gen.prog) (s := s8) (.int ⟨32, true⟩ 1))
  -- assemble the read-guard true branch
  have hreadThen : ExS Gen.prog s3 (iteThen (stmtHd gifLoop4T3)) .normal s9 := by
    change ExS Gen.prog s3
      (.seq
        (.set 34 (.bin .div (some ⟨64, false⟩) (.var 10)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
        (.seq
          (.set 35 (.cast ⟨32, false⟩
            (.bin .mod (some ⟨64, false⟩) (.var 10)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))))
          (.seq
            (.set 36 (.const (.int ⟨32, false⟩ 0)))
            (.seq
              (.seq
                (.set 37 (.const (.int ⟨32, false⟩ 0)))
                Gen.ni_gif_decode_into_loop0)
              (.seq
                (.set 30 (.cast ⟨16, false⟩
                  (.bin .band (some ⟨32, false⟩)
                    (.bin .shr (some ⟨32, false⟩) (.var 36) (.var 35))
                    (.bin .sub (some ⟨32, false⟩)
                      (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 28))
                      (.const (.int ⟨32, false⟩ 1))))))
                (.set 33 (.const (.int ⟨32, true⟩ 1)))))))) .normal s9
    refine ExS.seq hset34 ?_
    refine ExS.seq hset35 ?_
    refine ExS.seq hset36 ?_
    refine ExS.seq (ExS.seq hset37 hloopEx) ?_
    refine ExS.seq hset30 ?_
    exact hset33
  have hreadIte : ExS Gen.prog s3 (stmtHd gifLoop4T3) .normal s9 := by
    change ExS Gen.prog s3 (stmtHd gifLoop4T3) .normal s9
    change ExS Gen.prog s3
      (.ite (iteCond (stmtHd gifLoop4T3)) (iteThen (stmtHd gifLoop4T3))
        (iteElse (stmtHd gifLoop4T3))) .normal s9
    exact ExS.ite hguard (truthy_boolVal true) hreadThen
  -- ok check: local 33 = 1, so ok == 0 is false
  have h33_9 : s9.locals 33 = some (.int ⟨32, true⟩ 1) := by
    simpa [s9] using (Locals.upd_same s8.locals 33 (.int ⟨32, true⟩ 1))
  have hokCond : EvE Gen.prog s9
      (.bin .eq (some ⟨32, true⟩) (.var 33) (.const (.int ⟨32, true⟩ 0)))
      (boolVal false) := by
    have h := EvE.bin (EvE.var h33_9)
      (EvE.const (p := Gen.prog) (s := s9) (.int ⟨32, true⟩ 0))
      (gif_bin_i32_eq_small 1 0 (by decide) (by decide))
    have hd : decide (1 = 0) = false := by decide
    simpa [hd] using h
  have hokIte : ExS Gen.prog s9 (stmtHd gifLoop4T4) .normal s9 := by
    change ExS Gen.prog s9
      (.ite (.bin .eq (some ⟨32, true⟩) (.var 33) (.const (.int ⟨32, true⟩ 0)))
        (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip) .normal s9
    refine ExS.ite hokCond (truthy_boolVal false) ?_
    change ExS Gen.prog s9 .skip .normal s9
    exact ExS.skip
  -- set 10 = bitPos + codeSize
  have hbitSafe : st.bitPos + st.codeSize < 18446744073709551616 := by omega
  let s10 : State :=
    { s9 with locals := s9.locals.upd 10 (.int ⟨64, false⟩ bp) }
  have hset10 : ExS Gen.prog s9 (stmtHd gifLoop4T5) .normal s10 := by
    change ExS Gen.prog s9
      (.set 10 (.cast ⟨64, false⟩
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10))
          (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28)))))) .normal s10
    have h10_L0 : sL0.locals 10 = some (.int ⟨64, false⟩ st.bitPos) := by
      have hfr := hfrL0 10 (by decide) (by decide)
      have h7 : s7.locals 10 = some (.int ⟨64, false⟩ st.bitPos) := by
        simpa [s7, s6, s5, s4, s3, s2, s1, Locals.upd] using inv.l10
      exact hfr.trans h7
    have h10_9 : s9.locals 10 = some (.int ⟨64, false⟩ st.bitPos) := by
      simpa [s9, s8, Locals.upd] using h10_L0
    have h28_9 : s9.locals 28 = some (.int ⟨32, false⟩ st.codeSize) := by
      simpa [s9, s8, Locals.upd] using h28_L0
    have hc10 : EvE Gen.prog s9 (.cast ⟨64, false⟩ (.var 10))
        (.int ⟨64, false⟩ st.bitPos) :=
      EvE.cast (EvE.var h10_9)
        (gif_cast_u64_u64 st.bitPos (by omega))
    have hc28i : EvE Gen.prog s9 (.cast ⟨64, false⟩ (.var 28))
        (.int ⟨64, false⟩ st.codeSize) :=
      EvE.cast (EvE.var h28_9)
        (u32_u64_cast st.codeSize (by omega))
    have hc28 : EvE Gen.prog s9 (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28)))
        (.int ⟨64, false⟩ st.codeSize) :=
      EvE.cast hc28i (gif_cast_u64_u64 st.codeSize (by omega))
    have hadd : EvE Gen.prog s9
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10))
          (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28))))
        (.int ⟨64, false⟩ (st.bitPos + st.codeSize)) :=
      EvE.bin hc10 hc28 (bin_u64_add st.bitPos st.codeSize hbitSafe)
    have hcast := EvE.cast hadd
      (gif_cast_u64_u64 (st.bitPos + st.codeSize) hbitSafe)
    have hbpVal : st.bitPos + st.codeSize = bp := hbpEq.symm
    have hcast' : EvE Gen.prog s9
        (.cast ⟨64, false⟩
          (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10))
            (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.var 28)))))
        (.int ⟨64, false⟩ bp) := by
      rw [← hbpVal]
      exact hcast
    exact ExS.set hcast'
  -- state facts for the continuation
  -- hmem chain: sL0.mem = s7.mem = s6.mem ... = s.mem
  have hmem7 : s7.mem = s.mem := by
    show s6.mem = s.mem
    show s5.mem = s.mem
    show s4.mem = s.mem
    show s3.mem = s.mem
    show s2.mem = s.mem
    show s1.mem = s.mem
    rfl
  have hmemL : sL0.mem = s.mem := by
    rw [hmemL0]
  have hmem10' : s10.mem = s.mem := by
    simp [s10, s9, s8, hmemL]
  have hro7 : s7.ro = s.ro := rfl
  have hroL : sL0.ro = s.ro := by
    rw [hroL0]
  have hro10 : s10.ro = s.ro := by
    simp [s10, s9, s8, hroL]
  have h10_10 : s10.locals 10 = some (.int ⟨64, false⟩ bp) := by
    simpa [s10] using (Locals.upd_same s9.locals 10 (.int ⟨64, false⟩ bp))
  have h30_10 : s10.locals 30 = some (.int ⟨16, false⟩ code) := by
    have h := Locals.upd_same s8.locals 30 (.int ⟨16, false⟩ code)
    simpa [s10, s9, s8, Locals.upd] using h
  have h32_L0 : sL0.locals 32 = some (.int ⟨64, false⟩ 0) := by
    have h2 : s2.locals 32 = some (.int ⟨64, false⟩ 0) := by
      simpa [s2] using (Locals.upd_same s1.locals 32 (.int ⟨64, false⟩ 0))
    have h7 : s7.locals 32 = some (.int ⟨64, false⟩ 0) := by
      simpa [s7, s6, s5, s4, s3, Locals.upd] using h2
    exact (hfrL0 32 (by decide) (by decide)).trans h7
  have h32_10 : s10.locals 32 = some (.int ⟨64, false⟩ 0) := by
    simpa [s10, s9, s8, Locals.upd] using h32_L0
  have hframe10 : ∀ j, j ≠ 10 → j ≠ 30 → j ≠ 32 → j ≠ 33 → j ≠ 34 → j ≠ 35 →
      j ≠ 36 → j ≠ 37 → s10.locals j = s.locals j := by
    intro j hj10 hj30 hj32 hj33 hj34 hj35 hj36 hj37
    have h9 : s9.locals j = s8.locals j := by
      simpa [s9, Locals.upd, hj33] using
        (Locals.upd_ne s8.locals (.int ⟨32, true⟩ 1) (i := 33) (j := j) hj33)
    have h8 : s8.locals j = sL0.locals j := by
      simpa [s8, Locals.upd, hj30] using
        (Locals.upd_ne sL0.locals (.int ⟨16, false⟩ code) (i := 30) (j := j) hj30)
    have hL0 : sL0.locals j = s7.locals j := hfrL0 j hj36 hj37
    have h7 : s7.locals j = s6.locals j := by
      simpa [s7, Locals.upd, hj37] using
        (Locals.upd_ne s6.locals (.int ⟨32, false⟩ 0) (i := 37) (j := j) hj37)
    have h6 : s6.locals j = s5.locals j := by
      simpa [s6, Locals.upd, hj36] using
        (Locals.upd_ne s5.locals (.int ⟨32, false⟩ 0) (i := 36) (j := j) hj36)
    have h5 : s5.locals j = s4.locals j := by
      simpa [s5, Locals.upd, hj35] using
        (Locals.upd_ne s4.locals (.int ⟨32, false⟩ (st.bitPos % 8)) (i := 35) (j := j) hj35)
    have h4 : s4.locals j = s3.locals j := by
      simpa [s4, Locals.upd, hj34] using
        (Locals.upd_ne s3.locals (.int ⟨64, false⟩ (st.bitPos / 8)) (i := 34) (j := j) hj34)
    have h3 : s3.locals j = s2.locals j := by
      simpa [s3, Locals.upd, hj33] using
        (Locals.upd_ne s2.locals (.int ⟨32, true⟩ 0) (i := 33) (j := j) hj33)
    have h2 : s2.locals j = s1.locals j := by
      simpa [s2, Locals.upd, hj32] using
        (Locals.upd_ne s1.locals (.int ⟨64, false⟩ 0) (i := 32) (j := j) hj32)
    have h1 : s1.locals j = s.locals j := by
      simpa [s1, Locals.upd, hj30] using
        (Locals.upd_ne s.locals (.int ⟨16, false⟩ 0) (i := 30) (j := j) hj30)
    have h10' : s10.locals j = s9.locals j := by
      simpa [s10, Locals.upd, hj10] using
        (Locals.upd_ne s9.locals (.int ⟨64, false⟩ bp) (i := 10) (j := j) hj10)
    exact h10'.trans (h9.trans (h8.trans (hL0.trans (h7.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans h1)))))))))
  obtain ⟨sFin, hcont, hP⟩ := hrest s10 hmem10' hro10 h10_10 h30_10 h32_10 hframe10
  refine ⟨sFin, ?_, hP⟩
  change ExS Gen.prog s
    (.seq (stmtHd gifLoop4T0)
      (.seq (stmtHd gifLoop4T1)
        (.seq (stmtHd gifLoop4T2)
          (.seq (stmtHd gifLoop4T3)
            (.seq (stmtHd gifLoop4T4) (.seq (stmtHd gifLoop4T5) rest)))))) r sFin
  refine ExS.seq h0 ?_
  refine ExS.seq h1 ?_
  refine ExS.seq h2 ?_
  refine ExS.seq hreadIte ?_
  refine ExS.seq hokIte ?_
  refine ExS.seq hset10 ?_
  exact hcont

/-- Special-case `code == next_code` handling (the `nextEq` branch of loop 4). -/
private theorem gifLoop4_nextEq_exs
    (st : GifLzwSt) (code : Nat) (stp : Nat) (stkblk : List UInt8) (s : State)
    (hstp : s.mem stp = some stkblk)
    (hstack : GifStackMem stkblk [])
    (hl8 : s.locals 8 = some (.ptr stp 0))
    (hl26 : s.locals 26 = some (.int ⟨16, false⟩ st.oldCode))
    (hl25 : s.locals 25 = some (.int ⟨16, false⟩ st.nextCode))
    (hl27 : s.locals 27 = some (.int ⟨8, false⟩ st.firstChar.toNat))
    (hl30 : s.locals 30 = some (.int ⟨16, false⟩ code))
    (hl32 : s.locals 32 = some (.int ⟨64, false⟩ 0))
    (hro : s.ro = false)
    (hcode : code < 65536) (hnext : st.nextCode < 65536)
    (hold64 : st.oldCode < 65536) :
    ∃ sOut, ExS Gen.prog s (stmtHd gifLoop4T10) .normal sOut ∧
      ∃ stk0 stkblk0,
        stk0 = (if code = st.nextCode then [st.firstChar] else []) ∧
        sOut.mem stp = some stkblk0 ∧ GifStackMem stkblk0 stk0 ∧
        sOut.locals 30 = some (.int ⟨16, false⟩
          (if code = st.nextCode then st.oldCode else code)) ∧
        sOut.locals 32 = some (.int ⟨64, false⟩ stk0.length) ∧
        sOut.ro = s.ro ∧
        (∀ b, b ≠ stp → sOut.mem b = s.mem b) ∧
        (∀ j, j ≠ 30 → j ≠ 32 → sOut.locals j = s.locals j) := by
  have hcond : EvE Gen.prog s
      (.bin .eq (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 30))
        (.cast ⟨32, true⟩ (.var 25)))
      (boolVal (decide (code = st.nextCode))) := by
    have h30c : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 30))
        (.int ⟨32, true⟩ code) :=
      EvE.cast (EvE.var (p := Gen.prog) hl30) (gif_cast_u16_i32 code hcode)
    have h25c : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 25))
        (.int ⟨32, true⟩ st.nextCode) :=
      EvE.cast (EvE.var (p := Gen.prog) hl25) (gif_cast_u16_i32 st.nextCode hnext)
    exact EvE.bin h30c h25c
      (gif_bin_i32_eq_small code st.nextCode (by omega) (by omega))
  by_cases heq : code = st.nextCode
  · -- true branch: push first_char, bump stack_size, code := old_code
    have hcondT : EvE Gen.prog s
        (.bin .eq (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.var 30))
          (.cast ⟨32, true⟩ (.var 25))) (boolVal true) := by
      simpa [show decide (code = st.nextCode) = true from decide_eq_true heq] using hcond
    let v : Nat := st.firstChar.toNat
    have hvLt : v < 256 := UInt8.toNat_lt st.firstChar
    have hstkLen : stkblk.length = 4096 := by
      simpa [gifStackSize] using hstack.1
    have haddr : EvE Gen.prog s (.index (.var 8) (.var 32) 1)
        (.ptr stp (0 + 0 * 1)) := by
      refine EvE.index (EvE.var (p := Gen.prog) hl8) (EvE.var (p := Gen.prog) hl32) ?_
      change ptrAddN s.mem (.ptr stp 0) (0 * 1) = .ok (.ptr stp (0 + 0 * 1))
      exact ptrAddN_ok hstp (by omega)
    have hval : EvE Gen.prog s (.var 27) (.int ⟨8, false⟩ v) := EvE.var hl27
    let stkNew : List UInt8 :=
      stkblk.take 0 ++ encodeLE 1 v ++ stkblk.drop 1
    have hstoreMem :
        store s.mem (.int ⟨8, false⟩) (.ptr stp (0 + 0 * 1)) (.int ⟨8, false⟩ v) =
          .ok (s.mem.upd stp stkNew) := by
      have h := gif_store_u8 s.mem stp stkblk hstp (0 + 0 * 1) v (by omega) hvLt
      simpa [stkNew, Nat.zero_add, Nat.mul_one] using h
    let s1 : State := { s with mem := s.mem.upd stp stkNew }
    have hstore : ExS Gen.prog s
        (.store (.int ⟨8, false⟩) (.index (.var 8) (.var 32) 1) (.var 27))
        .normal s1 :=
      ExS.store haddr hval hro hstoreMem
    -- set 32 = 0 + 1
    have h32_1 : s1.locals 32 = some (.int ⟨64, false⟩ 0) := hl32
    have hc1 : EvE Gen.prog s1
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))) (.int ⟨64, false⟩ 1) :=
      EvE.cast (EvE.const (p := Gen.prog) (s := s1) (.int ⟨32, false⟩ 1))
        (u32_u64_cast 1 (by omega))
    have hadd32 := EvE.bin (EvE.var (p := Gen.prog) h32_1) hc1
      (bin_u64_add 0 1 (by omega))
    let s2 : State :=
      { s1 with locals := s1.locals.upd 32 (.int ⟨64, false⟩ (0 + 1)) }
    have hset32 : ExS Gen.prog s1
        (.set 32 (.bin .add (some ⟨64, false⟩) (.var 32)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))) .normal s2 :=
      ExS.set hadd32
    -- set 30 = old_code
    have h30_2 : s2.locals 30 = some (.int ⟨16, false⟩ code) := by
      simpa [s2, s1, Locals.upd] using hl30
    let s3 : State := { s2 with locals := s2.locals.upd 30 (.int ⟨16, false⟩ st.oldCode) }
    have hset30 : ExS Gen.prog s2
        (.set 30 (.var 26)) .normal s3 := by
      have h26 : s2.locals 26 = some (.int ⟨16, false⟩ st.oldCode) := by
        simpa [s2, s1, Locals.upd] using hl26
      exact ExS.set (EvE.var (p := Gen.prog) h26)
    have hNext0 : ExS Gen.prog s gifLoop4Next0 .normal s3 := by
      refine ExS.seq hstore ?_
      refine ExS.seq hset32 ?_
      exact hset30
    have hIte : ExS Gen.prog s (stmtHd gifLoop4T10) .normal s3 := by
      refine ExS.ite hcondT (truthy_boolVal true) ?_
      exact hNext0
    have hstackPush := gifStackMem_push stkblk [] v 0 hstack rfl (by omega) hvLt
    have hround : v.toUInt8 = st.firstChar := gif_uint8_roundtrip st.firstChar
    have hstackNew : GifStackMem stkNew [st.firstChar] := by
      simp [stkNew, gifStackMem_push]
      -- use helper directly
      have h := hstackPush
      simpa [stkNew, hround] using h
    have hstk0 : [st.firstChar] = (if code = st.nextCode then [st.firstChar] else []) := by
      simp [heq]
    refine ⟨s3, hIte, [st.firstChar], stkNew, hstk0, ?_, hstackNew, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s3, s2, s1, Mem.upd]
    · simp [s3, s2, s1, Locals.upd, heq]
    · simp [s3, s2, s1, Locals.upd, heq, Locals.upd]
    · simp [s3, s2, s1]
    · intro b hb
      simp [s3, s2, s1, Mem.upd, hb]
    · intro j hj30 hj32
      simp [s3, s2, s1, Locals.upd, hj30, hj32]
  · -- false branch: skip
    have hcondF : EvE Gen.prog s
        (.bin .eq (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.var 30))
          (.cast ⟨32, true⟩ (.var 25))) (boolVal false) := by
      simpa [show decide (code = st.nextCode) = false from decide_eq_false heq] using hcond
    have hIte : ExS Gen.prog s (stmtHd gifLoop4T10) .normal s := by
      refine ExS.ite hcondF (truthy_boolVal false) ?_
      exact ExS.skip
    refine ⟨s, hIte, [], stkblk, by simp [heq], hstp, hstack, by simp [heq, hl30],
      by simpa using hl32, rfl, (fun b _ => rfl), (fun j _ _ => rfl)⟩

/-- Normal (non-clear, non-end) successful emission iteration of loop 4,
    up through the loop-3 pixel emitter. -/
private theorem gifLoop4_emit_exs
    (h : GifInfo) (d data : List UInt8)
    (db dataB outp dpp dsp stp mcs cle endc outSize : Nat)
    (hw : 0 < h.width)
    (houtSize : h.outputSize = 4 * (h.width * h.height))
    (houtN : outSize = h.width * h.height)
    (hinter : h.interlaced = 0 ∨ h.interlaced = 1)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1)
    (htrans : h.transparentIndex < 256)
    (hwidth : h.width < 65536) (hheight : h.height < 65536)
    (hcol64 : h.colorOffset + h.colorEntries * 3 < 18446744073709551616)
    (hcolpal : h.colorOffset + h.colorEntries * 3 ≤ d.length)
    (hdataSafe : data.length * 8 + 16 < 18446744073709551616)
    (hne : GifBasesDistinct db dataB outp dpp dsp stp)
    (hmcs2 : 2 ≤ mcs) (hmcs8 : mcs ≤ 8)
    (hcleEq : cle = 2 ^ mcs) (hendcEq : endc = cle + 1)
    (m0 : Mem)
    (outb pblk sblk stkblk : List UInt8) (st : GifLzwSt) (s : State)
    (inv : GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
      outb pblk sblk stkblk st s)
    (sRead : State)
    (code bp : Nat)
    (hmemR : sRead.mem = s.mem) (hroR : sRead.ro = s.ro)
    (hl10R : sRead.locals 10 = some (.int ⟨64, false⟩ bp))
    (hl30R : sRead.locals 30 = some (.int ⟨16, false⟩ code))
    (hl32R : sRead.locals 32 = some (.int ⟨64, false⟩ 0))
    (hfrR : ∀ j, j ≠ 10 → j ≠ 30 → j ≠ 32 → j ≠ 33 → j ≠ 34 → j ≠ 35 →
      j ≠ 36 → j ≠ 37 → sRead.locals j = s.locals j)
    (hread : gifReadCode data st.bitPos st.codeSize = some (code, bp))
    (hcodeNeCle : code ≠ cle) (hcodeNeEndc : code ≠ endc)
    (hvalid : ¬ (code > st.nextCode ∨ (code = st.nextCode ∧ st.haveOld = false)))
    (stk : List UInt8) (base : Nat)
    (hwalk : gifWalk st.dictPrefix st.dictSuffix st.nextCode cle
      (data.length * 8 + outSize + 1)
      (if code = st.nextCode then st.oldCode else code)
      (if code = st.nextCode then [st.firstChar] else []) = .ok (stk, base))
    (hstkLt : stk.length < 4096) :
    ((st.out.length + (gifNextFull stk base).length ≤ outSize) →
      (∀ b ∈ gifNextFull stk base, b.toNat < h.colorEntries) →
      ∃ sFin, ExS Gen.prog sRead gifLoop4T6 .normal sFin ∧
        ∃ outb' pblk' sblk' stkblk',
          GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
            outb' pblk' sblk' stkblk' (gifNextSt st code bp stk base) sFin) ∧
    ((∃ b ∈ (gifNextFull stk base).take (h.width * h.height - st.out.length),
        h.colorEntries ≤ b.toNat) →
      ∃ sFin, ExS Gen.prog sRead gifLoop4T6
        (.ret (some (.int ⟨32, true⟩ 14))) sFin) ∧
    ((h.width * h.height - st.out.length < (gifNextFull stk base).length ∧
        (∀ b ∈ (gifNextFull stk base).take (h.width * h.height - st.out.length),
          b.toNat < h.colorEntries)) →
      ∃ sFin, ExS Gen.prog sRead gifLoop4T6
        (.ret (some (.int ⟨32, true⟩ 17))) sFin) := by
  have hrd := gifReadCode_some data st.bitPos st.codeSize code bp hread
  rcases hrd with ⟨hcs0ne, hcs12, hbitLe, hbpEq, hcodeMod⟩
  have hcle_le256 : cle ≤ 256 := by
    rw [hcleEq]
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmcs8
    simpa using hp
  have hcleLt : cle < 65536 := by omega
  have hendcLt : endc < 65536 := by omega
  have hnextLt : st.nextCode < 65536 := by have := inv.hnextle; omega
  have hcodeLt4096 : code < 4096 := by
    have hmod : code < 2 ^ st.codeSize := by
      rw [hcodeMod]
      exact Nat.mod_lt _ (Nat.two_pow_pos st.codeSize)
    have hle : 2 ^ st.codeSize ≤ 4096 := by
      have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) inv.hcodeLe
      simpa using hp
    omega
  have hcodeLt : code < 65536 := by omega
  have hfcToNat : (gifNextFirst base).toNat = base % 256 := by
    simp [gifNextFirst, Nat.toUInt8, UInt8.toNat_ofNat]
  have hroRead : sRead.ro = false := by rw [hroR, inv.hro]
  -- frame facts at sRead
  have h8R : sRead.locals 8 = some (.ptr stp 0) :=
    (hfrR 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans inv.l8
  have h23R : sRead.locals 23 = some (.int ⟨16, false⟩ cle) :=
    (hfrR 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans inv.l23
  have h24R : sRead.locals 24 = some (.int ⟨16, false⟩ endc) :=
    (hfrR 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans inv.l24
  have h25R : sRead.locals 25 = some (.int ⟨16, false⟩ st.nextCode) :=
    (hfrR 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans inv.l25
  have h26R : sRead.locals 26 = some (.int ⟨16, false⟩ st.oldCode) :=
    (hfrR 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans inv.l26
  have h27R : sRead.locals 27 = some (.int ⟨8, false⟩ st.firstChar.toNat) :=
    (hfrR 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans inv.l27
  have h29R : sRead.locals 29 =
      some (.int ⟨32, true⟩ (if st.haveOld then 1 else 0)) :=
    (hfrR 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans inv.l29
  -- H6: clear-code test (false)
  have hH6 : ExS Gen.prog sRead (stmtHd gifLoop4T6) .normal sRead := by
    have h30c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 30))
        (.int ⟨32, true⟩ code) :=
      EvE.cast (EvE.var (p := Gen.prog) hl30R) (gif_cast_u16_i32 code hcodeLt)
    have h23c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 23))
        (.int ⟨32, true⟩ cle) :=
      EvE.cast (EvE.var (p := Gen.prog) h23R) (gif_cast_u16_i32 cle hcleLt)
    have hc := EvE.bin h30c h23c (gif_bin_i32_eq_small code cle (by omega) (by omega))
    have hd : decide (code = cle) = false := decide_eq_false hcodeNeCle
    have hcond : EvE Gen.prog sRead
        (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
          (.cast ⟨32, true⟩ (.var 23))) (boolVal false) := by
      simpa [hd] using hc
    refine ExS.ite hcond (truthy_boolVal false) ?_
    exact ExS.skip
  -- H7: end-code test (false)
  have hH7 : ExS Gen.prog sRead (stmtHd gifLoop4T7) .normal sRead := by
    have h30c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 30))
        (.int ⟨32, true⟩ code) :=
      EvE.cast (EvE.var (p := Gen.prog) hl30R) (gif_cast_u16_i32 code hcodeLt)
    have h24c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 24))
        (.int ⟨32, true⟩ endc) :=
      EvE.cast (EvE.var (p := Gen.prog) h24R) (gif_cast_u16_i32 endc hendcLt)
    have hc := EvE.bin h30c h24c (gif_bin_i32_eq_small code endc (by omega) (by omega))
    have hd : decide (code = endc) = false := decide_eq_false hcodeNeEndc
    have hcond : EvE Gen.prog sRead
        (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
          (.cast ⟨32, true⟩ (.var 24))) (boolVal false) := by
      simpa [hd] using hc
    refine ExS.ite hcond (truthy_boolVal false) ?_
    exact ExS.skip
  -- H8: invalid-code test (false)
  have hH8 : ExS Gen.prog sRead (stmtHd gifLoop4T8) .normal sRead := by
    have h30c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 30))
        (.int ⟨32, true⟩ code) :=
      EvE.cast (EvE.var (p := Gen.prog) hl30R) (gif_cast_u16_i32 code hcodeLt)
    have h25c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 25))
        (.int ⟨32, true⟩ st.nextCode) :=
      EvE.cast (EvE.var (p := Gen.prog) h25R) (gif_cast_u16_i32 st.nextCode hnextLt)
    have hgt := EvE.bin h30c h25c
      (gif_bin_i32_gt_small code st.nextCode (by omega) (by omega))
    have heq := EvE.bin h30c h25c
      (gif_bin_i32_eq_small code st.nextCode (by omega) (by omega))
    have h29eq : EvE Gen.prog sRead
        (.bin .eq (some ⟨32, true⟩) (.var 29) (.const (.int ⟨32, true⟩ 0)))
        (boolVal (decide (st.haveOld = false))) := by
      by_cases hho : st.haveOld
      · have h29 : sRead.locals 29 = some (.int ⟨32, true⟩ 1) := by
          simpa [hho] using h29R
        have he := EvE.bin (EvE.var (p := Gen.prog) h29)
          (EvE.const (p := Gen.prog) (s := sRead) (.int ⟨32, true⟩ 0))
          (gif_bin_i32_eq_small 1 0 (by decide) (by decide))
        simpa [hho] using he
      · have h29 : sRead.locals 29 = some (.int ⟨32, true⟩ 0) := by
          simpa [hho] using h29R
        have he := EvE.bin (EvE.var (p := Gen.prog) h29)
          (EvE.const (p := Gen.prog) (s := sRead) (.int ⟨32, true⟩ 0))
          (gif_bin_i32_eq_small 0 0 (by decide) (by decide))
        simpa [hho] using he
    have hcondV : EvE Gen.prog sRead
        (.lor
          (.bin .gt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
            (.cast ⟨32, true⟩ (.var 25)))
          (.land
            (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
              (.cast ⟨32, true⟩ (.var 25)))
            (.bin .eq (some ⟨32, true⟩) (.var 29)
              (.const (.int ⟨32, true⟩ 0)))))
        (boolVal (decide (st.nextCode < code) ||
          (decide (code = st.nextCode) && !st.haveOld))) := by
      simpa using EvE.lor_boolVal hgt (EvE.land_boolVal heq h29eq)
    have hbv : (decide (st.nextCode < code) ||
        (decide (code = st.nextCode) && !st.haveOld)) = false := by
      by_cases h1 : st.nextCode < code
      · exact (hvalid (Or.inl h1)).elim
      · by_cases h2 : code = st.nextCode
        · cases hho : st.haveOld
          · have hbad := hvalid (Or.inr ⟨h2, hho⟩)
            exact hbad.elim
          · simp [h1, h2, hho]
        · simp [h1, h2]
    have hcond : EvE Gen.prog sRead
        (.lor
          (.bin .gt (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
            (.cast ⟨32, true⟩ (.var 25)))
          (.land
            (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 30))
              (.cast ⟨32, true⟩ (.var 25)))
            (.bin .eq (some ⟨32, true⟩) (.var 29)
              (.const (.int ⟨32, true⟩ 0))))) (boolVal false) := by
      simpa [hbv] using hcondV
    refine ExS.ite hcond (truthy_boolVal false) ?_
    exact ExS.skip
  -- H9: save code in local 31
  let s31 : State := { sRead with locals := sRead.locals.upd 31 (.int ⟨16, false⟩ code) }
  have hH9 : ExS Gen.prog sRead (stmtHd gifLoop4T9) .normal s31 := by
    change ExS Gen.prog sRead (.set 31 (.var 30)) .normal s31
    exact ExS.set (EvE.var (p := Gen.prog) hl30R)
  -- H10: special case code == nextCode
  have h30_31 : s31.locals 30 = some (.int ⟨16, false⟩ code) := by
    simpa [s31, Locals.upd] using hl30R
  have h32_31 : s31.locals 32 = some (.int ⟨64, false⟩ 0) := by
    simpa [s31, Locals.upd] using hl32R
  have h8_31 : s31.locals 8 = some (.ptr stp 0) := by
    simpa [s31, Locals.upd] using h8R
  have h26_31 : s31.locals 26 = some (.int ⟨16, false⟩ st.oldCode) := by
    simpa [s31, Locals.upd] using h26R
  have h25_31 : s31.locals 25 = some (.int ⟨16, false⟩ st.nextCode) := by
    simpa [s31, Locals.upd] using h25R
  have h27_31 : s31.locals 27 = some (.int ⟨8, false⟩ st.firstChar.toNat) := by
    simpa [s31, Locals.upd] using h27R
  have hmStk31 : s31.mem stp = some stkblk := by
    simpa [s31, hmemR] using inv.mStk
  have hro31 : s31.ro = false := by simpa [s31] using hroRead
  obtain ⟨sN, hH10, stk0, stkblk0, hstk0eq, hmStkN, hstackN, hl30N, hl32N,
      hroN, hmemN, hfrN⟩ :=
    gifLoop4_nextEq_exs st code stp stkblk s31 hmStk31 inv.hstk h8_31 h26_31
      h25_31 h27_31 h30_31 h32_31 hro31 hcodeLt hnextLt inv.hold64
  let code0 : Nat := if code = st.nextCode then st.oldCode else code
  have hcode0Lt : code0 < 65536 := by
    have hold := inv.hold64
    have hcl := hcodeLt
    dsimp [code0]
    split <;> omega
  have hwalk0 : gifWalk st.dictPrefix st.dictSuffix st.nextCode cle
      (data.length * 8 + outSize + 1) code0 stk0 = .ok (stk, base) := by
    have hw := hwalk
    rw [← hstk0eq] at hw
    exact hw
  -- memory/frame facts at sN
  have hmP_R : sRead.mem dpp = some pblk := by rw [hmemR]; exact inv.mP
  have hmS_R : sRead.mem dsp = some sblk := by rw [hmemR]; exact inv.mS
  have hmDB_R : sRead.mem db = some d := by rw [hmemR]; exact inv.mDB
  have hmOut_R : sRead.mem outp = some outb := by rw [hmemR]; exact inv.mOut
  have hmP_N : sN.mem dpp = some pblk := by
    rw [hmemN dpp hne.df]; exact hmP_R
  have hmS_N : sN.mem dsp = some sblk := by
    rw [hmemN dsp hne.ef]; exact hmS_R
  have hl6_N : sN.locals 6 = some (.ptr dpp 0) := by
    have hN : sN.locals 6 = s31.locals 6 := hfrN 6 (by decide) (by decide)
    have h31 : s31.locals 6 = sRead.locals 6 := by simp [s31, Locals.upd]
    have hR := hfrR 6 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [hN, h31, hR]; exact inv.l6
  have hl7_N : sN.locals 7 = some (.ptr dsp 0) := by
    have hN : sN.locals 7 = s31.locals 7 := hfrN 7 (by decide) (by decide)
    have h31 : s31.locals 7 = sRead.locals 7 := by simp [s31, Locals.upd]
    have hR := hfrR 7 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [hN, h31, hR]; exact inv.l7
  have hl8_N : sN.locals 8 = some (.ptr stp 0) := by
    have hN : sN.locals 8 = s31.locals 8 := hfrN 8 (by decide) (by decide)
    have h31 : s31.locals 8 = sRead.locals 8 := by simp [s31, Locals.upd]
    rw [hN, h31]; exact h8R
  have hl23_N : sN.locals 23 = some (.int ⟨16, false⟩ cle) := by
    have hN : sN.locals 23 = s31.locals 23 := hfrN 23 (by decide) (by decide)
    have h31 : s31.locals 23 = sRead.locals 23 := by simp [s31, Locals.upd]
    rw [hN, h31]; exact h23R
  have hl25_N : sN.locals 25 = some (.int ⟨16, false⟩ st.nextCode) := by
    have hN : sN.locals 25 = s31.locals 25 := hfrN 25 (by decide) (by decide)
    have h31 : s31.locals 25 = sRead.locals 25 := by simp [s31, Locals.upd]
    rw [hN, h31]; exact h25R
  have hl30_N0 : sN.locals 30 = some (.int ⟨16, false⟩ code0) := by
    simpa [code0] using hl30N
  have hro_N : sN.ro = false := by rw [hroN, hro31]
  -- H11: dictionary walk loop
  have hloop1 := ni_gif_decode_into_loop1_exs st.dictPrefix st.dictSuffix
    st.nextCode cle pblk sblk stkblk0 dpp dsp stp (data.length * 8 + outSize + 1)
    code0 stk0 stk base sN hcode0Lt inv.hpm inv.hsm inv.hplen inv.hslen inv.hchain
    hcleLt hnextLt hne.df hne.ef hmP_N hmS_N hmStkN hstackN hl6_N hl7_N hl8_N
    hl23_N hl25_N hl30_N0 hl32N hro_N hwalk0
  obtain ⟨sL1, hL1, hL1_30, hL1_32, hL1_memP, hL1_memS, stkBlk1,
      hL1_memStk, hL1_stack, hL1_roN, hL1_memFrame, hL1_locFrame⟩ := hloop1
  -- H12: first character of the emitted string
  let fc : UInt8 := gifNextFirst base
  let full : List UInt8 := fc :: stk
  let s27 : State :=
    { sL1 with locals := sL1.locals.upd 27 (.int ⟨8, false⟩ (base % 256)) }
  have hH12 : ExS Gen.prog sL1 (stmtHd gifLoop4T12) .normal s27 := by
    change ExS Gen.prog sL1 (.set 27 (.cast ⟨8, false⟩ (.var 30))) .normal s27
    exact ExS.set (EvE.cast (EvE.var (p := Gen.prog) hL1_30) (gif_cast_u16_u8 base))
  -- H13: stack overflow test (false)
  have h32_27 : s27.locals 32 = some (.int ⟨64, false⟩ stk.length) := by
    simpa [s27, Locals.upd] using hL1_32
  have hro27 : s27.ro = false := by
    have hN : sN.ro = false := hro_N
    rw [show s27.ro = sL1.ro from rfl, hL1_roN, hN]
  have hH13 : ExS Gen.prog s27 (stmtHd gifLoop4T13) .normal s27 := by
    have hc4096 : EvE Gen.prog s27
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4096)))
        (.int ⟨64, false⟩ 4096) :=
      EvE.cast (EvE.const (p := Gen.prog) (s := s27) (.int ⟨32, false⟩ 4096))
        (u32_u64_cast 4096 (by omega))
    have hc := EvE.bin (EvE.var (p := Gen.prog) h32_27) hc4096
      (bin_u64_ge stk.length 4096)
    have hd : decide (stk.length ≥ 4096) = false := decide_eq_false (by omega)
    have hcond : EvE Gen.prog s27
        (.bin .ge (some ⟨64, false⟩) (.var 32)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4096))))
        (boolVal false) := by
      simpa [hd] using hc
    refine ExS.ite hcond (truthy_boolVal false) ?_
    exact ExS.skip
  -- H14: push first character onto the stack
  have h8_27 : s27.locals 8 = some (.ptr stp 0) := by
    have hL1 : sL1.locals 8 = sN.locals 8 := hL1_locFrame 8 (by decide) (by decide)
    have hN : sN.locals 8 = s31.locals 8 := hfrN 8 (by decide) (by decide)
    have h31 : s31.locals 8 = sRead.locals 8 := by simp [s31, Locals.upd]
    rw [show s27.locals 8 = sL1.locals 8 from by simp [s27, Locals.upd], hL1, hN, h31, h8R]
  have h27_27 : s27.locals 27 = some (.int ⟨8, false⟩ (base % 256)) := by
    simpa [s27] using (Locals.upd_same sL1.locals 27 (.int ⟨8, false⟩ (base % 256)))
  have hvLt : base % 256 < 256 := Nat.mod_lt _ (by decide)
  let stkBlk2 : List UInt8 :=
    stkBlk1.take stk.length ++ encodeLE 1 (base % 256) ++ stkBlk1.drop (stk.length + 1)
  have hstoreStack :
      store s27.mem (.int ⟨8, false⟩)
          (.ptr stp (stk.length + 0 * 1)) (.int ⟨8, false⟩ (base % 256)) =
        .ok (s27.mem.upd stp stkBlk2) := by
    have hm := hL1_memStk
    have hs := gif_store_u8 s27.mem stp stkBlk1 hm (stk.length + 0 * 1) (base % 256)
      (by
        have hlen : stkBlk1.length = 4096 := by
          have := hL1_stack.1; simpa [gifStackSize] using this
        omega)
      hvLt
    simpa [stkBlk2, Nat.add_zero, Nat.mul_zero] using hs
  have hH14 : ExS Gen.prog s27 (stmtHd gifLoop4T14) .normal
      { s27 with mem := s27.mem.upd stp stkBlk2 } := by
    have h32_27' : s27.locals 32 = some (.int ⟨64, false⟩ stk.length) := h32_27
    have haddr : EvE Gen.prog s27 (.index (.var 8) (.var 32) 1)
        (.ptr stp (stk.length + 0 * 1)) := by
      refine EvE.index (EvE.var (p := Gen.prog) h8_27)
        (EvE.var (p := Gen.prog) h32_27') ?_
      change ptrAddN s27.mem (.ptr stp 0) (stk.length * 1) =
        .ok (.ptr stp (stk.length + 0 * 1))
      have hm27 : s27.mem stp = some stkBlk1 := hL1_memStk
      have hk : 0 + stk.length * 1 ≤ stkBlk1.length := by
        have hlen : stkBlk1.length = 4096 := by
          have := hL1_stack.1; simpa [gifStackSize] using this
        rw [hlen, Nat.mul_one, Nat.zero_add]
        omega
      simpa using ptrAddN_ok hm27 hk
    have hval : EvE Gen.prog s27 (.var 27) (.int ⟨8, false⟩ (base % 256)) :=
      EvE.var (p := Gen.prog) h27_27
    exact ExS.store haddr hval hro27 hstoreStack
  let sPush : State := { s27 with mem := s27.mem.upd stp stkBlk2 }
  have hstackFull : GifStackMem stkBlk2 full := by
    have hp := gifStackMem_push stkBlk1 stk (base % 256) stk.length hL1_stack rfl hstkLt hvLt
    have hround : (base % 256).toUInt8 = fc := by
      have h := gif_uint8_roundtrip (gifNextFirst base)
      rw [hfcToNat] at h
      simpa [fc] using h
    have := hp
    -- stack list becomes (base%256).toUInt8 :: stk = fc :: stk = full
    simpa [stkBlk2, hround, full] using hp
  -- H15: stack_size++
  have h32_push : sPush.locals 32 = some (.int ⟨64, false⟩ stk.length) := by
    simpa [sPush, s27, Locals.upd] using hL1_32
  let sFull : State :=
    { sPush with locals := sPush.locals.upd 32 (.int ⟨64, false⟩ (stk.length + 1)) }
  have hfullLen : full.length = stk.length + 1 := by simp [full]
  have hH15 : ExS Gen.prog sPush (stmtHd gifLoop4T15) .normal sFull := by
    change ExS Gen.prog sPush
      (.set 32 (.bin .add (some ⟨64, false⟩) (.var 32)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))) .normal sFull
    have hc1 : EvE Gen.prog sPush
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))
        (.int ⟨64, false⟩ 1) :=
      EvE.cast (EvE.const (p := Gen.prog) (s := sPush) (.int ⟨32, false⟩ 1))
        (u32_u64_cast 1 (by omega))
    have hadd := EvE.bin (EvE.var (p := Gen.prog) h32_push) hc1
      (bin_u64_add stk.length 1 (by omega))
    exact ExS.set hadd
  have hl32Full : sFull.locals 32 = some (.int ⟨64, false⟩ full.length) := by
    have hs : sFull.locals 32 = some (.int ⟨64, false⟩ (stk.length + 1)) := by
      simpa [sFull] using
        (Locals.upd_same sPush.locals 32 (.int ⟨64, false⟩ (stk.length + 1)))
    simpa [hfullLen] using hs
  have hroFull : sFull.ro = false := by
    show sPush.ro = false
    show s27.ro = false
    exact hro27
  have hmemFullStk : sFull.mem stp = some stkBlk2 := by
    simp [sFull, sPush, Mem.upd]
  -- locals preserved to sFull from sL1
  have hFull_of_L1 : ∀ j, j ≠ 27 → j ≠ 32 → sFull.locals j = sL1.locals j := by
    intro j hj27 hj32
    have h1 : sFull.locals j = sPush.locals j := by
      have hne : j ≠ 32 := hj32
      simp [sFull, Locals.upd, hne]
    have h2 : sPush.locals j = s27.locals j := by rfl
    have h3 : s27.locals j = sL1.locals j := by
      simp [s27, Locals.upd, hj27]
    rw [h1, h2, h3]
  have hL1_of_Read : ∀ j, j ≠ 30 → j ≠ 32 → j ≠ 31 → sL1.locals j = sRead.locals j := by
    intro j hj30 hj32 hj31
    have hL1 : sL1.locals j = sN.locals j := hL1_locFrame j hj30 hj32
    have hN : sN.locals j = s31.locals j := hfrN j hj30 hj32
    have h31 : s31.locals j = sRead.locals j := by simp [s31, Locals.upd, hj31]
    rw [hL1, hN, h31]
  have hFull_of_Read : ∀ j, j ≠ 27 → j ≠ 31 → j ≠ 30 → j ≠ 32 →
      j ≠ 10 → j ≠ 33 → j ≠ 34 → j ≠ 35 → j ≠ 36 → j ≠ 37 →
      sFull.locals j = s.locals j := by
    intro j hj27 hj31 hj30 hj32 hj10 hj33 hj34 hj35 hj36 hj37
    rw [hFull_of_L1 j hj27 hj32, hL1_of_Read j hj30 hj32 hj31]
    exact hfrR j hj10 hj30 hj32 hj33 hj34 hj35 hj36 hj37
  have hF_lt27 : ∀ j, j < 27 → j ≠ 10 → sFull.locals j = s.locals j := by
    intro j hj h10
    apply hFull_of_Read j <;> omega
  have hmemFull_of_ne : ∀ b, b ≠ stp → sFull.mem b = sRead.mem b := by
    intro b hb
    have h1 : sFull.mem b = sPush.mem b := rfl
    have h2 : sPush.mem b = s27.mem b := by simp [sPush, Mem.upd, hb]
    have h3 : s27.mem = sL1.mem := rfl
    have h4 : sL1.mem b = sN.mem b := hL1_memFrame b hb
    have h5 : sN.mem b = s31.mem b := hmemN b hb
    have h6 : s31.mem = sRead.mem := rfl
    rw [h1, h2, h3, h4, h5, h6]
  have hmDBFull : sFull.mem db = some d := by
    rw [hmemFull_of_ne db hne.af]; exact hmDB_R
  have hmOutFull : sFull.mem outp = some outb := by
    rw [hmemFull_of_ne outp hne.cf]; exact hmOut_R
  have hl0F : sFull.locals 0 = some (.ptr db 0) :=
    (hF_lt27 0 (by decide) (by decide)).trans inv.l0
  have hl4F : sFull.locals 4 = some (.ptr outp 0) :=
    (hF_lt27 4 (by decide) (by decide)).trans inv.l4
  have hl8F : sFull.locals 8 = some (.ptr stp 0) :=
    (hF_lt27 8 (by decide) (by decide)).trans inv.l8
  have hl9F : sFull.locals 9 = some (.int ⟨64, false⟩ st.out.length) :=
    (hF_lt27 9 (by decide) (by decide)).trans inv.l9
  have hl11F : sFull.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)) :=
    (hF_lt27 11 (by decide) (by decide)).trans inv.l11
  have hl12F : sFull.locals 12 = some (.int ⟨64, false⟩ h.colorOffset) :=
    (hF_lt27 12 (by decide) (by decide)).trans inv.l12
  have hl13F : sFull.locals 13 = some (.int ⟨64, false⟩ h.colorEntries) :=
    (hF_lt27 13 (by decide) (by decide)).trans inv.l13
  have hl14F : sFull.locals 14 = some (.int ⟨32, false⟩ h.width) :=
    (hF_lt27 14 (by decide) (by decide)).trans inv.l14
  have hl15F : sFull.locals 15 = some (.int ⟨32, false⟩ h.height) :=
    (hF_lt27 15 (by decide) (by decide)).trans inv.l15
  have hl16F : sFull.locals 16 = some (.int ⟨32, false⟩
      (gifCursorRunS h st.out.length ⟨0, 0, 0⟩).2.x) :=
    (hF_lt27 16 (by decide) (by decide)).trans inv.l16
  have hl17F : sFull.locals 17 = some (.int ⟨32, false⟩
      (gifCursorRunS h st.out.length ⟨0, 0, 0⟩).2.y) :=
    (hF_lt27 17 (by decide) (by decide)).trans inv.l17
  have hl18F : sFull.locals 18 = some (.int ⟨32, false⟩
      (gifCursorRunS h st.out.length ⟨0, 0, 0⟩).2.pass) :=
    (hF_lt27 18 (by decide) (by decide)).trans inv.l18
  have hl20F : sFull.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex) :=
    (hF_lt27 20 (by decide) (by decide)).trans inv.l20
  have hl21F : sFull.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent) :=
    (hF_lt27 21 (by decide) (by decide)).trans inv.l21
  have hl22F : sFull.locals 22 = some (.int ⟨32, true⟩ h.interlaced) :=
    (hF_lt27 22 (by decide) (by decide)).trans inv.l22
  -- H16: stack-pop pixel emitter (all outcomes)
  have hloop3raw := ni_gif_decode_into_loop3_exs h d db outp stp hw houtSize hinter
    hhas htrans hwidth hheight hcol64 hcolpal hne.ac (fun h => hne.cf h.symm)
    full st.out outb stkBlk2 sFull inv.houtb (by have := inv.houtle; omega) hmDBFull
    hmOutFull hmemFullStk hstackFull hroFull hl0F hl4F hl8F hl9F hl11F hl12F
    hl13F hl14F hl15F hl16F hl17F hl18F hl20F hl21F hl22F hl32Full
  have wrapRet : ∀ (e : Nat) (sL : State),
      ExS Gen.prog sFull Gen.ni_gif_decode_into_loop3
        (.ret (some (.int ⟨32, true⟩ e))) sL →
      ∃ sFin, ExS Gen.prog sRead gifLoop4T6
        (.ret (some (.int ⟨32, true⟩ e))) sFin := by
    intro e sL hL
    have hT16 : ExS Gen.prog sFull gifLoop4T16
        (.ret (some (.int ⟨32, true⟩ e))) sL := ExS.seq_ret hL
    have hT15 : ExS Gen.prog sPush gifLoop4T15
        (.ret (some (.int ⟨32, true⟩ e))) sL := ExS.seq hH15 hT16
    have hT14 : ExS Gen.prog s27 gifLoop4T14
        (.ret (some (.int ⟨32, true⟩ e))) sL := ExS.seq hH14 hT15
    have hT13 : ExS Gen.prog s27 gifLoop4T13
        (.ret (some (.int ⟨32, true⟩ e))) sL := ExS.seq hH13 hT14
    have hT12 : ExS Gen.prog sL1 gifLoop4T12
        (.ret (some (.int ⟨32, true⟩ e))) sL := ExS.seq hH12 hT13
    have hT11 : ExS Gen.prog sN gifLoop4T11
        (.ret (some (.int ⟨32, true⟩ e))) sL := ExS.seq hL1 hT12
    have hT10 : ExS Gen.prog s31 gifLoop4T10
        (.ret (some (.int ⟨32, true⟩ e))) sL := ExS.seq hH10 hT11
    have hT9 : ExS Gen.prog sRead gifLoop4T9
        (.ret (some (.int ⟨32, true⟩ e))) sL := ExS.seq hH9 hT10
    have hT8 : ExS Gen.prog sRead gifLoop4T8
        (.ret (some (.int ⟨32, true⟩ e))) sL := ExS.seq hH8 hT9
    have hT7 : ExS Gen.prog sRead gifLoop4T7
        (.ret (some (.int ⟨32, true⟩ e))) sL := ExS.seq hH7 hT8
    have hT6 : ExS Gen.prog sRead gifLoop4T6
        (.ret (some (.int ⟨32, true⟩ e))) sL := ExS.seq hH6 hT7
    exact ⟨sL, hT6⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hcap hfullColor
    have hfullColor' : ∀ b ∈ full, b.toNat < h.colorEntries := by
      intro b hb
      exact hfullColor b (by simpa [full, fc, gifNextFull] using hb)
    have hcapLoop : st.out.length + full.length ≤ h.width * h.height := by
      have hcap' : st.out.length + full.length ≤ outSize := by
        simpa [full, fc, gifNextFull] using hcap
      omega
    have hloop3 := hloop3raw.1 hcapLoop hfullColor'
    obtain ⟨sL3, hH16, hL3_9, hL3_16, hL3_17, hL3_18, hL3_32, hL3_memOut,
        hL3_memDB, hL3_memStk, hL3_ro, hL3_memFrame, hL3_locFrame⟩ := hloop3
    -- facts at sL3 needed for the growth tail
    have hL3_25 : sL3.locals 25 = some (.int ⟨16, false⟩ st.nextCode) := by
      have hL3 : sL3.locals 25 = sFull.locals 25 :=
        hL3_locFrame 25 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      rw [hL3]; exact (hF_lt27 25 (by decide) (by decide)).trans inv.l25
    have hL3_26 : sL3.locals 26 = some (.int ⟨16, false⟩ st.oldCode) := by
      have hL3 : sL3.locals 26 = sFull.locals 26 :=
        hL3_locFrame 26 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      rw [hL3]; exact (hF_lt27 26 (by decide) (by decide)).trans inv.l26
    have hL3_27 : sL3.locals 27 = some (.int ⟨8, false⟩ (base % 256)) := by
      have hL3 : sL3.locals 27 = sFull.locals 27 :=
        hL3_locFrame 27 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      have hPush27 : sPush.locals 27 = s27.locals 27 := by simp [sPush, Locals.upd]
      have hFull27 : sFull.locals 27 = sPush.locals 27 := by simp [sFull, Locals.upd]
      rw [hL3, hFull27, hPush27]; exact h27_27
    have hL3_28 : sL3.locals 28 = some (.int ⟨32, false⟩ st.codeSize) := by
      have hL3 : sL3.locals 28 = sFull.locals 28 :=
        hL3_locFrame 28 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      have hF : sFull.locals 28 = sL1.locals 28 := hFull_of_L1 28 (by decide) (by decide)
      have hR : sL1.locals 28 = sRead.locals 28 :=
        hL1_of_Read 28 (by decide) (by decide) (by decide)
      have hread : sRead.locals 28 = s.locals 28 :=
        hfrR 28 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      rw [hL3, hF, hR, hread]; exact inv.l28
    have hL3_29 : sL3.locals 29 =
        some (.int ⟨32, true⟩ (if st.haveOld then 1 else 0)) := by
      have hL3 : sL3.locals 29 = sFull.locals 29 :=
        hL3_locFrame 29 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      have hF : sFull.locals 29 = sL1.locals 29 := hFull_of_L1 29 (by decide) (by decide)
      have hR : sL1.locals 29 = sRead.locals 29 :=
        hL1_of_Read 29 (by decide) (by decide) (by decide)
      rw [hL3, hF, hR]; exact h29R
    have hL3_31 : sL3.locals 31 = some (.int ⟨16, false⟩ code) := by
      have hL3 : sL3.locals 31 = sFull.locals 31 :=
        hL3_locFrame 31 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      have hF : sFull.locals 31 = sL1.locals 31 := hFull_of_L1 31 (by decide) (by decide)
      have hL1 : sL1.locals 31 = sN.locals 31 := hL1_locFrame 31 (by decide) (by decide)
      have hN : sN.locals 31 = s31.locals 31 := hfrN 31 (by decide) (by decide)
      have h31 : s31.locals 31 = some (.int ⟨16, false⟩ code) := by
        simpa [s31] using (Locals.upd_same sRead.locals 31 (.int ⟨16, false⟩ code))
      rw [hL3, hF, hL1, hN, h31]
    have hL3_6 : sL3.locals 6 = some (.ptr dpp 0) := by
      have hL3 : sL3.locals 6 = sFull.locals 6 :=
        hL3_locFrame 6 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      rw [hL3]; exact (hF_lt27 6 (by decide) (by decide)).trans inv.l6
    have hL3_7 : sL3.locals 7 = some (.ptr dsp 0) := by
      have hL3 : sL3.locals 7 = sFull.locals 7 :=
        hL3_locFrame 7 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      rw [hL3]; exact (hF_lt27 7 (by decide) (by decide)).trans inv.l7
    have hL3_8 : sL3.locals 8 = some (.ptr stp 0) := by
      have hL3 : sL3.locals 8 = sFull.locals 8 :=
        hL3_locFrame 8 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      rw [hL3]; exact (hF_lt27 8 (by decide) (by decide)).trans inv.l8
    have hL3_memP : sL3.mem dpp = some pblk := by
      have hL3 : sL3.mem dpp = sFull.mem dpp :=
        hL3_memFrame dpp (fun h => hne.cd h.symm)
      rw [hL3, hmemFull_of_ne dpp hne.df]; exact hmP_R
    have hL3_memS : sL3.mem dsp = some sblk := by
      have hL3 : sL3.mem dsp = sFull.mem dsp :=
        hL3_memFrame dsp (fun h => hne.ce h.symm)
      rw [hL3, hmemFull_of_ne dsp hne.ef]; exact hmS_R
    have hroL3 : sL3.ro = false := by rw [hL3_ro, hroFull]
    -- H17 condition: (have_old != 0) && (next_code < 4096)
    have h29ne : EvE Gen.prog sL3
        (.bin .ne (some ⟨32, true⟩) (.var 29) (.const (.int ⟨32, true⟩ 0)))
        (boolVal (decide (st.haveOld = true))) := by
      by_cases hho : st.haveOld
      · have h29 : sL3.locals 29 = some (.int ⟨32, true⟩ 1) := by
          simpa [hho] using hL3_29
        have he := EvE.bin (EvE.var (p := Gen.prog) h29)
          (EvE.const (p := Gen.prog) (s := sL3) (.int ⟨32, true⟩ 0))
          (gif_bin_i32_ne_small 1 0 (by decide) (by decide))
        simpa [hho] using he
      · have h29 : sL3.locals 29 = some (.int ⟨32, true⟩ 0) := by
          simpa [hho] using hL3_29
        have he := EvE.bin (EvE.var (p := Gen.prog) h29)
          (EvE.const (p := Gen.prog) (s := sL3) (.int ⟨32, true⟩ 0))
          (gif_bin_i32_ne_small 0 0 (by decide) (by decide))
        simpa [hho] using he
    have h25castL3 : EvE Gen.prog sL3 (.cast ⟨32, false⟩ (.var 25))
        (.int ⟨32, false⟩ st.nextCode) :=
      EvE.cast (EvE.var (p := Gen.prog) hL3_25)
        (gif_cast_u16_u32 st.nextCode hnextLt)
    have hlt4096L3 : EvE Gen.prog sL3
        (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 25))
          (.const (.int ⟨32, false⟩ 4096)))
        (boolVal (decide (st.nextCode < 4096))) :=
      EvE.bin h25castL3
        (EvE.const (p := Gen.prog) (s := sL3) (.int ⟨32, false⟩ 4096))
        (bin_u32_lt st.nextCode 4096)
    have hcondGrow : EvE Gen.prog sL3
        (.land
          (.bin .ne (some ⟨32, true⟩) (.var 29) (.const (.int ⟨32, true⟩ 0)))
          (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 25))
            (.const (.int ⟨32, false⟩ 4096))))
        (boolVal (st.haveOld && decide (st.nextCode < 4096))) := by
      simpa using EvE.land_boolVal h29ne hlt4096L3
    let growthProp : Prop := st.haveOld = true ∧ st.nextCode < 4096
    let sAfterGrow : State :=
      if growthProp then
        let pblkStore : List UInt8 :=
          pblk.take (st.nextCode * 2) ++ encodeLE 2 st.oldCode ++
            pblk.drop (st.nextCode * 2 + 2)
        let sPre : State := { sL3 with mem := sL3.mem.upd dpp pblkStore }
        let sblkStore : List UInt8 :=
          sblk.take st.nextCode ++ encodeLE 1 (base % 256) ++
            sblk.drop (st.nextCode + 1)
        let sPre2 : State := { sPre with mem := sPre.mem.upd dsp sblkStore }
        let sSet25 : State := { sPre2 with locals := sPre2.locals.upd 25 (.int ⟨16, false⟩ (st.nextCode + 1)) }
        if st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12 then
          { sSet25 with locals := sSet25.locals.upd 28 (.int ⟨32, false⟩ (st.codeSize + 1)) }
        else sSet25
      else sL3
    have hH17 : ExS Gen.prog sL3 (stmtHd gifLoop4T17) .normal sAfterGrow := by
      change ExS Gen.prog sL3
        (.ite
          (.land
            (.bin .ne (some ⟨32, true⟩) (.var 29) (.const (.int ⟨32, true⟩ 0)))
            (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 25))
              (.const (.int ⟨32, false⟩ 4096))))
          gifLoop4Grow0 .skip) .normal sAfterGrow
      by_cases hg : growthProp
      · have hg' : st.haveOld = true ∧ st.nextCode < 4096 := hg
        have hb : (st.haveOld && decide (st.nextCode < 4096)) = true := by
          simp [hg'.1, hg'.2]
        have hcondT : EvE Gen.prog sL3
            (.land
              (.bin .ne (some ⟨32, true⟩) (.var 29) (.const (.int ⟨32, true⟩ 0)))
              (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 25))
                (.const (.int ⟨32, false⟩ 4096)))) (boolVal true) := by
          simpa [hb] using hcondGrow
        -- store prefix entry
        let pblkStore : List UInt8 :=
          pblk.take (st.nextCode * 2) ++ encodeLE 2 st.oldCode ++
            pblk.drop (st.nextCode * 2 + 2)
        let sPre : State := { sL3 with mem := sL3.mem.upd dpp pblkStore }
        have hnextLt4096 : st.nextCode < 4096 := hg'.2
        have hstoreP : ExS Gen.prog sL3
            (.store (.int ⟨16, false⟩) (.index (.var 6) (.var 25) 2) (.var 26))
            .normal sPre := by
          have haddr : EvE Gen.prog sL3 (.index (.var 6) (.var 25) 2)
              (.ptr dpp (st.nextCode * 2 + 0 * 2)) := by
            refine EvE.index (EvE.var (p := Gen.prog) hL3_6)
              (EvE.var (p := Gen.prog) hL3_25) ?_
            change ptrAddN sL3.mem (.ptr dpp 0) (st.nextCode * 2) =
              .ok (.ptr dpp (st.nextCode * 2 + 0 * 2))
            have hlen : pblk.length = 8192 := by
              simpa [gifPrefixSize] using inv.hpm.1
            have hk : 0 + st.nextCode * 2 ≤ pblk.length := by omega
            simpa using ptrAddN_ok hL3_memP hk
          have hval : EvE Gen.prog sL3 (.var 26) (.int ⟨16, false⟩ st.oldCode) :=
            EvE.var (p := Gen.prog) hL3_26
          have hmemStore : store sL3.mem (.int ⟨16, false⟩)
              (.ptr dpp (st.nextCode * 2 + 0 * 2))
              (.int ⟨16, false⟩ st.oldCode) = .ok (sL3.mem.upd dpp pblkStore) := by
            have hlen : pblk.length = 8192 := by
              simpa [gifPrefixSize] using inv.hpm.1
            have h := gif_store_u16 sL3.mem dpp pblk hL3_memP
              (st.nextCode * 2 + 0 * 2) st.oldCode (by omega) inv.hold64
            simpa [pblkStore, Nat.add_zero, Nat.mul_zero] using h
          exact ExS.store haddr hval hroL3 hmemStore
        -- store suffix entry
        let sblkStore : List UInt8 :=
          sblk.take st.nextCode ++ encodeLE 1 (base % 256) ++
            sblk.drop (st.nextCode + 1)
        let sPre2 : State := { sPre with mem := sPre.mem.upd dsp sblkStore }
        have hmemPreDsp : sPre.mem dsp = some sblk := by
          have hne : dsp ≠ dpp := (hne.de.symm)
          simp [sPre, Mem.upd, hne, hL3_memS]
        have hstoreS : ExS Gen.prog sPre
            (.store (.int ⟨8, false⟩) (.index (.var 7) (.var 25) 1) (.var 27))
            .normal sPre2 := by
          have h6 : sPre.locals 7 = some (.ptr dsp 0) := by
            simpa [sPre] using hL3_7
          have h25 : sPre.locals 25 = some (.int ⟨16, false⟩ st.nextCode) := by
            simpa [sPre] using hL3_25
          have h27 : sPre.locals 27 = some (.int ⟨8, false⟩ (base % 256)) := by
            simpa [sPre] using hL3_27
          have haddr : EvE Gen.prog sPre (.index (.var 7) (.var 25) 1)
              (.ptr dsp (st.nextCode * 1 + 0 * 1)) := by
            refine EvE.index (EvE.var (p := Gen.prog) h6)
              (EvE.var (p := Gen.prog) h25) ?_
            change ptrAddN sPre.mem (.ptr dsp 0) (st.nextCode * 1) =
              .ok (.ptr dsp (st.nextCode * 1 + 0 * 1))
            have hlen : sblk.length = 4096 := by
              simpa [gifSuffixSize] using inv.hsm.1
            have hk : 0 + st.nextCode * 1 ≤ sblk.length := by
              rw [hlen, Nat.mul_one, Nat.zero_add]; omega
            simpa using ptrAddN_ok hmemPreDsp hk
          have hval : EvE Gen.prog sPre (.var 27) (.int ⟨8, false⟩ (base % 256)) :=
            EvE.var (p := Gen.prog) h27
          have hmemStore : store sPre.mem (.int ⟨8, false⟩)
              (.ptr dsp (st.nextCode * 1 + 0 * 1))
              (.int ⟨8, false⟩ (base % 256)) = .ok (sPre.mem.upd dsp sblkStore) := by
            have hlen : sblk.length = 4096 := by
              simpa [gifSuffixSize] using inv.hsm.1
            have h := gif_store_u8 sPre.mem dsp sblk hmemPreDsp
              (st.nextCode * 1 + 0 * 1) (base % 256) (by omega) hvLt
            simpa [sblkStore, Nat.add_zero, Nat.mul_zero, Nat.mul_one] using h
          exact ExS.store haddr hval (by simpa [sPre] using hroL3) hmemStore
        -- next_code := next_code + 1
        let sSet25 : State := { sPre2 with locals := sPre2.locals.upd 25 (.int ⟨16, false⟩ (st.nextCode + 1)) }
        have h25_pre : sPre2.locals 25 = some (.int ⟨16, false⟩ st.nextCode) := by
          have h1 : sPre2.locals 25 = sPre.locals 25 := by simp [sPre2, Locals.upd]
          have h2 : sPre.locals 25 = sL3.locals 25 := by simp [sPre]
          rw [h1, h2]; exact hL3_25
        have hset25 : ExS Gen.prog sPre2
            (.set 25 (.cast ⟨16, false⟩
              (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 25))
                (.const (.int ⟨32, true⟩ 1))))) .normal sSet25 := by
          have h25c : EvE Gen.prog sPre2 (.cast ⟨32, true⟩ (.var 25))
              (.int ⟨32, true⟩ st.nextCode) :=
            EvE.cast (EvE.var (p := Gen.prog) h25_pre)
              (gif_cast_u16_i32 st.nextCode hnextLt)
          have hadd := EvE.bin h25c
            (EvE.const (p := Gen.prog) (s := sPre2) (.int ⟨32, true⟩ 1))
            (gif_bin_i32_add_small st.nextCode 1 (by omega))
          have hcast := EvE.cast hadd (gif_cast_i32_u16_small (st.nextCode + 1) (by omega))
          exact ExS.set hcast
        -- code_size growth test
        let sAfterCS : State := if st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12 then
          { sSet25 with locals := sSet25.locals.upd 28 (.int ⟨32, false⟩ (st.codeSize + 1)) }
          else sSet25
        have hCSite : ExS Gen.prog sSet25
            (.ite
              (.land
                (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 25))
                  (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
                    (.var 28)))
                (.bin .lt (some ⟨32, false⟩) (.var 28)
                  (.const (.int ⟨32, false⟩ 12))))
              (.set 28 (.cast ⟨32, false⟩
                (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
                  (.const (.int ⟨32, false⟩ 1)))))
              .skip) .normal sAfterCS := by
          have h25_s : sSet25.locals 25 = some (.int ⟨16, false⟩ (st.nextCode + 1)) := by
            simpa [sSet25] using
              (Locals.upd_same sPre2.locals 25 (.int ⟨16, false⟩ (st.nextCode + 1)))
          have h28_s : sSet25.locals 28 = some (.int ⟨32, false⟩ st.codeSize) := by
            have h1 : sSet25.locals 28 = sPre2.locals 28 := by simp [sSet25, Locals.upd]
            have h2 : sPre2.locals 28 = sPre.locals 28 := by simp [sPre2, Locals.upd]
            have h3 : sPre.locals 28 = sL3.locals 28 := by simp [sPre]
            rw [h1, h2, h3]; exact hL3_28
          have h25u : EvE Gen.prog sSet25 (.cast ⟨32, false⟩ (.var 25))
              (.int ⟨32, false⟩ (st.nextCode + 1)) :=
            EvE.cast (EvE.var (p := Gen.prog) h25_s)
              (gif_cast_u16_u32 (st.nextCode + 1) (by omega))
          have hpowLt : 2 ^ st.codeSize < 4294967296 := by
            have hle : 2 ^ st.codeSize ≤ 4096 := by
              have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) inv.hcodeLe
              simpa using hp
            omega
          have hshl : EvE Gen.prog sSet25
              (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
                (.var 28)) (.int ⟨32, false⟩ (2 ^ st.codeSize)) := by
            have h := EvE.bin (EvE.const (p := Gen.prog) (s := sSet25) (.int ⟨32, false⟩ 1))
              (EvE.var (p := Gen.prog) h28_s)
              (gif_bin_u32_shl 1 st.codeSize (by omega))
            simpa [Nat.one_mul, Nat.mod_eq_of_lt hpowLt] using h
          have heq := EvE.bin h25u hshl (bin_u32_eq (st.nextCode + 1) (2 ^ st.codeSize))
          have hlt := EvE.bin (EvE.var (p := Gen.prog) h28_s)
            (EvE.const (p := Gen.prog) (s := sSet25) (.int ⟨32, false⟩ 12))
            (bin_u32_lt st.codeSize 12)
          have hland := EvE.land_boolVal heq hlt
          by_cases hcs : st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12
          · have hb : (decide (st.nextCode + 1 = 2 ^ st.codeSize) &&
                decide (st.codeSize < 12)) = true := by simp [hcs.1, hcs.2]
            have hcondT : EvE Gen.prog sSet25
                (.land
                  (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 25))
                    (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
                      (.var 28)))
                  (.bin .lt (some ⟨32, false⟩) (.var 28)
                    (.const (.int ⟨32, false⟩ 12)))) (boolVal true) := by
              simpa [hb] using hland
            have hcast28 : EvE Gen.prog sSet25 (.cast ⟨32, false⟩ (.var 28))
                (.int ⟨32, false⟩ st.codeSize) :=
              EvE.cast (EvE.var (p := Gen.prog) h28_s)
                (gif_cast_u32_u32 st.codeSize (by omega))
            have hadd := EvE.bin hcast28
              (EvE.const (p := Gen.prog) (s := sSet25) (.int ⟨32, false⟩ 1))
              (gif_bin_u32_add st.codeSize 1 (by omega))
            have hcastOuter : EvE Gen.prog sSet25
                (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
                  (.cast ⟨32, false⟩ (.var 28))
                  (.const (.int ⟨32, false⟩ 1))))
                (.int ⟨32, false⟩ (st.codeSize + 1)) :=
              EvE.cast hadd (gif_cast_u32_u32 (st.codeSize + 1) (by omega))
            have hset28 : ExS Gen.prog sSet25
                (.set 28 (.cast ⟨32, false⟩
                  (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
                    (.const (.int ⟨32, false⟩ 1)))))
                .normal { sSet25 with locals := sSet25.locals.upd 28 (.int ⟨32, false⟩ (st.codeSize + 1)) } :=
              ExS.set hcastOuter
            have h : ExS Gen.prog sSet25
                (.ite
                  (.land
                    (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 25))
                      (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
                        (.var 28)))
                    (.bin .lt (some ⟨32, false⟩) (.var 28)
                      (.const (.int ⟨32, false⟩ 12))))
                  (.set 28 (.cast ⟨32, false⟩
                    (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
                      (.const (.int ⟨32, false⟩ 1)))))
                  .skip) .normal { sSet25 with locals := sSet25.locals.upd 28 (.int ⟨32, false⟩ (st.codeSize + 1)) } := by
              refine ExS.ite hcondT (truthy_boolVal true) ?_
              exact hset28
            simpa [sAfterCS, hcs] using h
          · have hb : (decide (st.nextCode + 1 = 2 ^ st.codeSize) &&
                decide (st.codeSize < 12)) = false := by
              by_cases h1 : st.nextCode + 1 = 2 ^ st.codeSize <;>
                by_cases h2 : st.codeSize < 12 <;> simp_all
            have hcondF : EvE Gen.prog sSet25
                (.land
                  (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 25))
                    (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
                      (.var 28)))
                  (.bin .lt (some ⟨32, false⟩) (.var 28)
                    (.const (.int ⟨32, false⟩ 12)))) (boolVal false) := by
              simpa [hb] using hland
            have h : ExS Gen.prog sSet25
                (.ite
                  (.land
                    (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 25))
                      (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
                        (.var 28)))
                    (.bin .lt (some ⟨32, false⟩) (.var 28)
                      (.const (.int ⟨32, false⟩ 12))))
                  (.set 28 (.cast ⟨32, false⟩
                    (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
                      (.const (.int ⟨32, false⟩ 1)))))
                  .skip) .normal sSet25 := by
              refine ExS.ite hcondF (truthy_boolVal false) ?_
              exact ExS.skip
            simpa [sAfterCS, hcs] using h
        have hGrowBlock : ExS Gen.prog sL3 gifLoop4Grow0 .normal sAfterCS := by
          change ExS Gen.prog sL3
            (.seq (.store (.int ⟨16, false⟩) (.index (.var 6) (.var 25) 2) (.var 26))
              (.seq (.store (.int ⟨8, false⟩) (.index (.var 7) (.var 25) 1) (.var 27))
                (.seq (.set 25 (.cast ⟨16, false⟩
                  (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 25))
                    (.const (.int ⟨32, true⟩ 1)))))
                  (.ite
                    (.land
                      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 25))
                        (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
                          (.var 28)))
                      (.bin .lt (some ⟨32, false⟩) (.var 28)
                        (.const (.int ⟨32, false⟩ 12))))
                    (.set 28 (.cast ⟨32, false⟩
                      (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
                        (.const (.int ⟨32, false⟩ 1)))))
                    .skip)))) .normal sAfterCS
          exact ExS.seq hstoreP (ExS.seq hstoreS (ExS.seq hset25 hCSite))
        have hIte : ExS Gen.prog sL3
            (.ite
              (.land
                (.bin .ne (some ⟨32, true⟩) (.var 29) (.const (.int ⟨32, true⟩ 0)))
                (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 25))
                  (.const (.int ⟨32, false⟩ 4096))))
              gifLoop4Grow0 .skip) .normal sAfterCS := by
          refine ExS.ite hcondT (truthy_boolVal true) ?_
          exact hGrowBlock
        have hst : sAfterGrow = sAfterCS := by
          simp [sAfterGrow, growthProp, hg, sAfterCS, sSet25, sPre2, sPre,
            pblkStore, sblkStore]
        rw [hst]; exact hIte
      · have hb : (st.haveOld && decide (st.nextCode < 4096)) = false := by
          by_cases h1 : st.haveOld = true <;>
            by_cases h2 : st.nextCode < 4096 <;> simp_all [growthProp]
        have hcondF : EvE Gen.prog sL3
            (.land
              (.bin .ne (some ⟨32, true⟩) (.var 29) (.const (.int ⟨32, true⟩ 0)))
              (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 25))
                (.const (.int ⟨32, false⟩ 4096)))) (boolVal false) := by
          simpa [hb] using hcondGrow
        have hIte : ExS Gen.prog sL3
            (.ite
              (.land
                (.bin .ne (some ⟨32, true⟩) (.var 29) (.const (.int ⟨32, true⟩ 0)))
                (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 25))
                  (.const (.int ⟨32, false⟩ 4096))))
              gifLoop4Grow0 .skip) .normal sL3 := by
          refine ExS.ite hcondF (truthy_boolVal false) ?_
          exact ExS.skip
        have hst : sAfterGrow = sL3 := by simp [sAfterGrow, growthProp, hg]
        rw [hst]; exact hIte
    -- H18: old_code := saved code
    have h31_after : sAfterGrow.locals 31 = some (.int ⟨16, false⟩ code) := by
      by_cases hg : growthProp
      · by_cases hcs : st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12
        · simp [sAfterGrow, growthProp, hg, hcs, Locals.upd, hL3_31]
        · simp [sAfterGrow, growthProp, hg, hcs, Locals.upd, hL3_31]
      · simp [sAfterGrow, hg]; exact hL3_31
    let sH18 : State :=
      { sAfterGrow with locals := sAfterGrow.locals.upd 26 (.int ⟨16, false⟩ code) }
    have hH18 : ExS Gen.prog sAfterGrow (stmtHd gifLoop4T18) .normal sH18 := by
      change ExS Gen.prog sAfterGrow (.set 26 (.var 31)) .normal sH18
      exact ExS.set (EvE.var (p := Gen.prog) h31_after)
    -- H19: have_old := 1
    let sFin : State :=
      { sH18 with locals := sH18.locals.upd 29 (.int ⟨32, true⟩ 1) }
    have hH19 : ExS Gen.prog sH18 gifLoop4T19 .normal sFin := by
      change ExS Gen.prog sH18
        (.set 29 (.const (.int ⟨32, true⟩ 1))) .normal sFin
      exact ExS.set (EvE.const (p := Gen.prog) (s := sH18) (.int ⟨32, true⟩ 1))
    -- final pure state and memory blocks
    let outNext : List Nat := st.out ++ full.map (fun b => b.toNat)
    let stF : GifLzwSt := gifNextSt st code bp stk base
    let pblkStore : List UInt8 :=
      pblk.take (st.nextCode * 2) ++ encodeLE 2 st.oldCode ++
        pblk.drop (st.nextCode * 2 + 2)
    let sblkStore : List UInt8 :=
      sblk.take st.nextCode ++ encodeLE 1 (base % 256) ++
        sblk.drop (st.nextCode + 1)
    let pblkFin : List UInt8 := if growthProp then pblkStore else pblk
    let sblkFin : List UInt8 := if growthProp then sblkStore else sblk
    have hstF_out : stF.out = outNext := by
      by_cases hg : growthProp
      · simp [stF, gifNextSt, growthProp, hg, outNext, full, gifNextOut,
          gifNextFull, fc]
      · simp [stF, gifNextSt, growthProp, hg, outNext, full, gifNextOut,
          gifNextFull, fc]
    have hstF_bitPos : stF.bitPos = bp := by
      by_cases hg : growthProp <;> simp [stF, gifNextSt, growthProp, hg]
    have hstF_old : stF.oldCode = code := by
      by_cases hg : growthProp <;> simp [stF, gifNextSt, growthProp, hg]
    have hstF_first : stF.firstChar = fc := by
      by_cases hg : growthProp <;> simp [stF, gifNextSt, growthProp, hg, fc]
    have hstF_haveOld : stF.haveOld = true := by
      by_cases hg : growthProp <;> simp [stF, gifNextSt, growthProp, hg]
    have hstF_next : stF.nextCode = if growthProp then st.nextCode + 1 else st.nextCode := by
      by_cases hg : growthProp <;> simp [stF, gifNextSt, growthProp, hg]
    have hstF_cs : stF.codeSize =
        if growthProp then
          (if st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12 then
            st.codeSize + 1 else st.codeSize)
        else st.codeSize := by
      by_cases hg : growthProp <;> by_cases hcs :
        st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12 <;>
        simp [stF, gifNextSt, growthProp, hg, hcs]
    have hstF_pref : stF.dictPrefix =
        if growthProp then st.dictPrefix ++ [st.oldCode] else st.dictPrefix := by
      by_cases hg : growthProp <;> simp [stF, gifNextSt, growthProp, hg]
    have hstF_suff : stF.dictSuffix =
        if growthProp then st.dictSuffix ++ [fc] else st.dictSuffix := by
      by_cases hg : growthProp <;> simp [stF, gifNextSt, growthProp, hg, fc]
    have houtNextLen : outNext.length = st.out.length + full.length := by
      simp [outNext, full]
    have hstF_outLen : stF.out.length = st.out.length + full.length := by
      rw [hstF_out]; exact houtNextLen
    -- frame and memory facts across the growth tail
    have hFin_mem : sFin.mem = sAfterGrow.mem := rfl
    have hAfterGrow_loc : ∀ j, j ≠ 25 → j ≠ 28 →
        sAfterGrow.locals j = sL3.locals j := by
      intro j hj25 hj28
      by_cases hg : growthProp
      · by_cases hcs : st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12
        · simp [sAfterGrow, growthProp, hg, hcs, Locals.upd, hj25, hj28]
        · simp [sAfterGrow, growthProp, hg, hcs, Locals.upd, hj25, hj28]
      · simp [sAfterGrow, hg]
    have hAfterGrow_mem : ∀ b, b ≠ dpp → b ≠ dsp →
        sAfterGrow.mem b = sL3.mem b := by
      intro b hbP hbS
      by_cases hg : growthProp
      · by_cases hcs : st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12
        · simp [sAfterGrow, growthProp, hg, hcs, Mem.upd, hbP, hbS]
        · simp [sAfterGrow, growthProp, hg, hcs, Mem.upd, hbP, hbS]
      · simp [sAfterGrow, hg]
    have hFin_of_L3 : ∀ j, j ≠ 25 → j ≠ 28 → j ≠ 26 → j ≠ 29 →
        sFin.locals j = sL3.locals j := by
      intro j hj25 hj28 hj26 hj29
      have hFin : sFin.locals j = sAfterGrow.locals j := by
        simp [sFin, sH18, Locals.upd, hj26, hj29]
      rw [hFin, hAfterGrow_loc j hj25 hj28]
    -- memory facts at sL3 needed for the final invariant
    have hmData_L3 : sL3.mem dataB = some data := by
      have hL3 : sL3.mem dataB = sFull.mem dataB := hL3_memFrame dataB hne.bc
      rw [hL3, hmemFull_of_ne dataB hne.bf, hmemR]
      exact inv.mData
    have hmDB_fin : sFin.mem db = some d := by
      rw [hFin_mem, hAfterGrow_mem db hne.ad hne.ae]; exact hL3_memDB
    have hmData_fin : sFin.mem dataB = some data := by
      rw [hFin_mem, hAfterGrow_mem dataB hne.bd hne.be]; exact hmData_L3
    have hmOut_fin : sFin.mem outp = some (gifPixels d h outNext) := by
      rw [hFin_mem, hAfterGrow_mem outp hne.cd hne.ce]; exact hL3_memOut
    have hmStk_fin : sFin.mem stp = some stkBlk2 := by
      rw [hFin_mem, hAfterGrow_mem stp (fun h => hne.df h.symm)
        (fun h => hne.ef h.symm)]
      exact hL3_memStk
    have hmP_fin : sFin.mem dpp = some pblkFin := by
      rw [hFin_mem]
      by_cases hg : growthProp
      · by_cases hcs : st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12
        · simp [sAfterGrow, growthProp, hg, hcs, pblkFin, pblkStore, Mem.upd,
            hne.de, hL3_memP]
        · simp [sAfterGrow, growthProp, hg, hcs, pblkFin, pblkStore, Mem.upd,
            hne.de, hL3_memP]
      · simp [sAfterGrow, hg, pblkFin, hL3_memP]
    have hmS_fin : sFin.mem dsp = some sblkFin := by
      rw [hFin_mem]
      by_cases hg : growthProp
      · by_cases hcs : st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12
        · simp [sAfterGrow, growthProp, hg, hcs, sblkFin, sblkStore, Mem.upd,
            hne.de, hL3_memS]
        · simp [sAfterGrow, growthProp, hg, hcs, sblkFin, sblkStore, Mem.upd,
            hne.de, hL3_memS]
      · simp [sAfterGrow, hg, sblkFin, hL3_memS]
    have hstackFin : GifStackMem stkBlk2 [] := by
      refine ⟨hstackFull.1, by simp, ?_⟩
      intro j hj
      simp at hj
    -- dictionary memory facts after optional growth
    have hblockP : pblkStore = pblk.take (2 * st.nextCode) ++ encodeLE 2 st.oldCode ++
        pblk.drop (2 * st.nextCode + 2) := by
      simp only [pblkStore]
      rw [Nat.mul_comm st.nextCode 2]
    have hpm_fin : GifPrefixMem pblkFin stF.dictPrefix := by
      rw [hstF_pref]
      by_cases hg : growthProp
      · have hg' : st.haveOld = true ∧ st.nextCode < 4096 := hg
        simp only [hg, if_true]
        have hp := gifPrefixMem_append_store pblk st.dictPrefix st.oldCode
          st.nextCode inv.hpm inv.hplen hg'.2 inv.hold64
        have hfin : pblkFin = pblkStore := by simp [pblkFin, hg]
        rw [hfin, hblockP]; exact hp
      · simp only [hg, if_false]
        have hfin : pblkFin = pblk := by simp [pblkFin, hg]
        rw [hfin]; exact inv.hpm
    have hsm_fin : GifSuffixMem sblkFin stF.dictSuffix := by
      rw [hstF_suff]
      by_cases hg : growthProp
      · have hg' : st.haveOld = true ∧ st.nextCode < 4096 := hg
        simp only [hg, if_true]
        have hround : (base % 256).toUInt8 = fc := by
          have h := gif_uint8_roundtrip (gifNextFirst base)
          rw [hfcToNat] at h
          simpa [fc] using h
        have hs := gifSuffixMem_append_store sblk st.dictSuffix (base % 256)
          st.nextCode inv.hsm inv.hslen hg'.2 hvLt
        have hs' : GifSuffixMem sblkStore (st.dictSuffix ++ [fc]) := by
          have h := hs; rw [hround] at h; exact h
        have hfin : sblkFin = sblkStore := by simp [sblkFin, hg]
        rw [hfin]; exact hs'
      · simp only [hg, if_false]
        have hfin : sblkFin = sblk := by simp [sblkFin, hg]
        rw [hfin]; exact inv.hsm
    have hplen_fin : stF.dictPrefix.length = stF.nextCode := by
      rw [hstF_pref, hstF_next]
      by_cases hg : growthProp
      · simp [hg, inv.hplen]
      · simp [hg, inv.hplen]
    have hslen_fin : stF.dictSuffix.length = stF.nextCode := by
      rw [hstF_suff, hstF_next]
      by_cases hg : growthProp
      · simp [hg, inv.hslen]
      · simp [hg, inv.hslen]
    have hchain_fin : ∀ j, cle ≤ j → j < stF.dictPrefix.length →
        stF.dictPrefix.getD j 0 < j := by
      intro j hj hjlt
      by_cases hg : growthProp
      · have hg' : st.haveOld = true ∧ st.nextCode < 4096 := hg
        have hpref : stF.dictPrefix = st.dictPrefix ++ [st.oldCode] := by
          rw [hstF_pref]; simp [hg]
        rw [hpref] at hjlt ⊢
        by_cases hjl : j < st.dictPrefix.length
        · have hget : (st.dictPrefix ++ [st.oldCode]).getD j 0 =
              st.dictPrefix.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
            simp [List.getElem?_append, hjl]
          rw [hget]
          exact inv.hchain j hj hjl
        · have hjeq : j = st.dictPrefix.length := by
            simp only [List.length_append, List.length_singleton] at hjlt
            omega
          subst j
          have hget : (st.dictPrefix ++ [st.oldCode]).getD st.dictPrefix.length 0 =
              st.oldCode := by
            simp [List.getD_eq_getElem?_getD]
          rw [hget, inv.hplen]
          exact inv.holdLt hg'.1
      · have hpref : stF.dictPrefix = st.dictPrefix := by
          rw [hstF_pref]; simp [hg]
        rw [hpref] at hjlt ⊢
        exact inv.hchain j hj hjlt
    -- bounds on the final pure state
    have houtle_fin : stF.out.length ≤ h.width * h.height := by
      rw [hstF_outLen]; exact hcapLoop
    have hnextle_fin : stF.nextCode ≤ 4096 := by
      rw [hstF_next]
      by_cases hg : growthProp
      · have hg' : st.haveOld = true ∧ st.nextCode < 4096 := hg
        simp [hg]; omega
      · simp [hg]; exact inv.hnextle
    have hnextge_fin : endc + 1 ≤ stF.nextCode := by
      have hge := inv.hnextge
      rw [hstF_next]
      by_cases hg : growthProp
      · simp [hg]; omega
      · simp [hg]; exact hge
    have hcodePos_fin : 0 < stF.codeSize := by
      rw [hstF_cs]
      by_cases hg : growthProp <;> by_cases hcs :
        st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12 <;>
        simp [hg, hcs] <;> omega
    have hcodeLe_fin : stF.codeSize ≤ 12 := by
      rw [hstF_cs]
      by_cases hg : growthProp <;> by_cases hcs :
        st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12 <;>
        simp [hg, hcs] <;> omega
    have holdLt_fin : stF.haveOld → stF.oldCode < stF.nextCode := by
      intro _
      rw [hstF_old, hstF_next]
      by_cases hg : growthProp
      · simp [hg]
        have hle : code ≤ st.nextCode := by
          by_cases hgt : code > st.nextCode
          · exact (hvalid (Or.inl hgt)).elim
          · omega
        omega
      · simp [hg]
        by_cases hnextRes : st.nextCode < 4096
        · have hhoFalse : st.haveOld = false := by
            cases hho : st.haveOld
            · rfl
            · exfalso; exact hg ⟨hho, hnextRes⟩
          have hle : code ≤ st.nextCode := by
            by_cases hgt : code > st.nextCode
            · exact (hvalid (Or.inl hgt)).elim
            · omega
          have hne : code ≠ st.nextCode := by
            intro he; exact hvalid (Or.inr ⟨he, hhoFalse⟩)
          omega
        · have hnextEq : st.nextCode = 4096 := by
            have hn := inv.hnextle
            omega
          have hcodeSmall := hcodeLt4096
          omega
    have hold64_fin : stF.oldCode < 65536 := by rw [hstF_old]; exact hcodeLt
    have hbitLe_fin : stF.bitPos ≤ data.length * 8 := by
      rw [hstF_bitPos]; omega
    -- local-variable facts at the final state
    have hL3_from_inv : ∀ j, j < 27 → j ≠ 9 → j ≠ 10 → j ≠ 16 →
        j ≠ 17 → j ≠ 18 → sL3.locals j = s.locals j := by
      intro j hj h9 h10 h16 h17 h18
      have hL3 : sL3.locals j = sFull.locals j := by
        refine hL3_locFrame j ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
      rw [hL3]
      exact hF_lt27 j hj h10
    have hFinInv : ∀ j, j < 27 → j ≠ 9 → j ≠ 10 → j ≠ 16 →
        j ≠ 17 → j ≠ 18 → j ≠ 25 → j ≠ 26 → sFin.locals j = s.locals j := by
      intro j hj h9 h10 h16 h17 h18 h25 h26
      have hFin : sFin.locals j = sL3.locals j := by
        exact hFin_of_L3 j h25 (by omega) h26 (by omega)
      rw [hFin]
      exact hL3_from_inv j hj h9 h10 h16 h17 h18
    have hl0f : sFin.locals 0 = some (.ptr db 0) :=
      (hFinInv 0 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l0
    have hl1f : sFin.locals 1 = some (.ptr dataB 0) :=
      (hFinInv 1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l1
    have hl2f : sFin.locals 2 = some (.int ⟨64, false⟩ data.length) :=
      (hFinInv 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l2
    have hl4f : sFin.locals 4 = some (.ptr outp 0) :=
      (hFinInv 4 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l4
    have hl6f : sFin.locals 6 = some (.ptr dpp 0) :=
      (hFinInv 6 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l6
    have hl7f : sFin.locals 7 = some (.ptr dsp 0) :=
      (hFinInv 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l7
    have hl8f : sFin.locals 8 = some (.ptr stp 0) :=
      (hFinInv 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l8
    have hl10f : sFin.locals 10 = some (.int ⟨64, false⟩ stF.bitPos) := by
      have hFin : sFin.locals 10 = sL3.locals 10 :=
        hFin_of_L3 10 (by decide) (by decide) (by decide) (by decide)
      have hL3 : sL3.locals 10 = sFull.locals 10 := by
        refine hL3_locFrame 10 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide
      have hF : sFull.locals 10 = sL1.locals 10 := hFull_of_L1 10 (by decide) (by decide)
      have hR : sL1.locals 10 = sRead.locals 10 :=
        hL1_of_Read 10 (by decide) (by decide) (by decide)
      rw [hFin, hL3, hF, hR, hl10R, hstF_bitPos]
    have hl11f : sFin.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)) :=
      (hFinInv 11 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l11
    have hl12f : sFin.locals 12 = some (.int ⟨64, false⟩ h.colorOffset) :=
      (hFinInv 12 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l12
    have hl13f : sFin.locals 13 = some (.int ⟨64, false⟩ h.colorEntries) :=
      (hFinInv 13 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l13
    have hl14f : sFin.locals 14 = some (.int ⟨32, false⟩ h.width) :=
      (hFinInv 14 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l14
    have hl15f : sFin.locals 15 = some (.int ⟨32, false⟩ h.height) :=
      (hFinInv 15 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l15
    have hl19f : sFin.locals 19 = some (.int ⟨8, false⟩ mcs) :=
      (hFinInv 19 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l19
    have hl20f : sFin.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex) :=
      (hFinInv 20 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l20
    have hl21f : sFin.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent) :=
      (hFinInv 21 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l21
    have hl22f : sFin.locals 22 = some (.int ⟨32, true⟩ h.interlaced) :=
      (hFinInv 22 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l22
    have hl23f : sFin.locals 23 = some (.int ⟨16, false⟩ cle) :=
      (hFinInv 23 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l23
    have hl24f : sFin.locals 24 = some (.int ⟨16, false⟩ endc) :=
      (hFinInv 24 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans inv.l24
    have hl9f : sFin.locals 9 = some (.int ⟨64, false⟩ stF.out.length) := by
      have hFin : sFin.locals 9 = sL3.locals 9 :=
        hFin_of_L3 9 (by decide) (by decide) (by decide) (by decide)
      rw [hFin, hL3_9, hstF_outLen]
    have hl16f : sFin.locals 16 = some (.int ⟨32, false⟩
        (gifCursorRunS h stF.out.length ⟨0, 0, 0⟩).2.x) := by
      have hFin : sFin.locals 16 = sL3.locals 16 :=
        hFin_of_L3 16 (by decide) (by decide) (by decide) (by decide)
      rw [hFin, hL3_16, hstF_outLen]
    have hl17f : sFin.locals 17 = some (.int ⟨32, false⟩
        (gifCursorRunS h stF.out.length ⟨0, 0, 0⟩).2.y) := by
      have hFin : sFin.locals 17 = sL3.locals 17 :=
        hFin_of_L3 17 (by decide) (by decide) (by decide) (by decide)
      rw [hFin, hL3_17, hstF_outLen]
    have hl18f : sFin.locals 18 = some (.int ⟨32, false⟩
        (gifCursorRunS h stF.out.length ⟨0, 0, 0⟩).2.pass) := by
      have hFin : sFin.locals 18 = sL3.locals 18 :=
        hFin_of_L3 18 (by decide) (by decide) (by decide) (by decide)
      rw [hFin, hL3_18, hstF_outLen]
    have hl25f : sFin.locals 25 = some (.int ⟨16, false⟩ stF.nextCode) := by
      have hFin : sFin.locals 25 = sAfterGrow.locals 25 := by
        simp [sFin, sH18, Locals.upd]
      rw [hFin, hstF_next]
      by_cases hg : growthProp
      · simp only [hg, if_true]
        by_cases hcs : st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12
        · simp [sAfterGrow, growthProp, hg, hcs, Locals.upd]
        · simp [sAfterGrow, growthProp, hg, hcs, Locals.upd]
      · simp only [hg, if_false]
        simp [sAfterGrow, hg]
        exact hL3_25
    have hl26f : sFin.locals 26 = some (.int ⟨16, false⟩ stF.oldCode) := by
      have hFin : sFin.locals 26 = sH18.locals 26 := by simp [sFin, Locals.upd]
      rw [hFin]
      have hH : sH18.locals 26 = some (.int ⟨16, false⟩ code) := by
        simpa [sH18] using
          (Locals.upd_same sAfterGrow.locals 26 (.int ⟨16, false⟩ code))
      rw [hH, hstF_old]
    have hl27f : sFin.locals 27 = some (.int ⟨8, false⟩ stF.firstChar.toNat) := by
      have hFin : sFin.locals 27 = sL3.locals 27 :=
        hFin_of_L3 27 (by decide) (by decide) (by decide) (by decide)
      rw [hFin, hL3_27, hstF_first, hfcToNat]
    have hl28f : sFin.locals 28 = some (.int ⟨32, false⟩ stF.codeSize) := by
      have hFin : sFin.locals 28 = sAfterGrow.locals 28 := by
        simp [sFin, sH18, Locals.upd]
      rw [hFin]
      by_cases hg : growthProp
      · by_cases hcs : st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12
        · simp [sAfterGrow, growthProp, hg, hcs, Locals.upd, hstF_cs, hcs]
        · simp [sAfterGrow, growthProp, hg, hcs, Locals.upd, hstF_cs, hcs,
            hL3_28]
      · simp [sAfterGrow, hg, hL3_28, hstF_cs, hg]
    have hl29f : sFin.locals 29 =
        some (.int ⟨32, true⟩ (if stF.haveOld then 1 else 0)) := by
      have hupd : sFin.locals 29 = some (.int ⟨32, true⟩ 1) := by
        simpa [sFin] using
          (Locals.upd_same sH18.locals 29 (.int ⟨32, true⟩ 1))
      rw [hupd, hstF_haveOld]
      simp
    have hl32f : sFin.locals 32 = some (.int ⟨64, false⟩ 0) := by
      have hFin : sFin.locals 32 = sL3.locals 32 :=
        hFin_of_L3 32 (by decide) (by decide) (by decide) (by decide)
      rw [hFin]; exact hL3_32
    -- assemble the final invariant
    have hInv : GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
        (gifPixels d h outNext) pblkFin sblkFin stkBlk2 stF sFin := by
      refine
        {
          mDB := hmDB_fin
          mData := hmData_fin
          mOut := hmOut_fin
          mP := hmP_fin
          mS := hmS_fin
          mStk := hmStk_fin
          memOther := by
            intro j hjDB hjData hjOut hjP hjS hjT
            rw [hFin_mem, hAfterGrow_mem j hjP hjS, hL3_memFrame j hjOut,
              hmemFull_of_ne j (by intro h; exact hjT h), hmemR]
            exact inv.memOther j hjDB hjData hjOut hjP hjS hjT
          houtb := by rw [hstF_out]
          hpm := hpm_fin
          hsm := hsm_fin
          hstk := hstackFin
          hplen := hplen_fin
          hslen := hslen_fin
          hchain := hchain_fin
          hro := ?_
          l0 := hl0f
          l1 := hl1f
          l2 := hl2f
          l4 := hl4f
          l6 := hl6f
          l7 := hl7f
          l8 := hl8f
          l9 := hl9f
          l10 := hl10f
          l11 := hl11f
          l12 := hl12f
          l13 := hl13f
          l14 := hl14f
          l15 := hl15f
          l16 := hl16f
          l17 := hl17f
          l18 := hl18f
          l19 := hl19f
          l20 := hl20f
          l21 := hl21f
          l22 := hl22f
          l23 := hl23f
          l24 := hl24f
          l25 := hl25f
          l26 := hl26f
          l27 := hl27f
          l28 := hl28f
          l29 := hl29f
          houtle := houtle_fin
          hnextle := hnextle_fin
          hnextge := hnextge_fin
          hnextbit := by
            have hbpGePlus : bp = st.bitPos + st.codeSize := hbpEq
            have hcsPos : 0 < st.codeSize := inv.hcodePos
            rw [hstF_next, hstF_bitPos]
            by_cases hg : growthProp
            · have hstar : st.nextCode + 1 ≤ endc + 1 + bp := by
                have := inv.hnextbit
                omega
              simpa [hg] using hstar
            · have hstar : st.nextCode ≤ endc + 1 + bp := by
                have := inv.hnextbit
                omega
              simpa [hg] using hstar
          hcodePos := hcodePos_fin
          hcodeGe := by
            have hcs := inv.hcodeGe
            show 3 ≤ stF.codeSize
            rw [hstF_cs]
            by_cases hg : growthProp
            · simp only [hg, if_true]
              split <;> omega
            · simp only [hg, if_false]
              exact hcs
          hcodeLe := hcodeLe_fin
          holdLt := holdLt_fin
          hold64 := hold64_fin
          hbitLe := hbitLe_fin
        }
      show sFin.ro = false
      show sH18.ro = false
      show sAfterGrow.ro = false
      by_cases hg : growthProp
      · by_cases hcs : st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12
        · simp [sAfterGrow, growthProp, hg, hcs]; exact hroL3
        · simp [sAfterGrow, growthProp, hg, hcs]; exact hroL3
      · simp [sAfterGrow, hg]
        exact hroL3
    -- assemble the statement sequence for T6 and return the witness
    have hT18 : ExS Gen.prog sAfterGrow gifLoop4T18 .normal sFin :=
      ExS.seq hH18 hH19
    have hT17 : ExS Gen.prog sL3 gifLoop4T17 .normal sFin :=
      ExS.seq hH17 hT18
    have hT16 : ExS Gen.prog sFull gifLoop4T16 .normal sFin :=
      ExS.seq hH16 hT17
    have hT15 : ExS Gen.prog sPush gifLoop4T15 .normal sFin :=
      ExS.seq hH15 hT16
    have hT14 : ExS Gen.prog s27 gifLoop4T14 .normal sFin :=
      ExS.seq hH14 hT15
    have hT13 : ExS Gen.prog s27 gifLoop4T13 .normal sFin :=
      ExS.seq hH13 hT14
    have hT12 : ExS Gen.prog sL1 gifLoop4T12 .normal sFin :=
      ExS.seq hH12 hT13
    have hT11 : ExS Gen.prog sN gifLoop4T11 .normal sFin :=
      ExS.seq hL1 hT12
    have hT10 : ExS Gen.prog s31 gifLoop4T10 .normal sFin :=
      ExS.seq hH10 hT11
    have hT9 : ExS Gen.prog sRead gifLoop4T9 .normal sFin :=
      ExS.seq hH9 hT10
    have hT8 : ExS Gen.prog sRead gifLoop4T8 .normal sFin :=
      ExS.seq hH8 hT9
    have hT7 : ExS Gen.prog sRead gifLoop4T7 .normal sFin :=
      ExS.seq hH7 hT8
    have hT6 : ExS Gen.prog sRead gifLoop4T6 .normal sFin :=
      ExS.seq hH6 hT7
    exact ⟨sFin, hT6, gifPixels d h outNext, pblkFin, sblkFin, stkBlk2, hInv⟩
  · intro hbad
    have hbadFull : ∃ b ∈ full.take (h.width * h.height - st.out.length),
        h.colorEntries ≤ b.toNat := by
      simpa [full, fc, gifNextFull] using hbad
    obtain ⟨sL, hL⟩ := hloop3raw.2.1 hbadFull
    obtain ⟨sFin, hT6⟩ := wrapRet 14 sL hL
    exact ⟨sFin, hT6⟩
  · intro hcapBad
    have hlenF : h.width * h.height - st.out.length < full.length := by
      have h1 : h.width * h.height - st.out.length < (gifNextFull stk base).length := hcapBad.1
      simpa [full, fc, gifNextFull] using h1
    have hvalidF : ∀ b ∈ full.take (h.width * h.height - st.out.length),
        b.toNat < h.colorEntries := by
      intro b hb
      exact hcapBad.2 b (by simpa [full, fc, gifNextFull] using hb)
    obtain ⟨sL, hL⟩ := hloop3raw.2.2 ⟨hlenF, hvalidF⟩
    obtain ⟨sFin, hT6⟩ := wrapRet 17 sL hL
    exact ⟨sFin, hT6⟩

/-- Invariant after a clear-code reset. -/
theorem gifLoopInv_afterClear
    (h : GifInfo) (d data : List UInt8)
    (db dataB outp dpp dsp stp mcs cle endc : Nat)
    (m0 : Mem)
    (outb pblk sblk stkblk : List UInt8) (st : GifLzwSt) (s : State)
    (inv : GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
      outb pblk sblk stkblk st s)
    (hmcs2 : 2 ≤ mcs) (hmcs8 : mcs ≤ 8)
    (hcleEq : cle = 2 ^ mcs) (hendcEq : endc = cle + 1)
    (bp : Nat) (s' : State)
    (hmem : s'.mem = s.mem) (hro' : s'.ro = s.ro)
    (hl10 : s'.locals 10 = some (.int ⟨64, false⟩ bp))
    (hl25 : s'.locals 25 = some (.int ⟨16, false⟩ (endc + 1)))
    (hl28 : s'.locals 28 = some (.int ⟨32, false⟩ (mcs + 1)))
    (hl29 : s'.locals 29 = some (.int ⟨32, true⟩ 0))
    (hframe : ∀ j, j ≠ 10 → j ≠ 25 → j ≠ 28 → j ≠ 29 →
      j < 30 → s'.locals j = s.locals j)
    (hbpLe : bp ≤ data.length * 8) :
    let st' : GifLzwSt := { st with bitPos := bp, nextCode := endc + 1, codeSize := mcs + 1, haveOld := false, dictPrefix := st.dictPrefix.take (endc + 1), dictSuffix := st.dictSuffix.take (endc + 1) };
    GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
      outb pblk sblk stkblk st' s' := by
  intro st'
  have hcle_le : cle ≤ 256 := by
    rw [hcleEq]
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmcs8
    simpa using hp
  have hendc_le : endc + 1 ≤ 4096 := by omega
  have htake_le : endc + 1 ≤ st.dictPrefix.length := by
    rw [inv.hplen]
    exact inv.hnextge
  have htake_le_s : endc + 1 ≤ st.dictSuffix.length := by
    rw [inv.hslen]
    exact inv.hnextge
  have htake_len : (st.dictPrefix.take (endc + 1)).length = endc + 1 := by
    rw [List.length_take, Nat.min_eq_left htake_le]
  have htake_len_s : (st.dictSuffix.take (endc + 1)).length = endc + 1 := by
    rw [List.length_take, Nat.min_eq_left htake_le_s]
  refine
    {
      mDB := hmem.symm ▸ inv.mDB
      mData := hmem.symm ▸ inv.mData
      mOut := hmem.symm ▸ inv.mOut
      mP := hmem.symm ▸ inv.mP
      mS := hmem.symm ▸ inv.mS
      mStk := hmem.symm ▸ inv.mStk
      memOther := by
        intro j hjDB hjData hjOut hjP hjS hjT
        rw [hmem]
        exact inv.memOther j hjDB hjData hjOut hjP hjS hjT
      houtb := inv.houtb
      hpm := gifPrefixMem_take pblk st.dictPrefix (endc + 1) inv.hpm
      hsm := gifSuffixMem_take sblk st.dictSuffix (endc + 1) inv.hsm
      hstk := inv.hstk
      hplen := htake_len
      hslen := htake_len_s
      hchain := by
        intro j hj hjlt
        have hjlt' : j < st.dictPrefix.length := by
          have hle : (st.dictPrefix.take (endc + 1)).length ≤
              st.dictPrefix.length := by
            rw [List.length_take]
            exact Nat.min_le_right _ _
          exact Nat.lt_of_lt_of_le hjlt hle
        have hltEnd : j < endc + 1 := by
          have hle : (st.dictPrefix.take (endc + 1)).length ≤ endc + 1 := by
            rw [List.length_take]
            exact Nat.min_le_left _ _
          exact Nat.lt_of_lt_of_le hjlt hle
        have hget : (st.dictPrefix.take (endc + 1)).getD j 0 =
            st.dictPrefix.getD j 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          rw [List.getElem?_take]
          simp [hltEnd]
        rw [hget]
        exact inv.hchain j hj hjlt'
      hro := hro'.trans inv.hro
      l0 := (hframe 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l0
      l1 := (hframe 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l1
      l2 := (hframe 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l2
      l4 := (hframe 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l4
      l6 := (hframe 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l6
      l7 := (hframe 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l7
      l8 := (hframe 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l8
      l9 := (hframe 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l9
      l10 := hl10
      l11 := (hframe 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l11
      l12 := (hframe 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l12
      l13 := (hframe 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l13
      l14 := (hframe 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l14
      l15 := (hframe 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l15
      l16 := (hframe 16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l16
      l17 := (hframe 17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l17
      l18 := (hframe 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l18
      l19 := (hframe 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l19
      l20 := (hframe 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l20
      l21 := (hframe 21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l21
      l22 := (hframe 22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l22
      l23 := (hframe 23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l23
      l24 := (hframe 24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l24
      l25 := hl25
      l26 := (hframe 26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l26
      l27 := (hframe 27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.l27
      l28 := hl28
      l29 := hl29
      houtle := inv.houtle
      hnextle := by
        have hnext : st'.nextCode = endc + 1 := rfl
        rw [hnext]
        exact hendc_le
      hnextge := Nat.le_refl _
      hnextbit := by
        have hnext : st'.nextCode = endc + 1 := rfl
        have hbit : st'.bitPos = bp := rfl
        rw [hnext, hbit]
        omega
      hcodePos := by
        have hcs : st'.codeSize = mcs + 1 := rfl
        rw [hcs]
        omega
      hcodeGe := by
        have hcs : st'.codeSize = mcs + 1 := rfl
        rw [hcs]
        omega
      hcodeLe := by
        have hcs : st'.codeSize = mcs + 1 := rfl
        rw [hcs]
        omega
      holdLt := by
        have hold : st'.haveOld = false := rfl
        simp [hold]
      hold64 := inv.hold64
      hbitLe := hbpLe
    }

/-- One successful iteration that takes the clear-code branch (ends with `continue`). -/
private theorem gifLoop4_clear_exs
    (h : GifInfo) (d data : List UInt8)
    (db dataB outp dpp dsp stp mcs cle endc outSize : Nat)
    (hw : 0 < h.width)
    (houtSize : h.outputSize = 4 * (h.width * h.height))
    (houtN : outSize = h.width * h.height)
    (hinter : h.interlaced = 0 ∨ h.interlaced = 1)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1)
    (htrans : h.transparentIndex < 256)
    (hwidth : h.width < 65536) (hheight : h.height < 65536)
    (hcol64 : h.colorOffset + h.colorEntries * 3 < 18446744073709551616)
    (hcolpal : h.colorOffset + h.colorEntries * 3 ≤ d.length)
    (hdataSafe : data.length * 8 + 16 < 18446744073709551616)
    (hne : GifBasesDistinct db dataB outp dpp dsp stp)
    (hmcs2 : 2 ≤ mcs) (hmcs8 : mcs ≤ 8)
    (hcleEq : cle = 2 ^ mcs) (hendcEq : endc = cle + 1)
    (m0 : Mem)
    (outb pblk sblk stkblk : List UInt8) (st : GifLzwSt) (s : State)
    (inv : GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
      outb pblk sblk stkblk st s)
    (hlen : st.out.length < outSize)
    (code bp : Nat)
    (hread : gifReadCode data st.bitPos st.codeSize = some (code, bp))
    (hcodeEq : code = cle) :
    let stC : GifLzwSt := { st with bitPos := bp, nextCode := endc + 1, codeSize := mcs + 1, haveOld := false, dictPrefix := st.dictPrefix.take (endc + 1), dictSuffix := st.dictSuffix.take (endc + 1) };
    ∃ sFin, ExS Gen.prog s gifLoop4Body .cont sFin ∧
      GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
        outb pblk sblk stkblk stC sFin := by
  intro stC
  have hrd := gifReadCode_some data st.bitPos st.codeSize code bp hread
  rcases hrd with ⟨hcs0ne, hcs12, hbitLe, hbpEq, _⟩
  have hcle_le256 : cle ≤ 256 := by
    rw [hcleEq]
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmcs8
    simpa using hp
  have hcleLt : cle < 65536 := by omega
  have hendcLt : endc < 65536 := by omega
  have hguardBody : EvE Gen.prog s (iteCond gifLoop4Body) (boolVal true) := by
    have hg := gifLoop4_guard_evE s st.out.length (h.width * h.height) inv.l9 inv.l11
    have hlt : st.out.length < h.width * h.height := by omega
    simpa [show decide (st.out.length < h.width * h.height) = true from
      decide_eq_true hlt] using hg
  have hOut := gifLoop4_head_exs h d data db dataB outp dpp dsp stp mcs cle endc outSize
    hw houtSize houtN hinter hhas htrans hwidth hheight hcol64 hcolpal hdataSafe hne
    hmcs2 hmcs8 hcleEq hendcEq m0 outb pblk sblk stkblk st s inv code bp hread
    gifLoop4T6 .cont (fun sFin =>
      GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
        outb pblk sblk stkblk stC sFin)
    (by
      intro sRead hmemR hroR h10R h30R h32R hframeR
      have h19R : sRead.locals 19 = some (.int ⟨8, false⟩ mcs) :=
        (hframeR 19 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans inv.l19
      have h23R : sRead.locals 23 = some (.int ⟨16, false⟩ cle) :=
        (hframeR 23 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans inv.l23
      have h24R : sRead.locals 24 = some (.int ⟨16, false⟩ endc) :=
        (hframeR 24 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans inv.l24
      have hcodeLt : code < 65536 := by rw [hcodeEq]; exact hcleLt
      have hcondClear : EvE Gen.prog sRead
          (.bin .eq (some ⟨32, true⟩)
            (.cast ⟨32, true⟩ (.var 30))
            (.cast ⟨32, true⟩ (.var 23))) (boolVal true) := by
        have h30c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 30))
            (.int ⟨32, true⟩ code) :=
          EvE.cast (EvE.var (p := Gen.prog) h30R) (gif_cast_u16_i32 code hcodeLt)
        have h23c : EvE Gen.prog sRead (.cast ⟨32, true⟩ (.var 23))
            (.int ⟨32, true⟩ cle) :=
          EvE.cast (EvE.var (p := Gen.prog) h23R) (gif_cast_u16_i32 cle hcleLt)
        have h := EvE.bin h30c h23c (gif_bin_i32_eq_small code cle (by omega) (by omega))
        have hd : decide (code = cle) = true := decide_eq_true hcodeEq
        simpa [hd] using h
      let sC1 : State :=
        { sRead with locals := sRead.locals.upd 25 (.int ⟨16, false⟩ (endc + 1)) }
      have hset25 : ExS Gen.prog sRead
          (.set 25 (.cast ⟨16, false⟩
            (.bin .add (some ⟨32, false⟩)
              (.cast ⟨32, false⟩ (.var 24))
              (.const (.int ⟨32, false⟩ 1))))) .normal sC1 := by
        have h24c : EvE Gen.prog sRead (.cast ⟨32, false⟩ (.var 24))
            (.int ⟨32, false⟩ endc) :=
          EvE.cast (EvE.var (p := Gen.prog) h24R) (gif_cast_u16_u32 endc hendcLt)
        have hadd := EvE.bin h24c
          (EvE.const (p := Gen.prog) (s := sRead) (.int ⟨32, false⟩ 1))
          (gif_bin_u32_add endc 1 (by omega))
        have hcast := EvE.cast hadd (cast_u32_u16_small (endc + 1) (by omega))
        exact ExS.set hcast
      let sC2 : State :=
        { sC1 with locals := sC1.locals.upd 28 (.int ⟨32, false⟩ (mcs + 1)) }
      have hset28 : ExS Gen.prog sC1
          (.set 28 (.bin .add (some ⟨32, false⟩)
            (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 1)))) .normal sC2 := by
        have h19c : EvE Gen.prog sC1 (.cast ⟨32, false⟩ (.var 19))
            (.int ⟨32, false⟩ mcs) :=
          EvE.cast (EvE.var (p := Gen.prog) h19R) (gif_cast_u8_u32 mcs (by omega))
        have hadd := EvE.bin h19c
          (EvE.const (p := Gen.prog) (s := sC1) (.int ⟨32, false⟩ 1))
          (gif_bin_u32_add mcs 1 (by omega))
        exact ExS.set hadd
      let sC3 : State :=
        { sC2 with locals := sC2.locals.upd 29 (.int ⟨32, true⟩ 0) }
      have hset29 : ExS Gen.prog sC2
          (.set 29 (.const (.int ⟨32, true⟩ 0))) .normal sC3 := by
        exact ExS.set (EvE.const (p := Gen.prog) (s := sC2) (.int ⟨32, true⟩ 0))
      have hClear0 : ExS Gen.prog sRead gifLoop4Clear0 .cont sC3 := by
        refine ExS.seq hset25 ?_
        refine ExS.seq hset28 ?_
        refine ExS.seq hset29 ?_
        exact ExS_cont_top (p := Gen.prog) (s := sC3)
      have hClearIte : ExS Gen.prog sRead (stmtHd gifLoop4T6) .cont sC3 := by
        refine ExS.ite hcondClear (truthy_boolVal true) ?_
        exact hClear0
      have hT6 : ExS Gen.prog sRead gifLoop4T6 .cont sC3 :=
        ExS_seq_cont_top hClearIte
      have hmemC : sC3.mem = s.mem := by
        simpa [sC3, sC2, sC1] using hmemR
      have hroC : sC3.ro = s.ro := by
        simpa [sC3, sC2, sC1] using hroR
      have h10C : sC3.locals 10 = some (.int ⟨64, false⟩ bp) := by
        simpa [sC3, sC2, sC1, Locals.upd] using h10R
      have h25C : sC3.locals 25 = some (.int ⟨16, false⟩ (endc + 1)) := by
        simpa [sC3, sC2, sC1, Locals.upd] using
          (Locals.upd_same sRead.locals 25 (.int ⟨16, false⟩ (endc + 1)))
      have h28C : sC3.locals 28 = some (.int ⟨32, false⟩ (mcs + 1)) := by
        simpa [sC3, sC2, sC1, Locals.upd] using
          (Locals.upd_same sC1.locals 28 (.int ⟨32, false⟩ (mcs + 1)))
      have h29C : sC3.locals 29 = some (.int ⟨32, true⟩ 0) := by
        simpa [sC3] using (Locals.upd_same sC2.locals 29 (.int ⟨32, true⟩ 0))
      have hframeC : ∀ j, j ≠ 10 → j ≠ 25 → j ≠ 28 → j ≠ 29 →
          j < 30 → sC3.locals j = s.locals j := by
        intro j hj10 hj25 hj28 hj29 hjlt30
        have h29 : sC3.locals j = sC2.locals j := by
          simpa [sC3, Locals.upd, hj29] using
            (Locals.upd_ne sC2.locals (.int ⟨32, true⟩ 0) (i := 29) (j := j) hj29)
        have h28' : sC2.locals j = sC1.locals j := by
          simpa [sC2, Locals.upd, hj28] using
            (Locals.upd_ne sC1.locals (.int ⟨32, false⟩ (mcs + 1)) (i := 28) (j := j) hj28)
        have h25' : sC1.locals j = sRead.locals j := by
          simpa [sC1, Locals.upd, hj25] using
            (Locals.upd_ne sRead.locals (.int ⟨16, false⟩ (endc + 1)) (i := 25) (j := j) hj25)
        have hC3R : sC3.locals j = sRead.locals j :=
          h29.trans (h28'.trans h25')
        have hj32 : j ≠ 32 := by omega
        have hR := hframeR j hj10 (by omega) hj32 (by omega) (by omega) (by omega)
          (by omega) (by omega)
        exact hC3R.trans hR
      have hbpLe : bp ≤ data.length * 8 := by
        rw [hbpEq]
        exact hbitLe
      have hinvC := gifLoopInv_afterClear h d data db dataB outp dpp dsp stp mcs cle endc m0
        outb pblk sblk stkblk st s inv hmcs2 hmcs8 hcleEq hendcEq bp sC3
        hmemC hroC h10C h25C h28C h29C hframeC hbpLe
      exact ⟨sC3, hT6, hinvC⟩)
  obtain ⟨sFin, hT0, hinvFin⟩ := hOut
  have hbody : ExS Gen.prog s gifLoop4Body .cont sFin := by
    change ExS Gen.prog s
      (.ite (iteCond gifLoop4Body) (iteThen gifLoop4Body) (iteElse gifLoop4Body))
      .cont sFin
    refine ExS.ite hguardBody (truthy_boolVal true) ?_
    change ExS Gen.prog s gifLoop4T0 .cont sFin
    exact hT0
  exact ⟨sFin, hbody, hinvFin⟩

private theorem gif_bin_u32_shl_i32 (k : Nat) (hk : k < 32)
    (hk2 : k < 2147483648) :
    evalBin .shl (some ⟨32, false⟩) (.int ⟨32, false⟩ 1) (.int ⟨32, true⟩ k) =
      .ok (.int ⟨32, false⟩ (2 ^ k)) := by
  have hpow : 2 ^ k < 4294967296 := by
    have h := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
    simpa using h
  simp [evalBin, evalBinInt, binInt, intOf, IntTy.u32, isPtr, ptrEq, C.guard,
    toInt_i32_small hk2, hk,
    show (k : Int) < 32 by omega,
    Int.ofNat_lt.mpr (show k < 32 by omega),
    show (⟨32, false⟩ : IntTy).modulus = 4294967296 from rfl,
    Nat.mod_eq_of_lt hpow]

private theorem gif_info_load_u8 (h : GifInfo) (s : State) (b off v : Nat)
    (hl3 : s.locals 3 = some (.ptr b 0))
    (hm : s.mem b = some (gifInfoBlock h))
    (ho : off + 1 ≤ 40)
    (hv : byteAt (gifInfoBlock h) off = v) :
    EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 3) off))
      (.int ⟨8, false⟩ v) := by
  have hlen : (gifInfoBlock h).length = 40 := gifInfoBlock_length h
  have hp : EvE Gen.prog s (.field (.var 3) off) (.ptr b off) :=
    EvE.field (EvE.var hl3)
      (by simpa using ptrAddN_ok (m := s.mem) hm (by omega : 0 + off ≤ (gifInfoBlock h).length))
  exact EvE.load hp (gif_load_u8 s.mem b off v (gifInfoBlock h) hm (by omega) hv)

private theorem gif_info_load_u16 (h : GifInfo) (s : State) (b off v : Nat)
    (hl3 : s.locals 3 = some (.ptr b 0))
    (hm : s.mem b = some (gifInfoBlock h))
    (ho : off + 2 ≤ 40)
    (hsl : ((gifInfoBlock h).drop off).take 2 = encodeLE 2 v)
    (hv : v < 65536) :
    EvE Gen.prog s (.load (.int ⟨16, false⟩) (.field (.var 3) off))
      (.int ⟨16, false⟩ v) := by
  have hlen : (gifInfoBlock h).length = 40 := gifInfoBlock_length h
  have hp : EvE Gen.prog s (.field (.var 3) off) (.ptr b off) :=
    EvE.field (EvE.var hl3)
      (by simpa using ptrAddN_ok (m := s.mem) hm (by omega : 0 + off ≤ (gifInfoBlock h).length))
  exact EvE.load hp (gif_load_u16 s.mem b off v (gifInfoBlock h) hm (by omega) hsl hv)

private theorem gif_info_load_u64 (h : GifInfo) (s : State) (b off v : Nat)
    (hl3 : s.locals 3 = some (.ptr b 0))
    (hm : s.mem b = some (gifInfoBlock h))
    (ho : off + 8 ≤ 40)
    (hsl : ((gifInfoBlock h).drop off).take 8 = encodeLE 8 v)
    (hv : v < 18446744073709551616) :
    EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 3) off))
      (.int ⟨64, false⟩ v) := by
  have hlen : (gifInfoBlock h).length = 40 := gifInfoBlock_length h
  have hp : EvE Gen.prog s (.field (.var 3) off) (.ptr b off) :=
    EvE.field (EvE.var hl3)
      (by simpa using ptrAddN_ok (m := s.mem) hm (by omega : 0 + off ≤ (gifInfoBlock h).length))
  exact EvE.load hp (gif_load_u64 s.mem b off v (gifInfoBlock h) hm (by omega) hsl hv)

/-- Loop-4 refinement on the success path: any terminating `gifLzwLoop`
    run from a state satisfying `GifLoopInv` is matched by
    `Gen.ni_gif_decode_into_loop4`. -/
private theorem gifLoop4_ok_exs
    (h : GifInfo) (d data : List UInt8)
    (db dataB outp dpp dsp stp mcs cle endc outSize : Nat)
    (hw : 0 < h.width)
    (houtSize : h.outputSize = 4 * (h.width * h.height))
    (houtN : outSize = h.width * h.height)
    (hinter : h.interlaced = 0 ∨ h.interlaced = 1)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1)
    (htrans : h.transparentIndex < 256)
    (hwidth : h.width < 65536) (hheight : h.height < 65536)
    (hcol64 : h.colorOffset + h.colorEntries * 3 < 18446744073709551616)
    (hcolpal : h.colorOffset + h.colorEntries * 3 ≤ d.length)
    (hdataSafe : data.length * 8 + 16 < 18446744073709551616)
    (hne : GifBasesDistinct db dataB outp dpp dsp stp)
    (hmcs2 : 2 ≤ mcs) (hmcs8 : mcs ≤ 8)
    (hcleEq : cle = 2 ^ mcs) (hendcEq : endc = cle + 1)
    (m0 : Mem) :
    ∀ (fuel : Nat) (outb pblk sblk stkblk : List UInt8) (st : GifLzwSt) (s : State)
      (out : List Nat),
      GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
        outb pblk sblk stkblk st s →
      (∀ idx ∈ out, idx < h.colorEntries) →
      gifLzwLoop data mcs cle endc outSize fuel st = .ok out →
      ∃ sFin outb' pblk' sblk' stkblk' stF,
        ExS Gen.prog s Gen.ni_gif_decode_into_loop4 .normal sFin ∧
        GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
          outb' pblk' sblk' stkblk' stF sFin ∧
        stF.out = out ∧ out.length = outSize := by
  intro fuel
  induction fuel with
  | zero =>
      intro outb pblk sblk stkblk st s out inv hcolor hspec
      simp [gifLzwLoop] at hspec
  | succ fuel ih =>
      intro outb pblk sblk stkblk st s out inv hcolor hspec
      by_cases hlen : st.out.length < outSize
      · cases hread : gifReadCode data st.bitPos st.codeSize with
        | none =>
            simp [gifLzwLoop, hlen, hread] at hspec
        | some pr =>
            obtain ⟨code, bp⟩ := pr
            by_cases hcle : code = cle
            · -- clear code: reset dictionary and continue
              let stC : GifLzwSt :=
                { st with bitPos := bp, nextCode := endc + 1, codeSize := mcs + 1, haveOld := false, dictPrefix := st.dictPrefix.take (endc + 1), dictSuffix := st.dictSuffix.take (endc + 1) }
              have hspecC : gifLzwLoop data mcs cle endc outSize fuel stC = .ok out := by
                have hh := hspec
                simp [gifLzwLoop, hlen, hread, hcle] at hh
                simpa [stC] using hh
              obtain ⟨sFin, hBody, hInvC⟩ :=
                gifLoop4_clear_exs h d data db dataB outp dpp dsp stp mcs cle endc outSize
                  hw houtSize houtN hinter hhas htrans hwidth hheight hcol64 hcolpal hdataSafe
                  hne hmcs2 hmcs8 hcleEq hendcEq m0 outb pblk sblk stkblk st s inv hlen code bp
                  hread hcle
              obtain ⟨sEnd, ob', pb', sb', tb', stF, hLoop, hInvF, hOutEq, hOutLen⟩ :=
                ih outb pblk sblk stkblk stC sFin out hInvC hcolor hspecC
              exact ⟨sEnd, ob', pb', sb', tb', stF,
                ExS.loop_next hBody (Or.inr rfl) ExS.skip hLoop, hInvF, hOutEq, hOutLen⟩
            · by_cases hend : code = endc
              · subst code
                have hne : ¬ (st.out.length = outSize) := by omega
                simp [gifLzwLoop, hlen, hread, hcle, hne] at hspec
              · by_cases hbad : st.nextCode < code ∨
                    (code = st.nextCode ∧ st.haveOld = false)
                · simp [gifLzwLoop, hlen, hread, hcle, hend, hbad] at hspec
                · have hltFalse : ¬ (st.nextCode < code) := fun hlt => hbad (Or.inl hlt)
                  have hbad2 : ¬ (code = st.nextCode ∧ st.haveOld = false) :=
                    fun hcon => hbad (Or.inr hcon)
                  have hvalid : ¬ (code > st.nextCode ∨
                      (code = st.nextCode ∧ st.haveOld = false)) := by
                    intro hv
                    apply hbad
                    rcases hv with h1 | h2
                    · exact Or.inl h1
                    · exact Or.inr h2
                  let stack0 : List UInt8 :=
                    if code = st.nextCode then [st.firstChar] else []
                  let code0 : Nat := if code = st.nextCode then st.oldCode else code
                  cases hwalk : gifWalk st.dictPrefix st.dictSuffix st.nextCode cle
                      (data.length * 8 + outSize + 1) code0 stack0 with
                  | error e =>
                      simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, hltFalse, hbad2,
                        stack0, code0, hwalk] at hspec
                  | ok res =>
                      obtain ⟨stk, base⟩ := res
                      by_cases hstk : 4096 ≤ stk.length
                      · simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, hltFalse, hbad2,
                          stack0, code0, hwalk, hstk] at hspec
                      · by_cases hcap : outSize < st.out.length + (stk.length + 1)
                        · simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, hltFalse, hbad2,
                            stack0, code0, hwalk, hstk, hcap] at hspec
                        · let fc : UInt8 := gifNextFirst base
                          let full : List UInt8 := fc :: stk
                          let outN : List Nat := st.out ++ full.map (fun b => b.toNat)
                          let stRec : GifLzwSt :=
                            if st.haveOld ∧ st.nextCode < 4096 then
                              { bitPos := bp, codeSize := (if st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12 then st.codeSize + 1 else st.codeSize), dictPrefix := st.dictPrefix ++ [st.oldCode], dictSuffix := st.dictSuffix ++ [fc], oldCode := code, firstChar := fc, nextCode := st.nextCode + 1, haveOld := true, out := outN }
                            else
                              { bitPos := bp, codeSize := st.codeSize, dictPrefix := st.dictPrefix, dictSuffix := st.dictSuffix, oldCode := code, firstChar := fc, nextCode := st.nextCode, haveOld := true, out := outN }
                          have hspecRec : gifLzwLoop data mcs cle endc outSize fuel stRec = .ok out := by
                            by_cases hg : st.haveOld = true ∧ st.nextCode < 4096
                            · have hh := hspec
                              simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, hltFalse,
                                hbad2, stack0, code0, hwalk, hstk, hcap, hg] at hh
                              simpa [stRec, fc, full, outN, gifNextFirst, UInt8.toNat_ofNat,
                                hg] using hh
                            · have hh := hspec
                              simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, hltFalse,
                                hbad2, stack0, code0, hwalk, hstk, hcap, hg] at hh
                              simpa [stRec, fc, full, outN, gifNextFirst, UInt8.toNat_ofNat,
                                hg] using hh
                          have hstRecEq : stRec = gifNextSt st code bp stk base := by
                            unfold stRec gifNextSt gifNextOut
                            dsimp only
                            by_cases hg : st.haveOld ∧ st.nextCode < 4096
                            · rcases hg with ⟨hho, hlt⟩
                              simp [hho, hlt, gifNextFull, gifNextFirst, fc, full, outN]
                            · rw [if_neg hg, if_neg hg]
                              simp [gifNextFull, gifNextFirst, fc, full, outN]
                          have hspecF : gifLzwLoop data mcs cle endc outSize fuel
                              (gifNextSt st code bp stk base) = .ok out := by
                            rw [← hstRecEq]
                            exact hspecRec
                          have hstOut : (gifNextSt st code bp stk base).out =
                              st.out ++ (gifNextFull stk base).map (fun b => b.toNat) := by
                            unfold gifNextSt gifNextOut
                            dsimp only
                            split <;> rfl
                          obtain ⟨tail, htail⟩ :=
                            gifLzwLoop_prefix data mcs cle endc outSize fuel
                              (gifNextSt st code bp stk base) out hspecF
                          have hmemfull : ∀ b ∈ gifNextFull stk base,
                              b.toNat < h.colorEntries := by
                            intro b hb
                            apply hcolor b.toNat
                            rw [htail, hstOut]
                            exact List.mem_append_left _ <|
                              List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
                          have hstkLt : stk.length < 4096 := by omega
                          have hcap' : st.out.length + (gifNextFull stk base).length ≤ outSize := by
                            have hlenfull : (gifNextFull stk base).length = stk.length + 1 := by
                              simp [gifNextFull]
                            rw [hlenfull]
                            omega
                          obtain ⟨sFin, hBodySeq, hP⟩ :=
                            gifLoop4_head_exs h d data db dataB outp dpp dsp stp mcs cle endc
                              outSize hw houtSize houtN hinter hhas htrans hwidth hheight
                              hcol64 hcolpal hdataSafe hne hmcs2 hmcs8 hcleEq hendcEq m0
                              outb pblk sblk stkblk st s inv code bp hread gifLoop4T6 .normal
                              (fun sFin =>
                                ∃ ob' pb' sb' tb',
                                  GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
                                    ob' pb' sb' tb' (gifNextSt st code bp stk base) sFin)
                              (by
                                intro sRead hmemR hroR h10R h30R h32R hframeR
                                obtain ⟨sF, hT6, ob', pb', sb', tb', hInvE⟩ :=
                                  (gifLoop4_emit_exs h d data db dataB outp dpp dsp stp
                                    mcs cle endc outSize hw houtSize houtN hinter hhas
                                    htrans hwidth hheight hcol64 hcolpal hdataSafe hne
                                    hmcs2 hmcs8 hcleEq hendcEq m0 outb pblk sblk stkblk st s inv
                                    sRead code bp hmemR hroR h10R h30R h32R hframeR hread
                                    (fun heq => hcle heq) (fun heq => hend heq) hvalid
                                    stk base hwalk hstkLt).1 hcap' hmemfull
                                exact ⟨sF, hT6, ob', pb', sb', tb', hInvE⟩)
                          obtain ⟨ob', pb', sb', tb', hInvF⟩ := hP
                          have hguardTrue : EvE Gen.prog s (iteCond gifLoop4Body)
                              (boolVal true) := by
                            have hg := gifLoop4_guard_evE s st.out.length
                              (h.width * h.height) inv.l9 inv.l11
                            have hlt : st.out.length < h.width * h.height := by omega
                            simpa [show decide (st.out.length < h.width * h.height) = true
                              from decide_eq_true hlt] using hg
                          have hBody : ExS Gen.prog s gifLoop4Body .normal sFin := by
                            change ExS Gen.prog s
                              (.ite (iteCond gifLoop4Body) (iteThen gifLoop4Body)
                                (iteElse gifLoop4Body)) .normal sFin
                            refine ExS.ite hguardTrue (truthy_boolVal true) ?_
                            change ExS Gen.prog s gifLoop4T0 .normal sFin
                            exact hBodySeq
                          obtain ⟨sEnd, ob2, pb2, sb2, tb2, stF, hLoop, hInv2, hOutEq, hOutLen⟩ :=
                            ih ob' pb' sb' tb' (gifNextSt st code bp stk base) sFin out
                              hInvF hcolor hspecF
                          exact ⟨sEnd, ob2, pb2, sb2, tb2, stF,
                            ExS.loop_next hBody (Or.inl rfl) ExS.skip hLoop,
                            hInv2, hOutEq, hOutLen⟩
      · -- output full: loop exits normally
        have heq : st.out = out := by
          have hh := hspec
          simpa [gifLzwLoop, hlen] using hh
        have houtLen : out.length = outSize := by
          have hle : out.length ≤ outSize := by
            rw [← heq]
            have := inv.houtle
            rw [houtN]
            exact this
          have hge : outSize ≤ out.length := by
            rw [← heq]
            omega
          omega
        have hgeN : h.width * h.height ≤ st.out.length := by
          rw [← houtN]
          omega
        have hLoop : ExS Gen.prog s Gen.ni_gif_decode_into_loop4 .normal s :=
          gifLoop4_exit_exs s st.out.length (h.width * h.height) inv.l9 inv.l11 hgeN
        exact ⟨s, outb, pblk, sblk, stkblk, st, hLoop, inv, heq, houtLen⟩

/-- Loop-4 error refinement: a non-terminating `gifLzwLoop` run from a
    reachable invariant state is matched by `Gen.ni_gif_decode_into_loop4`.
    Because the C decoder checks palette indices while emitting, a palette
    failure (code 14) can take precedence over a later stream error; the
    statement therefore returns either the exact spec error (code 13 via the
    epilogue, or an in-loop return) or the earlier palette code 14. -/
private theorem gifLoop4_err_exs
    (h : GifInfo) (d data : List UInt8)
    (db dataB outp dpp dsp stp mcs cle endc outSize : Nat)
    (hw : 0 < h.width)
    (houtSize : h.outputSize = 4 * (h.width * h.height))
    (houtN : outSize = h.width * h.height)
    (hinter : h.interlaced = 0 ∨ h.interlaced = 1)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1)
    (htrans : h.transparentIndex < 256)
    (hwidth : h.width < 65536) (hheight : h.height < 65536)
    (hcol64 : h.colorOffset + h.colorEntries * 3 < 18446744073709551616)
    (hcolpal : h.colorOffset + h.colorEntries * 3 ≤ d.length)
    (hdataSafe : data.length * 8 + 16 < 18446744073709551616)
    (hne : GifBasesDistinct db dataB outp dpp dsp stp)
    (hmcs2 : 2 ≤ mcs) (hmcs8 : mcs ≤ 8)
    (hcleEq : cle = 2 ^ mcs) (hendcEq : endc = cle + 1)
    (m0 : Mem) (hNpos : 0 < outSize) :
    ∀ (fuel t : Nat) (outb pblk sblk stkblk : List UInt8) (st : GifLzwSt)
      (s : State) (e : Nat),
      GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
        outb pblk sblk stkblk st s →
      fuel + t = data.length * 8 + outSize + 1 →
      3 * t ≤ st.bitPos →
      st.nextCode ≤ endc + 1 + t →
      gifLzwLoop data mcs cle endc outSize fuel st = .error e →
      ((e = 13) ∧ ∃ sFin k,
          ExS Gen.prog s Gen.ni_gif_decode_into_loop4 .normal sFin ∧
          sFin.locals 9 = some (.int ⟨64, false⟩ k) ∧
          sFin.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)) ∧
          k < h.width * h.height)
      ∨ ((e ≠ 13) ∧ ∃ sFin,
          ExS Gen.prog s Gen.ni_gif_decode_into_loop4
            (.ret (some (.int ⟨32, true⟩ e))) sFin)
      ∨ (∃ sFin,
          ExS Gen.prog s Gen.ni_gif_decode_into_loop4
            (.ret (some (.int ⟨32, true⟩ 14))) sFin) := by
  intro fuel
  induction fuel with
  | zero =>
      intro t outb pblk sblk stkblk st s e inv hfuelF hsteps hnextT hspec
      have hb := inv.hbitLe
      have hpos := hNpos
      omega
  | succ fuel ih =>
      intro t outb pblk sblk stkblk st s e inv hfuelF hsteps hnextT hspec
      by_cases hlen : st.out.length < outSize
      · cases hread : gifReadCode data st.bitPos st.codeSize with
        | none =>
            have he12 : e = 12 := by
              have hh := hspec
              simp [gifLzwLoop, hlen, hread] at hh
              exact hh.symm
            have hres := gifLoop4_readFail_exs h d data db dataB outp dpp dsp stp
              mcs cle endc outSize m0 outb pblk sblk stkblk st s houtN hdataSafe inv
              hlen hread
            have hres' : ∃ sFin, ExS Gen.prog s Gen.ni_gif_decode_into_loop4
                (.ret (some (.int ⟨32, true⟩ e))) sFin := by
              simpa [he12] using hres
            exact Or.inr (Or.inl ⟨by omega, hres'⟩)
        | some pr =>
            obtain ⟨code, bp⟩ := pr
            by_cases hcle : code = cle
            · -- clear code: reset dictionary and recurse
              let stC : GifLzwSt := { st with bitPos := bp, nextCode := endc + 1, codeSize := mcs + 1, haveOld := false, dictPrefix := st.dictPrefix.take (endc + 1), dictSuffix := st.dictSuffix.take (endc + 1) }
              have hspecC : gifLzwLoop data mcs cle endc outSize fuel stC = .error e := by
                have hh := hspec
                simp [gifLzwLoop, hlen, hread, hcle] at hh
                simpa [stC] using hh
              obtain ⟨sFinC, hBody, hInvC⟩ :=
                gifLoop4_clear_exs h d data db dataB outp dpp dsp stp mcs cle endc outSize
                  hw houtSize houtN hinter hhas htrans hwidth hheight hcol64 hcolpal hdataSafe
                  hne hmcs2 hmcs8 hcleEq hendcEq m0 outb pblk sblk stkblk st s inv hlen code bp
                  hread hcle
              have hrd := gifReadCode_some data st.bitPos st.codeSize code bp hread
              rcases hrd with ⟨hcs0ne, hcs12, hbitLe, hbpEq, hcodeMod⟩
              have hfuelF' : fuel + (t + 1) = data.length * 8 + outSize + 1 := by omega
              have hsteps' : 3 * (t + 1) ≤ stC.bitPos := by
                show 3 * (t + 1) ≤ bp
                have hge := inv.hcodeGe
                omega
              have hnextT' : stC.nextCode ≤ endc + 1 + (t + 1) := by
                show endc + 1 ≤ endc + 1 + (t + 1)
                omega
              have hres := ih (t + 1) outb pblk sblk stkblk stC sFinC e hInvC
                hfuelF' hsteps' hnextT' hspecC
              rcases hres with ⟨he13, sEnd, k, hLoop, h9, h11, hltN⟩
                | ⟨hne13, sEnd, hLoop⟩ | ⟨sEnd, hLoop⟩
              · refine Or.inl ⟨he13, sEnd, k, ?_, h9, h11, hltN⟩
                exact ExS.loop_next hBody (Or.inr rfl) ExS.skip hLoop
              · refine Or.inr (Or.inl ⟨hne13, sEnd, ?_⟩)
                exact ExS.loop_next hBody (Or.inr rfl) ExS.skip hLoop
              · refine Or.inr (Or.inr ⟨sEnd, ?_⟩)
                exact ExS.loop_next hBody (Or.inr rfl) ExS.skip hLoop
            · by_cases hend : code = endc
              · -- end code: break out of loop; epilogue returns 13
                have hneLen : ¬ (st.out.length = outSize) := by omega
                have hcleEnd : ¬ (endc = cle) := by omega
                have he13 : e = 13 := by
                  have hh := hspec
                  simp [gifLzwLoop, hlen, hread, hcle, hend, hcleEnd, hneLen] at hh
                  exact hh.symm
                have hcodeNeCle : code ≠ cle := hcle
                obtain ⟨sFin, hBodySeq, hP⟩ :=
                  gifLoop4_head_exs h d data db dataB outp dpp dsp stp mcs cle endc outSize
                    hw houtSize houtN hinter hhas htrans hwidth hheight hcol64 hcolpal hdataSafe
                    hne hmcs2 hmcs8 hcleEq hendcEq m0 outb pblk sblk stkblk st s inv code bp
                    hread gifLoop4T6 .brk
                    (fun sF => sF.locals 9 = some (.int ⟨64, false⟩ st.out.length) ∧
                      sF.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)))
                    (by
                      intro sRead hmemR hroR h10R h30R h32R hframeR
                      have hstop := gifLoop4_stop_exs h d data db dataB outp dpp dsp stp
                        mcs cle endc outSize m0 outb pblk sblk stkblk st s inv hmcs2 hmcs8
                        hcleEq hendcEq sRead code bp hframeR h30R hread hcodeNeCle
                      have hEx := hstop.1 hend
                      refine ⟨sRead, hEx, ?_, ?_⟩
                      · exact (hframeR 9 (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide)).trans inv.l9
                      · exact (hframeR 11 (by decide) (by decide) (by decide) (by decide)
                          (by decide) (by decide) (by decide) (by decide)).trans inv.l11)
                have hltN : st.out.length < h.width * h.height := by
                  rw [← houtN]; exact hlen
                have hBody : ExS Gen.prog s gifLoop4Body .brk sFin :=
                  gifLoop4_body_of_T0 s sFin .brk st.out.length (h.width * h.height)
                    inv.l9 inv.l11 hltN hBodySeq
                have hLoop : ExS Gen.prog s Gen.ni_gif_decode_into_loop4 .normal sFin := by
                  rw [gifDecodeLoop4_eq]
                  exact ExS.loop_brk hBody
                exact Or.inl ⟨he13, sFin, st.out.length, hLoop, hP.1, hP.2, hltN⟩
              · by_cases hbad : st.nextCode < code ∨
                    (code = st.nextCode ∧ st.haveOld = false)
                · -- invalid code: return 14
                  obtain ⟨sFin, hBodySeq, _⟩ :=
                    gifLoop4_head_exs h d data db dataB outp dpp dsp stp mcs cle endc outSize
                      hw houtSize houtN hinter hhas htrans hwidth hheight hcol64 hcolpal hdataSafe
                      hne hmcs2 hmcs8 hcleEq hendcEq m0 outb pblk sblk stkblk st s inv code bp
                      hread gifLoop4T6 (.ret (some (.int ⟨32, true⟩ 14))) (fun _ => True)
                      (by
                        intro sRead hmemR hroR h10R h30R h32R hframeR
                        have hstop := gifLoop4_stop_exs h d data db dataB outp dpp dsp stp
                          mcs cle endc outSize m0 outb pblk sblk stkblk st s inv hmcs2 hmcs8
                          hcleEq hendcEq sRead code bp hframeR h30R hread hcle
                        obtain ⟨sF, hEx⟩ := hstop.2 hend (by
                          rcases hbad with h1 | h2
                          · exact Or.inl (by omega)
                          · exact Or.inr h2)
                        exact ⟨sF, hEx, trivial⟩)
                  have hltN : st.out.length < h.width * h.height := by
                    rw [← houtN]; exact hlen
                  have hBody : ExS Gen.prog s gifLoop4Body
                      (.ret (some (.int ⟨32, true⟩ 14))) sFin :=
                    gifLoop4_body_of_T0 s sFin (.ret (some (.int ⟨32, true⟩ 14)))
                      st.out.length (h.width * h.height) inv.l9 inv.l11 hltN hBodySeq
                  have hLoop : ExS Gen.prog s Gen.ni_gif_decode_into_loop4
                      (.ret (some (.int ⟨32, true⟩ 14))) sFin := by
                    rw [gifDecodeLoop4_eq]
                    exact ExS.loop_ret hBody
                  exact Or.inr (Or.inr ⟨sFin, hLoop⟩)
                · -- valid code: walk dictionary, then emit
                  have hltFalse : ¬ st.nextCode < code := fun hlt => hbad (Or.inl hlt)
                  have hbad2 : ¬ (code = st.nextCode ∧ st.haveOld = false) :=
                    fun hcon => hbad (Or.inr hcon)
                  have hvalid : ¬ (code > st.nextCode ∨
                      (code = st.nextCode ∧ st.haveOld = false)) := by
                    intro hv
                    rcases hv with h1 | h2
                    · exact hltFalse (by omega)
                    · exact hbad2 h2
                  have hrd0 := gifReadCode_some data st.bitPos st.codeSize code bp hread
                  rcases hrd0 with ⟨hcs0ne0, hcs12_0, hbitLe0, hbpEq0, hcodeMod0⟩
                  let stack0 : List UInt8 :=
                    if code = st.nextCode then [st.firstChar] else []
                  let code0 : Nat := if code = st.nextCode then st.oldCode else code
                  have hcode0Lt : code0 < st.nextCode := by
                    by_cases hceq : code = st.nextCode
                    · have hho : st.haveOld = true := by
                        cases hho : st.haveOld with
                        | false => exact absurd ⟨hceq, hho⟩ hbad2
                        | true => rfl
                      have hlt := inv.holdLt hho
                      simpa [code0, hceq] using hlt
                    · have hle : code ≤ st.nextCode := by
                        by_cases hgt : code > st.nextCode
                        · exact absurd (by omega) hltFalse
                        · omega
                      have hlt : code < st.nextCode := by omega
                      simpa [code0, hceq] using hlt
                  have hfuelPos : 1 ≤ data.length * 8 + outSize + 1 := by omega
                  have hfuel0 : code0 < cle ∨
                      code0 - cle + 2 ≤ data.length * 8 + outSize + 1 := by
                    by_cases hc0 : code0 < cle
                    · exact Or.inl hc0
                    · right
                      have hle : code0 ≤ cle + 1 + t := by
                        have hnt := hnextT
                        have hlt := hcode0Lt
                        have he := hendcEq
                        omega
                      have hge := inv.hcodeGe
                      have hF0 := hfuelF
                      have hpos := hNpos
                      omega
                  have hstkLe : stack0.length ≤ 1 := by
                    by_cases hceq : code = st.nextCode <;> simp [stack0, hceq]
                  have hcle4 : 4 ≤ cle := by
                    rw [hcleEq]
                    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmcs2
                    simpa using hp
                  obtain ⟨sk', bs', hwalkOkEq, hbslt, hstkLt'⟩ :=
                    gifWalk_ok_bounded st.dictPrefix st.dictSuffix st.nextCode cle
                      (data.length * 8 + outSize + 1) code0 stack0
                      hcode0Lt inv.hplen inv.hchain hfuelPos hfuel0 hstkLe hcle4 inv.hnextle
                  cases hwalk : gifWalk st.dictPrefix st.dictSuffix st.nextCode cle
                      (data.length * 8 + outSize + 1) code0 stack0 with
                  | error ew =>
                      rw [hwalk] at hwalkOkEq
                      simp at hwalkOkEq
                  | ok res =>
                      obtain ⟨stk, base⟩ := res
                      have hstkLt : stk.length < 4096 := by
                        have hh := hwalkOkEq
                        rw [hwalk] at hh
                        cases hh
                        exact hstkLt'
                      have hstkF : ¬ (4096 ≤ stk.length) := by omega
                      by_cases hcap : outSize < st.out.length + (stk.length + 1)
                      · -- output overflow 17 (or earlier palette 14)
                        have hspec17 := hspec
                        simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, hltFalse, hbad2,
                          stack0, code0, hwalk, hstkF, hcap] at hspec17
                        have he17 : e = 17 := hspec17.symm
                        let full0 : List UInt8 := gifNextFull stk base
                        have hlenfull : h.width * h.height - st.out.length < full0.length := by
                          have h1 := hcap
                          have hN := houtN
                          simp [full0, gifNextFull]
                          omega
                        by_cases hbpre : ∃ b ∈ full0.take
                            (h.width * h.height - st.out.length), h.colorEntries ≤ b.toNat
                        · obtain ⟨sFin, hBodySeq, _⟩ :=
                            gifLoop4_head_exs h d data db dataB outp dpp dsp stp mcs cle endc
                              outSize hw houtSize houtN hinter hhas htrans hwidth hheight
                              hcol64 hcolpal hdataSafe hne hmcs2 hmcs8 hcleEq hendcEq m0
                              outb pblk sblk stkblk st s inv code bp hread gifLoop4T6
                              (.ret (some (.int ⟨32, true⟩ 14))) (fun _ => True)
                              (by
                                intro sRead hmemR hroR h10R h30R h32R hframeR
                                have hE := gifLoop4_emit_exs h d data db dataB outp dpp dsp stp
                                  mcs cle endc outSize hw houtSize houtN hinter hhas htrans
                                  hwidth hheight hcol64 hcolpal hdataSafe hne hmcs2 hmcs8
                                  hcleEq hendcEq m0 outb pblk sblk stkblk st s inv sRead code bp
                                  hmemR hroR h10R h30R h32R hframeR hread
                                  (fun heq => hcle heq) (fun heq => hend heq) hvalid
                                  stk base hwalk hstkLt
                                obtain ⟨sF, hT6⟩ := hE.2.1 hbpre
                                exact ⟨sF, hT6, trivial⟩)
                          have hltN : st.out.length < h.width * h.height := by
                            rw [← houtN]; exact hlen
                          have hBody : ExS Gen.prog s gifLoop4Body
                              (.ret (some (.int ⟨32, true⟩ 14))) sFin :=
                            gifLoop4_body_of_T0 s sFin (.ret (some (.int ⟨32, true⟩ 14)))
                              st.out.length (h.width * h.height) inv.l9 inv.l11 hltN hBodySeq
                          have hLoop : ExS Gen.prog s Gen.ni_gif_decode_into_loop4
                              (.ret (some (.int ⟨32, true⟩ 14))) sFin := by
                            rw [gifDecodeLoop4_eq]
                            exact ExS.loop_ret hBody
                          exact Or.inr (Or.inr ⟨sFin, hLoop⟩)
                        · have hpreValid : ∀ b ∈ full0.take
                              (h.width * h.height - st.out.length),
                              b.toNat < h.colorEntries := by
                            intro b hb
                            by_cases hlt : b.toNat < h.colorEntries
                            · exact hlt
                            · exact absurd ⟨b, hb, by omega⟩ hbpre
                          obtain ⟨sFin, hBodySeq, _⟩ :=
                            gifLoop4_head_exs h d data db dataB outp dpp dsp stp mcs cle endc
                              outSize hw houtSize houtN hinter hhas htrans hwidth hheight
                              hcol64 hcolpal hdataSafe hne hmcs2 hmcs8 hcleEq hendcEq m0
                              outb pblk sblk stkblk st s inv code bp hread gifLoop4T6
                              (.ret (some (.int ⟨32, true⟩ 17))) (fun _ => True)
                              (by
                                intro sRead hmemR hroR h10R h30R h32R hframeR
                                have hE := gifLoop4_emit_exs h d data db dataB outp dpp dsp stp
                                  mcs cle endc outSize hw houtSize houtN hinter hhas htrans
                                  hwidth hheight hcol64 hcolpal hdataSafe hne hmcs2 hmcs8
                                  hcleEq hendcEq m0 outb pblk sblk stkblk st s inv sRead code bp
                                  hmemR hroR h10R h30R h32R hframeR hread
                                  (fun heq => hcle heq) (fun heq => hend heq) hvalid
                                  stk base hwalk hstkLt
                                obtain ⟨sF, hT6⟩ := hE.2.2 ⟨hlenfull, hpreValid⟩
                                exact ⟨sF, hT6, trivial⟩)
                          have hltN : st.out.length < h.width * h.height := by
                            rw [← houtN]; exact hlen
                          have hBody : ExS Gen.prog s gifLoop4Body
                              (.ret (some (.int ⟨32, true⟩ 17))) sFin :=
                            gifLoop4_body_of_T0 s sFin (.ret (some (.int ⟨32, true⟩ 17)))
                              st.out.length (h.width * h.height) inv.l9 inv.l11 hltN hBodySeq
                          have hLoop : ExS Gen.prog s Gen.ni_gif_decode_into_loop4
                              (.ret (some (.int ⟨32, true⟩ 17))) sFin := by
                            rw [gifDecodeLoop4_eq]
                            exact ExS.loop_ret hBody
                          have hLoop' : ExS Gen.prog s Gen.ni_gif_decode_into_loop4
                              (.ret (some (.int ⟨32, true⟩ e))) sFin := by
                            simpa [he17] using hLoop
                          exact Or.inr (Or.inl ⟨by omega, sFin, hLoop'⟩)
                      · -- emission fits; check color, then recurse
                        let fc : UInt8 := gifNextFirst base
                        let full : List UInt8 := fc :: stk
                        let outN : List Nat := st.out ++ full.map (fun b => b.toNat)
                        let stRec : GifLzwSt :=
                          if st.haveOld ∧ st.nextCode < 4096 then
                            { bitPos := bp, codeSize := (if st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12 then st.codeSize + 1 else st.codeSize), dictPrefix := st.dictPrefix ++ [st.oldCode], dictSuffix := st.dictSuffix ++ [fc], oldCode := code, firstChar := fc, nextCode := st.nextCode + 1, haveOld := true, out := outN }
                          else
                            { bitPos := bp, codeSize := st.codeSize, dictPrefix := st.dictPrefix, dictSuffix := st.dictSuffix, oldCode := code, firstChar := fc, nextCode := st.nextCode, haveOld := true, out := outN }
                        have hspecRec : gifLzwLoop data mcs cle endc outSize fuel stRec = .error e := by
                          by_cases hg : st.haveOld = true ∧ st.nextCode < 4096
                          · have hh := hspec
                            simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, hltFalse,
                              hbad2, stack0, code0, hwalk, hstkF, hcap, hg] at hh
                            simpa [stRec, fc, full, outN, gifNextFirst, UInt8.toNat_ofNat,
                              hg] using hh
                          · have hh := hspec
                            simp [gifLzwLoop, hlen, hread, hcle, hend, hbad, hltFalse,
                              hbad2, stack0, code0, hwalk, hstkF, hcap, hg] at hh
                            simpa [stRec, fc, full, outN, gifNextFirst, UInt8.toNat_ofNat,
                              hg] using hh
                        have hstRecEq : stRec = gifNextSt st code bp stk base := by
                          unfold stRec gifNextSt gifNextOut
                          dsimp only
                          by_cases hg : st.haveOld ∧ st.nextCode < 4096
                          · rcases hg with ⟨hho, hlt⟩
                            simp [hho, hlt, gifNextFull, gifNextFirst, fc, full, outN]
                          · rw [if_neg hg, if_neg hg]
                            simp [gifNextFull, gifNextFirst, fc, full, outN]
                        have hspecF : gifLzwLoop data mcs cle endc outSize fuel
                            (gifNextSt st code bp stk base) = .error e := by
                          rw [← hstRecEq]
                          exact hspecRec
                        have hcapGood : st.out.length + (gifNextFull stk base).length ≤ outSize := by
                          have hlenfull : (gifNextFull stk base).length = stk.length + 1 := by
                            simp [gifNextFull]
                          omega
                        have hcapGoodFull : st.out.length + full.length ≤ outSize := by
                          simpa [full, fc, gifNextFull] using hcapGood
                        by_cases hbadColor : ∃ b ∈ gifNextFull stk base,
                            h.colorEntries ≤ b.toNat
                        · -- first invalid palette index returns 14 during emit
                          have htake : full.take (h.width * h.height - st.out.length) = full := by
                            apply List.take_of_length_le
                            have h1 := hcapGoodFull
                            simp [full, fc, gifNextFull]
                            omega
                          have hbpre : ∃ b ∈ full.take (h.width * h.height - st.out.length),
                              h.colorEntries ≤ b.toNat := by
                            rcases hbadColor with ⟨b, hb, hle⟩
                            refine ⟨b, ?_, hle⟩
                            rw [htake]
                            simpa [full, fc, gifNextFull] using hb
                          obtain ⟨sFin, hBodySeq, _⟩ :=
                            gifLoop4_head_exs h d data db dataB outp dpp dsp stp mcs cle endc
                              outSize hw houtSize houtN hinter hhas htrans hwidth hheight
                              hcol64 hcolpal hdataSafe hne hmcs2 hmcs8 hcleEq hendcEq m0
                              outb pblk sblk stkblk st s inv code bp hread gifLoop4T6
                              (.ret (some (.int ⟨32, true⟩ 14))) (fun _ => True)
                              (by
                                intro sRead hmemR hroR h10R h30R h32R hframeR
                                have hE := gifLoop4_emit_exs h d data db dataB outp dpp dsp stp
                                  mcs cle endc outSize hw houtSize houtN hinter hhas htrans
                                  hwidth hheight hcol64 hcolpal hdataSafe hne hmcs2 hmcs8
                                  hcleEq hendcEq m0 outb pblk sblk stkblk st s inv sRead code bp
                                  hmemR hroR h10R h30R h32R hframeR hread
                                  (fun heq => hcle heq) (fun heq => hend heq) hvalid
                                  stk base hwalk hstkLt
                                obtain ⟨sF, hT6⟩ := hE.2.1 hbpre
                                exact ⟨sF, hT6, trivial⟩)
                          have hltN : st.out.length < h.width * h.height := by
                            rw [← houtN]; exact hlen
                          have hBody : ExS Gen.prog s gifLoop4Body
                              (.ret (some (.int ⟨32, true⟩ 14))) sFin :=
                            gifLoop4_body_of_T0 s sFin (.ret (some (.int ⟨32, true⟩ 14)))
                              st.out.length (h.width * h.height) inv.l9 inv.l11 hltN hBodySeq
                          have hLoop : ExS Gen.prog s Gen.ni_gif_decode_into_loop4
                              (.ret (some (.int ⟨32, true⟩ 14))) sFin := by
                            rw [gifDecodeLoop4_eq]
                            exact ExS.loop_ret hBody
                          exact Or.inr (Or.inr ⟨sFin, hLoop⟩)
                        · -- emitted colors valid: recurse with updated invariant
                          have hfullColor : ∀ b ∈ gifNextFull stk base,
                              b.toNat < h.colorEntries := by
                            intro b hb
                            by_cases hlt : b.toNat < h.colorEntries
                            · exact hlt
                            · exact absurd ⟨b, hb, by omega⟩ hbadColor
                          obtain ⟨sFin, hBodySeq, hP⟩ :=
                            gifLoop4_head_exs h d data db dataB outp dpp dsp stp mcs cle endc
                              outSize hw houtSize houtN hinter hhas htrans hwidth hheight
                              hcol64 hcolpal hdataSafe hne hmcs2 hmcs8 hcleEq hendcEq m0
                              outb pblk sblk stkblk st s inv code bp hread gifLoop4T6 .normal
                              (fun sF =>
                                ∃ ob' pb' sb' tb',
                                  GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
                                    ob' pb' sb' tb' (gifNextSt st code bp stk base) sF)
                              (by
                                intro sRead hmemR hroR h10R h30R h32R hframeR
                                have hE := gifLoop4_emit_exs h d data db dataB outp dpp dsp stp
                                  mcs cle endc outSize hw houtSize houtN hinter hhas htrans
                                  hwidth hheight hcol64 hcolpal hdataSafe hne hmcs2 hmcs8
                                  hcleEq hendcEq m0 outb pblk sblk stkblk st s inv sRead code bp
                                  hmemR hroR h10R h30R h32R hframeR hread
                                  (fun heq => hcle heq) (fun heq => hend heq) hvalid
                                  stk base hwalk hstkLt
                                obtain ⟨sF, hT6, ob', pb', sb', tb', hInvE⟩ :=
                                  hE.1 hcapGood hfullColor
                                exact ⟨sF, hT6, ob', pb', sb', tb', hInvE⟩)
                          obtain ⟨ob', pb', sb', tb', hInvF⟩ := hP
                          have hltN : st.out.length < h.width * h.height := by
                            rw [← houtN]; exact hlen
                          have hBody : ExS Gen.prog s gifLoop4Body .normal sFin :=
                            gifLoop4_body_of_T0 s sFin .normal st.out.length (h.width * h.height)
                              inv.l9 inv.l11 hltN hBodySeq
                          have hfuelF' : fuel + (t + 1) = data.length * 8 + outSize + 1 := by omega
                          have hsteps' : 3 * (t + 1) ≤
                              (gifNextSt st code bp stk base).bitPos := by
                            rw [gifNextSt_bitPos]
                            have hge := inv.hcodeGe
                            have hbpEq := hbpEq0
                            omega
                          have hnextT' : (gifNextSt st code bp stk base).nextCode ≤
                              endc + 1 + (t + 1) := by
                            have hle := gifNextSt_nextCode_le st code bp stk base
                            have hnt := hnextT
                            omega
                          have hres := ih (t + 1) ob' pb' sb' tb'
                            (gifNextSt st code bp stk base) sFin e hInvF
                            hfuelF' hsteps' hnextT' hspecF
                          rcases hres with ⟨he13, sEnd, k, hLoop, h9, h11, hltNb⟩
                            | ⟨hne13, sEnd, hLoop⟩ | ⟨sEnd, hLoop⟩
                          · refine Or.inl ⟨he13, sEnd, k, ?_, h9, h11, hltNb⟩
                            exact ExS.loop_next hBody (Or.inl rfl) ExS.skip hLoop
                          · refine Or.inr (Or.inl ⟨hne13, sEnd, ?_⟩)
                            exact ExS.loop_next hBody (Or.inl rfl) ExS.skip hLoop
                          · refine Or.inr (Or.inr ⟨sEnd, ?_⟩)
                            exact ExS.loop_next hBody (Or.inl rfl) ExS.skip hLoop
      · -- loop guard false: spec returns ok, contradicting error
        simp [gifLzwLoop, hlen] at hspec

/-- If the spec LZW loop succeeds but its decoded index list contains an
    out-of-palette index, the C loop emits pixels one-by-one and returns error
    14 at the first such index. -/
private theorem gifLoop4_badColor_exs
    (h : GifInfo) (d data : List UInt8)
    (db dataB outp dpp dsp stp mcs cle endc outSize : Nat)
    (hw : 0 < h.width)
    (houtSize : h.outputSize = 4 * (h.width * h.height))
    (houtN : outSize = h.width * h.height)
    (hinter : h.interlaced = 0 ∨ h.interlaced = 1)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1)
    (htrans : h.transparentIndex < 256)
    (hwidth : h.width < 65536) (hheight : h.height < 65536)
    (hcol64 : h.colorOffset + h.colorEntries * 3 < 18446744073709551616)
    (hcolpal : h.colorOffset + h.colorEntries * 3 ≤ d.length)
    (hdataSafe : data.length * 8 + 16 < 18446744073709551616)
    (hne : GifBasesDistinct db dataB outp dpp dsp stp)
    (hmcs2 : 2 ≤ mcs) (hmcs8 : mcs ≤ 8)
    (hcleEq : cle = 2 ^ mcs) (hendcEq : endc = cle + 1)
    (m0 : Mem) :
    ∀ (fuel : Nat) (outb pblk sblk stkblk : List UInt8) (st : GifLzwSt)
      (s : State) (out : List Nat),
      GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
        outb pblk sblk stkblk st s →
      (∀ idx ∈ st.out, idx < h.colorEntries) →
      gifLzwLoop data mcs cle endc outSize fuel st = .ok out →
      (∃ idx ∈ out, h.colorEntries ≤ idx) →
      ∃ sFin, ExS Gen.prog s Gen.ni_gif_decode_into_loop4
        (.ret (some (.int ⟨32, true⟩ 14))) sFin := by
  intro fuel
  induction fuel with
  | zero =>
      intro outb pblk sblk stkblk st s out inv hpre hspec hbad
      simp [gifLzwLoop] at hspec
  | succ fuel ih =>
      intro outb pblk sblk stkblk st s out inv hpre hspec hbad
      by_cases hlen : st.out.length < outSize
      · cases hread : gifReadCode data st.bitPos st.codeSize with
        | none =>
            simp [gifLzwLoop, hlen, hread] at hspec
        | some pr =>
            obtain ⟨code, bp⟩ := pr
            by_cases hcle : code = cle
            · let stC : GifLzwSt := { st with bitPos := bp, nextCode := endc + 1, codeSize := mcs + 1, haveOld := false, dictPrefix := st.dictPrefix.take (endc + 1), dictSuffix := st.dictSuffix.take (endc + 1) }
              have hspecC : gifLzwLoop data mcs cle endc outSize fuel stC = .ok out := by
                have hh := hspec
                simp [gifLzwLoop, hlen, hread, hcle] at hh
                simpa [stC] using hh
              obtain ⟨sFinC, hBody, hInvC⟩ :=
                gifLoop4_clear_exs h d data db dataB outp dpp dsp stp mcs cle endc outSize
                  hw houtSize houtN hinter hhas htrans hwidth hheight hcol64 hcolpal hdataSafe
                  hne hmcs2 hmcs8 hcleEq hendcEq m0 outb pblk sblk stkblk st s inv hlen code bp
                  hread hcle
              have hpreC : ∀ idx ∈ stC.out, idx < h.colorEntries := by
                simpa [stC] using hpre
              obtain ⟨sEnd, hLoop⟩ :=
                ih outb pblk sblk stkblk stC sFinC out hInvC hpreC hspecC hbad
              exact ⟨sEnd, ExS.loop_next hBody (Or.inr rfl) ExS.skip hLoop⟩
            · by_cases hend : code = endc
              · subst code
                have hne : ¬ (st.out.length = outSize) := by omega
                simp [gifLzwLoop, hlen, hread, hcle, hne] at hspec
              · by_cases hbadCode : st.nextCode < code ∨
                    (code = st.nextCode ∧ st.haveOld = false)
                · simp [gifLzwLoop, hlen, hread, hcle, hend, hbadCode] at hspec
                · have hltFalse : ¬ st.nextCode < code := fun hlt => hbadCode (Or.inl hlt)
                  have hbad2 : ¬ (code = st.nextCode ∧ st.haveOld = false) :=
                    fun hcon => hbadCode (Or.inr hcon)
                  have hvalid : ¬ (code > st.nextCode ∨
                      (code = st.nextCode ∧ st.haveOld = false)) := by
                    intro hv
                    rcases hv with h1 | h2
                    · exact hltFalse (by omega)
                    · exact hbad2 h2
                  let stack0 : List UInt8 :=
                    if code = st.nextCode then [st.firstChar] else []
                  let code0 : Nat := if code = st.nextCode then st.oldCode else code
                  cases hwalk : gifWalk st.dictPrefix st.dictSuffix st.nextCode cle
                      (data.length * 8 + outSize + 1) code0 stack0 with
                  | error e =>
                      simp [gifLzwLoop, hlen, hread, hcle, hend, hbadCode, hltFalse, hbad2,
                        stack0, code0, hwalk] at hspec
                  | ok res =>
                      obtain ⟨stk, base⟩ := res
                      by_cases hstk : 4096 ≤ stk.length
                      · simp [gifLzwLoop, hlen, hread, hcle, hend, hbadCode, hltFalse, hbad2,
                          stack0, code0, hwalk, hstk] at hspec
                      · by_cases hcap : outSize < st.out.length + (stk.length + 1)
                        · simp [gifLzwLoop, hlen, hread, hcle, hend, hbadCode, hltFalse, hbad2,
                            stack0, code0, hwalk, hstk, hcap] at hspec
                        · let fc : UInt8 := gifNextFirst base
                          let full : List UInt8 := fc :: stk
                          let outN : List Nat := st.out ++ full.map (fun b => b.toNat)
                          let stRec : GifLzwSt :=
                            if st.haveOld ∧ st.nextCode < 4096 then
                              { bitPos := bp, codeSize := (if st.nextCode + 1 = 2 ^ st.codeSize ∧ st.codeSize < 12 then st.codeSize + 1 else st.codeSize), dictPrefix := st.dictPrefix ++ [st.oldCode], dictSuffix := st.dictSuffix ++ [fc], oldCode := code, firstChar := fc, nextCode := st.nextCode + 1, haveOld := true, out := outN }
                            else
                              { bitPos := bp, codeSize := st.codeSize, dictPrefix := st.dictPrefix, dictSuffix := st.dictSuffix, oldCode := code, firstChar := fc, nextCode := st.nextCode, haveOld := true, out := outN }
                          have hspecRec : gifLzwLoop data mcs cle endc outSize fuel stRec = .ok out := by
                            by_cases hg : st.haveOld = true ∧ st.nextCode < 4096
                            · have hh := hspec
                              simp [gifLzwLoop, hlen, hread, hcle, hend, hbadCode, hltFalse,
                                hbad2, stack0, code0, hwalk, hstk, hcap, hg] at hh
                              simpa [stRec, fc, full, outN, gifNextFirst, UInt8.toNat_ofNat,
                                hg] using hh
                            · have hh := hspec
                              simp [gifLzwLoop, hlen, hread, hcle, hend, hbadCode, hltFalse,
                                hbad2, stack0, code0, hwalk, hstk, hcap, hg] at hh
                              simpa [stRec, fc, full, outN, gifNextFirst, UInt8.toNat_ofNat,
                                hg] using hh
                          have hstRecEq : stRec = gifNextSt st code bp stk base := by
                            unfold stRec gifNextSt gifNextOut
                            dsimp only
                            by_cases hg : st.haveOld ∧ st.nextCode < 4096
                            · rcases hg with ⟨hho, hlt⟩
                              simp [hho, hlt, gifNextFull, gifNextFirst, fc, full, outN]
                            · rw [if_neg hg, if_neg hg]
                              simp [gifNextFull, gifNextFirst, fc, full, outN]
                          have hspecF : gifLzwLoop data mcs cle endc outSize fuel
                              (gifNextSt st code bp stk base) = .ok out := by
                            rw [← hstRecEq]
                            exact hspecRec
                          have hstOut : (gifNextSt st code bp stk base).out =
                              st.out ++ (gifNextFull stk base).map (fun b => b.toNat) := by
                            unfold gifNextSt gifNextOut
                            dsimp only
                            split <;> rfl
                          have hstkLt : stk.length < 4096 := by omega
                          have hcapGood : st.out.length + (gifNextFull stk base).length ≤ outSize := by
                            have hlenfull : (gifNextFull stk base).length = stk.length + 1 := by
                              simp [gifNextFull]
                            omega
                          have hcapGoodFull : st.out.length + full.length ≤ outSize := by
                            simpa [full, fc, gifNextFull] using hcapGood
                          by_cases hbadColor : ∃ b ∈ gifNextFull stk base,
                              h.colorEntries ≤ b.toNat
                          · have htake : full.take (h.width * h.height - st.out.length) = full := by
                              apply List.take_of_length_le
                              simp [full, fc, gifNextFull]
                              omega
                            have hbpre : ∃ b ∈ full.take (h.width * h.height - st.out.length),
                                h.colorEntries ≤ b.toNat := by
                              rcases hbadColor with ⟨b, hb, hle⟩
                              refine ⟨b, ?_, hle⟩
                              rw [htake]
                              simpa [full, fc, gifNextFull] using hb
                            obtain ⟨sFin, hBodySeq, _⟩ :=
                              gifLoop4_head_exs h d data db dataB outp dpp dsp stp mcs cle endc
                                outSize hw houtSize houtN hinter hhas htrans hwidth hheight
                                hcol64 hcolpal hdataSafe hne hmcs2 hmcs8 hcleEq hendcEq m0
                                outb pblk sblk stkblk st s inv code bp hread gifLoop4T6
                                (.ret (some (.int ⟨32, true⟩ 14))) (fun _ => True)
                                (by
                                  intro sRead hmemR hroR h10R h30R h32R hframeR
                                  have hE := gifLoop4_emit_exs h d data db dataB outp dpp dsp stp
                                    mcs cle endc outSize hw houtSize houtN hinter hhas htrans
                                    hwidth hheight hcol64 hcolpal hdataSafe hne hmcs2 hmcs8
                                    hcleEq hendcEq m0 outb pblk sblk stkblk st s inv sRead code bp
                                    hmemR hroR h10R h30R h32R hframeR hread
                                    (fun heq => hcle heq) (fun heq => hend heq) hvalid
                                    stk base hwalk hstkLt
                                  obtain ⟨sF, hT6⟩ := hE.2.1 hbpre
                                  exact ⟨sF, hT6, trivial⟩)
                            have hltN : st.out.length < h.width * h.height := by
                              rw [← houtN]; exact hlen
                            have hBody : ExS Gen.prog s gifLoop4Body
                                (.ret (some (.int ⟨32, true⟩ 14))) sFin :=
                              gifLoop4_body_of_T0 s sFin (.ret (some (.int ⟨32, true⟩ 14)))
                                st.out.length (h.width * h.height) inv.l9 inv.l11 hltN hBodySeq
                            have hLoop : ExS Gen.prog s Gen.ni_gif_decode_into_loop4
                                (.ret (some (.int ⟨32, true⟩ 14))) sFin := by
                              rw [gifDecodeLoop4_eq]
                              exact ExS.loop_ret hBody
                            exact ⟨sFin, hLoop⟩
                          · have hfullColor : ∀ b ∈ gifNextFull stk base,
                                b.toNat < h.colorEntries := by
                              intro b hb
                              by_cases hlt : b.toNat < h.colorEntries
                              · exact hlt
                              · exact absurd ⟨b, hb, by omega⟩ hbadColor
                            obtain ⟨sFin, hBodySeq, hP⟩ :=
                              gifLoop4_head_exs h d data db dataB outp dpp dsp stp mcs cle endc
                                outSize hw houtSize houtN hinter hhas htrans hwidth hheight
                                hcol64 hcolpal hdataSafe hne hmcs2 hmcs8 hcleEq hendcEq m0
                                outb pblk sblk stkblk st s inv code bp hread gifLoop4T6 .normal
                                (fun sF =>
                                  ∃ ob' pb' sb' tb',
                                    GifLoopInv h d data db dataB outp dpp dsp stp m0 mcs cle endc
                                      ob' pb' sb' tb' (gifNextSt st code bp stk base) sF)
                                (by
                                  intro sRead hmemR hroR h10R h30R h32R hframeR
                                  have hE := gifLoop4_emit_exs h d data db dataB outp dpp dsp stp
                                    mcs cle endc outSize hw houtSize houtN hinter hhas htrans
                                    hwidth hheight hcol64 hcolpal hdataSafe hne hmcs2 hmcs8
                                    hcleEq hendcEq m0 outb pblk sblk stkblk st s inv sRead code bp
                                    hmemR hroR h10R h30R h32R hframeR hread
                                    (fun heq => hcle heq) (fun heq => hend heq) hvalid
                                    stk base hwalk hstkLt
                                  obtain ⟨sF, hT6, ob', pb', sb', tb', hInvE⟩ :=
                                    hE.1 hcapGood hfullColor
                                  exact ⟨sF, hT6, ob', pb', sb', tb', hInvE⟩)
                            obtain ⟨ob', pb', sb', tb', hInvF⟩ := hP
                            have hltN : st.out.length < h.width * h.height := by
                              rw [← houtN]; exact hlen
                            have hBody : ExS Gen.prog s gifLoop4Body .normal sFin :=
                              gifLoop4_body_of_T0 s sFin .normal st.out.length
                                (h.width * h.height) inv.l9 inv.l11 hltN hBodySeq
                            have hpreRec : ∀ idx ∈ (gifNextSt st code bp stk base).out,
                                idx < h.colorEntries := by
                              intro idx hidx
                              rw [hstOut, List.mem_append] at hidx
                              rcases hidx with h | h
                              · exact hpre idx h
                              · rw [List.mem_map] at h
                                rcases h with ⟨b, hb, rfl⟩
                                exact hfullColor b hb
                            obtain ⟨sEnd, hLoop⟩ :=
                              ih ob' pb' sb' tb' (gifNextSt st code bp stk base) sFin out
                                hInvF hpreRec hspecF hbad
                            exact ⟨sEnd, ExS.loop_next hBody (Or.inl rfl) ExS.skip hLoop⟩
      · -- loop exited with output already done: out = st.out, contradicting pre-validity
        have heq : st.out = out := by
          have hh := hspec
          simpa [gifLzwLoop, hlen] using hh
        rcases hbad with ⟨idx, hidx, hge⟩
        have hpreidx := hpre idx (by rw [heq]; exact hidx)
        omega

private theorem gif_getD_replicate_zero (n j : Nat) (hj : j < n) :
    (List.replicate n (0 : Nat)).getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hj]
  rfl

private theorem gif_bin_u64_ne (n k : Nat) :
    evalBin .ne (some ⟨64, false⟩) (.int ⟨64, false⟩ n) (.int ⟨64, false⟩ k) =
      .ok (boolVal (decide (n ≠ k))) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, boolVal]

/-- Full success refinement for `ni_gif_decode_into` (fid 28): the prologue
    establishes the loop invariant, loop 4 matches `NANO.gifLzw`, and the
    epilogue checks the output length and returns 0. -/
private theorem gifDecode_early_exs (bytesSize : Nat)
    (m : Mem) (h : GifInfo) (d data pblk sblk stkblk : List UInt8)
    (db dataB infoBd outp dpp dsp stp outCap : Nat) (ro : Bool)
    (hmD : m db = some d)
    (hmData : m dataB = some data)
    (hmInfo : m infoBd = some (gifInfoBlock h))
    (hmOut : m outp = some (List.replicate h.outputSize 0))
    (hmP : m dpp = some pblk)
    (hmS : m dsp = some sblk)
    (hmStk : m stp = some stkblk)
    (hbounds : GifInfoBounds h)
    (hro : ro = false) :
    ((h.minCodeSize < 2 ∨ 8 < h.minCodeSize) →
      ∃ sFin, ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
          ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
            .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
            .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
        Gen.ni_gif_decode_into.body (.ret (some (.int ⟨32, true⟩ 18))) sFin) ∧
    (¬ (h.minCodeSize < 2 ∨ 8 < h.minCodeSize) → outCap < h.outputSize →
      ∃ sFin, ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
          ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
            .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
            .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
        Gen.ni_gif_decode_into.body (.ret (some (.int ⟨32, true⟩ 21))) sFin) := by
  obtain ⟨hout64, hcoloff64, hcolent64, _hdataoff64, hwidth, hheight, hmcs256,
    htrans, hhas256, hinter256⟩ := hbounds
  let s0 : State :=
    ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
      ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
        .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
        .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
  have h0_0 : s0.locals 0 = some (.ptr db 0) := rfl
  have h1_0 : s0.locals 1 = some (.ptr dataB 0) := rfl
  have h2_0 : s0.locals 2 = some (.int ⟨64, false⟩ data.length) := rfl
  have h3_0 : s0.locals 3 = some (.ptr infoBd 0) := rfl
  have h4_0 : s0.locals 4 = some (.ptr outp 0) := rfl
  have h5_0 : s0.locals 5 = some (.int ⟨64, false⟩ outCap) := rfl
  have h6_0 : s0.locals 6 = some (.ptr dpp 0) := rfl
  have h7_0 : s0.locals 7 = some (.ptr dsp 0) := rfl
  have h8_0 : s0.locals 8 = some (.ptr stp 0) := rfl
  -- step 0: out_pos := 0
  let s1 : State :=
    { s0 with locals := s0.locals.upd 9 (.int ⟨64, false⟩ 0) }
  have hSet9 : ExS Gen.prog s0
      (.set 9 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s1 :=
    ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s0) (.int ⟨32, false⟩ 0))
      (u32_u64_cast 0 (by decide)))
  -- step 1: bit_pos := 0
  let s2 : State :=
    { s1 with locals := s1.locals.upd 10 (.int ⟨64, false⟩ 0) }
  have hSet10 : ExS Gen.prog s1
      (.set 10 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s2 :=
    ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s1) (.int ⟨32, false⟩ 0))
      (u32_u64_cast 0 (by decide)))
  -- steps 2..4: x, y, pass := 0
  let s3 : State :=
    { s2 with locals := s2.locals.upd 16 (.int ⟨32, false⟩ 0) }
  have hSet16 : ExS Gen.prog s2
      (.set 16 (.const (.int ⟨32, false⟩ 0))) .normal s3 :=
    ExS.set (EvE.const (p := Gen.prog) (s := s2) (.int ⟨32, false⟩ 0))
  let s4 : State :=
    { s3 with locals := s3.locals.upd 17 (.int ⟨32, false⟩ 0) }
  have hSet17 : ExS Gen.prog s3
      (.set 17 (.const (.int ⟨32, false⟩ 0))) .normal s4 :=
    ExS.set (EvE.const (p := Gen.prog) (s := s3) (.int ⟨32, false⟩ 0))
  let s5 : State :=
    { s4 with locals := s4.locals.upd 18 (.int ⟨32, false⟩ 0) }
  have hSet18 : ExS Gen.prog s4
      (.set 18 (.const (.int ⟨32, false⟩ 0))) .normal s5 :=
    ExS.set (EvE.const (p := Gen.prog) (s := s4) (.int ⟨32, false⟩ 0))
  -- step 5: old_code := 0
  let s6 : State :=
    { s5 with locals := s5.locals.upd 26 (.int ⟨16, false⟩ 0) }
  have hSet26 : ExS Gen.prog s5
      (.set 26 (.cast ⟨16, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s6 :=
    ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s5) (.int ⟨32, false⟩ 0))
      (cast_u32_u16_small 0 (by decide)))
  -- step 6: first_char := 0
  let s7 : State :=
    { s6 with locals := s6.locals.upd 27 (.int ⟨8, false⟩ 0) }
  have hSet27 : ExS Gen.prog s6
      (.set 27 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s7 :=
    ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s6) (.int ⟨32, false⟩ 0))
      (by simp [evalCast, IntTy.modulus]))
  -- step 7: have_old := 0
  let s8 : State :=
    { s7 with locals := s7.locals.upd 29 (.int ⟨32, true⟩ 0) }
  have hSet29 : ExS Gen.prog s7
      (.set 29 (.const (.int ⟨32, true⟩ 0))) .normal s8 :=
    ExS.set (EvE.const (p := Gen.prog) (s := s7) (.int ⟨32, true⟩ 0))
  -- parameter null checks at s8
  have hl0_8 : s8.locals 0 = some (.ptr db 0) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h0_0
  have hl1_8 : s8.locals 1 = some (.ptr dataB 0) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h1_0
  have hl3_8 : s8.locals 3 = some (.ptr infoBd 0) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h3_0
  have hl4_8 : s8.locals 4 = some (.ptr outp 0) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h4_0
  have hl6_8 : s8.locals 6 = some (.ptr dpp 0) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h6_0
  have hl7_8 : s8.locals 7 = some (.ptr dsp 0) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h7_0
  have hl8_8 : s8.locals 8 = some (.ptr stp 0) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h8_0
  have hEq0 : EvE Gen.prog s8
      (.bin .eq none (.var 0) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl0_8) (EvE.const _) (by rfl)
  have hEq1 : EvE Gen.prog s8
      (.bin .eq none (.var 1) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl1_8) (EvE.const _) (by rfl)
  have hEq3 : EvE Gen.prog s8
      (.bin .eq none (.var 3) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl3_8) (EvE.const _) (by rfl)
  have hEq4 : EvE Gen.prog s8
      (.bin .eq none (.var 4) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl4_8) (EvE.const _) (by rfl)
  have hEq6 : EvE Gen.prog s8
      (.bin .eq none (.var 6) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl6_8) (EvE.const _) (by rfl)
  have hEq7 : EvE Gen.prog s8
      (.bin .eq none (.var 7) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl7_8) (EvE.const _) (by rfl)
  have hEq8 : EvE Gen.prog s8
      (.bin .eq none (.var 8) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl8_8) (EvE.const _) (by rfl)
  have hNullFalse : EvE Gen.prog s8
      (.lor (.lor (.lor (.lor (.lor (.lor
        (.bin .eq none (.var 0) (.const .null))
        (.bin .eq none (.var 1) (.const .null)))
        (.bin .eq none (.var 3) (.const .null)))
        (.bin .eq none (.var 4) (.const .null)))
        (.bin .eq none (.var 6) (.const .null)))
        (.bin .eq none (.var 7) (.const .null)))
        (.bin .eq none (.var 8) (.const .null))) (boolVal false) :=
    EvE.lor_false
      (EvE.lor_false
        (EvE.lor_false
          (EvE.lor_false
            (EvE.lor_false
              (EvE.lor_false hEq0 (truthy_boolVal false) hEq1 (truthy_boolVal false))
              (truthy_boolVal false) hEq3 (truthy_boolVal false))
            (truthy_boolVal false) hEq4 (truthy_boolVal false))
          (truthy_boolVal false) hEq6 (truthy_boolVal false))
        (truthy_boolVal false) hEq7 (truthy_boolVal false))
      (truthy_boolVal false) hEq8 (truthy_boolVal false)
  have hSkipNull : ExS Gen.prog s8
      (.ite
        (.lor (.lor (.lor (.lor (.lor (.lor
          (.bin .eq none (.var 0) (.const .null))
          (.bin .eq none (.var 1) (.const .null)))
          (.bin .eq none (.var 3) (.const .null)))
          (.bin .eq none (.var 4) (.const .null)))
          (.bin .eq none (.var 6) (.const .null)))
          (.bin .eq none (.var 7) (.const .null)))
          (.bin .eq none (.var 8) (.const .null)))
        (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal s8 :=
    ExS.ite hNullFalse (truthy_boolVal false) ExS.skip
  -- step 9: mcs := info->min_code_size
  have hm8 : s8.mem infoBd = some (gifInfoBlock h) := hmInfo
  have hLoadMcs : EvE Gen.prog s8
      (.load (.int ⟨8, false⟩) (.field (.var 3) 36))
      (.int ⟨8, false⟩ h.minCodeSize) :=
    gif_info_load_u8 h s8 infoBd 36 h.minCodeSize hl3_8 hm8 (by omega)
      (gifInfoBlock_u8_36 h hmcs256)
  let s9 : State :=
    { s8 with locals := s8.locals.upd 19 (.int ⟨8, false⟩ h.minCodeSize) }
  have hSet19 : ExS Gen.prog s8
      (.set 19 (.load (.int ⟨8, false⟩) (.field (.var 3) 36))) .normal s9 :=
    ExS.set hLoadMcs
  -- step 10: min_code_size range guard
  have hl19_9 : s9.locals 19 = some (.int ⟨8, false⟩ h.minCodeSize) := by
    simpa [s9] using (Locals.upd_same s8.locals 19 (.int ⟨8, false⟩ h.minCodeSize))
  have h3_9 : s9.locals 3 = some (.ptr infoBd 0) := by
    simpa [s9, Locals.upd] using hl3_8
  have hm9 : s9.mem infoBd = some (gifInfoBlock h) := hmInfo
  have hCast19_9 : EvE Gen.prog s9 (.cast ⟨32, false⟩ (.var 19))
      (.int ⟨32, false⟩ h.minCodeSize) :=
    EvE.cast (EvE.var hl19_9) (gif_cast_u8_u32 h.minCodeSize hmcs256)
  have hMcsLt : EvE Gen.prog s9
      (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
        (.const (.int ⟨32, false⟩ 2)))
      (boolVal (decide (h.minCodeSize < 2))) := by
    simpa using EvE.bin hCast19_9
      (EvE.const (p := Gen.prog) (s := s9) (.int ⟨32, false⟩ 2))
      (bin_u32_lt h.minCodeSize 2)
  have hMcsGt : EvE Gen.prog s9
      (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
        (.const (.int ⟨32, false⟩ 8)))
      (boolVal (decide (h.minCodeSize > 8))) := by
    simpa using EvE.bin hCast19_9
      (EvE.const (p := Gen.prog) (s := s9) (.int ⟨32, false⟩ 8))
      (bin_u32_gt h.minCodeSize 8)
  -- step 11: output-capacity guard
  have hl5_9 : s9.locals 5 = some (.int ⟨64, false⟩ outCap) := by
    simpa [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h5_0
  have hLoadOutSize : EvE Gen.prog s9
      (.load (.int ⟨64, false⟩) (.field (.var 3) 0))
      (.int ⟨64, false⟩ h.outputSize) :=
    gif_info_load_u64 h s9 infoBd 0 h.outputSize h3_9 hm9 (by omega)
      (gifInfoBlock_u64_0 h) hout64
  have hCap : EvE Gen.prog s9
      (.bin .lt (some ⟨64, false⟩) (.var 5)
        (.load (.int ⟨64, false⟩) (.field (.var 3) 0)))
      (boolVal (decide (outCap < h.outputSize))) := by
    simpa using EvE.bin (EvE.var hl5_9) hLoadOutSize
      (bin_u64_lt outCap h.outputSize)
  have hChain10 : ∀ (k : Stmt) (r : Outcome) (sFin : State),
      ExS Gen.prog s9 k r sFin →
      ExS Gen.prog s0 (stmtPrefix 10 Gen.ni_gif_decode_into.body k) r sFin := by
    intro k r sFin hk
    refine ExS.seq hSet9 ?_
    refine ExS.seq hSet10 ?_
    refine ExS.seq hSet16 ?_
    refine ExS.seq hSet17 ?_
    refine ExS.seq hSet18 ?_
    refine ExS.seq hSet26 ?_
    refine ExS.seq hSet27 ?_
    refine ExS.seq hSet29 ?_
    refine ExS.seq hSkipNull ?_
    refine ExS.seq hSet19 ?_
    exact hk
  constructor
  · intro hmcsBad
    have hbv : (decide (h.minCodeSize < 2) || decide (h.minCodeSize > 8)) = true := by
      rcases hmcsBad with hb | hb <;> simp [hb]
    have hMcsTrue : EvE Gen.prog s9
        (.lor
          (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 2)))
          (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 8)))) (boolVal true) :=
      by
        have h := EvE.lor_boolVal hMcsLt hMcsGt
        simpa [hbv] using h
    have hRet18 : ExS Gen.prog s9
        (.ite
          (.lor
            (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
              (.const (.int ⟨32, false⟩ 2)))
            (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
              (.const (.int ⟨32, false⟩ 8))))
          (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip)
        (.ret (some (.int ⟨32, true⟩ 18))) s9 :=
      ExS.ite hMcsTrue (truthy_boolVal true)
        (ExS.ret (EvE.const (p := Gen.prog) (s := s9) (.int ⟨32, true⟩ 18)))
    have hTail : ExS Gen.prog s9 (stmtTail 10 Gen.ni_gif_decode_into.body)
        (.ret (some (.int ⟨32, true⟩ 18))) s9 := by
      change ExS Gen.prog s9
        (.seq
          (.ite
            (.lor
              (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
                (.const (.int ⟨32, false⟩ 2)))
              (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
                (.const (.int ⟨32, false⟩ 8))))
            (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip)
          _) _ s9
      exact ExS.seq_ret hRet18
    have hBody := hChain10 (stmtTail 10 Gen.ni_gif_decode_into.body) _ _ hTail
    rw [stmtPrefix_stmtTail] at hBody
    exact ⟨s9, hBody⟩
  · intro hmcsValid hcapShort
    have hmcs2 : 2 ≤ h.minCodeSize := by omega
    have hmcs8 : h.minCodeSize ≤ 8 := by omega
    have hMcsFalse : EvE Gen.prog s9
        (.lor
          (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 2)))
          (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 8)))) (boolVal false) := by
      have hlt : decide (h.minCodeSize < 2) = false := decide_eq_false (by omega)
      have hgt : decide (h.minCodeSize > 8) = false := decide_eq_false (by omega)
      have h1 : EvE Gen.prog s9
          (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 2))) (boolVal false) := by
        simpa [hlt] using hMcsLt
      have h2 : EvE Gen.prog s9
          (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 8))) (boolVal false) := by
        simpa [hgt] using hMcsGt
      exact EvE.lor_false h1 (truthy_boolVal false) h2 (truthy_boolVal false)
    have hSkipMcs : ExS Gen.prog s9
        (.ite
          (.lor
            (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
              (.const (.int ⟨32, false⟩ 2)))
            (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
              (.const (.int ⟨32, false⟩ 8))))
          (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal s9 :=
      ExS.ite hMcsFalse (truthy_boolVal false) ExS.skip
    have hCapTrue : EvE Gen.prog s9
        (.bin .lt (some ⟨64, false⟩) (.var 5)
          (.load (.int ⟨64, false⟩) (.field (.var 3) 0))) (boolVal true) := by
      have hd : decide (outCap < h.outputSize) = true := decide_eq_true hcapShort
      simpa [hd] using hCap
    have hRet21 : ExS Gen.prog s9
        (.ite (.bin .lt (some ⟨64, false⟩) (.var 5)
            (.load (.int ⟨64, false⟩) (.field (.var 3) 0)))
          (.ret (some (.const (.int ⟨32, true⟩ 21)))) .skip)
        (.ret (some (.int ⟨32, true⟩ 21))) s9 :=
      ExS.ite hCapTrue (truthy_boolVal true)
        (ExS.ret (EvE.const (p := Gen.prog) (s := s9) (.int ⟨32, true⟩ 21)))
    have hTail : ExS Gen.prog s9 (stmtTail 10 Gen.ni_gif_decode_into.body)
        (.ret (some (.int ⟨32, true⟩ 21))) s9 := by
      change ExS Gen.prog s9
        (.seq
          (.ite
            (.lor
              (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
                (.const (.int ⟨32, false⟩ 2)))
              (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
                (.const (.int ⟨32, false⟩ 8))))
            (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip)
          (.seq
            (.ite (.bin .lt (some ⟨64, false⟩) (.var 5)
                (.load (.int ⟨64, false⟩) (.field (.var 3) 0)))
              (.ret (some (.const (.int ⟨32, true⟩ 21)))) .skip)
            _)) _ s9
      exact ExS.seq hSkipMcs (ExS.seq_ret hRet21)
    have hBody := hChain10 (stmtTail 10 Gen.ni_gif_decode_into.body) _ _ hTail
    rw [stmtPrefix_stmtTail] at hBody
    exact ⟨s9, hBody⟩

private theorem gifDecode_prologue_exs (bytesSize : Nat)
    (m : Mem) (h : GifInfo) (d data pblk sblk stkblk : List UInt8)
    (db dataB infoBd outp dpp dsp stp outCap : Nat) (ro : Bool)
    (hmD : m db = some d)
    (hmData : m dataB = some data)
    (hmInfo : m infoBd = some (gifInfoBlock h))
    (hmOut : m outp = some (List.replicate h.outputSize 0))
    (hmP : m dpp = some pblk)
    (hmS : m dsp = some sblk)
    (hmStk : m stp = some stkblk)
    (hpm0 : GifPrefixMem pblk (List.replicate (2 ^ h.minCodeSize + 2) 0))
    (hsm0 : GifSuffixMem sblk (List.replicate (2 ^ h.minCodeSize + 2) 0))
    (hstk0 : GifStackMem stkblk [])
    (hne : GifBasesDistinct db dataB outp dpp dsp stp)
    (hbounds : GifInfoBounds h)
    (hw : 0 < h.width)
    (houtSize : h.outputSize = 4 * (h.width * h.height))
    (hinter : h.interlaced = 0 ∨ h.interlaced = 1)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1)
    (hcol64 : h.colorOffset + h.colorEntries * 3 < 18446744073709551616)
    (hcolpal : h.colorOffset + h.colorEntries * 3 ≤ d.length)
    (hdataSafe : data.length * 8 + 16 < 18446744073709551616)
    (hro : ro = false)
    (hmcs2 : 2 ≤ h.minCodeSize) (hmcs8 : h.minCodeSize ≤ 8)
    (hcap : h.outputSize ≤ outCap) :
    ∃ s21, GifLoopInv h d data db dataB outp dpp dsp stp m h.minCodeSize
        (2 ^ h.minCodeSize) (2 ^ h.minCodeSize + 1)
        (List.replicate h.outputSize 0) pblk sblk stkblk
        { bitPos := 0, codeSize := h.minCodeSize + 1,
          dictPrefix := List.replicate (2 ^ h.minCodeSize + 2) 0,
          dictSuffix := List.replicate (2 ^ h.minCodeSize + 2) 0,
          oldCode := 0, firstChar := 0, nextCode := 2 ^ h.minCodeSize + 2,
          haveOld := false, out := [] } s21 ∧
      ∀ (k : Stmt) (r : Outcome) (sFin : State),
        ExS Gen.prog s21 k r sFin →
        ExS Gen.prog
          ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
            ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
              .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
              .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
          (gifDecodePrefix k) r sFin := by
  obtain ⟨hout64, hcoloff64, hcolent64, _hdataoff64, hwidth, hheight, hmcs256,
    htrans, hhas256, hinter256⟩ := hbounds
  have hcapBad : ¬ (outCap < h.outputSize) := by omega
  let cle : Nat := 2 ^ h.minCodeSize
  let endc : Nat := 2 ^ h.minCodeSize + 1
  let stInit : GifLzwSt :=
    { bitPos := 0, codeSize := h.minCodeSize + 1,
      dictPrefix := List.replicate (2 ^ h.minCodeSize + 2) 0,
      dictSuffix := List.replicate (2 ^ h.minCodeSize + 2) 0,
      oldCode := 0, firstChar := 0, nextCode := 2 ^ h.minCodeSize + 2,
      haveOld := false, out := [] }
  -- prologue
  let s0 : State :=
    ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
      ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
        .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
        .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
  have h0_0 : s0.locals 0 = some (.ptr db 0) := rfl
  have h1_0 : s0.locals 1 = some (.ptr dataB 0) := rfl
  have h2_0 : s0.locals 2 = some (.int ⟨64, false⟩ data.length) := rfl
  have h3_0 : s0.locals 3 = some (.ptr infoBd 0) := rfl
  have h4_0 : s0.locals 4 = some (.ptr outp 0) := rfl
  have h5_0 : s0.locals 5 = some (.int ⟨64, false⟩ outCap) := rfl
  have h6_0 : s0.locals 6 = some (.ptr dpp 0) := rfl
  have h7_0 : s0.locals 7 = some (.ptr dsp 0) := rfl
  have h8_0 : s0.locals 8 = some (.ptr stp 0) := rfl
  -- step 0: out_pos := 0
  let s1 : State :=
    { s0 with locals := s0.locals.upd 9 (.int ⟨64, false⟩ 0) }
  have hSet9 : ExS Gen.prog s0
      (.set 9 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s1 :=
    ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s0) (.int ⟨32, false⟩ 0))
      (u32_u64_cast 0 (by decide)))
  -- step 1: bit_pos := 0
  let s2 : State :=
    { s1 with locals := s1.locals.upd 10 (.int ⟨64, false⟩ 0) }
  have hSet10 : ExS Gen.prog s1
      (.set 10 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s2 :=
    ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s1) (.int ⟨32, false⟩ 0))
      (u32_u64_cast 0 (by decide)))
  -- steps 2..4: x, y, pass := 0
  let s3 : State :=
    { s2 with locals := s2.locals.upd 16 (.int ⟨32, false⟩ 0) }
  have hSet16 : ExS Gen.prog s2
      (.set 16 (.const (.int ⟨32, false⟩ 0))) .normal s3 :=
    ExS.set (EvE.const (p := Gen.prog) (s := s2) (.int ⟨32, false⟩ 0))
  let s4 : State :=
    { s3 with locals := s3.locals.upd 17 (.int ⟨32, false⟩ 0) }
  have hSet17 : ExS Gen.prog s3
      (.set 17 (.const (.int ⟨32, false⟩ 0))) .normal s4 :=
    ExS.set (EvE.const (p := Gen.prog) (s := s3) (.int ⟨32, false⟩ 0))
  let s5 : State :=
    { s4 with locals := s4.locals.upd 18 (.int ⟨32, false⟩ 0) }
  have hSet18 : ExS Gen.prog s4
      (.set 18 (.const (.int ⟨32, false⟩ 0))) .normal s5 :=
    ExS.set (EvE.const (p := Gen.prog) (s := s4) (.int ⟨32, false⟩ 0))
  -- step 5: old_code := 0
  let s6 : State :=
    { s5 with locals := s5.locals.upd 26 (.int ⟨16, false⟩ 0) }
  have hSet26 : ExS Gen.prog s5
      (.set 26 (.cast ⟨16, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s6 :=
    ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s5) (.int ⟨32, false⟩ 0))
      (cast_u32_u16_small 0 (by decide)))
  -- step 6: first_char := 0
  let s7 : State :=
    { s6 with locals := s6.locals.upd 27 (.int ⟨8, false⟩ 0) }
  have hSet27 : ExS Gen.prog s6
      (.set 27 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s7 :=
    ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s6) (.int ⟨32, false⟩ 0))
      (by simp [evalCast, IntTy.modulus]))
  -- step 7: have_old := 0
  let s8 : State :=
    { s7 with locals := s7.locals.upd 29 (.int ⟨32, true⟩ 0) }
  have hSet29 : ExS Gen.prog s7
      (.set 29 (.const (.int ⟨32, true⟩ 0))) .normal s8 :=
    ExS.set (EvE.const (p := Gen.prog) (s := s7) (.int ⟨32, true⟩ 0))
  -- parameter null checks at s8
  have hl0_8 : s8.locals 0 = some (.ptr db 0) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h0_0
  have hl1_8 : s8.locals 1 = some (.ptr dataB 0) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h1_0
  have hl3_8 : s8.locals 3 = some (.ptr infoBd 0) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h3_0
  have hl4_8 : s8.locals 4 = some (.ptr outp 0) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h4_0
  have hl6_8 : s8.locals 6 = some (.ptr dpp 0) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h6_0
  have hl7_8 : s8.locals 7 = some (.ptr dsp 0) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h7_0
  have hl8_8 : s8.locals 8 = some (.ptr stp 0) := by
    simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h8_0
  have hEq0 : EvE Gen.prog s8
      (.bin .eq none (.var 0) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl0_8) (EvE.const _) (by rfl)
  have hEq1 : EvE Gen.prog s8
      (.bin .eq none (.var 1) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl1_8) (EvE.const _) (by rfl)
  have hEq3 : EvE Gen.prog s8
      (.bin .eq none (.var 3) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl3_8) (EvE.const _) (by rfl)
  have hEq4 : EvE Gen.prog s8
      (.bin .eq none (.var 4) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl4_8) (EvE.const _) (by rfl)
  have hEq6 : EvE Gen.prog s8
      (.bin .eq none (.var 6) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl6_8) (EvE.const _) (by rfl)
  have hEq7 : EvE Gen.prog s8
      (.bin .eq none (.var 7) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl7_8) (EvE.const _) (by rfl)
  have hEq8 : EvE Gen.prog s8
      (.bin .eq none (.var 8) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl8_8) (EvE.const _) (by rfl)
  have hNullFalse : EvE Gen.prog s8
      (.lor (.lor (.lor (.lor (.lor (.lor
        (.bin .eq none (.var 0) (.const .null))
        (.bin .eq none (.var 1) (.const .null)))
        (.bin .eq none (.var 3) (.const .null)))
        (.bin .eq none (.var 4) (.const .null)))
        (.bin .eq none (.var 6) (.const .null)))
        (.bin .eq none (.var 7) (.const .null)))
        (.bin .eq none (.var 8) (.const .null))) (boolVal false) :=
    EvE.lor_false
      (EvE.lor_false
        (EvE.lor_false
          (EvE.lor_false
            (EvE.lor_false
              (EvE.lor_false hEq0 (truthy_boolVal false) hEq1 (truthy_boolVal false))
              (truthy_boolVal false) hEq3 (truthy_boolVal false))
            (truthy_boolVal false) hEq4 (truthy_boolVal false))
          (truthy_boolVal false) hEq6 (truthy_boolVal false))
        (truthy_boolVal false) hEq7 (truthy_boolVal false))
      (truthy_boolVal false) hEq8 (truthy_boolVal false)
  have hSkipNull : ExS Gen.prog s8
      (.ite
        (.lor (.lor (.lor (.lor (.lor (.lor
          (.bin .eq none (.var 0) (.const .null))
          (.bin .eq none (.var 1) (.const .null)))
          (.bin .eq none (.var 3) (.const .null)))
          (.bin .eq none (.var 4) (.const .null)))
          (.bin .eq none (.var 6) (.const .null)))
          (.bin .eq none (.var 7) (.const .null)))
          (.bin .eq none (.var 8) (.const .null)))
        (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal s8 :=
    ExS.ite hNullFalse (truthy_boolVal false) ExS.skip
  -- step 9: mcs := info->min_code_size
  have hm8 : s8.mem infoBd = some (gifInfoBlock h) := hmInfo
  have hLoadMcs : EvE Gen.prog s8
      (.load (.int ⟨8, false⟩) (.field (.var 3) 36))
      (.int ⟨8, false⟩ h.minCodeSize) :=
    gif_info_load_u8 h s8 infoBd 36 h.minCodeSize hl3_8 hm8 (by omega)
      (gifInfoBlock_u8_36 h hmcs256)
  let s9 : State :=
    { s8 with locals := s8.locals.upd 19 (.int ⟨8, false⟩ h.minCodeSize) }
  have hSet19 : ExS Gen.prog s8
      (.set 19 (.load (.int ⟨8, false⟩) (.field (.var 3) 36))) .normal s9 :=
    ExS.set hLoadMcs
  -- step 10: min_code_size range guard
  have hl19_9 : s9.locals 19 = some (.int ⟨8, false⟩ h.minCodeSize) := by
    simpa [s9] using (Locals.upd_same s8.locals 19 (.int ⟨8, false⟩ h.minCodeSize))
  have h3_9 : s9.locals 3 = some (.ptr infoBd 0) := by
    simpa [s9, Locals.upd] using hl3_8
  have hm9 : s9.mem infoBd = some (gifInfoBlock h) := hmInfo
  have hCast19_9 : EvE Gen.prog s9 (.cast ⟨32, false⟩ (.var 19))
      (.int ⟨32, false⟩ h.minCodeSize) :=
    EvE.cast (EvE.var hl19_9) (gif_cast_u8_u32 h.minCodeSize hmcs256)
  have hMcsLtF : EvE Gen.prog s9
      (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
        (.const (.int ⟨32, false⟩ 2)))
      (boolVal false) := by
    have hev := EvE.bin hCast19_9
      (EvE.const (p := Gen.prog) (s := s9) (.int ⟨32, false⟩ 2))
      (bin_u32_lt h.minCodeSize 2)
    have hd : decide (h.minCodeSize < 2) = false := decide_eq_false (by omega)
    simpa [hd] using hev
  have hMcsGtF : EvE Gen.prog s9
      (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
        (.const (.int ⟨32, false⟩ 8)))
      (boolVal false) := by
    have hev := EvE.bin hCast19_9
      (EvE.const (p := Gen.prog) (s := s9) (.int ⟨32, false⟩ 8))
      (bin_u32_gt h.minCodeSize 8)
    have hd : decide (h.minCodeSize > 8) = false := decide_eq_false (by omega)
    simpa [hd] using hev
  have hMcsBadEvE : EvE Gen.prog s9
      (.lor
        (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
          (.const (.int ⟨32, false⟩ 2)))
        (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
          (.const (.int ⟨32, false⟩ 8)))) (boolVal false) :=
    EvE.lor_false hMcsLtF (truthy_boolVal false) hMcsGtF (truthy_boolVal false)
  have hSkipMcs : ExS Gen.prog s9
      (.ite
        (.lor
          (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 2)))
          (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 8))))
        (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal s9 :=
    ExS.ite hMcsBadEvE (truthy_boolVal false) ExS.skip
  -- step 11: output-capacity guard
  have hl5_9 : s9.locals 5 = some (.int ⟨64, false⟩ outCap) := by
    simpa [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h5_0
  have hLoadOutSize : EvE Gen.prog s9
      (.load (.int ⟨64, false⟩) (.field (.var 3) 0))
      (.int ⟨64, false⟩ h.outputSize) :=
    gif_info_load_u64 h s9 infoBd 0 h.outputSize h3_9 hm9 (by omega)
      (gifInfoBlock_u64_0 h) hout64
  have hCapFalse : EvE Gen.prog s9
      (.bin .lt (some ⟨64, false⟩) (.var 5)
        (.load (.int ⟨64, false⟩) (.field (.var 3) 0)))
      (boolVal false) := by
    have hev := EvE.bin (EvE.var hl5_9) hLoadOutSize
      (bin_u64_lt outCap h.outputSize)
    have hd : decide (outCap < h.outputSize) = false := decide_eq_false hcapBad
    simpa [hd] using hev
  have hSkipCap : ExS Gen.prog s9
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 5)
          (.load (.int ⟨64, false⟩) (.field (.var 3) 0)))
        (.ret (some (.const (.int ⟨32, true⟩ 21)))) .skip) .normal s9 :=
    ExS.ite hCapFalse (truthy_boolVal false) ExS.skip
  -- step 12: width
  have hLoadWidth : EvE Gen.prog s9
      (.load (.int ⟨16, false⟩) (.field (.var 3) 32))
      (.int ⟨16, false⟩ h.width) :=
    gif_info_load_u16 h s9 infoBd 32 h.width h3_9 hm9 (by omega)
      (gifInfoBlock_u16_32 h) hwidth
  let s10 : State :=
    { s9 with locals := s9.locals.upd 14 (.int ⟨32, false⟩ h.width) }
  have hSet14 : ExS Gen.prog s9
      (.set 14 (.cast ⟨32, false⟩
        (.load (.int ⟨16, false⟩) (.field (.var 3) 32)))) .normal s10 :=
    ExS.set (EvE.cast hLoadWidth (gif_cast_u16_u32 h.width hwidth))
  -- step 13: height
  have h3_10 : s10.locals 3 = some (.ptr infoBd 0) := by
    simpa [s10, Locals.upd] using h3_9
  have hm10 : s10.mem infoBd = some (gifInfoBlock h) := hm9
  have hLoadHeight : EvE Gen.prog s10
      (.load (.int ⟨16, false⟩) (.field (.var 3) 34))
      (.int ⟨16, false⟩ h.height) :=
    gif_info_load_u16 h s10 infoBd 34 h.height h3_10 hm10 (by omega)
      (gifInfoBlock_u16_34 h) hheight
  let s11 : State :=
    { s10 with locals := s10.locals.upd 15 (.int ⟨32, false⟩ h.height) }
  have hSet15 : ExS Gen.prog s10
      (.set 15 (.cast ⟨32, false⟩
        (.load (.int ⟨16, false⟩) (.field (.var 3) 34)))) .normal s11 :=
    ExS.set (EvE.cast hLoadHeight (gif_cast_u16_u32 h.height hheight))
  -- step 14: pixel_count = width * height
  have hl14_11 : s11.locals 14 = some (.int ⟨32, false⟩ h.width) := by
    have h10 : s10.locals 14 = some (.int ⟨32, false⟩ h.width) := by
      simpa [s10] using (Locals.upd_same s9.locals 14 (.int ⟨32, false⟩ h.width))
    simpa [s11, Locals.upd] using h10
  have hl15_11 : s11.locals 15 = some (.int ⟨32, false⟩ h.height) := by
    simpa [s11] using (Locals.upd_same s10.locals 15 (.int ⟨32, false⟩ h.height))
  have hw32 : h.width < 4294967296 := by omega
  have hh32 : h.height < 4294967296 := by omega
  have hwh64 : h.width * h.height < 18446744073709551616 := by
    have hle : h.width * h.height ≤ 65535 * 65535 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hCastW : EvE Gen.prog s11 (.cast ⟨64, false⟩ (.var 14))
      (.int ⟨64, false⟩ h.width) :=
    EvE.cast (EvE.var hl14_11) (u32_u64_cast h.width hw32)
  have hCastH : EvE Gen.prog s11 (.cast ⟨64, false⟩ (.var 15))
      (.int ⟨64, false⟩ h.height) :=
    EvE.cast (EvE.var hl15_11) (u32_u64_cast h.height hh32)
  let s12 : State :=
    { s11 with locals := s11.locals.upd 11 (.int ⟨64, false⟩ (h.width * h.height)) }
  have hSet11 : ExS Gen.prog s11
      (.set 11 (.bin .mul (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 14))
        (.cast ⟨64, false⟩ (.var 15)))) .normal s12 :=
    ExS.set (EvE.bin hCastW hCastH (bin_u64_mul h.width h.height hwh64))
  -- step 15: color_offset
  have h3_12 : s12.locals 3 = some (.ptr infoBd 0) := by
    simpa [s12, s11, s10, Locals.upd] using h3_9
  have hm12 : s12.mem infoBd = some (gifInfoBlock h) := hm9
  have hLoadCO : EvE Gen.prog s12
      (.load (.int ⟨64, false⟩) (.field (.var 3) 8))
      (.int ⟨64, false⟩ h.colorOffset) :=
    gif_info_load_u64 h s12 infoBd 8 h.colorOffset h3_12 hm12 (by omega)
      (gifInfoBlock_u64_8 h) hcoloff64
  let s13 : State :=
    { s12 with locals := s12.locals.upd 12 (.int ⟨64, false⟩ h.colorOffset) }
  have hSet12 : ExS Gen.prog s12
      (.set 12 (.load (.int ⟨64, false⟩) (.field (.var 3) 8))) .normal s13 :=
    ExS.set hLoadCO
  -- step 16: color_entries
  have h3_13 : s13.locals 3 = some (.ptr infoBd 0) := by
    simpa [s13, Locals.upd] using h3_12
  have hm13 : s13.mem infoBd = some (gifInfoBlock h) := hm9
  have hLoadCE : EvE Gen.prog s13
      (.load (.int ⟨64, false⟩) (.field (.var 3) 16))
      (.int ⟨64, false⟩ h.colorEntries) :=
    gif_info_load_u64 h s13 infoBd 16 h.colorEntries h3_13 hm13 (by omega)
      (gifInfoBlock_u64_16 h) hcolent64
  let s14 : State :=
    { s13 with locals := s13.locals.upd 13 (.int ⟨64, false⟩ h.colorEntries) }
  have hSet13 : ExS Gen.prog s13
      (.set 13 (.load (.int ⟨64, false⟩) (.field (.var 3) 16))) .normal s14 :=
    ExS.set hLoadCE
  -- step 17: transparent_index
  have h3_14 : s14.locals 3 = some (.ptr infoBd 0) := by
    simpa [s14, Locals.upd] using h3_13
  have hm14 : s14.mem infoBd = some (gifInfoBlock h) := hm9
  have hLoadTI : EvE Gen.prog s14
      (.load (.int ⟨8, false⟩) (.field (.var 3) 37))
      (.int ⟨8, false⟩ h.transparentIndex) :=
    gif_info_load_u8 h s14 infoBd 37 h.transparentIndex h3_14 hm14 (by omega)
      (gifInfoBlock_u8_37 h htrans)
  let s15 : State :=
    { s14 with locals := s14.locals.upd 20 (.int ⟨8, false⟩ h.transparentIndex) }
  have hSet20 : ExS Gen.prog s14
      (.set 20 (.load (.int ⟨8, false⟩) (.field (.var 3) 37))) .normal s15 :=
    ExS.set hLoadTI
  -- step 18: has_transparent
  have h3_15 : s15.locals 3 = some (.ptr infoBd 0) := by
    simpa [s15, Locals.upd] using h3_14
  have hm15 : s15.mem infoBd = some (gifInfoBlock h) := hm9
  have hLoadHasT : EvE Gen.prog s15
      (.load (.int ⟨8, false⟩) (.field (.var 3) 38))
      (.int ⟨8, false⟩ h.hasTransparent) :=
    gif_info_load_u8 h s15 infoBd 38 h.hasTransparent h3_15 hm15 (by omega)
      (gifInfoBlock_u8_38 h hhas256)
  let s16 : State :=
    { s15 with locals := s15.locals.upd 21 (.int ⟨32, true⟩ h.hasTransparent) }
  have hSet21 : ExS Gen.prog s15
      (.set 21 (.cast ⟨32, true⟩
        (.load (.int ⟨8, false⟩) (.field (.var 3) 38)))) .normal s16 :=
    ExS.set (EvE.cast hLoadHasT (gif_cast_u8_i32 h.hasTransparent hhas256))
  -- step 19: interlaced
  have h3_16 : s16.locals 3 = some (.ptr infoBd 0) := by
    simpa [s16, Locals.upd] using h3_15
  have hm16 : s16.mem infoBd = some (gifInfoBlock h) := hm9
  have hLoadInter : EvE Gen.prog s16
      (.load (.int ⟨8, false⟩) (.field (.var 3) 39))
      (.int ⟨8, false⟩ h.interlaced) :=
    gif_info_load_u8 h s16 infoBd 39 h.interlaced h3_16 hm16 (by omega)
      (gifInfoBlock_u8_39 h hinter256)
  let s17 : State :=
    { s16 with locals := s16.locals.upd 22 (.int ⟨32, true⟩ h.interlaced) }
  have hSet22 : ExS Gen.prog s16
      (.set 22 (.cast ⟨32, true⟩
        (.load (.int ⟨8, false⟩) (.field (.var 3) 39)))) .normal s17 :=
    ExS.set (EvE.cast hLoadInter (gif_cast_u8_i32 h.interlaced hinter256))
  -- step 20: clear_code = 1 << mcs
  have hl19_17 : s17.locals 19 = some (.int ⟨8, false⟩ h.minCodeSize) := by
    simpa [s17, s16, s15, s14, s13, s12, s11, s10, s9, Locals.upd] using hl19_9
  have hCleLe : cle ≤ 256 := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmcs8
    simpa [cle] using this
  have hCleLt : cle < 65536 := by omega
  have hEndcEq : endc = cle + 1 := rfl
  have hCast19_17 : EvE Gen.prog s17 (.cast ⟨32, true⟩ (.var 19))
      (.int ⟨32, true⟩ h.minCodeSize) :=
    EvE.cast (EvE.var hl19_17) (gif_cast_u8_i32 h.minCodeSize hmcs256)
  have hShlEvE : EvE Gen.prog s17
      (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
        (.cast ⟨32, true⟩ (.var 19)))
      (.int ⟨32, false⟩ cle) := by
    have hev := EvE.bin (EvE.const (p := Gen.prog) (s := s17) (.int ⟨32, false⟩ 1))
      hCast19_17 (gif_bin_u32_shl_i32 h.minCodeSize (by omega) (by omega))
    simpa [cle] using hev
  let s18 : State :=
    { s17 with locals := s17.locals.upd 23 (.int ⟨16, false⟩ cle) }
  have hSet23 : ExS Gen.prog s17
      (.set 23 (.cast ⟨16, false⟩
        (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
          (.cast ⟨32, true⟩ (.var 19))))) .normal s18 :=
    ExS.set (EvE.cast hShlEvE (cast_u32_u16_small cle hCleLt))
  -- step 21: end_code = clear_code + 1
  have hl23_18 : s18.locals 23 = some (.int ⟨16, false⟩ cle) := by
    simpa [s18] using (Locals.upd_same s17.locals 23 (.int ⟨16, false⟩ cle))
  have hEndcLt : endc < 65536 := by
    rw [hEndcEq]; omega
  have hCast23_18 : EvE Gen.prog s18 (.cast ⟨32, false⟩ (.var 23))
      (.int ⟨32, false⟩ cle) :=
    EvE.cast (EvE.var hl23_18) (gif_cast_u16_u32 cle hCleLt)
  have hAddEnd : EvE Gen.prog s18
      (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 23))
        (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ endc) := by
    have hev := EvE.bin hCast23_18
      (EvE.const (p := Gen.prog) (s := s18) (.int ⟨32, false⟩ 1))
      (gif_bin_u32_add cle 1 (by omega))
    simpa [endc] using hev
  let s19 : State :=
    { s18 with locals := s18.locals.upd 24 (.int ⟨16, false⟩ endc) }
  have hSet24 : ExS Gen.prog s18
      (.set 24 (.cast ⟨16, false⟩
        (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 23))
          (.const (.int ⟨32, false⟩ 1))))) .normal s19 :=
    ExS.set (EvE.cast hAddEnd (cast_u32_u16_small endc hEndcLt))
  -- step 22: next_code = end_code + 1
  have hl24_19 : s19.locals 24 = some (.int ⟨16, false⟩ endc) := by
    simpa [s19] using (Locals.upd_same s18.locals 24 (.int ⟨16, false⟩ endc))
  have hNextLt : endc + 1 < 65536 := by
    rw [hEndcEq]; omega
  have hCast24_19 : EvE Gen.prog s19 (.cast ⟨32, false⟩ (.var 24))
      (.int ⟨32, false⟩ endc) :=
    EvE.cast (EvE.var hl24_19) (gif_cast_u16_u32 endc hEndcLt)
  have hAddNext : EvE Gen.prog s19
      (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 24))
        (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (endc + 1)) :=
    EvE.bin hCast24_19
      (EvE.const (p := Gen.prog) (s := s19) (.int ⟨32, false⟩ 1))
      (gif_bin_u32_add endc 1 (by omega))
  let s20 : State :=
    { s19 with locals := s19.locals.upd 25 (.int ⟨16, false⟩ (endc + 1)) }
  have hSet25 : ExS Gen.prog s19
      (.set 25 (.cast ⟨16, false⟩
        (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 24))
          (.const (.int ⟨32, false⟩ 1))))) .normal s20 :=
    ExS.set (EvE.cast hAddNext (cast_u32_u16_small (endc + 1) hNextLt))
  -- step 23: code_size = mcs + 1
  have hl19_20 : s20.locals 19 = some (.int ⟨8, false⟩ h.minCodeSize) := by
    simpa [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, Locals.upd]
      using hl19_9
  have hCast19_20 : EvE Gen.prog s20 (.cast ⟨32, false⟩ (.var 19))
      (.int ⟨32, false⟩ h.minCodeSize) :=
    EvE.cast (EvE.var hl19_20) (gif_cast_u8_u32 h.minCodeSize hmcs256)
  let s21 : State :=
    { s20 with locals := s20.locals.upd 28 (.int ⟨32, false⟩ (h.minCodeSize + 1)) }
  have hSet28 : ExS Gen.prog s20
      (.set 28 (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
        (.const (.int ⟨32, false⟩ 1)))) .normal s21 :=
    ExS.set (EvE.bin hCast19_20
      (EvE.const (p := Gen.prog) (s := s20) (.int ⟨32, false⟩ 1))
      (gif_bin_u32_add h.minCodeSize 1 (by omega)))
  have hl9_s1 : s1.locals 9 = some (.int ⟨64, false⟩ 0) := by
    simpa [s1] using (Locals.upd_same s0.locals 9 (.int ⟨64, false⟩ 0))
  have hl10_s2 : s2.locals 10 = some (.int ⟨64, false⟩ 0) := by
    simpa [s2] using (Locals.upd_same s1.locals 10 (.int ⟨64, false⟩ 0))
  have hl11_s12 : s12.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)) := by
    simpa [s12] using (Locals.upd_same s11.locals 11 (.int ⟨64, false⟩ (h.width * h.height)))
  have hl12_s13 : s13.locals 12 = some (.int ⟨64, false⟩ h.colorOffset) := by
    simpa [s13] using (Locals.upd_same s12.locals 12 (.int ⟨64, false⟩ h.colorOffset))
  have hl13_s14 : s14.locals 13 = some (.int ⟨64, false⟩ h.colorEntries) := by
    simpa [s14] using (Locals.upd_same s13.locals 13 (.int ⟨64, false⟩ h.colorEntries))
  have hl14_s10 : s10.locals 14 = some (.int ⟨32, false⟩ h.width) := by
    simpa [s10] using (Locals.upd_same s9.locals 14 (.int ⟨32, false⟩ h.width))
  have hl15_s11 : s11.locals 15 = some (.int ⟨32, false⟩ h.height) := by
    simpa [s11] using (Locals.upd_same s10.locals 15 (.int ⟨32, false⟩ h.height))
  have hl16_s3 : s3.locals 16 = some (.int ⟨32, false⟩ 0) := by
    simpa [s3] using (Locals.upd_same s2.locals 16 (.int ⟨32, false⟩ 0))
  have hl17_s4 : s4.locals 17 = some (.int ⟨32, false⟩ 0) := by
    simpa [s4] using (Locals.upd_same s3.locals 17 (.int ⟨32, false⟩ 0))
  have hl18_s5 : s5.locals 18 = some (.int ⟨32, false⟩ 0) := by
    simpa [s5] using (Locals.upd_same s4.locals 18 (.int ⟨32, false⟩ 0))
  have hl20_s15 : s15.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex) := by
    simpa [s15] using (Locals.upd_same s14.locals 20 (.int ⟨8, false⟩ h.transparentIndex))
  have hl21_s16 : s16.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent) := by
    simpa [s16] using (Locals.upd_same s15.locals 21 (.int ⟨32, true⟩ h.hasTransparent))
  have hl22_s17 : s17.locals 22 = some (.int ⟨32, true⟩ h.interlaced) := by
    simpa [s17] using (Locals.upd_same s16.locals 22 (.int ⟨32, true⟩ h.interlaced))
  have hl25_s20 : s20.locals 25 = some (.int ⟨16, false⟩ (endc + 1)) := by
    simpa [s20] using (Locals.upd_same s19.locals 25 (.int ⟨16, false⟩ (endc + 1)))
  have hl26_s6 : s6.locals 26 = some (.int ⟨16, false⟩ 0) := by
    simpa [s6] using (Locals.upd_same s5.locals 26 (.int ⟨16, false⟩ 0))
  have hl27_s7 : s7.locals 27 = some (.int ⟨8, false⟩ 0) := by
    simpa [s7] using (Locals.upd_same s6.locals 27 (.int ⟨8, false⟩ 0))
  have hl28_s21 : s21.locals 28 = some (.int ⟨32, false⟩ (h.minCodeSize + 1)) := by
    simpa [s21] using (Locals.upd_same s20.locals 28 (.int ⟨32, false⟩ (h.minCodeSize + 1)))
  have hl29_s8 : s8.locals 29 = some (.int ⟨32, true⟩ 0) := by
    simpa [s8] using (Locals.upd_same s7.locals 29 (.int ⟨32, true⟩ 0))
  have hl0P : s21.locals 0 = some (.ptr db 0) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h0_0
  have hl1P : s21.locals 1 = some (.ptr dataB 0) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h1_0
  have hl2P : s21.locals 2 = some (.int ⟨64, false⟩ data.length) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h2_0
  have hl4P : s21.locals 4 = some (.ptr outp 0) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h4_0
  have hl6P : s21.locals 6 = some (.ptr dpp 0) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h6_0
  have hl7P : s21.locals 7 = some (.ptr dsp 0) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h7_0
  have hl8P : s21.locals 8 = some (.ptr stp 0) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h8_0
  have hl9P : s21.locals 9 = some (.int ⟨64, false⟩ 0) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, Locals.upd] using hl9_s1
  have hl10P : s21.locals 10 = some (.int ⟨64, false⟩ 0) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, Locals.upd] using hl10_s2
  have hl11P : s21.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, Locals.upd] using hl11_s12
  have hl12P : s21.locals 12 = some (.int ⟨64, false⟩ h.colorOffset) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, Locals.upd] using hl12_s13
  have hl13P : s21.locals 13 = some (.int ⟨64, false⟩ h.colorEntries) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, Locals.upd] using hl13_s14
  have hl14P : s21.locals 14 = some (.int ⟨32, false⟩ h.width) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, Locals.upd] using hl14_s10
  have hl15P : s21.locals 15 = some (.int ⟨32, false⟩ h.height) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, Locals.upd] using hl15_s11
  have hl16P : s21.locals 16 = some (.int ⟨32, false⟩ 0) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, Locals.upd] using hl16_s3
  have hl17P : s21.locals 17 = some (.int ⟨32, false⟩ 0) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, Locals.upd] using hl17_s4
  have hl18P : s21.locals 18 = some (.int ⟨32, false⟩ 0) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, Locals.upd] using hl18_s5
  have hl19P : s21.locals 19 = some (.int ⟨8, false⟩ h.minCodeSize) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, Locals.upd] using hl19_9
  have hl20P : s21.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex) := by
    simpa [s21, s20, s19, s18, s17, s16, Locals.upd] using hl20_s15
  have hl21P : s21.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent) := by
    simpa [s21, s20, s19, s18, s17, Locals.upd] using hl21_s16
  have hl22P : s21.locals 22 = some (.int ⟨32, true⟩ h.interlaced) := by
    simpa [s21, s20, s19, s18, Locals.upd] using hl22_s17
  have hl23P : s21.locals 23 = some (.int ⟨16, false⟩ cle) := by
    simpa [s21, s20, s19, Locals.upd] using hl23_18
  have hl24P : s21.locals 24 = some (.int ⟨16, false⟩ endc) := by
    simpa [s21, s20, Locals.upd] using hl24_19
  have hl25P : s21.locals 25 = some (.int ⟨16, false⟩ (endc + 1)) := by
    simpa [s21, Locals.upd] using hl25_s20
  have hl26P : s21.locals 26 = some (.int ⟨16, false⟩ 0) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, Locals.upd] using hl26_s6
  have hl27P : s21.locals 27 = some (.int ⟨8, false⟩ 0) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, Locals.upd] using hl27_s7
  have hl28P : s21.locals 28 = some (.int ⟨32, false⟩ (h.minCodeSize + 1)) := hl28_s21
  have hl29P : s21.locals 29 = some (.int ⟨32, true⟩ 0) := by
    simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, Locals.upd] using hl29_s8
  have hcleEq : cle = 2 ^ h.minCodeSize := rfl
  have hendcEq : endc = cle + 1 := rfl
  have hclePos : 0 < cle := by
    have hp : 4 ≤ 2 ^ h.minCodeSize := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmcs2
      simpa using this
    simp [cle]
    omega
  have hpw256 : 2 ^ h.minCodeSize ≤ 256 := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmcs8
    simpa using this
  have hInvP : GifLoopInv h d data db dataB outp dpp dsp stp
      m h.minCodeSize cle endc (List.replicate h.outputSize 0)
      pblk sblk stkblk stInit s21 := by
    refine
      { mDB := hmD
        mData := hmData
        mOut := hmOut
        mP := hmP
        mS := hmS
        mStk := hmStk
        memOther := by intro j _ _ _ _ _ _; rfl
        houtb := by simp [gifPixels, stInit]
        hpm := by simpa [stInit] using hpm0
        hsm := by simpa [stInit] using hsm0
        hstk := hstk0
        hplen := by simp [stInit]
        hslen := by simp [stInit]
        hchain := by
          intro j hj hjlt
          have hget : stInit.dictPrefix.getD j 0 = 0 := by
            apply gif_getD_replicate_zero
            simpa [stInit] using hjlt
          rw [hget]
          omega
        hro := hro
        l0 := hl0P
        l1 := hl1P
        l2 := hl2P
        l4 := hl4P
        l6 := hl6P
        l7 := hl7P
        l8 := hl8P
        l9 := by simpa [stInit] using hl9P
        l10 := by simpa [stInit] using hl10P
        l11 := hl11P
        l12 := hl12P
        l13 := hl13P
        l14 := hl14P
        l15 := hl15P
        l16 := by simpa [stInit, gifCursorRunS] using hl16P
        l17 := by simpa [stInit, gifCursorRunS] using hl17P
        l18 := by simpa [stInit, gifCursorRunS] using hl18P
        l19 := hl19P
        l20 := hl20P
        l21 := hl21P
        l22 := hl22P
        l23 := hl23P
        l24 := hl24P
        l25 := by simpa [stInit, endc] using hl25P
        l26 := by simpa [stInit] using hl26P
        l27 := by simpa [stInit] using hl27P
        l28 := by simpa [stInit] using hl28P
        l29 := by simpa [stInit] using hl29P
        houtle := by simp [stInit]
        hnextle := by
          simp [stInit]
          omega
        hnextge := by simp [stInit, endc]
        hnextbit := by simp [stInit, endc, cle]
        hcodePos := by simp [stInit]
        hcodeGe := by simp [stInit]; omega
        hcodeLe := by simp [stInit]; omega
        holdLt := by simp [stInit]
        hold64 := by simp [stInit]
        hbitLe := by simp [stInit] }
  have hChain : ∀ (k : Stmt) (r : Outcome) (sFin : State),
      ExS Gen.prog s21 k r sFin →
      ExS Gen.prog s0 (gifDecodePrefix k) r sFin := by
    intro k r sFin hk
    refine ExS.seq hSet9 ?_
    refine ExS.seq hSet10 ?_
    refine ExS.seq hSet16 ?_
    refine ExS.seq hSet17 ?_
    refine ExS.seq hSet18 ?_
    refine ExS.seq hSet26 ?_
    refine ExS.seq hSet27 ?_
    refine ExS.seq hSet29 ?_
    refine ExS.seq hSkipNull ?_
    refine ExS.seq hSet19 ?_
    refine ExS.seq hSkipMcs ?_
    refine ExS.seq hSkipCap ?_
    refine ExS.seq hSet14 ?_
    refine ExS.seq hSet15 ?_
    refine ExS.seq hSet11 ?_
    refine ExS.seq hSet12 ?_
    refine ExS.seq hSet13 ?_
    refine ExS.seq hSet20 ?_
    refine ExS.seq hSet21 ?_
    refine ExS.seq hSet22 ?_
    refine ExS.seq hSet23 ?_
    refine ExS.seq hSet24 ?_
    refine ExS.seq hSet25 ?_
    refine ExS.seq hSet28 ?_
    exact hk
  exact ⟨s21, by simpa [cle, endc, stInit] using hInvP, hChain⟩

theorem ni_gif_decode_into_exs (bytesSize : Nat)
    (m : Mem) (h : GifInfo) (d data pblk sblk stkblk px : List UInt8)
    (db dataB infoBd outp dpp dsp stp outCap : Nat) (ro : Bool)
    (hmD : m db = some d)
    (hmData : m dataB = some data)
    (hmInfo : m infoBd = some (gifInfoBlock h))
    (hmOut : m outp = some (List.replicate h.outputSize 0))
    (hmP : m dpp = some pblk)
    (hmS : m dsp = some sblk)
    (hmStk : m stp = some stkblk)
    (hpm0 : GifPrefixMem pblk (List.replicate (2 ^ h.minCodeSize + 2) 0))
    (hsm0 : GifSuffixMem sblk (List.replicate (2 ^ h.minCodeSize + 2) 0))
    (hstk0 : GifStackMem stkblk [])
    (hne : GifBasesDistinct db dataB outp dpp dsp stp)
    (hbounds : GifInfoBounds h)
    (hw : 0 < h.width)
    (houtSize : h.outputSize = 4 * (h.width * h.height))
    (hinter : h.interlaced = 0 ∨ h.interlaced = 1)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1)
    (hcol64 : h.colorOffset + h.colorEntries * 3 < 18446744073709551616)
    (hcolpal : h.colorOffset + h.colorEntries * 3 ≤ d.length)
    (hdataSafe : data.length * 8 + 16 < 18446744073709551616)
    (hro : ro = false)
    (hdec : gifDecodeInto d h data outCap = .ok px) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
        ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
          .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
          .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
      Gen.ni_gif_decode_into.body (.ret (some (.int ⟨32, true⟩ 0))) s' ∧
      s'.mem outp = some px ∧ s'.ro = false ∧
      (∀ j, j ≠ db → j ≠ dataB → j ≠ outp → j ≠ dpp → j ≠ dsp → j ≠ stp →
        s'.mem j = m j) := by
  obtain ⟨hout64, hcoloff64, hcolent64, _hdataoff64, hwidth, hheight, hmcs256,
    htrans, hhas256, hinter256⟩ := hbounds
  -- Unpack the decode specification.
  have hmcsBad : ¬ (h.minCodeSize < 2 ∨ h.minCodeSize > 8) := by
    intro hb
    simp [gifDecodeInto, hb] at hdec
  have hmcs2 : 2 ≤ h.minCodeSize := by omega
  have hmcs8 : h.minCodeSize ≤ 8 := by omega
  have hcapBad : ¬ (outCap < h.outputSize) := by
    intro hb
    simp [gifDecodeInto, hmcsBad, hb] at hdec
  have hdec' := hdec
  simp only [gifDecodeInto, hmcsBad, hcapBad, ite_false] at hdec'
  cases hlzw : gifLzw data h.minCodeSize (h.width * h.height) with
  | error e =>
      simp [hlzw] at hdec'
  | ok idxs =>
      simp only [hlzw] at hdec'
      have hokColor : gifColorIndexOK h idxs = true := by
        by_cases hok : gifColorIndexOK h idxs = true
        · exact hok
        · have hfalse : gifColorIndexOK h idxs = false := by
            cases hb : gifColorIndexOK h idxs <;> simp_all
          simp [hfalse] at hdec'
      have hpxEq : gifPixels d h idxs = px := by
        have hh := hdec'
        simp only [hokColor, if_true, Except.ok.injEq] at hh
        exact hh
      have hcolorIdx : ∀ idx ∈ idxs, idx < h.colorEntries :=
        (gifColorIndexOK_iff h idxs).mp hokColor
      let cle : Nat := 2 ^ h.minCodeSize
      let endc : Nat := 2 ^ h.minCodeSize + 1
      let stInit : GifLzwSt :=
        { bitPos := 0, codeSize := h.minCodeSize + 1,
          dictPrefix := List.replicate (2 ^ h.minCodeSize + 2) 0,
          dictSuffix := List.replicate (2 ^ h.minCodeSize + 2) 0,
          oldCode := 0, firstChar := 0, nextCode := 2 ^ h.minCodeSize + 2,
          haveOld := false, out := [] }
      have hloopSpec : gifLzwLoop data h.minCodeSize cle endc (h.width * h.height)
          (data.length * 8 + h.width * h.height + 1) stInit = .ok idxs := by
        have hh := hlzw
        simp [gifLzw, hmcsBad, cle, endc, stInit] at hh
        exact hh
      -- prologue
      let s0 : State :=
        ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
          ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
            .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
            .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
      have h0_0 : s0.locals 0 = some (.ptr db 0) := rfl
      have h1_0 : s0.locals 1 = some (.ptr dataB 0) := rfl
      have h2_0 : s0.locals 2 = some (.int ⟨64, false⟩ data.length) := rfl
      have h3_0 : s0.locals 3 = some (.ptr infoBd 0) := rfl
      have h4_0 : s0.locals 4 = some (.ptr outp 0) := rfl
      have h5_0 : s0.locals 5 = some (.int ⟨64, false⟩ outCap) := rfl
      have h6_0 : s0.locals 6 = some (.ptr dpp 0) := rfl
      have h7_0 : s0.locals 7 = some (.ptr dsp 0) := rfl
      have h8_0 : s0.locals 8 = some (.ptr stp 0) := rfl
      -- step 0: out_pos := 0
      let s1 : State :=
        { s0 with locals := s0.locals.upd 9 (.int ⟨64, false⟩ 0) }
      have hSet9 : ExS Gen.prog s0
          (.set 9 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s1 :=
        ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s0) (.int ⟨32, false⟩ 0))
          (u32_u64_cast 0 (by decide)))
      -- step 1: bit_pos := 0
      let s2 : State :=
        { s1 with locals := s1.locals.upd 10 (.int ⟨64, false⟩ 0) }
      have hSet10 : ExS Gen.prog s1
          (.set 10 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s2 :=
        ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s1) (.int ⟨32, false⟩ 0))
          (u32_u64_cast 0 (by decide)))
      -- steps 2..4: x, y, pass := 0
      let s3 : State :=
        { s2 with locals := s2.locals.upd 16 (.int ⟨32, false⟩ 0) }
      have hSet16 : ExS Gen.prog s2
          (.set 16 (.const (.int ⟨32, false⟩ 0))) .normal s3 :=
        ExS.set (EvE.const (p := Gen.prog) (s := s2) (.int ⟨32, false⟩ 0))
      let s4 : State :=
        { s3 with locals := s3.locals.upd 17 (.int ⟨32, false⟩ 0) }
      have hSet17 : ExS Gen.prog s3
          (.set 17 (.const (.int ⟨32, false⟩ 0))) .normal s4 :=
        ExS.set (EvE.const (p := Gen.prog) (s := s3) (.int ⟨32, false⟩ 0))
      let s5 : State :=
        { s4 with locals := s4.locals.upd 18 (.int ⟨32, false⟩ 0) }
      have hSet18 : ExS Gen.prog s4
          (.set 18 (.const (.int ⟨32, false⟩ 0))) .normal s5 :=
        ExS.set (EvE.const (p := Gen.prog) (s := s4) (.int ⟨32, false⟩ 0))
      -- step 5: old_code := 0
      let s6 : State :=
        { s5 with locals := s5.locals.upd 26 (.int ⟨16, false⟩ 0) }
      have hSet26 : ExS Gen.prog s5
          (.set 26 (.cast ⟨16, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s6 :=
        ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s5) (.int ⟨32, false⟩ 0))
          (cast_u32_u16_small 0 (by decide)))
      -- step 6: first_char := 0
      let s7 : State :=
        { s6 with locals := s6.locals.upd 27 (.int ⟨8, false⟩ 0) }
      have hSet27 : ExS Gen.prog s6
          (.set 27 (.cast ⟨8, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s7 :=
        ExS.set (EvE.cast (EvE.const (p := Gen.prog) (s := s6) (.int ⟨32, false⟩ 0))
          (by simp [evalCast, IntTy.modulus]))
      -- step 7: have_old := 0
      let s8 : State :=
        { s7 with locals := s7.locals.upd 29 (.int ⟨32, true⟩ 0) }
      have hSet29 : ExS Gen.prog s7
          (.set 29 (.const (.int ⟨32, true⟩ 0))) .normal s8 :=
        ExS.set (EvE.const (p := Gen.prog) (s := s7) (.int ⟨32, true⟩ 0))
      -- parameter null checks at s8
      have hl0_8 : s8.locals 0 = some (.ptr db 0) := by
        simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h0_0
      have hl1_8 : s8.locals 1 = some (.ptr dataB 0) := by
        simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h1_0
      have hl3_8 : s8.locals 3 = some (.ptr infoBd 0) := by
        simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h3_0
      have hl4_8 : s8.locals 4 = some (.ptr outp 0) := by
        simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h4_0
      have hl6_8 : s8.locals 6 = some (.ptr dpp 0) := by
        simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h6_0
      have hl7_8 : s8.locals 7 = some (.ptr dsp 0) := by
        simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h7_0
      have hl8_8 : s8.locals 8 = some (.ptr stp 0) := by
        simpa [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h8_0
      have hEq0 : EvE Gen.prog s8
          (.bin .eq none (.var 0) (.const .null)) (boolVal false) :=
        EvE.bin (EvE.var hl0_8) (EvE.const _) (by rfl)
      have hEq1 : EvE Gen.prog s8
          (.bin .eq none (.var 1) (.const .null)) (boolVal false) :=
        EvE.bin (EvE.var hl1_8) (EvE.const _) (by rfl)
      have hEq3 : EvE Gen.prog s8
          (.bin .eq none (.var 3) (.const .null)) (boolVal false) :=
        EvE.bin (EvE.var hl3_8) (EvE.const _) (by rfl)
      have hEq4 : EvE Gen.prog s8
          (.bin .eq none (.var 4) (.const .null)) (boolVal false) :=
        EvE.bin (EvE.var hl4_8) (EvE.const _) (by rfl)
      have hEq6 : EvE Gen.prog s8
          (.bin .eq none (.var 6) (.const .null)) (boolVal false) :=
        EvE.bin (EvE.var hl6_8) (EvE.const _) (by rfl)
      have hEq7 : EvE Gen.prog s8
          (.bin .eq none (.var 7) (.const .null)) (boolVal false) :=
        EvE.bin (EvE.var hl7_8) (EvE.const _) (by rfl)
      have hEq8 : EvE Gen.prog s8
          (.bin .eq none (.var 8) (.const .null)) (boolVal false) :=
        EvE.bin (EvE.var hl8_8) (EvE.const _) (by rfl)
      have hNullFalse : EvE Gen.prog s8
          (.lor (.lor (.lor (.lor (.lor (.lor
            (.bin .eq none (.var 0) (.const .null))
            (.bin .eq none (.var 1) (.const .null)))
            (.bin .eq none (.var 3) (.const .null)))
            (.bin .eq none (.var 4) (.const .null)))
            (.bin .eq none (.var 6) (.const .null)))
            (.bin .eq none (.var 7) (.const .null)))
            (.bin .eq none (.var 8) (.const .null))) (boolVal false) :=
        EvE.lor_false
          (EvE.lor_false
            (EvE.lor_false
              (EvE.lor_false
                (EvE.lor_false
                  (EvE.lor_false hEq0 (truthy_boolVal false) hEq1 (truthy_boolVal false))
                  (truthy_boolVal false) hEq3 (truthy_boolVal false))
                (truthy_boolVal false) hEq4 (truthy_boolVal false))
              (truthy_boolVal false) hEq6 (truthy_boolVal false))
            (truthy_boolVal false) hEq7 (truthy_boolVal false))
          (truthy_boolVal false) hEq8 (truthy_boolVal false)
      have hSkipNull : ExS Gen.prog s8
          (.ite
            (.lor (.lor (.lor (.lor (.lor (.lor
              (.bin .eq none (.var 0) (.const .null))
              (.bin .eq none (.var 1) (.const .null)))
              (.bin .eq none (.var 3) (.const .null)))
              (.bin .eq none (.var 4) (.const .null)))
              (.bin .eq none (.var 6) (.const .null)))
              (.bin .eq none (.var 7) (.const .null)))
              (.bin .eq none (.var 8) (.const .null)))
            (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal s8 :=
        ExS.ite hNullFalse (truthy_boolVal false) ExS.skip
      -- step 9: mcs := info->min_code_size
      have hm8 : s8.mem infoBd = some (gifInfoBlock h) := hmInfo
      have hLoadMcs : EvE Gen.prog s8
          (.load (.int ⟨8, false⟩) (.field (.var 3) 36))
          (.int ⟨8, false⟩ h.minCodeSize) :=
        gif_info_load_u8 h s8 infoBd 36 h.minCodeSize hl3_8 hm8 (by omega)
          (gifInfoBlock_u8_36 h hmcs256)
      let s9 : State :=
        { s8 with locals := s8.locals.upd 19 (.int ⟨8, false⟩ h.minCodeSize) }
      have hSet19 : ExS Gen.prog s8
          (.set 19 (.load (.int ⟨8, false⟩) (.field (.var 3) 36))) .normal s9 :=
        ExS.set hLoadMcs
      -- step 10: min_code_size range guard
      have hl19_9 : s9.locals 19 = some (.int ⟨8, false⟩ h.minCodeSize) := by
        simpa [s9] using (Locals.upd_same s8.locals 19 (.int ⟨8, false⟩ h.minCodeSize))
      have h3_9 : s9.locals 3 = some (.ptr infoBd 0) := by
        simpa [s9, Locals.upd] using hl3_8
      have hm9 : s9.mem infoBd = some (gifInfoBlock h) := hmInfo
      have hCast19_9 : EvE Gen.prog s9 (.cast ⟨32, false⟩ (.var 19))
          (.int ⟨32, false⟩ h.minCodeSize) :=
        EvE.cast (EvE.var hl19_9) (gif_cast_u8_u32 h.minCodeSize hmcs256)
      have hMcsLtF : EvE Gen.prog s9
          (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 2)))
          (boolVal false) := by
        have hev := EvE.bin hCast19_9
          (EvE.const (p := Gen.prog) (s := s9) (.int ⟨32, false⟩ 2))
          (bin_u32_lt h.minCodeSize 2)
        have hd : decide (h.minCodeSize < 2) = false := decide_eq_false (by omega)
        simpa [hd] using hev
      have hMcsGtF : EvE Gen.prog s9
          (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 8)))
          (boolVal false) := by
        have hev := EvE.bin hCast19_9
          (EvE.const (p := Gen.prog) (s := s9) (.int ⟨32, false⟩ 8))
          (bin_u32_gt h.minCodeSize 8)
        have hd : decide (h.minCodeSize > 8) = false := decide_eq_false (by omega)
        simpa [hd] using hev
      have hMcsBadEvE : EvE Gen.prog s9
          (.lor
            (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
              (.const (.int ⟨32, false⟩ 2)))
            (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
              (.const (.int ⟨32, false⟩ 8)))) (boolVal false) :=
        EvE.lor_false hMcsLtF (truthy_boolVal false) hMcsGtF (truthy_boolVal false)
      have hSkipMcs : ExS Gen.prog s9
          (.ite
            (.lor
              (.bin .lt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
                (.const (.int ⟨32, false⟩ 2)))
              (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
                (.const (.int ⟨32, false⟩ 8))))
            (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal s9 :=
        ExS.ite hMcsBadEvE (truthy_boolVal false) ExS.skip
      -- step 11: output-capacity guard
      have hl5_9 : s9.locals 5 = some (.int ⟨64, false⟩ outCap) := by
        simpa [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h5_0
      have hLoadOutSize : EvE Gen.prog s9
          (.load (.int ⟨64, false⟩) (.field (.var 3) 0))
          (.int ⟨64, false⟩ h.outputSize) :=
        gif_info_load_u64 h s9 infoBd 0 h.outputSize h3_9 hm9 (by omega)
          (gifInfoBlock_u64_0 h) hout64
      have hCapFalse : EvE Gen.prog s9
          (.bin .lt (some ⟨64, false⟩) (.var 5)
            (.load (.int ⟨64, false⟩) (.field (.var 3) 0)))
          (boolVal false) := by
        have hev := EvE.bin (EvE.var hl5_9) hLoadOutSize
          (bin_u64_lt outCap h.outputSize)
        have hd : decide (outCap < h.outputSize) = false := decide_eq_false hcapBad
        simpa [hd] using hev
      have hSkipCap : ExS Gen.prog s9
          (.ite (.bin .lt (some ⟨64, false⟩) (.var 5)
              (.load (.int ⟨64, false⟩) (.field (.var 3) 0)))
            (.ret (some (.const (.int ⟨32, true⟩ 21)))) .skip) .normal s9 :=
        ExS.ite hCapFalse (truthy_boolVal false) ExS.skip
      -- step 12: width
      have hLoadWidth : EvE Gen.prog s9
          (.load (.int ⟨16, false⟩) (.field (.var 3) 32))
          (.int ⟨16, false⟩ h.width) :=
        gif_info_load_u16 h s9 infoBd 32 h.width h3_9 hm9 (by omega)
          (gifInfoBlock_u16_32 h) hwidth
      let s10 : State :=
        { s9 with locals := s9.locals.upd 14 (.int ⟨32, false⟩ h.width) }
      have hSet14 : ExS Gen.prog s9
          (.set 14 (.cast ⟨32, false⟩
            (.load (.int ⟨16, false⟩) (.field (.var 3) 32)))) .normal s10 :=
        ExS.set (EvE.cast hLoadWidth (gif_cast_u16_u32 h.width hwidth))
      -- step 13: height
      have h3_10 : s10.locals 3 = some (.ptr infoBd 0) := by
        simpa [s10, Locals.upd] using h3_9
      have hm10 : s10.mem infoBd = some (gifInfoBlock h) := hm9
      have hLoadHeight : EvE Gen.prog s10
          (.load (.int ⟨16, false⟩) (.field (.var 3) 34))
          (.int ⟨16, false⟩ h.height) :=
        gif_info_load_u16 h s10 infoBd 34 h.height h3_10 hm10 (by omega)
          (gifInfoBlock_u16_34 h) hheight
      let s11 : State :=
        { s10 with locals := s10.locals.upd 15 (.int ⟨32, false⟩ h.height) }
      have hSet15 : ExS Gen.prog s10
          (.set 15 (.cast ⟨32, false⟩
            (.load (.int ⟨16, false⟩) (.field (.var 3) 34)))) .normal s11 :=
        ExS.set (EvE.cast hLoadHeight (gif_cast_u16_u32 h.height hheight))
      -- step 14: pixel_count = width * height
      have hl14_11 : s11.locals 14 = some (.int ⟨32, false⟩ h.width) := by
        have h10 : s10.locals 14 = some (.int ⟨32, false⟩ h.width) := by
          simpa [s10] using (Locals.upd_same s9.locals 14 (.int ⟨32, false⟩ h.width))
        simpa [s11, Locals.upd] using h10
      have hl15_11 : s11.locals 15 = some (.int ⟨32, false⟩ h.height) := by
        simpa [s11] using (Locals.upd_same s10.locals 15 (.int ⟨32, false⟩ h.height))
      have hw32 : h.width < 4294967296 := by omega
      have hh32 : h.height < 4294967296 := by omega
      have hwh64 : h.width * h.height < 18446744073709551616 := by
        have hle : h.width * h.height ≤ 65535 * 65535 :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      have hCastW : EvE Gen.prog s11 (.cast ⟨64, false⟩ (.var 14))
          (.int ⟨64, false⟩ h.width) :=
        EvE.cast (EvE.var hl14_11) (u32_u64_cast h.width hw32)
      have hCastH : EvE Gen.prog s11 (.cast ⟨64, false⟩ (.var 15))
          (.int ⟨64, false⟩ h.height) :=
        EvE.cast (EvE.var hl15_11) (u32_u64_cast h.height hh32)
      let s12 : State :=
        { s11 with locals := s11.locals.upd 11 (.int ⟨64, false⟩ (h.width * h.height)) }
      have hSet11 : ExS Gen.prog s11
          (.set 11 (.bin .mul (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.var 14))
            (.cast ⟨64, false⟩ (.var 15)))) .normal s12 :=
        ExS.set (EvE.bin hCastW hCastH (bin_u64_mul h.width h.height hwh64))
      -- step 15: color_offset
      have h3_12 : s12.locals 3 = some (.ptr infoBd 0) := by
        simpa [s12, s11, s10, Locals.upd] using h3_9
      have hm12 : s12.mem infoBd = some (gifInfoBlock h) := hm9
      have hLoadCO : EvE Gen.prog s12
          (.load (.int ⟨64, false⟩) (.field (.var 3) 8))
          (.int ⟨64, false⟩ h.colorOffset) :=
        gif_info_load_u64 h s12 infoBd 8 h.colorOffset h3_12 hm12 (by omega)
          (gifInfoBlock_u64_8 h) hcoloff64
      let s13 : State :=
        { s12 with locals := s12.locals.upd 12 (.int ⟨64, false⟩ h.colorOffset) }
      have hSet12 : ExS Gen.prog s12
          (.set 12 (.load (.int ⟨64, false⟩) (.field (.var 3) 8))) .normal s13 :=
        ExS.set hLoadCO
      -- step 16: color_entries
      have h3_13 : s13.locals 3 = some (.ptr infoBd 0) := by
        simpa [s13, Locals.upd] using h3_12
      have hm13 : s13.mem infoBd = some (gifInfoBlock h) := hm9
      have hLoadCE : EvE Gen.prog s13
          (.load (.int ⟨64, false⟩) (.field (.var 3) 16))
          (.int ⟨64, false⟩ h.colorEntries) :=
        gif_info_load_u64 h s13 infoBd 16 h.colorEntries h3_13 hm13 (by omega)
          (gifInfoBlock_u64_16 h) hcolent64
      let s14 : State :=
        { s13 with locals := s13.locals.upd 13 (.int ⟨64, false⟩ h.colorEntries) }
      have hSet13 : ExS Gen.prog s13
          (.set 13 (.load (.int ⟨64, false⟩) (.field (.var 3) 16))) .normal s14 :=
        ExS.set hLoadCE
      -- step 17: transparent_index
      have h3_14 : s14.locals 3 = some (.ptr infoBd 0) := by
        simpa [s14, Locals.upd] using h3_13
      have hm14 : s14.mem infoBd = some (gifInfoBlock h) := hm9
      have hLoadTI : EvE Gen.prog s14
          (.load (.int ⟨8, false⟩) (.field (.var 3) 37))
          (.int ⟨8, false⟩ h.transparentIndex) :=
        gif_info_load_u8 h s14 infoBd 37 h.transparentIndex h3_14 hm14 (by omega)
          (gifInfoBlock_u8_37 h htrans)
      let s15 : State :=
        { s14 with locals := s14.locals.upd 20 (.int ⟨8, false⟩ h.transparentIndex) }
      have hSet20 : ExS Gen.prog s14
          (.set 20 (.load (.int ⟨8, false⟩) (.field (.var 3) 37))) .normal s15 :=
        ExS.set hLoadTI
      -- step 18: has_transparent
      have h3_15 : s15.locals 3 = some (.ptr infoBd 0) := by
        simpa [s15, Locals.upd] using h3_14
      have hm15 : s15.mem infoBd = some (gifInfoBlock h) := hm9
      have hLoadHasT : EvE Gen.prog s15
          (.load (.int ⟨8, false⟩) (.field (.var 3) 38))
          (.int ⟨8, false⟩ h.hasTransparent) :=
        gif_info_load_u8 h s15 infoBd 38 h.hasTransparent h3_15 hm15 (by omega)
          (gifInfoBlock_u8_38 h hhas256)
      let s16 : State :=
        { s15 with locals := s15.locals.upd 21 (.int ⟨32, true⟩ h.hasTransparent) }
      have hSet21 : ExS Gen.prog s15
          (.set 21 (.cast ⟨32, true⟩
            (.load (.int ⟨8, false⟩) (.field (.var 3) 38)))) .normal s16 :=
        ExS.set (EvE.cast hLoadHasT (gif_cast_u8_i32 h.hasTransparent hhas256))
      -- step 19: interlaced
      have h3_16 : s16.locals 3 = some (.ptr infoBd 0) := by
        simpa [s16, Locals.upd] using h3_15
      have hm16 : s16.mem infoBd = some (gifInfoBlock h) := hm9
      have hLoadInter : EvE Gen.prog s16
          (.load (.int ⟨8, false⟩) (.field (.var 3) 39))
          (.int ⟨8, false⟩ h.interlaced) :=
        gif_info_load_u8 h s16 infoBd 39 h.interlaced h3_16 hm16 (by omega)
          (gifInfoBlock_u8_39 h hinter256)
      let s17 : State :=
        { s16 with locals := s16.locals.upd 22 (.int ⟨32, true⟩ h.interlaced) }
      have hSet22 : ExS Gen.prog s16
          (.set 22 (.cast ⟨32, true⟩
            (.load (.int ⟨8, false⟩) (.field (.var 3) 39)))) .normal s17 :=
        ExS.set (EvE.cast hLoadInter (gif_cast_u8_i32 h.interlaced hinter256))
      -- step 20: clear_code = 1 << mcs
      have hl19_17 : s17.locals 19 = some (.int ⟨8, false⟩ h.minCodeSize) := by
        simpa [s17, s16, s15, s14, s13, s12, s11, s10, s9, Locals.upd] using hl19_9
      have hCleLe : cle ≤ 256 := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmcs8
        simpa [cle] using this
      have hCleLt : cle < 65536 := by omega
      have hEndcEq : endc = cle + 1 := rfl
      have hCast19_17 : EvE Gen.prog s17 (.cast ⟨32, true⟩ (.var 19))
          (.int ⟨32, true⟩ h.minCodeSize) :=
        EvE.cast (EvE.var hl19_17) (gif_cast_u8_i32 h.minCodeSize hmcs256)
      have hShlEvE : EvE Gen.prog s17
          (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
            (.cast ⟨32, true⟩ (.var 19)))
          (.int ⟨32, false⟩ cle) := by
        have hev := EvE.bin (EvE.const (p := Gen.prog) (s := s17) (.int ⟨32, false⟩ 1))
          hCast19_17 (gif_bin_u32_shl_i32 h.minCodeSize (by omega) (by omega))
        simpa [cle] using hev
      let s18 : State :=
        { s17 with locals := s17.locals.upd 23 (.int ⟨16, false⟩ cle) }
      have hSet23 : ExS Gen.prog s17
          (.set 23 (.cast ⟨16, false⟩
            (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
              (.cast ⟨32, true⟩ (.var 19))))) .normal s18 :=
        ExS.set (EvE.cast hShlEvE (cast_u32_u16_small cle hCleLt))
      -- step 21: end_code = clear_code + 1
      have hl23_18 : s18.locals 23 = some (.int ⟨16, false⟩ cle) := by
        simpa [s18] using (Locals.upd_same s17.locals 23 (.int ⟨16, false⟩ cle))
      have hEndcLt : endc < 65536 := by
        rw [hEndcEq]; omega
      have hCast23_18 : EvE Gen.prog s18 (.cast ⟨32, false⟩ (.var 23))
          (.int ⟨32, false⟩ cle) :=
        EvE.cast (EvE.var hl23_18) (gif_cast_u16_u32 cle hCleLt)
      have hAddEnd : EvE Gen.prog s18
          (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 23))
            (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨32, false⟩ endc) := by
        have hev := EvE.bin hCast23_18
          (EvE.const (p := Gen.prog) (s := s18) (.int ⟨32, false⟩ 1))
          (gif_bin_u32_add cle 1 (by omega))
        simpa [endc] using hev
      let s19 : State :=
        { s18 with locals := s18.locals.upd 24 (.int ⟨16, false⟩ endc) }
      have hSet24 : ExS Gen.prog s18
          (.set 24 (.cast ⟨16, false⟩
            (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 23))
              (.const (.int ⟨32, false⟩ 1))))) .normal s19 :=
        ExS.set (EvE.cast hAddEnd (cast_u32_u16_small endc hEndcLt))
      -- step 22: next_code = end_code + 1
      have hl24_19 : s19.locals 24 = some (.int ⟨16, false⟩ endc) := by
        simpa [s19] using (Locals.upd_same s18.locals 24 (.int ⟨16, false⟩ endc))
      have hNextLt : endc + 1 < 65536 := by
        rw [hEndcEq]; omega
      have hCast24_19 : EvE Gen.prog s19 (.cast ⟨32, false⟩ (.var 24))
          (.int ⟨32, false⟩ endc) :=
        EvE.cast (EvE.var hl24_19) (gif_cast_u16_u32 endc hEndcLt)
      have hAddNext : EvE Gen.prog s19
          (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 24))
            (.const (.int ⟨32, false⟩ 1)))
          (.int ⟨32, false⟩ (endc + 1)) :=
        EvE.bin hCast24_19
          (EvE.const (p := Gen.prog) (s := s19) (.int ⟨32, false⟩ 1))
          (gif_bin_u32_add endc 1 (by omega))
      let s20 : State :=
        { s19 with locals := s19.locals.upd 25 (.int ⟨16, false⟩ (endc + 1)) }
      have hSet25 : ExS Gen.prog s19
          (.set 25 (.cast ⟨16, false⟩
            (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 24))
              (.const (.int ⟨32, false⟩ 1))))) .normal s20 :=
        ExS.set (EvE.cast hAddNext (cast_u32_u16_small (endc + 1) hNextLt))
      -- step 23: code_size = mcs + 1
      have hl19_20 : s20.locals 19 = some (.int ⟨8, false⟩ h.minCodeSize) := by
        simpa [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, Locals.upd]
          using hl19_9
      have hCast19_20 : EvE Gen.prog s20 (.cast ⟨32, false⟩ (.var 19))
          (.int ⟨32, false⟩ h.minCodeSize) :=
        EvE.cast (EvE.var hl19_20) (gif_cast_u8_u32 h.minCodeSize hmcs256)
      let s21 : State :=
        { s20 with locals := s20.locals.upd 28 (.int ⟨32, false⟩ (h.minCodeSize + 1)) }
      have hSet28 : ExS Gen.prog s20
          (.set 28 (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 19))
            (.const (.int ⟨32, false⟩ 1)))) .normal s21 :=
        ExS.set (EvE.bin hCast19_20
          (EvE.const (p := Gen.prog) (s := s20) (.int ⟨32, false⟩ 1))
          (gif_bin_u32_add h.minCodeSize 1 (by omega)))
      have hl9_s1 : s1.locals 9 = some (.int ⟨64, false⟩ 0) := by
        simpa [s1] using (Locals.upd_same s0.locals 9 (.int ⟨64, false⟩ 0))
      have hl10_s2 : s2.locals 10 = some (.int ⟨64, false⟩ 0) := by
        simpa [s2] using (Locals.upd_same s1.locals 10 (.int ⟨64, false⟩ 0))
      have hl11_s12 : s12.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)) := by
        simpa [s12] using (Locals.upd_same s11.locals 11 (.int ⟨64, false⟩ (h.width * h.height)))
      have hl12_s13 : s13.locals 12 = some (.int ⟨64, false⟩ h.colorOffset) := by
        simpa [s13] using (Locals.upd_same s12.locals 12 (.int ⟨64, false⟩ h.colorOffset))
      have hl13_s14 : s14.locals 13 = some (.int ⟨64, false⟩ h.colorEntries) := by
        simpa [s14] using (Locals.upd_same s13.locals 13 (.int ⟨64, false⟩ h.colorEntries))
      have hl14_s10 : s10.locals 14 = some (.int ⟨32, false⟩ h.width) := by
        simpa [s10] using (Locals.upd_same s9.locals 14 (.int ⟨32, false⟩ h.width))
      have hl15_s11 : s11.locals 15 = some (.int ⟨32, false⟩ h.height) := by
        simpa [s11] using (Locals.upd_same s10.locals 15 (.int ⟨32, false⟩ h.height))
      have hl16_s3 : s3.locals 16 = some (.int ⟨32, false⟩ 0) := by
        simpa [s3] using (Locals.upd_same s2.locals 16 (.int ⟨32, false⟩ 0))
      have hl17_s4 : s4.locals 17 = some (.int ⟨32, false⟩ 0) := by
        simpa [s4] using (Locals.upd_same s3.locals 17 (.int ⟨32, false⟩ 0))
      have hl18_s5 : s5.locals 18 = some (.int ⟨32, false⟩ 0) := by
        simpa [s5] using (Locals.upd_same s4.locals 18 (.int ⟨32, false⟩ 0))
      have hl20_s15 : s15.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex) := by
        simpa [s15] using (Locals.upd_same s14.locals 20 (.int ⟨8, false⟩ h.transparentIndex))
      have hl21_s16 : s16.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent) := by
        simpa [s16] using (Locals.upd_same s15.locals 21 (.int ⟨32, true⟩ h.hasTransparent))
      have hl22_s17 : s17.locals 22 = some (.int ⟨32, true⟩ h.interlaced) := by
        simpa [s17] using (Locals.upd_same s16.locals 22 (.int ⟨32, true⟩ h.interlaced))
      have hl25_s20 : s20.locals 25 = some (.int ⟨16, false⟩ (endc + 1)) := by
        simpa [s20] using (Locals.upd_same s19.locals 25 (.int ⟨16, false⟩ (endc + 1)))
      have hl26_s6 : s6.locals 26 = some (.int ⟨16, false⟩ 0) := by
        simpa [s6] using (Locals.upd_same s5.locals 26 (.int ⟨16, false⟩ 0))
      have hl27_s7 : s7.locals 27 = some (.int ⟨8, false⟩ 0) := by
        simpa [s7] using (Locals.upd_same s6.locals 27 (.int ⟨8, false⟩ 0))
      have hl28_s21 : s21.locals 28 = some (.int ⟨32, false⟩ (h.minCodeSize + 1)) := by
        simpa [s21] using (Locals.upd_same s20.locals 28 (.int ⟨32, false⟩ (h.minCodeSize + 1)))
      have hl29_s8 : s8.locals 29 = some (.int ⟨32, true⟩ 0) := by
        simpa [s8] using (Locals.upd_same s7.locals 29 (.int ⟨32, true⟩ 0))
      have hl0P : s21.locals 0 = some (.ptr db 0) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h0_0
      have hl1P : s21.locals 1 = some (.ptr dataB 0) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h1_0
      have hl2P : s21.locals 2 = some (.int ⟨64, false⟩ data.length) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h2_0
      have hl4P : s21.locals 4 = some (.ptr outp 0) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h4_0
      have hl6P : s21.locals 6 = some (.ptr dpp 0) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h6_0
      have hl7P : s21.locals 7 = some (.ptr dsp 0) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h7_0
      have hl8P : s21.locals 8 = some (.ptr stp 0) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using h8_0
      have hl9P : s21.locals 9 = some (.int ⟨64, false⟩ 0) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, Locals.upd] using hl9_s1
      have hl10P : s21.locals 10 = some (.int ⟨64, false⟩ 0) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, Locals.upd] using hl10_s2
      have hl11P : s21.locals 11 = some (.int ⟨64, false⟩ (h.width * h.height)) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, Locals.upd] using hl11_s12
      have hl12P : s21.locals 12 = some (.int ⟨64, false⟩ h.colorOffset) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, Locals.upd] using hl12_s13
      have hl13P : s21.locals 13 = some (.int ⟨64, false⟩ h.colorEntries) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, Locals.upd] using hl13_s14
      have hl14P : s21.locals 14 = some (.int ⟨32, false⟩ h.width) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, Locals.upd] using hl14_s10
      have hl15P : s21.locals 15 = some (.int ⟨32, false⟩ h.height) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, Locals.upd] using hl15_s11
      have hl16P : s21.locals 16 = some (.int ⟨32, false⟩ 0) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, Locals.upd] using hl16_s3
      have hl17P : s21.locals 17 = some (.int ⟨32, false⟩ 0) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, Locals.upd] using hl17_s4
      have hl18P : s21.locals 18 = some (.int ⟨32, false⟩ 0) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, Locals.upd] using hl18_s5
      have hl19P : s21.locals 19 = some (.int ⟨8, false⟩ h.minCodeSize) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, Locals.upd] using hl19_9
      have hl20P : s21.locals 20 = some (.int ⟨8, false⟩ h.transparentIndex) := by
        simpa [s21, s20, s19, s18, s17, s16, Locals.upd] using hl20_s15
      have hl21P : s21.locals 21 = some (.int ⟨32, true⟩ h.hasTransparent) := by
        simpa [s21, s20, s19, s18, s17, Locals.upd] using hl21_s16
      have hl22P : s21.locals 22 = some (.int ⟨32, true⟩ h.interlaced) := by
        simpa [s21, s20, s19, s18, Locals.upd] using hl22_s17
      have hl23P : s21.locals 23 = some (.int ⟨16, false⟩ cle) := by
        simpa [s21, s20, s19, Locals.upd] using hl23_18
      have hl24P : s21.locals 24 = some (.int ⟨16, false⟩ endc) := by
        simpa [s21, s20, Locals.upd] using hl24_19
      have hl25P : s21.locals 25 = some (.int ⟨16, false⟩ (endc + 1)) := by
        simpa [s21, Locals.upd] using hl25_s20
      have hl26P : s21.locals 26 = some (.int ⟨16, false⟩ 0) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, Locals.upd] using hl26_s6
      have hl27P : s21.locals 27 = some (.int ⟨8, false⟩ 0) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, Locals.upd] using hl27_s7
      have hl28P : s21.locals 28 = some (.int ⟨32, false⟩ (h.minCodeSize + 1)) := hl28_s21
      have hl29P : s21.locals 29 = some (.int ⟨32, true⟩ 0) := by
        simpa [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, Locals.upd] using hl29_s8
      have hcleEq : cle = 2 ^ h.minCodeSize := rfl
      have hendcEq : endc = cle + 1 := rfl
      have hclePos : 0 < cle := by
        have hp : 4 ≤ 2 ^ h.minCodeSize := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmcs2
          simpa using this
        simp [cle]
        omega
      have hpw256 : 2 ^ h.minCodeSize ≤ 256 := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmcs8
        simpa using this
      have hInvP : GifLoopInv h d data db dataB outp dpp dsp stp
          m h.minCodeSize cle endc (List.replicate h.outputSize 0)
          pblk sblk stkblk stInit s21 := by
        refine
          { mDB := hmD
            mData := hmData
            mOut := hmOut
            mP := hmP
            mS := hmS
            mStk := hmStk
            memOther := by intro j _ _ _ _ _ _; rfl
            houtb := by simp [gifPixels, stInit]
            hpm := by simpa [stInit] using hpm0
            hsm := by simpa [stInit] using hsm0
            hstk := hstk0
            hplen := by simp [stInit]
            hslen := by simp [stInit]
            hchain := by
              intro j hj hjlt
              have hget : stInit.dictPrefix.getD j 0 = 0 := by
                apply gif_getD_replicate_zero
                simpa [stInit] using hjlt
              rw [hget]
              omega
            hro := hro
            l0 := hl0P
            l1 := hl1P
            l2 := hl2P
            l4 := hl4P
            l6 := hl6P
            l7 := hl7P
            l8 := hl8P
            l9 := by simpa [stInit] using hl9P
            l10 := by simpa [stInit] using hl10P
            l11 := hl11P
            l12 := hl12P
            l13 := hl13P
            l14 := hl14P
            l15 := hl15P
            l16 := by simpa [stInit, gifCursorRunS] using hl16P
            l17 := by simpa [stInit, gifCursorRunS] using hl17P
            l18 := by simpa [stInit, gifCursorRunS] using hl18P
            l19 := hl19P
            l20 := hl20P
            l21 := hl21P
            l22 := hl22P
            l23 := hl23P
            l24 := hl24P
            l25 := by simpa [stInit, endc] using hl25P
            l26 := by simpa [stInit] using hl26P
            l27 := by simpa [stInit] using hl27P
            l28 := by simpa [stInit] using hl28P
            l29 := by simpa [stInit] using hl29P
            houtle := by simp [stInit]
            hnextle := by
              simp [stInit]
              omega
            hnextge := by simp [stInit, endc]
            hnextbit := by simp [stInit, endc, cle]
            hcodePos := by simp [stInit]
            hcodeGe := by simp [stInit]; omega
            hcodeLe := by simp [stInit]; omega
            holdLt := by simp [stInit]
            hold64 := by simp [stInit]
            hbitLe := by simp [stInit] }
      -- loop 4
      have hLoopRes := gifLoop4_ok_exs h d data db dataB outp dpp dsp stp
        h.minCodeSize cle endc (h.width * h.height) hw houtSize rfl hinter
        hhas htrans hwidth hheight hcol64 hcolpal hdataSafe
        hne hmcs2 hmcs8 hcleEq hendcEq m
        (data.length * 8 + h.width * h.height + 1)
        (List.replicate h.outputSize 0) pblk sblk stkblk stInit s21 idxs
        hInvP hcolorIdx hloopSpec
      obtain ⟨sLoop, outbF, pblkF, sblkF, stkblkF, stF, hLoopExs, hInvF,
        hOutEq, _hOutLen⟩ := hLoopRes
      -- epilogue
      have h9Loop : sLoop.locals 9 =
          some (.int ⟨64, false⟩ (h.width * h.height)) := by
        have hl := hInvF.l9
        rw [hOutEq, _hOutLen] at hl
        exact hl
      have h11Loop : sLoop.locals 11 =
          some (.int ⟨64, false⟩ (h.width * h.height)) := hInvF.l11
      have hNeFalse : EvE Gen.prog sLoop
          (.bin .ne (some ⟨64, false⟩) (.var 9) (.var 11)) (boolVal false) := by
        have hev := EvE.bin (EvE.var (p := Gen.prog) h9Loop)
          (EvE.var (p := Gen.prog) h11Loop)
          (gif_bin_u64_ne (h.width * h.height) (h.width * h.height))
        have hd : decide (h.width * h.height ≠ h.width * h.height) = false :=
          decide_eq_false (by omega)
        simpa [hd] using hev
      have hSkipEpilogue : ExS Gen.prog sLoop
          (.ite (.bin .ne (some ⟨64, false⟩) (.var 9) (.var 11))
            (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip) .normal sLoop :=
        ExS.ite hNeFalse (truthy_boolVal false) ExS.skip
      have hRet0 : ExS Gen.prog sLoop
          (.ret (some (.const (.int ⟨32, true⟩ 0))))
          (.ret (some (.int ⟨32, true⟩ 0))) sLoop :=
        ExS.ret (EvE.const (p := Gen.prog) (s := sLoop) (.int ⟨32, true⟩ 0))
      have hEpilogue : ExS Gen.prog sLoop
          (.seq
            (.ite (.bin .ne (some ⟨64, false⟩) (.var 9) (.var 11))
              (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip)
            (.ret (some (.const (.int ⟨32, true⟩ 0)))))
          (.ret (some (.int ⟨32, true⟩ 0))) sLoop :=
        ExS.seq hSkipEpilogue hRet0
      have hTail : ExS Gen.prog s21
          (.seq Gen.ni_gif_decode_into_loop4
            (.seq
              (.ite (.bin .ne (some ⟨64, false⟩) (.var 9) (.var 11))
                (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip)
              (.ret (some (.const (.int ⟨32, true⟩ 0))))))
          (.ret (some (.int ⟨32, true⟩ 0))) sLoop :=
        ExS.seq hLoopExs hEpilogue
      have hFullBody : ExS Gen.prog s0 Gen.ni_gif_decode_into.body
          (.ret (some (.int ⟨32, true⟩ 0))) sLoop := by
        refine ExS.seq hSet9 ?_
        refine ExS.seq hSet10 ?_
        refine ExS.seq hSet16 ?_
        refine ExS.seq hSet17 ?_
        refine ExS.seq hSet18 ?_
        refine ExS.seq hSet26 ?_
        refine ExS.seq hSet27 ?_
        refine ExS.seq hSet29 ?_
        refine ExS.seq hSkipNull ?_
        refine ExS.seq hSet19 ?_
        refine ExS.seq hSkipMcs ?_
        refine ExS.seq hSkipCap ?_
        refine ExS.seq hSet14 ?_
        refine ExS.seq hSet15 ?_
        refine ExS.seq hSet11 ?_
        refine ExS.seq hSet12 ?_
        refine ExS.seq hSet13 ?_
        refine ExS.seq hSet20 ?_
        refine ExS.seq hSet21 ?_
        refine ExS.seq hSet22 ?_
        refine ExS.seq hSet23 ?_
        refine ExS.seq hSet24 ?_
        refine ExS.seq hSet25 ?_
        refine ExS.seq hSet28 ?_
        exact hTail
      have hMemOut : sLoop.mem outp = some px := by
        have hm := hInvF.mOut
        rw [hInvF.houtb, hOutEq, hpxEq] at hm
        exact hm
      exact ⟨sLoop, hFullBody, hMemOut, hInvF.hro, hInvF.memOther⟩
/-- Error refinement for the in-loop LZW failures of `ni_gif_decode_into`.
    With valid minimum code size and sufficient output capacity, a spec
    `gifLzwLoop` error is matched by the C loop returning the same code, or
    (when the C pixel emitter rejects a palette index first) code 14. -/
theorem ni_gif_decode_into_lzw_err_exs (bytesSize : Nat)
    (m : Mem) (h : GifInfo) (d data pblk sblk stkblk : List UInt8)
    (db dataB infoBd outp dpp dsp stp outCap : Nat) (ro : Bool)
    (hmD : m db = some d)
    (hmData : m dataB = some data)
    (hmInfo : m infoBd = some (gifInfoBlock h))
    (hmOut : m outp = some (List.replicate h.outputSize 0))
    (hmP : m dpp = some pblk)
    (hmS : m dsp = some sblk)
    (hmStk : m stp = some stkblk)
    (hpm0 : GifPrefixMem pblk (List.replicate (2 ^ h.minCodeSize + 2) 0))
    (hsm0 : GifSuffixMem sblk (List.replicate (2 ^ h.minCodeSize + 2) 0))
    (hstk0 : GifStackMem stkblk [])
    (hne : GifBasesDistinct db dataB outp dpp dsp stp)
    (hbounds : GifInfoBounds h)
    (hw : 0 < h.width)
    (houtSize : h.outputSize = 4 * (h.width * h.height))
    (hinter : h.interlaced = 0 ∨ h.interlaced = 1)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1)
    (hcol64 : h.colorOffset + h.colorEntries * 3 < 18446744073709551616)
    (hcolpal : h.colorOffset + h.colorEntries * 3 ≤ d.length)
    (hdataSafe : data.length * 8 + 16 < 18446744073709551616)
    (hro : ro = false)
    (hmcs2 : 2 ≤ h.minCodeSize) (hmcs8 : h.minCodeSize ≤ 8)
    (hcap : h.outputSize ≤ outCap)
    (e : Nat) (hdec : gifDecodeInto d h data outCap = .error e) :
    (∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
        ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
          .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
          .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
      Gen.ni_gif_decode_into.body (.ret (some (.int ⟨32, true⟩ e))) s') ∨
    (∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
        ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
          .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
          .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
      Gen.ni_gif_decode_into.body (.ret (some (.int ⟨32, true⟩ 14))) s') := by
  have hbounds' := hbounds
  obtain ⟨hout64, hcoloff64, hcolent64, _hdataoff64, hwidth, hheight, hmcs256,
    htrans, hhas256, hinter256⟩ := hbounds
  have hmcsBad : ¬ (h.minCodeSize < 2 ∨ h.minCodeSize > 8) := by omega
  have hcapBad : ¬ (outCap < h.outputSize) := by omega
  have hdec' := hdec
  simp only [gifDecodeInto, hmcsBad, hcapBad, ite_false] at hdec'
  let cle : Nat := 2 ^ h.minCodeSize
  let endc : Nat := 2 ^ h.minCodeSize + 1
  let outSize : Nat := h.width * h.height
  let stInit : GifLzwSt :=
    { bitPos := 0, codeSize := h.minCodeSize + 1,
      dictPrefix := List.replicate (2 ^ h.minCodeSize + 2) 0,
      dictSuffix := List.replicate (2 ^ h.minCodeSize + 2) 0,
      oldCode := 0, firstChar := 0, nextCode := 2 ^ h.minCodeSize + 2,
      haveOld := false, out := [] }
  obtain ⟨s21, hInvP, hChain⟩ :=
    gifDecode_prologue_exs bytesSize m h d data pblk sblk stkblk db dataB infoBd outp
      dpp dsp stp outCap ro hmD hmData hmInfo hmOut hmP hmS hmStk hpm0 hsm0
      hstk0 hne hbounds' hw houtSize hinter hhas hcol64 hcolpal hdataSafe hro
      hmcs2 hmcs8 hcap
  cases hlzw : gifLzw data h.minCodeSize (h.width * h.height) with
  | ok idxs =>
      rw [hlzw] at hdec'
      by_cases hok : gifColorIndexOK h idxs = true
      · simp [hok] at hdec'
      · simp [hok] at hdec'
        have hloopSpecOk : gifLzwLoop data h.minCodeSize cle endc outSize
            (data.length * 8 + outSize + 1) stInit = .ok idxs := by
          have hh := hlzw
          simp [gifLzw, hmcsBad, cle, endc, outSize, stInit] at hh
          exact hh
        have hallFalse : idxs.all (fun idx => decide (idx < h.colorEntries)) = false := by
          simpa [gifColorIndexOK] using hok
        obtain ⟨bad, hbadMem, hbadLt⟩ := list_exists_of_all_eq_false _ hallFalse
        have hbadIdx : ∃ idx ∈ idxs, h.colorEntries ≤ idx := by
          refine ⟨bad, hbadMem, ?_⟩
          have : ¬ bad < h.colorEntries := by simpa using hbadLt
          omega
        have hpre0 : ∀ idx ∈ stInit.out, idx < h.colorEntries := by simp [stInit]
        obtain ⟨sFin, hLoop⟩ := gifLoop4_badColor_exs h d data db dataB outp dpp dsp stp
          h.minCodeSize cle endc outSize hw houtSize rfl hinter hhas htrans hwidth
          hheight hcol64 hcolpal hdataSafe hne hmcs2 hmcs8 rfl rfl m
          (data.length * 8 + outSize + 1) (List.replicate h.outputSize 0)
          pblk sblk stkblk stInit s21 idxs hInvP hpre0 hloopSpecOk hbadIdx
        have hTail : ExS Gen.prog s21 gifDecodeTail
            (.ret (some (.int ⟨32, true⟩ 14))) sFin := by
          change ExS Gen.prog s21
            (.seq Gen.ni_gif_decode_into_loop4
              (.seq
                (.ite (.bin .ne (some ⟨64, false⟩) (.var 9) (.var 11))
                  (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip)
                (.ret (some (.const (.int ⟨32, true⟩ 0))))))
            (.ret (some (.int ⟨32, true⟩ 14))) sFin
          exact ExS.seq_ret hLoop
        have hBody : ExS Gen.prog
            ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
              ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
                .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
                .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
            Gen.ni_gif_decode_into.body
            (.ret (some (.int ⟨32, true⟩ 14))) sFin := by
          rw [← gifDecode_body_eq]
          exact hChain gifDecodeTail _ _ hTail
        exact Or.inr ⟨sFin, hBody⟩
  | error e' =>
      rw [hlzw] at hdec'
      simp only [Except.error.injEq] at hdec'
      have hloopSpec : gifLzwLoop data h.minCodeSize cle endc outSize
          (data.length * 8 + outSize + 1) stInit = .error e' := by
        have hh := hlzw
        simp [gifLzw, hmcsBad, cle, endc, outSize, stInit] at hh
        exact hh
      have hNpos : 0 < outSize := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz] at hloopSpec
        have hf : data.length * 8 + 0 + 1 = data.length * 8 + 1 := by omega
        rw [hf] at hloopSpec
        simp [gifLzwLoop] at hloopSpec
      have hnextT : stInit.nextCode ≤ endc + 1 + 0 := by
        simp [stInit, endc]
      have hres := gifLoop4_err_exs h d data db dataB outp dpp dsp stp
        h.minCodeSize cle endc outSize hw houtSize rfl hinter hhas htrans hwidth
        hheight hcol64 hcolpal hdataSafe hne hmcs2 hmcs8 rfl rfl m hNpos
        (data.length * 8 + outSize + 1) 0 (List.replicate h.outputSize 0)
        pblk sblk stkblk stInit s21 e' hInvP rfl (by omega) hnextT hloopSpec
      rcases hres with ⟨he13, sFin, k, hLoop, h9, h11, hltN⟩
        | ⟨hne13, sFin, hLoop⟩ | ⟨sFin, hLoop⟩
      · have hNeTrue : EvE Gen.prog sFin
            (.bin .ne (some ⟨64, false⟩) (.var 9) (.var 11)) (boolVal true) := by
          have hev := EvE.bin (EvE.var (p := Gen.prog) h9) (EvE.var (p := Gen.prog) h11)
            (gif_bin_u64_ne k (h.width * h.height))
          have hd : decide (k ≠ h.width * h.height) = true := decide_eq_true (by omega)
          simpa [hd] using hev
        have hIte13 : ExS Gen.prog sFin
            (.ite (.bin .ne (some ⟨64, false⟩) (.var 9) (.var 11))
              (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip)
            (.ret (some (.int ⟨32, true⟩ 13))) sFin :=
          ExS.ite hNeTrue (truthy_boolVal true)
            (ExS.ret (EvE.const (p := Gen.prog) (s := sFin) (.int ⟨32, true⟩ 13)))
        have hEpi13 : ExS Gen.prog sFin
            (.seq
              (.ite (.bin .ne (some ⟨64, false⟩) (.var 9) (.var 11))
                (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip)
              (.ret (some (.const (.int ⟨32, true⟩ 0)))))
            (.ret (some (.int ⟨32, true⟩ 13))) sFin :=
          ExS.seq_ret hIte13
        have hTail13 : ExS Gen.prog s21 gifDecodeTail
            (.ret (some (.int ⟨32, true⟩ 13))) sFin := by
          change ExS Gen.prog s21
            (.seq Gen.ni_gif_decode_into_loop4
              (.seq
                (.ite (.bin .ne (some ⟨64, false⟩) (.var 9) (.var 11))
                  (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip)
                (.ret (some (.const (.int ⟨32, true⟩ 0))))))
            (.ret (some (.int ⟨32, true⟩ 13))) sFin
          exact ExS.seq hLoop hEpi13
        have hBody : ExS Gen.prog
            ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
              ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
                .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
                .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
            Gen.ni_gif_decode_into.body
            (.ret (some (.int ⟨32, true⟩ e'))) sFin := by
          rw [← gifDecode_body_eq]
          have hh := hChain gifDecodeTail _ _ hTail13
          rw [← he13] at hh
          exact hh
        exact Or.inl ⟨sFin, by simpa [hdec'] using hBody⟩
      · have hTail : ExS Gen.prog s21 gifDecodeTail
            (.ret (some (.int ⟨32, true⟩ e'))) sFin := by
          change ExS Gen.prog s21
            (.seq Gen.ni_gif_decode_into_loop4
              (.seq
                (.ite (.bin .ne (some ⟨64, false⟩) (.var 9) (.var 11))
                  (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip)
                (.ret (some (.const (.int ⟨32, true⟩ 0))))))
            (.ret (some (.int ⟨32, true⟩ e'))) sFin
          exact ExS.seq_ret hLoop
        have hBody : ExS Gen.prog
            ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
              ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
                .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
                .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
            Gen.ni_gif_decode_into.body
            (.ret (some (.int ⟨32, true⟩ e'))) sFin := by
          rw [← gifDecode_body_eq]
          exact hChain gifDecodeTail _ _ hTail
        exact Or.inl ⟨sFin, by simpa [hdec'] using hBody⟩
      · have hTail : ExS Gen.prog s21 gifDecodeTail
            (.ret (some (.int ⟨32, true⟩ 14))) sFin := by
          change ExS Gen.prog s21
            (.seq Gen.ni_gif_decode_into_loop4
              (.seq
                (.ite (.bin .ne (some ⟨64, false⟩) (.var 9) (.var 11))
                  (.ret (some (.const (.int ⟨32, true⟩ 13)))) .skip)
                (.ret (some (.const (.int ⟨32, true⟩ 0))))))
            (.ret (some (.int ⟨32, true⟩ 14))) sFin
          exact ExS.seq_ret hLoop
        have hBody : ExS Gen.prog
            ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
              ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
                .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
                .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
            Gen.ni_gif_decode_into.body
            (.ret (some (.int ⟨32, true⟩ 14))) sFin := by
          rw [← gifDecode_body_eq]
          exact hChain gifDecodeTail _ _ hTail
        exact Or.inr ⟨sFin, hBody⟩
/-- Error refinement for `ni_gif_decode_into`: every spec error is matched by
    the C body returning that code, or (when the pixel emitter rejects a palette
    index first) code 14. -/
theorem ni_gif_decode_into_err_exs (bytesSize : Nat)
    (m : Mem) (h : GifInfo) (d data pblk sblk stkblk : List UInt8)
    (db dataB infoBd outp dpp dsp stp outCap : Nat) (ro : Bool)
    (hmD : m db = some d)
    (hmData : m dataB = some data)
    (hmInfo : m infoBd = some (gifInfoBlock h))
    (hmOut : m outp = some (List.replicate h.outputSize 0))
    (hmP : m dpp = some pblk)
    (hmS : m dsp = some sblk)
    (hmStk : m stp = some stkblk)
    (hpm0 : h.minCodeSize ≤ 8 → GifPrefixMem pblk (List.replicate (2 ^ h.minCodeSize + 2) 0))
    (hsm0 : h.minCodeSize ≤ 8 → GifSuffixMem sblk (List.replicate (2 ^ h.minCodeSize + 2) 0))
    (hstk0 : GifStackMem stkblk [])
    (hne : GifBasesDistinct db dataB outp dpp dsp stp)
    (hbounds : GifInfoBounds h)
    (hw : 0 < h.width)
    (houtSize : h.outputSize = 4 * (h.width * h.height))
    (hinter : h.interlaced = 0 ∨ h.interlaced = 1)
    (hhas : h.hasTransparent = 0 ∨ h.hasTransparent = 1)
    (hcol64 : h.colorOffset + h.colorEntries * 3 < 18446744073709551616)
    (hcolpal : h.colorOffset + h.colorEntries * 3 ≤ d.length)
    (hdataSafe : data.length * 8 + 16 < 18446744073709551616)
    (hro : ro = false)
    (e : Nat) (hdec : gifDecodeInto d h data outCap = .error e) :
    (∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
        ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
          .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
          .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
      Gen.ni_gif_decode_into.body (.ret (some (.int ⟨32, true⟩ e))) s') ∨
    (∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 41]
        ([.ptr db 0, .ptr dataB 0, .int ⟨64, false⟩ data.length, .ptr infoBd 0,
          .ptr outp 0, .int ⟨64, false⟩ outCap, .ptr dpp 0, .ptr dsp 0,
          .ptr stp 0, .int ⟨64, false⟩ bytesSize] : List Val), m, ro⟩
      Gen.ni_gif_decode_into.body (.ret (some (.int ⟨32, true⟩ 14))) s') := by
  by_cases hmcsBad : h.minCodeSize < 2 ∨ 8 < h.minCodeSize
  · obtain ⟨sFin, hBody⟩ := (gifDecode_early_exs bytesSize m h d data pblk sblk stkblk db
      dataB infoBd outp dpp dsp stp outCap ro hmD hmData hmInfo hmOut hmP hmS
      hmStk hbounds hro).1 hmcsBad
    have he : e = 18 := by
      have hh := hdec
      simp [gifDecodeInto, hmcsBad] at hh
      exact hh.symm
    exact Or.inl ⟨sFin, by simpa [he] using hBody⟩
  · have hmcs2 : 2 ≤ h.minCodeSize := by omega
    have hmcs8 : h.minCodeSize ≤ 8 := by omega
    by_cases hcapShort : outCap < h.outputSize
    · obtain ⟨sFin, hBody⟩ := (gifDecode_early_exs bytesSize m h d data pblk sblk stkblk db
        dataB infoBd outp dpp dsp stp outCap ro hmD hmData hmInfo hmOut hmP hmS
        hmStk hbounds hro).2 hmcsBad hcapShort
      have he : e = 21 := by
        have hh := hdec
        simp [gifDecodeInto, hmcsBad, hcapShort] at hh
        exact hh.symm
      exact Or.inl ⟨sFin, by simpa [he] using hBody⟩
    · have hcap : h.outputSize ≤ outCap := by omega
      exact ni_gif_decode_into_lzw_err_exs bytesSize m h d data pblk sblk stkblk db dataB
        infoBd outp dpp dsp stp outCap ro hmD hmData hmInfo hmOut hmP hmS hmStk
        (hpm0 hmcs8) (hsm0 hmcs8) hstk0 hne hbounds hw houtSize hinter hhas hcol64 hcolpal
        hdataSafe hro hmcs2 hmcs8 hcap e hdec

end NANO.C.Proofs
