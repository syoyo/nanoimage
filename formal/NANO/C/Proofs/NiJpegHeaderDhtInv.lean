/-
  `InfoMatches` preservation for one DHT table segment.

  `dhtSpecSeg` is `dhtFinalBlock` applied after the bits/values/min writes.
  All of those writes live at offsets ≥ 303; the only `InfoMatches` slice in
  that region is `have_huff[idx]` at 295+idx, written to 1 by the final block.
  Consequently the whole segment preserves the invariant.
-/
import NANO.C.Proofs.NiJpegDhtSlices
import NANO.C.Proofs.NiJpegHeaderHuffBridge

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C NANO.C.Proofs.StateInv

/-! ### Generic slice bridge -/

private theorem slice_eq_of_byteAt {a b : List UInt8}
    (ha : a.length = 3328) (hb : b.length = 3328) (k n : Nat)
    (hkn : k + n ≤ 3328)
    (h : ∀ j, k ≤ j → j < k + n → byteAt a j = byteAt b j) :
    (a.drop k).take n = (b.drop k).take n := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]
    omega
  · intro l hl1 hl2
    have hl : l < n := by
      have h := hl1
      simp [List.length_take, List.length_drop] at h
      omega
    have hb1 : l < ((b.drop k).take n).length := by
      simp [List.length_take, List.length_drop]
      omega
    have hA0 : ((a.drop k).take n)[l] = ((a.drop k).take n).getD l 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl1]
    have hB0 : ((b.drop k).take n)[l] = ((b.drop k).take n).getD l 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb1]
    have hA1 : ((a.drop k).take n).getD l 0 = a.getD (k + l) 0 :=
      getD_drop_take a k n l hl
    have hB1 : ((b.drop k).take n).getD l 0 = b.getD (k + l) 0 :=
      getD_drop_take b k n l hl
    calc ((a.drop k).take n)[l] = ((a.drop k).take n).getD l 0 := hA0
      _ = a.getD (k + l) 0 := hA1
      _ = b.getD (k + l) 0 := by
        apply UInt8.ext
        simpa [byteAt] using h (k + l) (by omega) (by omega)
      _ = ((b.drop k).take n).getD l 0 := hB1.symm
      _ = ((b.drop k).take n)[l] := hB0.symm

private theorem byteAt_set_ne' (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j ≠ base) :
    byteAt (blk.set base v) j = byteAt blk j := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_neg (by omega)]
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hj]

/-! ### Bits / values writes -/

private theorem dhtInv_bitsWrite_byteAt (blk d : List UInt8)
    (idx base j : Nat) (hj : j < 3328) (hlen : blk.length = 3328) :
    byteAt (dhtBitsWrite blk d idx base) j =
      if dhtBitsAddr idx 0 ≤ j ∧ j < dhtBitsAddr idx 16
      then byteAt d (base + (j - dhtBitsAddr idx 0)) else byteAt blk j := by
  unfold byteAt dhtBitsWrite
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_map]
  have hget : (List.range 3328)[j]? = some j := by
    rw [List.getElem?_eq_getElem (by simp [hj])]
    simp
  rw [hget]
  simp only [Option.map_some, Option.getD_some]
  by_cases hcond : dhtBitsAddr idx 0 ≤ j ∧ j < dhtBitsAddr idx 16
  · simp [hcond, byteAt, Nat.mod_eq_of_lt (byteAt_lt d (base + (j - dhtBitsAddr idx 0)))]
  · simp [hcond, byteAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hlen]; exact hj)]

private theorem dhtInv_valsWrite_byteAt (blk d : List UInt8)
    (idx base count j : Nat) (hj : j < 3328) (hlen : blk.length = 3328) :
    byteAt (dhtValsWrite blk d idx base count) j =
      if dhtValsAddr idx 0 ≤ j ∧ j < dhtValsAddr idx count
      then byteAt d (base + (j - dhtValsAddr idx 0)) else byteAt blk j := by
  unfold byteAt dhtValsWrite
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_map]
  have hget : (List.range 3328)[j]? = some j := by
    rw [List.getElem?_eq_getElem (by simp [hj])]
    simp
  rw [hget]
  simp only [Option.map_some, Option.getD_some]
  by_cases hcond : dhtValsAddr idx 0 ≤ j ∧ j < dhtValsAddr idx count
  · simp [hcond, byteAt, Nat.mod_eq_of_lt (byteAt_lt d (base + (j - dhtValsAddr idx 0)))]
  · simp [hcond, byteAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hlen]; exact hj)]

private theorem dhtInv_bitsWrite_len (blk d : List UInt8) (idx base : Nat) :
    (dhtBitsWrite blk d idx base).length = 3328 := by
  simp [dhtBitsWrite]

private theorem dhtInv_valsWrite_len (blk d : List UInt8) (idx base count : Nat) :
    (dhtValsWrite blk d idx base count).length = 3328 := by
  simp [dhtValsWrite]

theorem dhtBitsWrite_byteAt_low (blk d : List UInt8) (idx base j : Nat)
    (hlen : blk.length = 3328) (hj : j < 303) :
    byteAt (dhtBitsWrite blk d idx base) j = byteAt blk j := by
  rw [dhtInv_bitsWrite_byteAt blk d idx base j (by omega) hlen]
  have hfalse : ¬ (dhtBitsAddr idx 0 ≤ j ∧ j < dhtBitsAddr idx 16) := by
    intro h
    have h0 := h.1
    simp [dhtBitsAddr] at h0
    omega
  simp [hfalse]

theorem dhtValsWrite_byteAt_low (blk d : List UInt8) (idx base count j : Nat)
    (hlen : blk.length = 3328) (hj : j < 303) :
    byteAt (dhtValsWrite blk d idx base count) j = byteAt blk j := by
  rw [dhtInv_valsWrite_byteAt blk d idx base count j (by omega) hlen]
  have hfalse : ¬ (dhtValsAddr idx 0 ≤ j ∧ j < dhtValsAddr idx count) := by
    intro h
    have h0 := h.1
    simp [dhtValsAddr] at h0
    omega
  simp [hfalse]

theorem dhtBitsWrite_byteAt_high (blk d : List UInt8) (idx base j : Nat)
    (hlen : blk.length = 3328) (hidx : idx < 8) (hj : 3312 ≤ j) (jlt : j < 3328) :
    byteAt (dhtBitsWrite blk d idx base) j = byteAt blk j := by
  rw [dhtInv_bitsWrite_byteAt blk d idx base j jlt hlen]
  have hfalse : ¬ (dhtBitsAddr idx 0 ≤ j ∧ j < dhtBitsAddr idx 16) := by
    intro h
    have h2 := h.2
    simp [dhtBitsAddr] at h2
    omega
  simp [hfalse]

theorem dhtValsWrite_byteAt_high (blk d : List UInt8) (idx base count j : Nat)
    (hlen : blk.length = 3328) (hidx : idx < 8) (hcount : count ≤ 256)
    (hj : 3312 ≤ j) (jlt : j < 3328) :
    byteAt (dhtValsWrite blk d idx base count) j = byteAt blk j := by
  rw [dhtInv_valsWrite_byteAt blk d idx base count j jlt hlen]
  have hfalse : ¬ (dhtValsAddr idx 0 ≤ j ∧ j < dhtValsAddr idx count) := by
    intro h
    have h2 := h.2
    simp [dhtValsAddr] at h2
    omega
  simp [hfalse]

/-! ### Row writes -/

private theorem dhtWriteRow_len (blk : List UInt8) (a b c mn mx pt : Nat) :
    (dhtWriteRow blk a b c mn mx pt).length = blk.length := by
  simp [dhtWriteRow]

private theorem dhtInv_writeRows_succ (blk : List UInt8) (idx n : Nat)
    (mn mx ptr : List Nat) :
    dhtWriteRows blk idx (n + 1) mn mx ptr =
      dhtWriteRow (dhtWriteRows blk idx n mn mx ptr)
        (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
        (mn.getD (n + 1) 0) (mx.getD (n + 1) 0) (ptr.getD (n + 1) 0) := by
  simp [dhtWriteRows, List.range_succ]

private theorem dhtWriteRows_len (blk : List UInt8) (idx i : Nat)
    (mn mx ptr : List Nat) :
    (dhtWriteRows blk idx i mn mx ptr).length = blk.length := by
  induction i with
  | zero => simp [dhtWriteRows]
  | succ i ih =>
      rw [dhtInv_writeRows_succ]
      rw [dhtWriteRow_len, ih]

theorem dhtWriteRow_byteAt_low (blk : List UInt8) (a b c mn mx pt j : Nat)
    (hlen : blk.length = 3328) (hj : j < 303)
    (ha : 303 ≤ a) (hb : 303 ≤ b) (hc : 303 ≤ c) :
    byteAt (dhtWriteRow blk a b c mn mx pt) j = byteAt blk j := by
  unfold dhtWriteRow
  have hlen1 : (blk.set a ((mn % 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen]
  have hlen2 : ((blk.set a ((mn % 256).toUInt8)).set (a + 1) ((mn / 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen1]
  have hlen3 : (((blk.set a ((mn % 256).toUInt8)).set (a + 1) ((mn / 256).toUInt8)).set b
      ((mx % 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen2]
  have hlen4 : ((((blk.set a ((mn % 256).toUInt8)).set (a + 1) ((mn / 256).toUInt8)).set b
      ((mx % 256).toUInt8)).set (b + 1) ((mx / 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen3]
  have hlen5 : (((((blk.set a ((mn % 256).toUInt8)).set (a + 1) ((mn / 256).toUInt8)).set b
      ((mx % 256).toUInt8)).set (b + 1) ((mx / 256).toUInt8)).set c
      ((pt % 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen4]
  rw [byteAt_set_ne' _ (c + 1) j ((pt / 256).toUInt8) (by rw [hlen5]; omega) (by omega)]
  rw [byteAt_set_ne' _ c j ((pt % 256).toUInt8) (by rw [hlen4]; omega) (by omega)]
  rw [byteAt_set_ne' _ (b + 1) j ((mx / 256).toUInt8) (by rw [hlen3]; omega) (by omega)]
  rw [byteAt_set_ne' _ b j ((mx % 256).toUInt8) (by rw [hlen2]; omega) (by omega)]
  rw [byteAt_set_ne' _ (a + 1) j ((mn / 256).toUInt8) (by rw [hlen1]; omega) (by omega)]
  rw [byteAt_set_ne' _ a j ((mn % 256).toUInt8) (by rw [hlen]; omega) (by omega)]

theorem dhtWriteRow_byteAt_high (blk : List UInt8) (a b c mn mx pt j : Nat)
    (hlen : blk.length = 3328) (hj : 3312 ≤ j) (jlt : j < 3328)
    (ha : a + 1 ≤ 3311) (hb : b + 1 ≤ 3311) (hc : c + 1 ≤ 3311) :
    byteAt (dhtWriteRow blk a b c mn mx pt) j = byteAt blk j := by
  unfold dhtWriteRow
  have hlen1 : (blk.set a ((mn % 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen]
  have hlen2 : ((blk.set a ((mn % 256).toUInt8)).set (a + 1) ((mn / 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen1]
  have hlen3 : (((blk.set a ((mn % 256).toUInt8)).set (a + 1) ((mn / 256).toUInt8)).set b
      ((mx % 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen2]
  have hlen4 : ((((blk.set a ((mn % 256).toUInt8)).set (a + 1) ((mn / 256).toUInt8)).set b
      ((mx % 256).toUInt8)).set (b + 1) ((mx / 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen3]
  have hlen5 : (((((blk.set a ((mn % 256).toUInt8)).set (a + 1) ((mn / 256).toUInt8)).set b
      ((mx % 256).toUInt8)).set (b + 1) ((mx / 256).toUInt8)).set c
      ((pt % 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen4]
  rw [byteAt_set_ne' _ (c + 1) j ((pt / 256).toUInt8) (by rw [hlen5]; omega) (by omega)]
  rw [byteAt_set_ne' _ c j ((pt % 256).toUInt8) (by rw [hlen4]; omega) (by omega)]
  rw [byteAt_set_ne' _ (b + 1) j ((mx / 256).toUInt8) (by rw [hlen3]; omega) (by omega)]
  rw [byteAt_set_ne' _ b j ((mx % 256).toUInt8) (by rw [hlen2]; omega) (by omega)]
  rw [byteAt_set_ne' _ (a + 1) j ((mn / 256).toUInt8) (by rw [hlen1]; omega) (by omega)]
  rw [byteAt_set_ne' _ a j ((mn % 256).toUInt8) (by rw [hlen]; omega) (by omega)]

theorem dhtWriteRows_byteAt_low (blk : List UInt8) (idx i : Nat)
    (mn mx ptr : List Nat) (j : Nat) (hlen : blk.length = 3328) (hj : j < 303) :
    byteAt (dhtWriteRows blk idx i mn mx ptr) j = byteAt blk j := by
  induction i with
  | zero => simp [dhtWriteRows]
  | succ i ih =>
      rw [dhtInv_writeRows_succ]
      have hiLen : (dhtWriteRows blk idx i mn mx ptr).length = 3328 := by
        rw [dhtWriteRows_len]; exact hlen
      rw [dhtWriteRow_byteAt_low _ _ _ _ _ _ _ _ hiLen hj
        (by simp [dhtMinAddr]; omega) (by simp [dhtMaxAddr]; omega)
        (by simp [dhtPtrAddr]; omega)]
      exact ih

theorem dhtWriteRows_byteAt_high (blk : List UInt8) (idx i : Nat)
    (mn mx ptr : List Nat) (j : Nat) (hlen : blk.length = 3328)
    (hidx : idx < 8) (hi : i ≤ 16) (hj : 3312 ≤ j) (jlt : j < 3328) :
    byteAt (dhtWriteRows blk idx i mn mx ptr) j = byteAt blk j := by
  induction i with
  | zero => simp [dhtWriteRows]
  | succ i ih =>
      rw [dhtInv_writeRows_succ]
      have hiLen : (dhtWriteRows blk idx i mn mx ptr).length = 3328 := by
        rw [dhtWriteRows_len]; exact hlen
      rw [dhtWriteRow_byteAt_high _ _ _ _ _ _ _ _ hiLen hj jlt
        (by simp [dhtMinAddr]; omega) (by simp [dhtMaxAddr]; omega)
        (by simp [dhtPtrAddr]; omega)]
      exact ih (by omega)

theorem dhtMinWrite_byteAt_low (blk : List UInt8) (idx : Nat) (bits : List Nat)
    (j : Nat) (hlen : blk.length = 3328) (hj : j < 303) :
    byteAt (dhtMinWrite blk idx bits) j = byteAt blk j := by
  simp only [dhtMinWrite]
  exact dhtWriteRows_byteAt_low blk idx 16 _ _ _ j hlen hj

theorem dhtMinWrite_byteAt_high (blk : List UInt8) (idx : Nat) (bits : List Nat)
    (j : Nat) (hlen : blk.length = 3328) (hidx : idx < 8)
    (hj : 3312 ≤ j) (jlt : j < 3328) :
    byteAt (dhtMinWrite blk idx bits) j = byteAt blk j := by
  simp only [dhtMinWrite]
  exact dhtWriteRows_byteAt_high blk idx 16 _ _ _ j hlen hidx (by omega) hj jlt

/-! ### Mid block (bits + values + min) -/

theorem dhtMid_byteAt_low (blk d : List UInt8) (seg : DhtSegInfo) (j : Nat)
    (hlen : blk.length = 3328) (hj : j < 303) :
    byteAt (dhtMinWrite (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
      d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits) j = byteAt blk j := by
  rw [dhtMinWrite_byteAt_low _ _ _ j
    (by rw [dhtInv_valsWrite_len]) hj]
  rw [dhtValsWrite_byteAt_low _ _ _ _ _ j (by rw [dhtInv_bitsWrite_len]) hj]
  rw [dhtBitsWrite_byteAt_low _ _ _ _ j hlen hj]

theorem dhtMid_byteAt_high (blk d : List UInt8) (seg : DhtSegInfo) (j : Nat)
    (hlen : blk.length = 3328) (hidx : seg.idx < 8) (hcount : seg.count ≤ 256)
    (hj : 3312 ≤ j) (jlt : j < 3328) :
    byteAt (dhtMinWrite (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
      d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits) j = byteAt blk j := by
  rw [dhtMinWrite_byteAt_high _ _ _ j
    (by rw [dhtInv_valsWrite_len]) hidx hj jlt]
  rw [dhtValsWrite_byteAt_high _ _ _ _ _ j (by rw [dhtInv_bitsWrite_len]) hidx hcount hj jlt]
  rw [dhtBitsWrite_byteAt_high _ _ _ _ j hlen hidx hj jlt]

/-! ### Segment slice preservation -/

theorem dhtSpecSeg_slice_low (blk d : List UInt8) (seg : DhtSegInfo) (k n : Nat)
    (hlen : blk.length = 3328) (hidx : seg.idx < 8)
    (hkn : k + n ≤ 303)
    (hhave : k + n ≤ 295 + seg.idx ∨ 296 + seg.idx ≤ k) :
    ((dhtSpecSeg blk d seg).drop k).take n = (blk.drop k).take n := by
  dsimp [dhtSpecSeg]
  have hmidLen : (dhtMinWrite (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
      d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits).length = 3328 := by
    rw [show (dhtMinWrite (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
        d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits).length =
        (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
          d seg.idx (seg.p + 17) seg.count).length from by
      simp only [dhtMinWrite]
      rw [dhtWriteRows_len]]
    rw [dhtInv_valsWrite_len]
  have hmidSlice : ((dhtMinWrite (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
      d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits).drop k).take n =
      (blk.drop k).take n := by
    apply slice_eq_of_byteAt hmidLen hlen k n (by omega)
    intro j hj1 hj2
    exact dhtMid_byteAt_low blk d seg j hlen (by omega)
  rw [dhtSlices_finalBlock_slice_ne _ seg.idx k n hidx hmidLen
    (by rcases hhave with h | h
        · exact Or.inl h
        · exact Or.inr (by omega))
    (Or.inl (by simp [dhtMaxAddr]; omega))]
  exact hmidSlice

/-! ### Generic row / patch byte facts -/

private theorem byteAt_set_eq' (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j = base) :
    byteAt (blk.set base v) j = v.toNat := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_pos (by omega)]
  rfl

private theorem dhtInv_encodeLE2_set (blk : List UInt8) (off v : Nat)
    (h : off + 2 ≤ blk.length) (hv : v < 65536) :
    jbrPatch blk off (encodeLE 2 v) =
      (blk.set off ((v % 256).toUInt8)).set (off + 1) ((v / 256).toUInt8) := by
  have hmod : (v / 256) % 256 = v / 256 := Nat.mod_eq_of_lt (by omega)
  have hset2 := set_eq_take_cons_drop (blk.set off ((v % 256).toUInt8)) (off + 1)
      ((v / 256).toUInt8) (by simp [List.length_set]; omega)
  rw [hset2]
  rw [set_eq_take_cons_drop blk off ((v % 256).toUInt8) (by omega)]
  simp [jbrPatch, encodeLE, hmod, List.take_append, List.drop_append,
    Nat.min_eq_left (by omega : off ≤ blk.length)]
  have h2 : off + 1 + 1 = off + 2 := by omega
  rw [h2]
  simp [List.take_take]

private theorem dhtWriteRow_eq_patches (blk : List UInt8) (a b c mn mx pt : Nat)
    (hlen : blk.length = 3328) (ha : a + 2 ≤ 3328) (hb : b + 2 ≤ 3328)
    (hc : c + 2 ≤ 3328) (hmn : mn < 65536) (hmx : mx < 65536) (hpt : pt < 65536) :
    dhtWriteRow blk a b c mn mx pt =
      jbrPatch (jbrPatch (jbrPatch blk a (encodeLE 2 mn)) b (encodeLE 2 mx)) c
        (encodeLE 2 pt) := by
  have l0 : blk.length = 3328 := hlen
  have l1 : (jbrPatch blk a (encodeLE 2 mn)).length = 3328 := by
    rw [sfPatch_length]
    · exact hlen
    · simp [encodeLE_length]; omega
  have l2 : (jbrPatch (jbrPatch blk a (encodeLE 2 mn)) b (encodeLE 2 mx)).length = 3328 := by
    rw [sfPatch_length]
    · exact l1
    · simp [encodeLE_length]; omega
  have h1 := dhtInv_encodeLE2_set blk a mn (by omega) hmn
  have h2 := dhtInv_encodeLE2_set (jbrPatch blk a (encodeLE 2 mn)) b mx
    (by rw [l1]; omega) hmx
  have h3 := dhtInv_encodeLE2_set
    (jbrPatch (jbrPatch blk a (encodeLE 2 mn)) b (encodeLE 2 mx)) c pt
    (by rw [l2]; omega) hpt
  unfold dhtWriteRow
  dsimp only
  rw [← h1, ← h2, ← h3]

private theorem dhtWriteRow_minSlice (blk : List UInt8) (a b c mn mx pt : Nat)
    (hlen : blk.length = 3328) (ha : a + 2 ≤ 3328) (hb : b + 2 ≤ 3328)
    (hc : c + 2 ≤ 3328) (hab : a + 2 ≤ b) (hac : a + 2 ≤ c) (hbc : b + 2 ≤ c)
    (hmn : mn < 65536) (hmx : mx < 65536) (hpt : pt < 65536) :
    ((dhtWriteRow blk a b c mn mx pt).drop a).take 2 = encodeLE 2 mn := by
  rw [dhtWriteRow_eq_patches blk a b c mn mx pt hlen ha hb hc hmn hmx hpt]
  have l1 : (jbrPatch blk a (encodeLE 2 mn)).length = 3328 := by
    rw [sfPatch_length]
    · exact hlen
    · simp [encodeLE_length]; omega
  have l2 : (jbrPatch (jbrPatch blk a (encodeLE 2 mn)) b (encodeLE 2 mx)).length = 3328 := by
    rw [sfPatch_length]
    · exact l1
    · simp [encodeLE_length]; omega
  rw [patch_slice_outside
    (buf := jbrPatch (jbrPatch blk a (encodeLE 2 mn)) b (encodeLE 2 mx))
    (bs := encodeLE 2 pt) (off := c) (k := a) (n := 2)
    (by rw [l2]; omega) (by rw [l2]; simp [encodeLE_length]; omega) (Or.inl hac)]
  rw [patch_slice_outside (buf := jbrPatch blk a (encodeLE 2 mn))
    (bs := encodeLE 2 mx) (off := b) (k := a) (n := 2)
    (by rw [l1]; omega) (by rw [l1]; simp [encodeLE_length]; omega) (Or.inl hab)]
  exact patch16_at blk a mn (by omega) hmn

private theorem dhtWriteRow_maxSlice (blk : List UInt8) (a b c mn mx pt : Nat)
    (hlen : blk.length = 3328) (ha : a + 2 ≤ 3328) (hb : b + 2 ≤ 3328)
    (hc : c + 2 ≤ 3328) (hbc : b + 2 ≤ c)
    (hmn : mn < 65536) (hmx : mx < 65536) (hpt : pt < 65536) :
    ((dhtWriteRow blk a b c mn mx pt).drop b).take 2 = encodeLE 2 mx := by
  rw [dhtWriteRow_eq_patches blk a b c mn mx pt hlen ha hb hc hmn hmx hpt]
  have l1 : (jbrPatch blk a (encodeLE 2 mn)).length = 3328 := by
    rw [sfPatch_length]
    · exact hlen
    · simp [encodeLE_length]; omega
  have l2 : (jbrPatch (jbrPatch blk a (encodeLE 2 mn)) b (encodeLE 2 mx)).length = 3328 := by
    rw [sfPatch_length]
    · exact l1
    · simp [encodeLE_length]; omega
  rw [patch_slice_outside
    (buf := jbrPatch (jbrPatch blk a (encodeLE 2 mn)) b (encodeLE 2 mx))
    (bs := encodeLE 2 pt) (off := c) (k := b) (n := 2)
    (by rw [l2]; omega) (by rw [l2]; simp [encodeLE_length]; omega) (Or.inl hbc)]
  exact patch16_at (jbrPatch blk a (encodeLE 2 mn)) b mx (by rw [l1]; omega) hmx

private theorem dhtWriteRow_ptrSlice (blk : List UInt8) (a b c mn mx pt : Nat)
    (hlen : blk.length = 3328) (ha : a + 2 ≤ 3328) (hb : b + 2 ≤ 3328)
    (hc : c + 2 ≤ 3328)
    (hmn : mn < 65536) (hmx : mx < 65536) (hpt : pt < 65536) :
    ((dhtWriteRow blk a b c mn mx pt).drop c).take 2 = encodeLE 2 pt := by
  rw [dhtWriteRow_eq_patches blk a b c mn mx pt hlen ha hb hc hmn hmx hpt]
  have l1 : (jbrPatch blk a (encodeLE 2 mn)).length = 3328 := by
    rw [sfPatch_length]
    · exact hlen
    · simp [encodeLE_length]; omega
  have l2 : (jbrPatch (jbrPatch blk a (encodeLE 2 mn)) b (encodeLE 2 mx)).length = 3328 := by
    rw [sfPatch_length]
    · exact l1
    · simp [encodeLE_length]; omega
  exact patch16_at _ c pt (by rw [l2]; omega) hpt

private theorem dhtWriteRow_byteAt_out (blk : List UInt8) (a b c mn mx pt j : Nat)
    (hlen : blk.length = 3328) (hj : j < 3328)
    (ha : j ≠ a) (ha1 : j ≠ a + 1) (hb : j ≠ b) (hb1 : j ≠ b + 1)
    (hc : j ≠ c) (hc1 : j ≠ c + 1) :
    byteAt (dhtWriteRow blk a b c mn mx pt) j = byteAt blk j := by
  unfold dhtWriteRow
  have hlen1 : (blk.set a ((mn % 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen]
  have hlen2 : ((blk.set a ((mn % 256).toUInt8)).set (a + 1) ((mn / 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen1]
  have hlen3 : (((blk.set a ((mn % 256).toUInt8)).set (a + 1) ((mn / 256).toUInt8)).set b
      ((mx % 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen2]
  have hlen4 : ((((blk.set a ((mn % 256).toUInt8)).set (a + 1) ((mn / 256).toUInt8)).set b
      ((mx % 256).toUInt8)).set (b + 1) ((mx / 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen3]
  have hlen5 : (((((blk.set a ((mn % 256).toUInt8)).set (a + 1) ((mn / 256).toUInt8)).set b
      ((mx % 256).toUInt8)).set (b + 1) ((mx / 256).toUInt8)).set c
      ((pt % 256).toUInt8)).length = 3328 := by
    simp [List.length_set, hlen4]
  rw [byteAt_set_ne' _ (c + 1) j ((pt / 256).toUInt8) (by rw [hlen5]; exact hj) hc1]
  rw [byteAt_set_ne' _ c j ((pt % 256).toUInt8) (by rw [hlen4]; exact hj) hc]
  rw [byteAt_set_ne' _ (b + 1) j ((mx / 256).toUInt8) (by rw [hlen3]; exact hj) hb1]
  rw [byteAt_set_ne' _ b j ((mx % 256).toUInt8) (by rw [hlen2]; exact hj) hb]
  rw [byteAt_set_ne' _ (a + 1) j ((mn / 256).toUInt8) (by rw [hlen1]; exact hj) ha1]
  rw [byteAt_set_ne' _ a j ((mn % 256).toUInt8) (by rw [hlen]; exact hj) ha]

private theorem dhtWriteRows_byteAt_out (blk : List UInt8) (idx n : Nat)
    (mn mx ptr : List Nat) (j : Nat) (hlen : blk.length = 3328)
    (hj : j < 3328) (hn : n ≤ 16)
    (hout : ∀ i, 1 ≤ i → i ≤ n →
      j ≠ dhtMinAddr idx i ∧ j ≠ dhtMinAddr idx i + 1 ∧
      j ≠ dhtMaxAddr idx i ∧ j ≠ dhtMaxAddr idx i + 1 ∧
      j ≠ dhtPtrAddr idx i ∧ j ≠ dhtPtrAddr idx i + 1) :
    byteAt (dhtWriteRows blk idx n mn mx ptr) j = byteAt blk j := by
  induction n with
  | zero => simp [dhtWriteRows]
  | succ n ih =>
      rw [dhtInv_writeRows_succ]
      have hInner : (dhtWriteRows blk idx n mn mx ptr).length = 3328 := by
        rw [dhtWriteRows_len]; exact hlen
      have hd := hout (n + 1) (by omega) (by omega)
      rw [dhtWriteRow_byteAt_out _ _ _ _ _ _ _ j hInner hj
        hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2]
      exact ih (by omega) (fun i hi1 hin => hout i hi1 (by omega))

private theorem dhtWriteRows_minSlice (blk : List UInt8) (idx n : Nat)
    (mn mx ptr : List Nat) (i : Nat)
    (hlen : blk.length = 3328) (hidx : idx < 8) (hn : n ≤ 16)
    (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hmn : mn.getD i 0 < 65536) (hmx : mx.getD i 0 < 65536)
    (hptr : ptr.getD i 0 < 65536) :
    ((dhtWriteRows blk idx n mn mx ptr).drop (dhtMinAddr idx i)).take 2 =
      encodeLE 2 (mn.getD i 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [dhtInv_writeRows_succ]
      have hInner : (dhtWriteRows blk idx n mn mx ptr).length = 3328 := by
        rw [dhtWriteRows_len]; exact hlen
      have hRow : (dhtWriteRow (dhtWriteRows blk idx n mn mx ptr)
          (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
          ((mn.getD (n + 1) 0)) ((mx.getD (n + 1) 0)) ((ptr.getD (n + 1) 0))).length = 3328 := by
        rw [dhtWriteRow_len]; exact hInner
      by_cases hle : i ≤ n
      · have hslice : ((dhtWriteRow (dhtWriteRows blk idx n mn mx ptr)
            (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
            ((mn.getD (n + 1) 0)) ((mx.getD (n + 1) 0)) ((ptr.getD (n + 1) 0))).drop
            (dhtMinAddr idx i)).take 2 =
          ((dhtWriteRows blk idx n mn mx ptr).drop (dhtMinAddr idx i)).take 2 := by
          apply slice_eq_of_byteAt hRow hInner (dhtMinAddr idx i) 2
          · simp [dhtMinAddr]; omega
          · intro j hj1 hj2
            have hjlt : j < 3328 := by
              simp [dhtMinAddr] at hj1 hj2
              omega
            apply dhtWriteRow_byteAt_out _ _ _ _ _ _ _ j hInner hjlt
            all_goals (simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr] at hj1 hj2 ⊢; intro heq; omega)
        rw [hslice]
        exact ih (by omega) hle
      · have hiEq : i = n + 1 := by omega
        subst i
        refine dhtWriteRow_minSlice (dhtWriteRows blk idx n mn mx ptr)
          (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
          ((mn.getD (n + 1) 0)) ((mx.getD (n + 1) 0)) ((ptr.getD (n + 1) 0))
          hInner ?_ ?_ ?_ ?_ ?_ ?_ hmn hmx hptr
        all_goals simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr]; omega

private theorem dhtWriteRows_maxSlice (blk : List UInt8) (idx n : Nat)
    (mn mx ptr : List Nat) (i : Nat)
    (hlen : blk.length = 3328) (hidx : idx < 8) (hn : n ≤ 16)
    (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hmn : mn.getD i 0 < 65536) (hmx : mx.getD i 0 < 65536)
    (hptr : ptr.getD i 0 < 65536) :
    ((dhtWriteRows blk idx n mn mx ptr).drop (dhtMaxAddr idx i)).take 2 =
      encodeLE 2 (mx.getD i 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [dhtInv_writeRows_succ]
      have hInner : (dhtWriteRows blk idx n mn mx ptr).length = 3328 := by
        rw [dhtWriteRows_len]; exact hlen
      have hRow : (dhtWriteRow (dhtWriteRows blk idx n mn mx ptr)
          (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
          ((mn.getD (n + 1) 0)) ((mx.getD (n + 1) 0)) ((ptr.getD (n + 1) 0))).length = 3328 := by
        rw [dhtWriteRow_len]; exact hInner
      by_cases hle : i ≤ n
      · have hslice : ((dhtWriteRow (dhtWriteRows blk idx n mn mx ptr)
            (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
            ((mn.getD (n + 1) 0)) ((mx.getD (n + 1) 0)) ((ptr.getD (n + 1) 0))).drop
            (dhtMaxAddr idx i)).take 2 =
          ((dhtWriteRows blk idx n mn mx ptr).drop (dhtMaxAddr idx i)).take 2 := by
          apply slice_eq_of_byteAt hRow hInner (dhtMaxAddr idx i) 2
          · simp [dhtMaxAddr]; omega
          · intro j hj1 hj2
            have hjlt : j < 3328 := by
              simp [dhtMaxAddr] at hj1 hj2
              omega
            apply dhtWriteRow_byteAt_out _ _ _ _ _ _ _ j hInner hjlt
            all_goals (simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr] at hj1 hj2 ⊢; intro heq; omega)
        rw [hslice]
        exact ih (by omega) hle
      · have hiEq : i = n + 1 := by omega
        subst i
        refine dhtWriteRow_maxSlice (dhtWriteRows blk idx n mn mx ptr)
          (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
          ((mn.getD (n + 1) 0)) ((mx.getD (n + 1) 0)) ((ptr.getD (n + 1) 0))
          hInner ?_ ?_ ?_ ?_ hmn hmx hptr
        all_goals simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr]; omega

private theorem dhtWriteRows_ptrSlice (blk : List UInt8) (idx n : Nat)
    (mn mx ptr : List Nat) (i : Nat)
    (hlen : blk.length = 3328) (hidx : idx < 8) (hn : n ≤ 16)
    (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hmn : mn.getD i 0 < 65536) (hmx : mx.getD i 0 < 65536)
    (hptr : ptr.getD i 0 < 65536) :
    ((dhtWriteRows blk idx n mn mx ptr).drop (dhtPtrAddr idx i)).take 2 =
      encodeLE 2 (ptr.getD i 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [dhtInv_writeRows_succ]
      have hInner : (dhtWriteRows blk idx n mn mx ptr).length = 3328 := by
        rw [dhtWriteRows_len]; exact hlen
      have hRow : (dhtWriteRow (dhtWriteRows blk idx n mn mx ptr)
          (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
          ((mn.getD (n + 1) 0)) ((mx.getD (n + 1) 0)) ((ptr.getD (n + 1) 0))).length = 3328 := by
        rw [dhtWriteRow_len]; exact hInner
      by_cases hle : i ≤ n
      · have hslice : ((dhtWriteRow (dhtWriteRows blk idx n mn mx ptr)
            (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
            ((mn.getD (n + 1) 0)) ((mx.getD (n + 1) 0)) ((ptr.getD (n + 1) 0))).drop
            (dhtPtrAddr idx i)).take 2 =
          ((dhtWriteRows blk idx n mn mx ptr).drop (dhtPtrAddr idx i)).take 2 := by
          apply slice_eq_of_byteAt hRow hInner (dhtPtrAddr idx i) 2
          · simp [dhtPtrAddr]; omega
          · intro j hj1 hj2
            have hjlt : j < 3328 := by
              simp [dhtPtrAddr] at hj1 hj2
              omega
            apply dhtWriteRow_byteAt_out _ _ _ _ _ _ _ j hInner hjlt
            all_goals (simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr] at hj1 hj2 ⊢; intro heq; omega)
        rw [hslice]
        exact ih (by omega) hle
      · have hiEq : i = n + 1 := by omega
        subst i
        refine dhtWriteRow_ptrSlice (dhtWriteRows blk idx n mn mx ptr)
          (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
          ((mn.getD (n + 1) 0)) ((mx.getD (n + 1) 0)) ((ptr.getD (n + 1) 0))
          hInner ?_ ?_ ?_ hmn hmx hptr
        all_goals simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr]; omega

private theorem dhtBitsWrite_byteAt_out (blk d : List UInt8) (idx base j : Nat)
    (hlen : blk.length = 3328) (hj : j < 3328)
    (hnot : ¬ (dhtBitsAddr idx 0 ≤ j ∧ j < dhtBitsAddr idx 16)) :
    byteAt (dhtBitsWrite blk d idx base) j = byteAt blk j := by
  rw [dhtInv_bitsWrite_byteAt blk d idx base j hj hlen]
  simp [hnot]

private theorem dhtValsWrite_byteAt_out (blk d : List UInt8) (idx base count j : Nat)
    (hlen : blk.length = 3328) (hj : j < 3328)
    (hnot : ¬ (dhtValsAddr idx 0 ≤ j ∧ j < dhtValsAddr idx count)) :
    byteAt (dhtValsWrite blk d idx base count) j = byteAt blk j := by
  rw [dhtInv_valsWrite_byteAt blk d idx base count j hj hlen]
  simp [hnot]

private theorem dhtValsWrite_byteAt_at (blk d : List UInt8) (idx base count j : Nat)
    (hlen : blk.length = 3328) (hidx : idx < 8) (hcount : count ≤ 256) (hj : j < count) :
    byteAt (dhtValsWrite blk d idx base count) (dhtValsAddr idx j) =
      byteAt d (base + j) := by
  rw [dhtInv_valsWrite_byteAt blk d idx base count (dhtValsAddr idx j)
    (by simp [dhtValsAddr]; omega) hlen]
  simp [dhtValsAddr, hj]

private theorem dhtMinWrite_byteAt_out (blk : List UInt8) (idx : Nat)
    (bits : List Nat) (j : Nat) (hlen : blk.length = 3328) (hj : j < 3328)
    (hminD : j < dhtMinAddr idx 1 ∨ dhtMinAddr idx 16 + 2 ≤ j)
    (hmaxD : j < dhtMaxAddr idx 1 ∨ dhtMaxAddr idx 16 + 2 ≤ j)
    (hptrD : j < dhtPtrAddr idx 1 ∨ dhtPtrAddr idx 16 + 2 ≤ j) :
    byteAt (dhtMinWrite blk idx bits) j = byteAt blk j := by
  unfold dhtMinWrite
  apply dhtWriteRows_byteAt_out blk idx 16 _ _ _ j hlen hj (by omega)
  intro i hi1 hi16
  simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr] at hminD hmaxD hptrD ⊢
  omega

private theorem dhtMid_byteAt_out (blk d : List UInt8) (seg : DhtSegInfo) (j : Nat)
    (hlen : blk.length = 3328) (hj : j < 3328)
    (hbits : ¬ (dhtBitsAddr seg.idx 0 ≤ j ∧ j < dhtBitsAddr seg.idx 16))
    (hvals : ¬ (dhtValsAddr seg.idx 0 ≤ j ∧ j < dhtValsAddr seg.idx seg.count))
    (hminD : j < dhtMinAddr seg.idx 1 ∨ dhtMinAddr seg.idx 16 + 2 ≤ j)
    (hmaxD : j < dhtMaxAddr seg.idx 1 ∨ dhtMaxAddr seg.idx 16 + 2 ≤ j)
    (hptrD : j < dhtPtrAddr seg.idx 1 ∨ dhtPtrAddr seg.idx 16 + 2 ≤ j) :
    byteAt (dhtMinWrite (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
      d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits) j = byteAt blk j := by
  rw [dhtMinWrite_byteAt_out _ _ _ j
    (by rw [dhtInv_valsWrite_len]) hj hminD hmaxD hptrD]
  rw [dhtValsWrite_byteAt_out _ _ _ _ _ j
    (by rw [dhtInv_bitsWrite_len]) hj hvals]
  exact dhtBitsWrite_byteAt_out blk d seg.idx (seg.p + 1) j hlen hj hbits

private theorem dhtMid_byteAt_high' (blk d : List UInt8) (seg : DhtSegInfo) (j : Nat)
    (hlen : blk.length = 3328) (hidx : seg.idx < 8) (hcount : seg.count ≤ 256)
    (hj : 3312 ≤ j) (jlt : j < 3328) :
    byteAt (dhtMinWrite (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
      d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits) j = byteAt blk j :=
  dhtMid_byteAt_high blk d seg j hlen hidx hcount hj jlt

private theorem dhtMid_highSlice (blk d : List UInt8) (seg : DhtSegInfo) (k n : Nat)
    (hlen : blk.length = 3328) (hidx : seg.idx < 8) (hcount : seg.count ≤ 256)
    (hkn : k + n ≤ 3328) (hk : 3312 ≤ k) :
    ((dhtMinWrite (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
      d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits).drop k).take n =
      ((blk.drop k).take n) := by
  have hmidLen : (dhtMinWrite (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
      d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits).length = 3328 := by
    simp only [dhtMinWrite]
    rw [dhtWriteRows_len, dhtInv_valsWrite_len]
  apply slice_eq_of_byteAt hmidLen hlen k n hkn
  intro j hj1 hj2
  exact dhtMid_byteAt_high' blk d seg j hlen hidx hcount (by omega) (by omega)

private theorem dhtSpecSeg_byteAt_out (blk d : List UInt8) (seg : DhtSegInfo) (j : Nat)
    (hlen : blk.length = 3328) (hidx : seg.idx < 8) (hj : j < 3328)
    (hbits : ¬ (dhtBitsAddr seg.idx 0 ≤ j ∧ j < dhtBitsAddr seg.idx 16))
    (hvals : ¬ (dhtValsAddr seg.idx 0 ≤ j ∧ j < dhtValsAddr seg.idx seg.count))
    (hminD : j < dhtMinAddr seg.idx 1 ∨ dhtMinAddr seg.idx 16 + 2 ≤ j)
    (hmaxD : j < dhtMaxAddr seg.idx 1 ∨ dhtMaxAddr seg.idx 16 + 2 ≤ j)
    (hptrD : j < dhtPtrAddr seg.idx 1 ∨ dhtPtrAddr seg.idx 16 + 2 ≤ j)
    (hhave : j ≠ 295 + seg.idx) (hmax17a : j ≠ dhtMaxAddr seg.idx 17)
    (hmax17b : j ≠ dhtMaxAddr seg.idx 17 + 1) :
    byteAt (dhtSpecSeg blk d seg) j = byteAt blk j := by
  unfold dhtSpecSeg
  have hmidLen : (dhtMinWrite (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
      d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits).length = 3328 := by
    simp only [dhtMinWrite]
    rw [dhtWriteRows_len, dhtInv_valsWrite_len]
  rw [dhtSlices_finalBlock_byteAt_ne _ seg.idx j hidx hj hmidLen hhave hmax17a hmax17b]
  exact dhtMid_byteAt_out blk d seg j hlen hj hbits hvals hminD hmaxD hptrD

private theorem dhtSpecSeg_highSlice (blk d : List UInt8) (seg : DhtSegInfo) (k n : Nat)
    (hlen : blk.length = 3328) (hidx : seg.idx < 8) (hcount : seg.count ≤ 256)
    (hkn : k + n ≤ 3328) (hk : 3312 ≤ k) :
    ((dhtSpecSeg blk d seg).drop k).take n = ((blk.drop k).take n) := by
  have hmidLen : (dhtMinWrite (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
      d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits).length = 3328 := by
    simp only [dhtMinWrite]
    rw [dhtWriteRows_len, dhtInv_valsWrite_len]
  unfold dhtSpecSeg
  rw [dhtSlices_finalBlock_slice_ne _ seg.idx k n hidx hmidLen
    (Or.inr (by omega)) (Or.inr (by simp [dhtMaxAddr]; omega))]
  exact dhtMid_highSlice blk d seg k n hlen hidx hcount hkn hk

private theorem dhtSpecSeg_row0Out (blk d : List UInt8) (seg : DhtSegInfo) (j : Nat)
    (hlen : blk.length = 3328) (hidx : seg.idx < 8) (hcount : seg.count ≤ 256)
    (hcase :
      (dhtMinAddr seg.idx 0 ≤ j ∧ j < dhtMinAddr seg.idx 0 + 2) ∨
      (dhtMaxAddr seg.idx 0 ≤ j ∧ j < dhtMaxAddr seg.idx 0 + 2) ∨
      (dhtPtrAddr seg.idx 0 ≤ j ∧ j < dhtPtrAddr seg.idx 0 + 2)) :
    byteAt (dhtSpecSeg blk d seg) j = byteAt blk j := by
  have hjlt : j < 3328 := by
    rcases hcase with h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr] at h <;> omega
  refine dhtSpecSeg_byteAt_out blk d seg j hlen hidx hjlt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨h1, h2⟩
    rcases hcase with h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr, dhtBitsAddr] at h h1 h2 <;> omega
  · rintro ⟨h1, h2⟩
    rcases hcase with h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr, dhtValsAddr] at h h1 h2 <;> omega
  · rcases hcase with h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr] at h ⊢ <;> omega
  · rcases hcase with h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr] at h ⊢ <;> omega
  · rcases hcase with h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr] at h ⊢ <;> omega
  · intro heq
    rcases hcase with h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr] at h heq <;> omega
  · intro heq
    rcases hcase with h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr] at h heq <;> omega
  · intro heq
    rcases hcase with h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr] at h heq <;> omega

private theorem dhtSpecSeg_minZeroSlice (blk d : List UInt8) (seg : DhtSegInfo)
    (hlen : blk.length = 3328) (hidx : seg.idx < 8) (hcount : seg.count ≤ 256) :
    ((dhtSpecSeg blk d seg).drop (dhtMinAddr seg.idx 0)).take 2 =
      ((blk.drop (dhtMinAddr seg.idx 0)).take 2) := by
  apply slice_eq_of_byteAt (dhtSlices_specSeg_length blk d seg hlen) hlen
  · simp [dhtMinAddr]; omega
  · intro j hj1 hj2
    apply dhtSpecSeg_row0Out blk d seg j hlen hidx hcount
    left
    simp only [dhtMinAddr] at hj1 hj2 ⊢
    exact ⟨hj1, by omega⟩

private theorem dhtSpecSeg_maxZeroSlice (blk d : List UInt8) (seg : DhtSegInfo)
    (hlen : blk.length = 3328) (hidx : seg.idx < 8) (hcount : seg.count ≤ 256) :
    ((dhtSpecSeg blk d seg).drop (dhtMaxAddr seg.idx 0)).take 2 =
      ((blk.drop (dhtMaxAddr seg.idx 0)).take 2) := by
  apply slice_eq_of_byteAt (dhtSlices_specSeg_length blk d seg hlen) hlen
  · simp [dhtMaxAddr]; omega
  · intro j hj1 hj2
    apply dhtSpecSeg_row0Out blk d seg j hlen hidx hcount
    right; left
    simp only [dhtMaxAddr] at hj1 hj2 ⊢
    exact ⟨hj1, by omega⟩

private theorem dhtSpecSeg_ptrZeroSlice (blk d : List UInt8) (seg : DhtSegInfo)
    (hlen : blk.length = 3328) (hidx : seg.idx < 8) (hcount : seg.count ≤ 256) :
    ((dhtSpecSeg blk d seg).drop (dhtPtrAddr seg.idx 0)).take 2 =
      ((blk.drop (dhtPtrAddr seg.idx 0)).take 2) := by
  apply slice_eq_of_byteAt (dhtSlices_specSeg_length blk d seg hlen) hlen
  · simp [dhtPtrAddr]; omega
  · intro j hj1 hj2
    apply dhtSpecSeg_row0Out blk d seg j hlen hidx hcount
    right; right
    simp only [dhtPtrAddr] at hj1 hj2 ⊢
    exact ⟨hj1, by omega⟩

private theorem dhtSpecSeg_minSelfSlice (blk d : List UInt8) (seg : DhtSegInfo) (i : Nat)
    (hlen : blk.length = 3328) (hidx : seg.idx < 8)
    (hvalid : dhtBuildValid seg.bits 16 1 0 0)
    (hi1 : 1 ≤ i) (hi16 : i ≤ 16) :
    ((dhtSpecSeg blk d seg).drop (dhtMinAddr seg.idx i)).take 2 =
      encodeLE 2 ((dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0)
        (List.replicate 17 0) (List.replicate 17 0)).1.getD i 0) := by
  let inner := dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
    d seg.idx (seg.p + 17) seg.count
  have hInner : inner.length = 3328 := dhtInv_valsWrite_len _ _ _ _ _
  have hmidLen : (dhtMinWrite inner seg.idx seg.bits).length = 3328 := by
    simp only [dhtMinWrite]
    rw [dhtWriteRows_len, hInner]
  unfold dhtSpecSeg
  rw [dhtSlices_finalBlock_slice_ne _ seg.idx (dhtMinAddr seg.idx i) 2 hidx hmidLen
    (Or.inr (by simp [dhtMinAddr]; omega))
    (Or.inl (by simp [dhtMinAddr, dhtMaxAddr]; omega))]
  change ((dhtWriteRows inner seg.idx 16
    (dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
      (List.replicate 17 0)).1
    (dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
      (List.replicate 17 0)).2.1
    (dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
      (List.replicate 17 0)).2.2).drop (dhtMinAddr seg.idx i)).take 2 =
      encodeLE 2 ((dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0)
        (List.replicate 17 0) (List.replicate 17 0)).1.getD i 0)
  have hb := dhtBuildNat_bounds_17 seg.bits hvalid i hi16
  exact dhtWriteRows_minSlice inner seg.idx 16 _ _ _ i hInner hidx (by omega)
    hi1 hi16 hb.1 hb.2.1 hb.2.2

private theorem dhtSpecSeg_maxSelfSlice (blk d : List UInt8) (seg : DhtSegInfo) (i : Nat)
    (hlen : blk.length = 3328) (hidx : seg.idx < 8)
    (hvalid : dhtBuildValid seg.bits 16 1 0 0)
    (hi1 : 1 ≤ i) (hi16 : i ≤ 16) :
    ((dhtSpecSeg blk d seg).drop (dhtMaxAddr seg.idx i)).take 2 =
      encodeLE 2 ((dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0)
        (List.replicate 17 0) (List.replicate 17 0)).2.1.getD i 0) := by
  let inner := dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
    d seg.idx (seg.p + 17) seg.count
  have hInner : inner.length = 3328 := dhtInv_valsWrite_len _ _ _ _ _
  have hmidLen : (dhtMinWrite inner seg.idx seg.bits).length = 3328 := by
    simp only [dhtMinWrite]
    rw [dhtWriteRows_len, hInner]
  unfold dhtSpecSeg
  rw [dhtSlices_finalBlock_slice_ne _ seg.idx (dhtMaxAddr seg.idx i) 2 hidx hmidLen
    (Or.inr (by simp [dhtMaxAddr]; omega))
    (Or.inl (by simp [dhtMaxAddr]; omega))]
  change ((dhtWriteRows inner seg.idx 16
    (dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
      (List.replicate 17 0)).1
    (dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
      (List.replicate 17 0)).2.1
    (dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
      (List.replicate 17 0)).2.2).drop (dhtMaxAddr seg.idx i)).take 2 =
      encodeLE 2 ((dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0)
        (List.replicate 17 0) (List.replicate 17 0)).2.1.getD i 0)
  have hb := dhtBuildNat_bounds_17 seg.bits hvalid i hi16
  exact dhtWriteRows_maxSlice inner seg.idx 16 _ _ _ i hInner hidx (by omega)
    hi1 hi16 hb.1 hb.2.1 hb.2.2

private theorem dhtSpecSeg_ptrSelfSlice (blk d : List UInt8) (seg : DhtSegInfo) (i : Nat)
    (hlen : blk.length = 3328) (hidx : seg.idx < 8)
    (hvalid : dhtBuildValid seg.bits 16 1 0 0)
    (hi1 : 1 ≤ i) (hi16 : i ≤ 16) :
    ((dhtSpecSeg blk d seg).drop (dhtPtrAddr seg.idx i)).take 2 =
      encodeLE 2 ((dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0)
        (List.replicate 17 0) (List.replicate 17 0)).2.2.getD i 0) := by
  let inner := dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
    d seg.idx (seg.p + 17) seg.count
  have hInner : inner.length = 3328 := dhtInv_valsWrite_len _ _ _ _ _
  have hmidLen : (dhtMinWrite inner seg.idx seg.bits).length = 3328 := by
    simp only [dhtMinWrite]
    rw [dhtWriteRows_len, hInner]
  unfold dhtSpecSeg
  rw [dhtSlices_finalBlock_slice_ne _ seg.idx (dhtPtrAddr seg.idx i) 2 hidx hmidLen
    (Or.inr (by simp [dhtPtrAddr]; omega))
    (Or.inr (by simp [dhtMaxAddr, dhtPtrAddr]; omega))]
  change ((dhtWriteRows inner seg.idx 16
    (dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
      (List.replicate 17 0)).1
    (dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
      (List.replicate 17 0)).2.1
    (dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
      (List.replicate 17 0)).2.2).drop (dhtPtrAddr seg.idx i)).take 2 =
      encodeLE 2 ((dhtBuildNat seg.bits 17 1 0 0 (List.replicate 17 0)
        (List.replicate 17 0) (List.replicate 17 0)).2.2.getD i 0)
  have hb := dhtBuildNat_bounds_17 seg.bits hvalid i hi16
  exact dhtWriteRows_ptrSlice inner seg.idx 16 _ _ _ i hInner hidx (by omega)
    hi1 hi16 hb.1 hb.2.1 hb.2.2

private theorem dhtSpecSeg_byteAt_out_table (blk d : List UInt8) (seg : DhtSegInfo)
    (t j : Nat) (hlen : blk.length = 3328) (hidx : seg.idx < 8)
    (hcount : seg.count ≤ 256) (ht : t < 8) (hne : t ≠ seg.idx)
    (hcase :
      (dhtMinAddr t 0 ≤ j ∧ j < dhtMinAddr t 0 + 34) ∨
      (dhtMaxAddr t 0 ≤ j ∧ j < dhtMaxAddr t 0 + 36) ∨
      (dhtPtrAddr t 0 ≤ j ∧ j < dhtPtrAddr t 0 + 34) ∨
      (dhtValsAddr t 0 ≤ j ∧ j < dhtValsAddr t 0 + 256)) :
    byteAt (dhtSpecSeg blk d seg) j = byteAt blk j := by
  have hjlt : j < 3328 := by
    rcases hcase with h | h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr, dhtValsAddr] at h <;> omega
  refine dhtSpecSeg_byteAt_out blk d seg j hlen hidx hjlt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨h1, h2⟩
    rcases hcase with h | h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr, dhtValsAddr, dhtBitsAddr] at h h1 h2 <;>
      omega
  · rintro ⟨h1, h2⟩
    rcases hcase with h | h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr, dhtValsAddr] at h h1 h2 <;>
      omega
  · rcases hcase with h | h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr, dhtValsAddr] at h ⊢ <;>
      omega
  · rcases hcase with h | h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr, dhtValsAddr] at h ⊢ <;>
      omega
  · rcases hcase with h | h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr, dhtValsAddr] at h ⊢ <;>
      omega
  · rcases hcase with h | h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr, dhtValsAddr] at h ⊢ <;>
      omega
  · intro heq
    rcases hcase with h | h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr, dhtValsAddr] at h heq <;>
      omega
  · intro heq
    rcases hcase with h | h | h | h <;>
      simp [dhtMinAddr, dhtMaxAddr, dhtPtrAddr, dhtValsAddr] at h heq <;>
      omega

private theorem dhtSpecSeg_minSlice_ne (blk d : List UInt8) (seg : DhtSegInfo)
    (t i : Nat) (hlen : blk.length = 3328) (hidx : seg.idx < 8)
    (hcount : seg.count ≤ 256) (ht : t < 8) (hne : t ≠ seg.idx) (hi : i ≤ 16) :
    ((dhtSpecSeg blk d seg).drop (dhtMinAddr t i)).take 2 =
      ((blk.drop (dhtMinAddr t i)).take 2) := by
  apply slice_eq_of_byteAt (dhtSlices_specSeg_length blk d seg hlen) hlen
  · simp [dhtMinAddr]; omega
  · intro j hj1 hj2
    apply dhtSpecSeg_byteAt_out_table blk d seg t j hlen hidx hcount ht hne
    left
    simp [dhtMinAddr] at hj1 hj2 ⊢
    omega

private theorem dhtSpecSeg_maxSlice_ne (blk d : List UInt8) (seg : DhtSegInfo)
    (t i : Nat) (hlen : blk.length = 3328) (hidx : seg.idx < 8)
    (hcount : seg.count ≤ 256) (ht : t < 8) (hne : t ≠ seg.idx) (hi : i ≤ 16) :
    ((dhtSpecSeg blk d seg).drop (dhtMaxAddr t i)).take 2 =
      ((blk.drop (dhtMaxAddr t i)).take 2) := by
  apply slice_eq_of_byteAt (dhtSlices_specSeg_length blk d seg hlen) hlen
  · simp [dhtMaxAddr]; omega
  · intro j hj1 hj2
    apply dhtSpecSeg_byteAt_out_table blk d seg t j hlen hidx hcount ht hne
    right; left
    simp [dhtMaxAddr] at hj1 hj2 ⊢
    omega

private theorem dhtSpecSeg_ptrSlice_ne (blk d : List UInt8) (seg : DhtSegInfo)
    (t i : Nat) (hlen : blk.length = 3328) (hidx : seg.idx < 8)
    (hcount : seg.count ≤ 256) (ht : t < 8) (hne : t ≠ seg.idx) (hi : i ≤ 16) :
    ((dhtSpecSeg blk d seg).drop (dhtPtrAddr t i)).take 2 =
      ((blk.drop (dhtPtrAddr t i)).take 2) := by
  apply slice_eq_of_byteAt (dhtSlices_specSeg_length blk d seg hlen) hlen
  · simp [dhtPtrAddr]; omega
  · intro j hj1 hj2
    apply dhtSpecSeg_byteAt_out_table blk d seg t j hlen hidx hcount ht hne
    right; right; left
    simp [dhtPtrAddr] at hj1 hj2 ⊢
    omega

private theorem dhtSpecSeg_valsByte_ne (blk d : List UInt8) (seg : DhtSegInfo)
    (t j : Nat) (hlen : blk.length = 3328) (hidx : seg.idx < 8)
    (hcount : seg.count ≤ 256) (ht : t < 8) (hne : t ≠ seg.idx) (hj : j < 256) :
    byteAt (dhtSpecSeg blk d seg) (dhtValsAddr t j) =
      byteAt blk (dhtValsAddr t j) := by
  apply dhtSpecSeg_byteAt_out_table blk d seg t (dhtValsAddr t j) hlen hidx hcount ht hne
  right; right; right
  simp [dhtValsAddr]
  omega

/-! ### Segment invariant preservation -/

theorem dht_seg_preserves_info (blk : List UInt8) (d : List UInt8) (seg : DhtSegInfo)
    (st st' : JpegSt) (h : InfoMatches blk st) (hidx : seg.idx < 8)
    (hcount : seg.count ≤ 256)
    (hwidth : st'.width = st.width) (hheight : st'.height = st.height)
    (hrestart : st'.restart = st.restart) (hhaveRestart : st'.haveRestart = st.haveRestart)
    (hchannels : st'.channels = st.channels)
    (hids : st'.sofIds = st.sofIds) (hqs : st'.sofQ = st.sofQ)
    (hquant : st'.haveQuant = st.haveQuant)
    (hquantVals : st'.quant = st.quant)
    (hhuff : ∀ t, t < 8 → st'.haveHuff.getD t false = true →
      t = seg.idx ∨ st.haveHuff.getD t false = true)
    (hmaxH : st'.maxH = st.maxH) (hmaxV : st'.maxV = st.maxV)
    (hsofH : st'.sofH = st.sofH) (hsofV : st'.sofV = st.sofV)
    (hnscan : st'.nscan = st.nscan)
    (hscanComp : st'.scanComp = st.scanComp)
    (hscanDc : st'.scanDc = st.scanDc)
    (hscanAc : st'.scanAc = st.scanAc)
    (hsegBits : seg.bits = dhtSegBits d 0 seg.p)
    (hsumBits : seg.bits.foldl (fun a b => a + b) 0 = seg.count)
    (hcnt_ne0 : seg.count ≠ 0)
    (hbuildValid : dhtBuildValid seg.bits 16 1 0 0)
    (hbitsIdx : st'.huffBits.getD seg.idx [] = seg.bits)
    (hvalsIdx : st'.huffVals.getD seg.idx [] =
      (List.range seg.count).map (fun i => byteAt d (seg.p + 17 + i)))
    (hhaveIdx : st'.haveHuff.getD seg.idx false = true)
    (hbitsNe : ∀ t, t < 8 → t ≠ seg.idx →
      st'.huffBits.getD t [] = st.huffBits.getD t [])
    (hvalsNe : ∀ t, t < 8 → t ≠ seg.idx →
      st'.huffVals.getD t [] = st.huffVals.getD t [])
    (hhaveNe : ∀ t, t < 8 → t ≠ seg.idx →
      st'.haveHuff.getD t false = st.haveHuff.getD t false)
    (hhaveLen8 : 8 ≤ st'.haveHuff.length) (hbitsLen8 : 8 ≤ st'.huffBits.length)
    (hvalsLen8 : 8 ≤ st'.huffVals.length)
    (hscanOffset : st'.scanOffset = st.scanOffset) :
    InfoMatches (dhtSpecSeg blk d seg) st' := by
  let mid := dhtMinWrite (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
    d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits
  have hmidLen : mid.length = 3328 := by
    dsimp [mid]
    simp only [dhtMinWrite]
    rw [dhtWriteRows_len, dhtInv_valsWrite_len]
  have hspec : dhtSpecSeg blk d seg = dhtFinalBlock mid seg.idx := rfl
  have hlenF := dhtSlices_specSeg_length blk d seg h.hlen
  have hvalsGet : ∀ j, j < seg.count →
      ((List.range seg.count).map (fun i => byteAt d (seg.p + 17 + i))).getD j 0 =
        byteAt d (seg.p + 17 + j) := by
    intro j hj
    rw [List.getD_eq_getElem?_getD]
    simp [List.getElem?_map, List.getElem?_range, hj]
  have hlow : ∀ k n, k + n ≤ 303 →
      (k + n ≤ 295 + seg.idx ∨ 296 + seg.idx ≤ k) →
      ((dhtSpecSeg blk d seg).drop k).take n = ((blk.drop k).take n) :=
    fun k n hkn hdisj => dhtSpecSeg_slice_low blk d seg k n h.hlen hidx hkn hdisj
  have hhigh : ∀ k n, k + n ≤ 3328 → 3312 ≤ k →
      ((dhtSpecSeg blk d seg).drop k).take n = ((blk.drop k).take n) :=
    fun k n hkn hk => dhtSpecSeg_highSlice blk d seg k n h.hlen hidx hcount hkn hk
  have huffT : ∀ t, t < 8 → t ≠ seg.idx →
      huffTables st' t = huffTables st t := by
    intro t ht hti
    unfold huffTables
    rw [hhaveNe t ht hti, hbitsNe t ht hti, hvalsNe t ht hti]
  have hlayout : DecodeLayoutMatch (dhtSpecSeg blk d seg) st' := by
    refine ⟨by simpa [hmaxH] using h.layout.maxH8, by simpa [hmaxV] using h.layout.maxV8,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hne
      have hne' : st.width ≠ 0 := by rw [← hwidth]; exact hne
      rw [hlow 20 1 (by omega) (Or.inl (by omega))]
      simpa [hmaxH] using h.layout.maxHSlice hne'
    · intro hne
      have hne' : st.width ≠ 0 := by rw [← hwidth]; exact hne
      rw [hlow 21 1 (by omega) (Or.inl (by omega))]
      simpa [hmaxV] using h.layout.maxVSlice hne'
    · simpa [hsofH, hids] using h.layout.sofHLength
    · simpa [hsofV, hids] using h.layout.sofVLength
    · intro j hj
      simpa [hsofH, hids] using h.layout.sofHBound j (by simpa [hids] using hj)
    · intro j hj
      simpa [hsofV, hids] using h.layout.sofVBound j (by simpa [hids] using hj)
    · intro j hj
      have hj' : j < st.sofIds.length := by simpa [hids] using hj
      have hj3 : j < 3 := lt_of_lt_of_le hj' h.comp3
      rw [hlow (26 + j) 1 (by omega) (Or.inl (by omega))]
      simpa [hsofH] using h.layout.sofHSlice j hj'
    · intro j hj
      have hj' : j < st.sofIds.length := by simpa [hids] using hj
      have hj3 : j < 3 := lt_of_lt_of_le hj' h.comp3
      rw [hlow (29 + j) 1 (by omega) (Or.inl (by omega))]
      simpa [hsofV] using h.layout.sofVSlice j hj'
    · rw [hhigh 3312 1 (by omega) (by omega)]
      simpa [hnscan] using h.layout.nscanSlice
    · simpa [hnscan, hscanComp] using h.layout.nscanEq
    · simpa [hscanDc, hnscan] using h.layout.scanDcLen
    · simpa [hscanAc, hnscan] using h.layout.scanAcLen
    · intro c hc
      simpa [hscanComp, hnscan] using h.layout.scanCompBound c (by simpa [hnscan] using hc)
    · intro c hc
      simpa [hscanDc, hnscan] using h.layout.scanDcBound c (by simpa [hnscan] using hc)
    · intro c hc
      simpa [hscanAc, hnscan] using h.layout.scanAcBound c (by simpa [hnscan] using hc)
    · intro c hc
      have hc' : c < st.nscan := by simpa [hnscan] using hc
      have hc3 : c < 3 := by have h1 := h.layout.nscanEq.1; have h2 := h.layout.nscanEq.2; omega
      rw [hhigh (3313 + c) 1 (by omega) (by omega)]
      simpa [hscanComp] using h.layout.scanCompSlice c hc'
    · intro c hc
      have hc' : c < st.nscan := by simpa [hnscan] using hc
      have hc3 : c < 3 := by have h1 := h.layout.nscanEq.1; have h2 := h.layout.nscanEq.2; omega
      rw [hhigh (3316 + c) 1 (by omega) (by omega)]
      simpa [hscanDc] using h.layout.scanDcSlice c hc'
    · intro c hc
      have hc' : c < st.nscan := by simpa [hnscan] using hc
      have hc3 : c < 3 := by have h1 := h.layout.nscanEq.1; have h2 := h.layout.nscanEq.2; omega
      rw [hhigh (3319 + c) 1 (by omega) (by omega)]
      simpa [hscanAc] using h.layout.scanAcSlice c hc'
  have hhuffState : HuffStateMatch (dhtSpecSeg blk d seg) st' := by
    have hht := huffTables_eq_built (st := st') (t := seg.idx) hhaveIdx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t ht i hi
        by_cases hti : t = seg.idx
        · subst t
          by_cases hi0 : i = 0
          · subst i
            have hz0 := (huffTables_zeroIndex st seg.idx).1
            have hz1 := (huffTables_zeroIndex st' seg.idx).1
            change ((dhtSpecSeg blk d seg).drop (dhtMinAddr seg.idx 0)).take 2 =
              encodeLE 2 ((huffTables st' seg.idx).1.getD 0 0).toNat
            rw [dhtSpecSeg_minZeroSlice blk d seg h.hlen hidx hcount]
            change ((blk.drop (2480 + seg.idx * 34 + 2 * 0)).take 2) =
              encodeLE 2 ((huffTables st' seg.idx).1.getD 0 0).toNat
            rw [h.huff.huff.minSlice seg.idx hidx 0 (by omega)]
            change encodeLE 2 ((huffTables st seg.idx).1.getD 0 0).toNat =
              encodeLE 2 ((huffTables st' seg.idx).1.getD 0 0).toNat
            rw [hz0, hz1]
          · have hi1 : 1 ≤ i := by omega
            rw [show 2480 + seg.idx * 34 + 2 * i = dhtMinAddr seg.idx i by
              simp [dhtMinAddr, Nat.mul_comm]]
            rw [dhtSpecSeg_minSelfSlice blk d seg i h.hlen hidx hbuildValid hi1 hi]
            have hb := jpegBuildHuff_dht_17 seg.bits (st'.huffVals.getD seg.idx [])
              hbuildValid i hi
            rw [hht, hbitsIdx, hb.1]
            simp
        · rw [show 2480 + t * 34 + 2 * i = dhtMinAddr t i by
              simp [dhtMinAddr, Nat.mul_comm]]
          rw [dhtSpecSeg_minSlice_ne blk d seg t i h.hlen hidx hcount ht hti hi]
          rw [show dhtMinAddr t i = 2480 + t * 34 + 2 * i by simp [dhtMinAddr, Nat.mul_comm]]
          rw [h.huff.huff.minSlice t ht i hi]
          rw [huffT t ht hti]
      · intro t ht i hi
        by_cases hti : t = seg.idx
        · subst t
          by_cases hi0 : i = 0
          · subst i
            have hz0 := (huffTables_zeroIndex st seg.idx).2.1
            have hz1 := (huffTables_zeroIndex st' seg.idx).2.1
            change ((dhtSpecSeg blk d seg).drop (dhtMaxAddr seg.idx 0)).take 2 =
              encodeLE 2 ((huffTables st' seg.idx).2.1.getD 0 0).toNat
            rw [dhtSpecSeg_maxZeroSlice blk d seg h.hlen hidx hcount]
            change ((blk.drop (2752 + seg.idx * 36 + 2 * 0)).take 2) =
              encodeLE 2 ((huffTables st' seg.idx).2.1.getD 0 0).toNat
            rw [h.huff.huff.maxSlice seg.idx hidx 0 (by omega)]
            change encodeLE 2 ((huffTables st seg.idx).2.1.getD 0 0).toNat =
              encodeLE 2 ((huffTables st' seg.idx).2.1.getD 0 0).toNat
            rw [hz0, hz1]
          · have hi1 : 1 ≤ i := by omega
            rw [show 2752 + seg.idx * 36 + 2 * i = dhtMaxAddr seg.idx i by
              simp [dhtMaxAddr, Nat.mul_comm]]
            rw [dhtSpecSeg_maxSelfSlice blk d seg i h.hlen hidx hbuildValid hi1 hi]
            have hb := jpegBuildHuff_dht_17 seg.bits (st'.huffVals.getD seg.idx [])
              hbuildValid i hi
            rw [hht, hbitsIdx, hb.2.1]
            simp
        · rw [show 2752 + t * 36 + 2 * i = dhtMaxAddr t i by
              simp [dhtMaxAddr, Nat.mul_comm]]
          rw [dhtSpecSeg_maxSlice_ne blk d seg t i h.hlen hidx hcount ht hti hi]
          rw [show dhtMaxAddr t i = 2752 + t * 36 + 2 * i by simp [dhtMaxAddr, Nat.mul_comm]]
          rw [h.huff.huff.maxSlice t ht i hi]
          rw [huffT t ht hti]
      · intro t ht i hi
        by_cases hti : t = seg.idx
        · subst t
          by_cases hi0 : i = 0
          · subst i
            have hz0 := (huffTables_zeroIndex st seg.idx).2.2
            have hz1 := (huffTables_zeroIndex st' seg.idx).2.2
            change ((dhtSpecSeg blk d seg).drop (dhtPtrAddr seg.idx 0)).take 2 =
              encodeLE 2 (IntTy.wrap ⟨16, true⟩
                ((huffTables st' seg.idx).2.2.getD 0 (-1)))
            rw [dhtSpecSeg_ptrZeroSlice blk d seg h.hlen hidx hcount]
            change ((blk.drop (3040 + seg.idx * 34 + 2 * 0)).take 2) =
              encodeLE 2 (IntTy.wrap ⟨16, true⟩
                ((huffTables st' seg.idx).2.2.getD 0 (-1)))
            rw [h.huff.huff.ptrSlice seg.idx hidx 0 (by omega)]
            change encodeLE 2 (IntTy.wrap ⟨16, true⟩
                ((huffTables st seg.idx).2.2.getD 0 (-1))) =
              encodeLE 2 (IntTy.wrap ⟨16, true⟩
                ((huffTables st' seg.idx).2.2.getD 0 (-1)))
            rw [hz0, hz1]
          · have hi1 : 1 ≤ i := by omega
            rw [show 3040 + seg.idx * 34 + 2 * i = dhtPtrAddr seg.idx i by
              simp [dhtPtrAddr, Nat.mul_comm]]
            change ((dhtSpecSeg blk d seg).drop (dhtPtrAddr seg.idx i)).take 2 =
              encodeLE 2 (IntTy.wrap ⟨16, true⟩
                ((huffTables st' seg.idx).2.2.getD i (-1)))
            rw [dhtSpecSeg_ptrSelfSlice blk d seg i h.hlen hidx hbuildValid hi1 hi]
            have hb := jpegBuildHuff_dht_17 seg.bits (st'.huffVals.getD seg.idx [])
              hbuildValid i hi
            rw [hht, hbitsIdx, hb.2.2]
        · rw [show 3040 + t * 34 + 2 * i = dhtPtrAddr t i by
              simp [dhtPtrAddr, Nat.mul_comm]]
          rw [dhtSpecSeg_ptrSlice_ne blk d seg t i h.hlen hidx hcount ht hti hi]
          rw [show dhtPtrAddr t i = 3040 + t * 34 + 2 * i by simp [dhtPtrAddr, Nat.mul_comm]]
          rw [h.huff.huff.ptrSlice t ht i hi]
          rw [huffT t ht hti]
      · intro t ht j hj
        by_cases hti : t = seg.idx
        · subst t
          have hj' : j < seg.count := by
            rw [hvalsIdx] at hj
            simpa using hj
          have hj256 : j < 256 := by omega
          rw [hvalsIdx]
          rw [show ((List.range seg.count).map (fun i => byteAt d (seg.p + 17 + i))).getD j 0 =
              byteAt d (seg.p + 17 + j) from hvalsGet j hj']
          have hmidVals : byteAt mid (dhtValsAddr seg.idx j) = byteAt d (seg.p + 17 + j) := by
            dsimp [mid]
            rw [dhtMinWrite_byteAt_out _ _ _ (dhtValsAddr seg.idx j)
              (by rw [dhtInv_valsWrite_len])
              (by simp [dhtValsAddr]; omega)
              (by simp [dhtMinAddr, dhtValsAddr]; omega)
              (by simp [dhtMaxAddr, dhtValsAddr]; omega)
              (by simp [dhtPtrAddr, dhtValsAddr]; omega)]
            exact dhtValsWrite_byteAt_at (dhtBitsWrite blk d seg.idx (seg.p + 1))
              d seg.idx (seg.p + 17) seg.count j
              (by rw [dhtInv_bitsWrite_len]) hidx hcount hj'
          have hstep1 : byteAt (dhtSpecSeg blk d seg) (431 + seg.idx * 256 + j) =
              byteAt mid (dhtValsAddr seg.idx j) := by
            change byteAt (dhtFinalBlock mid seg.idx) (dhtValsAddr seg.idx j) =
              byteAt mid (dhtValsAddr seg.idx j)
            exact dhtSlices_finalBlock_valsByte mid seg.idx seg.idx j hidx hidx hj256 hmidLen
          rw [show byteAt (dhtSpecSeg blk d seg) (431 + seg.idx * 256 + j) =
              byteAt d (seg.p + 17 + j) from hstep1.trans hmidVals]
        · have hjold : j < (st.huffVals.getD t []).length := by
            rw [← hvalsNe t ht hti]
            exact hj
          have hj256 : j < 256 := lt_of_lt_of_le hjold (h.huff.huffValsLen256 t ht)
          have hnew := dhtSpecSeg_valsByte_ne blk d seg t j h.hlen hidx hcount ht hti hj256
          have hold := h.huff.huff.valsByte t ht j hjold
          rw [hvalsNe t ht hti]
          rw [show 431 + t * 256 + j = dhtValsAddr t j from rfl]
          exact Eq.trans hnew (by simpa [dhtValsAddr] using hold)
      · intro t ht j hj
        by_cases hti : t = seg.idx
        · subst t
          have hj' : j < seg.count := by
            rw [hvalsIdx] at hj
            simpa using hj
          rw [hvalsIdx]
          rw [show ((List.range seg.count).map (fun i => byteAt d (seg.p + 17 + i))).getD j 0 =
              byteAt d (seg.p + 17 + j) from hvalsGet j hj']
          exact byteAt_lt d (seg.p + 17 + j)
        · have hjold : j < (st.huffVals.getD t []).length := by
            rw [← hvalsNe t ht hti]
            exact hj
          rw [hvalsNe t ht hti]
          exact h.huff.huff.valsByteLt t ht j hjold
    · intro t ht
      by_cases hti : t = seg.idx
      · subst t
        have hb := dhtSlices_finalBlock_haveHuffByte mid seg.idx seg.idx hidx (by omega) hmidLen
        rw [hspec, hhaveIdx]
        simpa using hb
      · have hbyte := byteAt_of_slice1 (b := blk) (k := 295 + t)
          (hlow (295 + t) 1 (by omega) (by omega))
        rw [hbyte]
        have hold := h.huff.haveHuffByte t ht
        rw [hold, hhaveNe t ht hti]
    · intro t ht hh
      by_cases hti : t = seg.idx
      · subst t
        rw [hbitsIdx, hsegBits]
        simp [dhtSegBits]
      · have hh' : st.haveHuff.getD t false = true := by
          rw [← hhaveNe t ht hti]
          exact hh
        rw [hbitsNe t ht hti]
        exact h.huff.huffBitsLen t ht hh'
    · intro t ht hh
      by_cases hti : t = seg.idx
      · subst t
        rw [hbitsIdx, hvalsIdx, hsumBits]
        simp
      · have hh' : st.haveHuff.getD t false = true := by
          rw [← hhaveNe t ht hti]
          exact hh
        rw [hbitsNe t ht hti, hvalsNe t ht hti]
        exact h.huff.huffSumEq t ht hh'
    · intro t ht
      by_cases hti : t = seg.idx
      · subst t
        rw [hvalsIdx]
        simpa using (Nat.pos_of_ne_zero hcnt_ne0)
      · rw [hvalsNe t ht hti]
        exact h.huff.huffValsLenPos t ht
    · intro t ht
      by_cases hti : t = seg.idx
      · subst t
        rw [hvalsIdx]
        simpa using hcount
      · rw [hvalsNe t ht hti]
        exact h.huff.huffValsLen256 t ht
    · intro t ht hh
      by_cases hti : t = seg.idx
      · subst t
        rw [hbitsIdx]
        exact hbuildValid
      · have hh' : st.haveHuff.getD t false = true := by
          rw [← hhaveNe t ht hti]
          exact hh
        rw [hbitsNe t ht hti]
        exact h.huff.huffValid t ht hh'
  refine ⟨hlenF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hlayout, hhuffState, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hwidth] using h.width32
  · simpa [hheight] using h.height32
  · simpa [hrestart] using h.restart16
  · simpa [hchannels] using h.channels8
  · simpa [hids] using h.ncomp8
  · rw [hids]; exact h.comp3
  · intro j; simpa [hids] using h.sofId8 j
  · intro j; simpa [hqs] using h.sofQ8 j
  · intro hw
    have hw' : st.width ≠ 0 := by rw [← hwidth]; exact hw
    rw [hlow 8 4 (by omega) (Or.inl (by omega))]
    simpa [hwidth] using h.widthSlice hw'
  · intro hh
    have hh' : st.height ≠ 0 := by rw [← hheight]; exact hh
    rw [hlow 12 4 (by omega) (Or.inl (by omega))]
    simpa [hheight] using h.heightSlice hh'
  · rw [hlow 16 2 (by omega) (Or.inl (by omega))]
    simpa [hrestart] using h.restartSlice
  · rw [hlow 18 1 (by omega) (Or.inl (by omega))]
    simpa [hchannels] using h.channelsSlice
  · intro hn
    rw [hlow 22 1 (by omega) (Or.inl (by omega))]
    simpa [hids] using h.ncompSlice (by simpa [hids] using hn)
  · intro j hj
    have hj' : j < st.sofIds.length := by simpa [hids] using hj
    have hj3 : j < 3 := lt_of_lt_of_le hj' h.comp3
    rw [hlow (23 + j) 1 (by omega) (Or.inl (by omega))]
    simpa [hids] using h.sofIdSlice j hj'
  · intro j hj
    have hj' : j < st.sofIds.length := by simpa [hids] using hj
    have hj3 : j < 3 := lt_of_lt_of_le hj' h.comp3
    rw [hlow (32 + j) 1 (by omega) (Or.inl (by omega))]
    simpa [hqs] using h.sofQSlice j hj'
  · intro t ht hqt
    have hqt' : st.haveQuant.getD t false = true := by
      rw [← hquant]
      exact hqt
    rw [hlow (35 + t) 1 (by omega) (Or.inl (by omega))]
    simpa [hquant] using h.haveQuantSlice t ht hqt'
  · intro t ht hht
    by_cases hti : t = seg.idx
    · subst t
      have hb := dhtSlices_finalBlock_slice_haveHuff mid seg.idx hidx hmidLen
      simpa [hspec] using hb
    · have hht' : st.haveHuff.getD t false = true := by
        rw [← hhaveNe t ht hti]
        exact hht
      rw [hlow (295 + t) 1 (by omega) (by omega)]
      simpa [hhaveNe t ht hti] using h.haveHuffSlice t ht hht'
  · rw [hhigh 3322 1 (by omega) (by omega)]
    simpa [hhaveRestart] using h.haveRestartSlice
  · intro t ht
    rw [byteAt_of_slice1 (b := blk) (k := 35 + t)
      (hlow (35 + t) 1 (by omega) (Or.inl (by omega)))]
    simpa [hquant] using h.haveIff t ht
  · intro t ht j hj
    rw [byteAt_of_slice1 (b := blk) (k := 39 + t * 64 + j)
      (hlow (39 + t * 64 + j) 1 (by omega) (Or.inl (by omega)))]
    simpa [hquantVals] using h.quantMatch t ht j hj
  · simpa [hquant] using h.haveQuantLen
  · simpa [hquantVals] using h.quantLen
  · intro j hj
    rw [hqs]
    exact h.sofQ3 j (by simpa [hids] using hj)
  · exact hhaveLen8
  · exact hbitsLen8
  · exact hvalsLen8
  · simpa [hscanOffset] using h.scanOffset64
  · rw [hlow 0 8 (by omega) (Or.inl (by omega))]
    simpa [hscanOffset] using h.scanOffsetSlice

end NANO.C.Proofs
