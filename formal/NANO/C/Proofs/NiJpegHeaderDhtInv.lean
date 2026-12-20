/-
  `InfoMatches` preservation for one DHT table segment.

  `dhtSpecSeg` is `dhtFinalBlock` applied after the bits/values/min writes.
  All of those writes live at offsets ≥ 303; the only `InfoMatches` slice in
  that region is `have_huff[idx]` at 295+idx, written to 1 by the final block.
  Consequently the whole segment preserves the invariant.
-/
import NANO.C.Proofs.NiJpegDhtSlices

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
      t = seg.idx ∨ st.haveHuff.getD t false = true) :
    InfoMatches (dhtSpecSeg blk d seg) st' := by
  let mid := dhtMinWrite (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
    d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits
  have hmidLen : mid.length = 3328 := by
    dsimp [mid]
    rw [show (dhtMinWrite (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
        d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits).length =
        (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1))
          d seg.idx (seg.p + 17) seg.count).length from by
      simp only [dhtMinWrite]
      rw [dhtWriteRows_len]]
    rw [dhtInv_valsWrite_len]
  have hlow := dhtSpecSeg_slice_low blk d seg
  have hmidSlice : ∀ k n, k + n ≤ 303 →
      ((mid.drop k).take n) = ((blk.drop k).take n) := by
    intro k n hkn
    apply slice_eq_of_byteAt hmidLen h.hlen k n (by omega)
    intro j hj1 hj2
    exact dhtMid_byteAt_low blk d seg j h.hlen (by omega)
  have hmid : InfoMatches mid st := by
    refine ⟨hmidLen, h.width32, h.height32, h.restart16, h.channels8,
      h.ncomp8, h.comp3, h.sofId8, h.sofQ8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hw
      rw [hmidSlice 8 4 (by omega)]
      exact h.widthSlice hw
    · intro hh
      rw [hmidSlice 12 4 (by omega)]
      exact h.heightSlice hh
    · rw [hmidSlice 16 2 (by omega)]
      exact h.restartSlice
    · rw [hmidSlice 18 1 (by omega)]
      exact h.channelsSlice
    · intro hn
      rw [hmidSlice 22 1 (by omega)]
      exact h.ncompSlice hn
    · intro j hj
      have hj256 : j < 256 := by have := h.ncomp8; omega
      rw [hmidSlice (23 + j) 1 (by omega)]
      exact h.sofIdSlice j hj
    · intro j hj
      have hj256 : j < 256 := by have := h.ncomp8; omega
      rw [hmidSlice (32 + j) 1 (by omega)]
      exact h.sofQSlice j hj
    · intro t ht hq
      rw [hmidSlice (35 + t) 1 (by omega)]
      exact h.haveQuantSlice t ht hq
    · intro t ht hh
      rw [hmidSlice (295 + t) 1 (by omega)]
      exact h.haveHuffSlice t ht hh
    · rw [show ((mid.drop 3322).take 1) = ((blk.drop 3322).take 1) from by
        apply slice_eq_of_byteAt hmidLen h.hlen 3322 1 (by omega)
        intro j hj1 hj2
        exact dhtMid_byteAt_high blk d seg j h.hlen hidx hcount (by omega) (by omega)]
      exact h.haveRestartSlice
    · intro t ht
      rw [byteAt_of_slice1 (b := blk) (k := 35 + t) (hmidSlice (35 + t) 1 (by omega))]
      exact h.haveIff t ht
    · intro t ht j hj
      rw [byteAt_of_slice1 (b := blk) (k := 39 + t * 64 + j) (hmidSlice (39 + t * 64 + j) 1 (by omega))]
      exact h.quantMatch t ht j hj
    · exact h.haveQuantLen
    · exact h.quantLen
    · exact h.sofQ3
  have hfin := dht_final_preserves_info mid st st' seg.idx hmid hidx
    hwidth hheight hrestart hhaveRestart hchannels hids hqs hquant hquantVals hhuff
  simpa [dhtSpecSeg, mid] using hfin

end NANO.C.Proofs
