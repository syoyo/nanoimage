/-
  State-invariant bridge between the generated JPEG header info block and the
  spec `JpegSt`.  Each non-terminal header segment writes a disjoint set of
  `ni_jpeg_info` fields; this file records exactly the slices that the SOS
  callee later reads, proves that each segment step preserves them, and lands
  the unconditional header-success theorem.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderInfo
import NANO.C.Proofs.NiJpegHeaderDqt
import NANO.C.Proofs.NiJpegHeaderSofLoop2
import NANO.C.Proofs.NiJpegHeaderSofTop2
import NANO.C.Proofs.NiJpegHeaderSofFull
import NANO.C.Proofs.NiJpegHeaderDhtSegment
import NANO.C.Proofs.NiJpegHeaderDhtTop3
import NANO.C.Mono

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 10000000

namespace NANO.C.Proofs.StateInv
open NANO NANO.C NANO.C.Proofs

abbrev U64MAX : Nat := 18446744073709551616


theorem slice_replicate_zero (n k m : Nat) :
    ((List.replicate n (0 : UInt8)).drop k).take m =
      List.replicate (min m (n - k)) 0 := by
  rw [List.drop_replicate, List.take_replicate]

theorem getD_replicate_lt {α : Type} (n i : Nat) (a d : α) (hi : i < n) :
    (List.replicate n a).getD i d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hi]
  rfl

theorem getD_replicate_zero_nat (n i : Nat) (hi : i < n) :
    (List.replicate n (0 : Nat)).getD i 0 = 0 :=
  getD_replicate_lt n i 0 0 hi

theorem default_haveHuff_getD (t : Nat) :
    (({} : JpegSt).haveHuff.getD t false) = false := by
  show (List.replicate 8 false).getD t false = false
  have hfalse : (List.replicate 8 false).getD t false = false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  exact hfalse

theorem default_huffVals_getD (t : Nat) (ht : t < 8) :
    (({} : JpegSt).huffVals.getD t []) = List.replicate 256 0 := by
  show (List.replicate 8 (List.replicate 256 0)).getD t [] = List.replicate 256 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos ht]
  rfl

theorem default_huffTables (t : Nat) :
    huffTables ({} : JpegSt) t =
      (List.replicate 17 (0 : Int), List.replicate 17 (0 : Int), List.replicate 17 (0 : Int)) := by
  unfold huffTables
  rw [default_haveHuff_getD t]
  rfl

theorem huffTables_congr {st st' : JpegSt}
    (hh : st'.haveHuff = st.haveHuff) (hb : st'.huffBits = st.huffBits)
    (hv : st'.huffVals = st.huffVals) (t : Nat) :
    huffTables st' t = huffTables st t := by
  simp [huffTables, hh, hb, hv]

theorem byteAt_replicate_zero (n i : Nat) : byteAt (List.replicate n 0) i = 0 := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  by_cases h : i < n <;> simp [h]

theorem getD_replicate {α : Type} (n i : Nat) (a d : α) :
    (List.replicate n a).getD i d = if i < n then a else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem quant_getD_zero (t j : Nat) :
    (({} : JpegSt).quant.getD t []).getD j 0 = 0 := by
  have h : ({} : JpegSt).quant = List.replicate 4 (List.replicate 64 0) := rfl
  rw [h]
  rw [getD_replicate]
  by_cases ht : t < 4
  · rw [if_pos ht]
    by_cases hj : j < 64
    · rw [getD_replicate, if_pos hj]
    · rw [getD_replicate, if_neg hj]
  · rw [if_neg ht]
    rfl

theorem infoMatches_zero : InfoMatches (List.replicate 3328 0) ({} : JpegSt) := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; simp
  · intro j; simp
  · intro h; simp at h
  · intro h; simp at h
  · simp [encodeLE]
  · simp
  · intro h; simp at h
  · intro j h; simp at h
  · intro j h; simp at h
  · intro t ht hq; interval_cases t <;> simp at hq
  · intro t ht hh; interval_cases t <;> simp at hh
  · simp
  · intro t ht
    have hq : ({} : JpegSt).haveQuant.getD t false = false := by
      show (List.replicate 4 false).getD t false = false
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos ht]
      rfl
    rw [byteAt_replicate_zero, hq]
    simp
  · intro t ht j hj
    have hq : (({} : JpegSt).quant.getD t []).getD j 0 = 0 :=
      quant_getD_zero t j
    rw [byteAt_replicate_zero, hq]
  · simp [JpegSt.haveQuant]
  · simp [JpegSt.quant]
  · intro j hj; simp at hj
  · refine ⟨by decide, by decide, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · intro hw; simp at hw
    · intro hw; simp at hw
    · intro j hj; simp at hj
    · intro j hj; simp at hj
    · intro j hj; simp at hj
    · intro j hj; simp at hj
    · simp [encodeLE]
    · refine ⟨rfl, by decide⟩
    · rfl
    · rfl
    · intro c hc; simp at hc
    · intro c hc; simp at hc
    · intro c hc; simp at hc
    · intro c hc; simp at hc
    · intro c hc; simp at hc
    · intro c hc; simp at hc
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t ht i hi
        rw [default_huffTables]
        rw [slice_replicate_zero]
        have hmin : min 2 (3328 - (2480 + t * 34 + 2 * i)) = 2 := by omega
        rw [hmin]
        have hg : (List.replicate 17 (0 : Int)).getD i 0 = 0 := by
          exact getD_replicate_lt 17 i 0 0 (by omega)
        rw [hg]
        simp [encodeLE]
      · intro t ht i hi
        rw [default_huffTables]
        rw [slice_replicate_zero]
        have hmin : min 2 (3328 - (2752 + t * 36 + 2 * i)) = 2 := by omega
        rw [hmin]
        have hg : (List.replicate 17 (0 : Int)).getD i 0 = 0 := by
          exact getD_replicate_lt 17 i 0 0 (by omega)
        rw [hg]
        simp [encodeLE]
      · intro t ht i hi
        rw [default_huffTables]
        rw [slice_replicate_zero]
        have hmin : min 2 (3328 - (3040 + t * 34 + 2 * i)) = 2 := by omega
        rw [hmin]
        have hg : (List.replicate 17 (0 : Int)).getD i (-1) = 0 := by
          exact getD_replicate_lt 17 i 0 (-1) (by omega)
        rw [hg]
        simp [encodeLE, IntTy.wrap]
      · intro t ht j hj
        rw [default_huffVals_getD t ht] at hj ⊢
        have hj256 : j < 256 := by simpa using hj
        rw [byteAt_replicate_zero]
        symm
        exact getD_replicate_zero_nat 256 j hj256
      · intro t ht j hj
        rw [default_huffVals_getD t ht] at hj ⊢
        have hj256 : j < 256 := by simpa using hj
        rw [getD_replicate_zero_nat 256 j hj256]
        decide
    · intro t ht
      rw [byteAt_replicate_zero, default_haveHuff_getD t]
      simp
    · intro t ht hh
      rw [default_haveHuff_getD] at hh
      simp at hh
    · intro t ht hh
      rw [default_haveHuff_getD] at hh
      simp at hh
    · intro t ht
      rw [default_huffVals_getD t ht]
      simp
    · intro t ht
      rw [default_huffVals_getD t ht]
      simp
    · intro t ht hh
      rw [default_haveHuff_getD] at hh
      simp at hh
  · simp [JpegSt.haveHuff]
  · simp [JpegSt.huffBits]
  · simp [JpegSt.huffVals]
  · simp [JpegSt.scanOffset]
  · simp [encodeLE]

/-- Equal one-byte slices at `k` imply equal `byteAt` values. -/
theorem byteAt_of_slice1 {a b : List UInt8} {k : Nat}
    (h : (a.drop k).take 1 = (b.drop k).take 1) : byteAt a k = byteAt b k := by
  unfold byteAt
  have h' : ((a.drop k).take 1).getD 0 0 = ((b.drop k).take 1).getD 0 0 := by rw [h]
  have h'' : a.getD k 0 = b.getD k 0 := by
    simpa [getD_drop_take a k 1 0 (by omega), getD_drop_take b k 1 0 (by omega)] using h'
  exact congrArg UInt8.toNat h''

/-- A patch leaves a slice untouched when their byte ranges are disjoint. -/
theorem patch_slice_outside (buf bs : List UInt8) (off k n : Nat)
    (ho : off ≤ buf.length) (hoe : off + bs.length ≤ buf.length)
    (hd : k + n ≤ off ∨ off + bs.length ≤ k) :
    ((jbrPatch buf off bs).drop k).take n = (buf.drop k).take n := by
  rcases hd with hd | hd
  · exact sfPatch_before buf off bs k n ho hd
  · exact sfPatch_after buf off bs k n hoe hd

theorem patch2_slice_outside (buf bs1 bs2 : List UInt8) (off1 off2 k n : Nat)
    (ho1 : off1 ≤ buf.length) (he1 : off1 + bs1.length ≤ buf.length)
    (ho2 : off2 ≤ buf.length) (he2 : off2 + bs2.length ≤ buf.length)
    (hd1 : k + n ≤ off1 ∨ off1 + bs1.length ≤ k)
    (hd2 : k + n ≤ off2 ∨ off2 + bs2.length ≤ k) :
    ((jbrPatch (jbrPatch buf off1 bs1) off2 bs2).drop k).take n =
      (buf.drop k).take n := by
  have hl1 : (jbrPatch buf off1 bs1).length = buf.length := sfPatch_length buf off1 bs1 he1
  rw [patch_slice_outside (buf := jbrPatch buf off1 bs1) (bs := bs2) (off := off2)
    (k := k) (n := n) (by rw [hl1]; exact ho2) (by rw [hl1]; exact he2) hd2]
  exact patch_slice_outside buf bs1 off1 k n ho1 he1 hd1

theorem patch16_at (buf : List UInt8) (off v : Nat) (h : off ≤ buf.length) (hv : v < 65536) :
    ((jbrPatch buf off (encodeLE 2 v)).drop off).take 2 = encodeLE 2 v := by
  rw [sf2_patch_drop buf off (encodeLE 2 v) h]
  simp [encodeLE_length]

/-- The DRI segment writes only `restart` (offset 16) and `have_restart`
    (offset 3322); every other info field is untouched. -/
theorem dri_preserves (blk : List UInt8) (st : JpegSt) (restart : Nat)
    (h : InfoMatches blk st) (hr16 : restart < 65536) :
    InfoMatches (jbrPatch (jbrPatch blk 16 (encodeLE 2 restart)) 3322 (encodeLE 1 1))
      ({ st with restart := restart, haveRestart := true } : JpegSt) := by
  have hn8 : ({ st with restart := restart, haveRestart := true } : JpegSt).sofIds.length < 256 := by
    simpa using h.ncomp8
  have hlen1 : (jbrPatch blk 16 (encodeLE 2 restart)).length = 3328 := by
    rw [sfPatch_length]
    · exact h.hlen
    · simp [encodeLE_length, h.hlen]
  have hlenF : (jbrPatch (jbrPatch blk 16 (encodeLE 2 restart)) 3322 (encodeLE 1 1)).length = 3328 := by
    rw [sfPatch_length]
    · exact hlen1
    · simp [encodeLE_length, hlen1]
  have hout : ∀ k n, (k + n ≤ 16 ∨ 18 ≤ k) → k + n ≤ 3322 →
      ((jbrPatch (jbrPatch blk 16 (encodeLE 2 restart)) 3322 (encodeLE 1 1)).drop k).take n =
        (blk.drop k).take n := by
    intro k n hd1 hk
    exact patch2_slice_outside blk (encodeLE 2 restart) (encodeLE 1 1) 16 3322 k n
      (by rw [h.hlen]; omega) (by simp [encodeLE_length, h.hlen])
      (by rw [h.hlen]; omega) (by simp [encodeLE_length, h.hlen])
      hd1 (Or.inl (by simpa [encodeLE_length] using hk))
  refine ⟨hlenF, h.width32, h.height32, hr16, h.channels8, h.ncomp8, h.comp3, h.sofId8, h.sofQ8,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hw; rw [hout 8 4 (Or.inl (by omega)) (by omega)]; exact h.widthSlice hw
  · intro hh; rw [hout 12 4 (Or.inl (by omega)) (by omega)]; exact h.heightSlice hh
  · rw [patch_slice_outside (buf := jbrPatch blk 16 (encodeLE 2 restart)) (bs := encodeLE 1 1)
      (off := 3322) (k := 16) (n := 2) (by rw [hlen1]; omega)
      (by simp [encodeLE_length, hlen1]) (Or.inl (by omega))]
    rw [patch16_at blk 16 restart (by rw [h.hlen]; omega) hr16]
  · rw [hout 18 1 (Or.inr (by omega)) (by omega)]; exact h.channelsSlice
  · intro hn; rw [hout 22 1 (Or.inr (by omega)) (by omega)]; exact h.ncompSlice hn
  · intro j hj; rw [hout (23 + j) 1 (Or.inr (by omega)) (by omega)]; exact h.sofIdSlice j hj
  · intro j hj; rw [hout (32 + j) 1 (Or.inr (by omega)) (by omega)]; exact h.sofQSlice j hj
  · intro t ht hqt; rw [hout (35 + t) 1 (Or.inr (by omega)) (by omega)]; exact h.haveQuantSlice t ht hqt
  · intro t ht hht; rw [hout (295 + t) 1 (Or.inr (by omega)) (by omega)]; exact h.haveHuffSlice t ht hht
  · rw [sf2_patch_at_u8 (jbrPatch blk 16 (encodeLE 2 restart)) 3322 1
      (by rw [hlen1]; omega) (by omega)]
    simp
  · intro t ht
    rw [byteAt_of_slice1 (b := blk) (k := 35 + t)
      (hout (35 + t) 1 (Or.inr (by omega)) (by omega))]
    exact h.haveIff t ht
  · intro t ht j hj
    rw [byteAt_of_slice1 (b := blk) (k := 39 + t * 64 + j)
      (hout (39 + t * 64 + j) 1 (Or.inr (by omega)) (by omega))]
    exact h.quantMatch t ht j hj
  · simpa using h.haveQuantLen
  · simpa using h.quantLen
  · intro j hj; exact h.sofQ3 j (by simpa using hj)
  · let st' : JpegSt := { st with restart := restart, haveRestart := true }
    change DecodeLayoutMatch
      (jbrPatch (jbrPatch blk 16 (encodeLE 2 restart)) 3322 (encodeLE 1 1)) st'
    refine ⟨h.layout.maxH8, h.layout.maxV8, ?_, ?_, h.layout.sofHLength,
      h.layout.sofVLength, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hw
      rw [hout 20 1 (Or.inr (by omega)) (by omega)]
      exact h.layout.maxHSlice hw
    · intro hw
      rw [hout 21 1 (Or.inr (by omega)) (by omega)]
      exact h.layout.maxVSlice hw
    · intro j hj
      exact h.layout.sofHBound j (by simpa [st'] using hj)
    · intro j hj
      exact h.layout.sofVBound j (by simpa [st'] using hj)
    · intro j hj
      have hj' : j < st.sofIds.length := by simpa [st'] using hj
      have hj3 : j < 3 := by have := h.comp3; omega
      rw [hout (26 + j) 1 (Or.inr (by omega)) (by omega)]
      exact h.layout.sofHSlice j hj'
    · intro j hj
      have hj' : j < st.sofIds.length := by simpa [st'] using hj
      have hj3 : j < 3 := by have := h.comp3; omega
      rw [hout (29 + j) 1 (Or.inr (by omega)) (by omega)]
      exact h.layout.sofVSlice j hj'
    · rw [hout 3312 1 (Or.inr (by omega)) (by omega)]
      simpa [st'] using h.layout.nscanSlice
    · simpa [st'] using h.layout.nscanEq
    · simpa [st'] using h.layout.scanDcLen
    · simpa [st'] using h.layout.scanAcLen
    · intro c hc
      have hc' : c < st.nscan := by simpa [st'] using hc
      simpa [st'] using h.layout.scanCompBound c hc'
    · intro c hc
      have hc' : c < st.nscan := by simpa [st'] using hc
      simpa [st'] using h.layout.scanDcBound c hc'
    · intro c hc
      have hc' : c < st.nscan := by simpa [st'] using hc
      simpa [st'] using h.layout.scanAcBound c hc'
    · intro c hc
      have hc' : c < st.nscan := by simpa [st'] using hc
      have hc3 : c < 3 := by have h1 := h.layout.nscanEq.1; have h2 := h.layout.nscanEq.2; omega
      rw [hout (3313 + c) 1 (Or.inr (by omega)) (by omega)]
      simpa [st'] using h.layout.scanCompSlice c hc'
    · intro c hc
      have hc' : c < st.nscan := by simpa [st'] using hc
      have hc3 : c < 3 := by have h1 := h.layout.nscanEq.1; have h2 := h.layout.nscanEq.2; omega
      rw [hout (3316 + c) 1 (Or.inr (by omega)) (by omega)]
      simpa [st'] using h.layout.scanDcSlice c hc'
    · intro c hc
      have hc' : c < st.nscan := by simpa [st'] using hc
      have hc3 : c < 3 := by have h1 := h.layout.nscanEq.1; have h2 := h.layout.nscanEq.2; omega
      rw [hout (3319 + c) 1 (Or.inr (by omega)) (by omega)]
      simpa [st'] using h.layout.scanAcSlice c hc'
  · let st' : JpegSt := { st with restart := restart, haveRestart := true }
    change HuffStateMatch
      (jbrPatch (jbrPatch blk 16 (encodeLE 2 restart)) 3322 (encodeLE 1 1)) st'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t ht i hi
        rw [hout (2480 + t * 34 + 2 * i) 2 (Or.inr (by omega)) (by omega)]
        simpa [huffTables] using h.huff.huff.minSlice t ht i hi
      · intro t ht i hi
        rw [hout (2752 + t * 36 + 2 * i) 2 (Or.inr (by omega)) (by omega)]
        simpa [huffTables] using h.huff.huff.maxSlice t ht i hi
      · intro t ht i hi
        rw [hout (3040 + t * 34 + 2 * i) 2 (Or.inr (by omega)) (by omega)]
        simpa [huffTables] using h.huff.huff.ptrSlice t ht i hi
      · intro t ht j hj
        have hj256 : j < 256 := lt_of_lt_of_le hj (h.huff.huffValsLen256 t ht)
        rw [byteAt_of_slice1 (b := blk) (k := 431 + t * 256 + j)
          (hout (431 + t * 256 + j) 1 (Or.inr (by omega)) (by omega))]
        simpa [huffTables] using h.huff.huff.valsByte t ht j hj
      · intro t ht j hj
        simpa [huffTables] using h.huff.huff.valsByteLt t ht j hj
    · intro t ht
      rw [byteAt_of_slice1 (b := blk) (k := 295 + t)
        (hout (295 + t) 1 (Or.inr (by omega)) (by omega))]
      simpa using h.huff.haveHuffByte t ht
    · intro t ht hh; simpa using h.huff.huffBitsLen t ht hh
    · intro t ht hh; simpa using h.huff.huffSumEq t ht hh
    · intro t ht; simpa using h.huff.huffValsLenPos t ht
    · intro t ht; simpa using h.huff.huffValsLen256 t ht
    · intro t ht hh; simpa using h.huff.huffValid t ht hh
  · simpa using h.haveHuffLen8
  · simpa using h.huffBitsLen8
  · simpa using h.huffValsLen8
  · simpa using h.scanOffset64
  · rw [hout 0 8 (Or.inl (by omega)) (by omega)]
    exact h.scanOffsetSlice

theorem sfSet_slice_outside (buf : List UInt8) (off k n v : Nat)
    (hoff : off + 1 ≤ buf.length) (h : k + n ≤ off ∨ off + 1 ≤ k) :
    ((sfSet buf off v).drop k).take n = (buf.drop k).take n := by
  rcases h with h | h
  · exact sfSet_before buf off k n v (by omega) h
  · exact sfSet_after buf off k n v hoff h

theorem sfCompPatch_qSlice_ne (blk : List UInt8) (i j id h v q : Nat)
    (hlen : blk.length = 3328) (hi : i < 3) (hj : j < 3) (hne : i ≠ j) :
    ((sfCompPatch blk i id h v q).drop (32 + j)).take 1 = (blk.drop (32 + j)).take 1 := by
  have hlen1 : (sfSet blk (23 + i) id).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen]; omega)]
    exact hlen
  have hlen2 : (sfSet (sfSet blk (23 + i) id) (26 + i) h).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen1]; omega)]
    exact hlen1
  have hlen3 : (sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen2]; omega)]
    exact hlen2
  dsimp [sfCompPatch]
  rw [sfSet_slice_outside _ (32 + i) (32 + j) 1 q (by rw [hlen3]; omega) (by omega)]
  rw [sfSet_slice_outside _ (29 + i) (32 + j) 1 v (by rw [hlen2]; omega) (Or.inr (by omega))]
  rw [sfSet_slice_outside _ (26 + i) (32 + j) 1 h (by rw [hlen1]; omega) (Or.inr (by omega))]
  rw [sfSet_slice_outside _ (23 + i) (32 + j) 1 id (by rw [hlen]; omega) (Or.inr (by omega))]

theorem sfCompPatch_hSlice_ne (blk : List UInt8) (i j id h v q : Nat)
    (hlen : blk.length = 3328) (hi : i < 3) (hj : j < 3) (hne : i ≠ j) :
    ((sfCompPatch blk i id h v q).drop (26 + j)).take 1 = (blk.drop (26 + j)).take 1 := by
  have hlen1 : (sfSet blk (23 + i) id).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen]; omega)]
    exact hlen
  have hlen2 : (sfSet (sfSet blk (23 + i) id) (26 + i) h).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen1]; omega)]
    exact hlen1
  have hlen3 : (sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen2]; omega)]
    exact hlen2
  dsimp [sfCompPatch]
  rw [sfSet_slice_outside _ (32 + i) (26 + j) 1 q (by rw [hlen3]; omega) (by omega)]
  rw [sfSet_slice_outside _ (29 + i) (26 + j) 1 v (by rw [hlen2]; omega) (by omega)]
  rw [sfSet_slice_outside _ (26 + i) (26 + j) 1 h (by rw [hlen1]; omega) (by omega)]
  rw [sfSet_slice_outside _ (23 + i) (26 + j) 1 id (by rw [hlen]; omega) (by omega)]

theorem sfCompPatch_vSlice_ne (blk : List UInt8) (i j id h v q : Nat)
    (hlen : blk.length = 3328) (hi : i < 3) (hj : j < 3) (hne : i ≠ j) :
    ((sfCompPatch blk i id h v q).drop (29 + j)).take 1 = (blk.drop (29 + j)).take 1 := by
  have hlen1 : (sfSet blk (23 + i) id).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen]; omega)]
    exact hlen
  have hlen2 : (sfSet (sfSet blk (23 + i) id) (26 + i) h).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen1]; omega)]
    exact hlen1
  have hlen3 : (sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen2]; omega)]
    exact hlen2
  dsimp [sfCompPatch]
  rw [sfSet_slice_outside _ (32 + i) (29 + j) 1 q (by rw [hlen3]; omega) (by omega)]
  rw [sfSet_slice_outside _ (29 + i) (29 + j) 1 v (by rw [hlen2]; omega) (by omega)]
  rw [sfSet_slice_outside _ (26 + i) (29 + j) 1 h (by rw [hlen1]; omega) (by omega)]
  rw [sfSet_slice_outside _ (23 + i) (29 + j) 1 id (by rw [hlen]; omega) (by omega)]

theorem sfCompsFrom_hSlice (blk : List UInt8) (c : Nat) (id h v q : Nat → Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 3)
    (hid8 : ∀ j, j < c → id j < 256) (hh8 : ∀ j, j < c → h j < 256)
    (hv8 : ∀ j, j < c → v j < 256) (hq8 : ∀ j, j < c → q j < 256)
    (j : Nat) (hj : j < c) :
    ((sfCompsFrom blk c id h v q).drop (26 + j)).take 1 = [(h j).toUInt8] := by
  induction c generalizing j with
  | zero => omega
  | succ c ih =>
      rw [sfCompsFrom_succ]
      by_cases hjEq : j = c
      · subst j
        exact (sfCompPatch_slices (blk := sfCompsFrom blk c id h v q) (i := c)
          (id := id c) (h := h c) (v := v c) (q := q c)
          (sfCompsFrom_length blk c id h v q hlen (by omega)) (by omega)
          (hid8 c (by omega)) (hh8 c (by omega)) (hv8 c (by omega)) (hq8 c (by omega))).2.1
      · have hj' : j < c := by omega
        calc
          ((sfCompPatch (sfCompsFrom blk c id h v q) c (id c) (h c) (v c) (q c)
              ).drop (26 + j)).take 1
              = ((sfCompsFrom blk c id h v q).drop (26 + j)).take 1 :=
            sfCompPatch_hSlice_ne (blk := sfCompsFrom blk c id h v q) (i := c) (j := j)
              (id := id c) (h := h c) (v := v c) (q := q c)
              (sfCompsFrom_length blk c id h v q hlen (by omega)) (by omega) (by omega) (by omega)
          _ = [(h j).toUInt8] := ih (by omega)
              (fun t ht => hid8 t (by omega)) (fun t ht => hh8 t (by omega))
              (fun t ht => hv8 t (by omega)) (fun t ht => hq8 t (by omega)) j hj'

theorem sfCompsFrom_vSlice (blk : List UInt8) (c : Nat) (id h v q : Nat → Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 3)
    (hid8 : ∀ j, j < c → id j < 256) (hh8 : ∀ j, j < c → h j < 256)
    (hv8 : ∀ j, j < c → v j < 256) (hq8 : ∀ j, j < c → q j < 256)
    (j : Nat) (hj : j < c) :
    ((sfCompsFrom blk c id h v q).drop (29 + j)).take 1 = [(v j).toUInt8] := by
  induction c generalizing j with
  | zero => omega
  | succ c ih =>
      rw [sfCompsFrom_succ]
      by_cases hjEq : j = c
      · subst j
        exact (sfCompPatch_slices (blk := sfCompsFrom blk c id h v q) (i := c)
          (id := id c) (h := h c) (v := v c) (q := q c)
          (sfCompsFrom_length blk c id h v q hlen (by omega)) (by omega)
          (hid8 c (by omega)) (hh8 c (by omega)) (hv8 c (by omega)) (hq8 c (by omega))).2.2.1
      · have hj' : j < c := by omega
        calc
          ((sfCompPatch (sfCompsFrom blk c id h v q) c (id c) (h c) (v c) (q c)
              ).drop (29 + j)).take 1
              = ((sfCompsFrom blk c id h v q).drop (29 + j)).take 1 :=
            sfCompPatch_vSlice_ne (blk := sfCompsFrom blk c id h v q) (i := c) (j := j)
              (id := id c) (h := h c) (v := v c) (q := q c)
              (sfCompsFrom_length blk c id h v q hlen (by omega)) (by omega) (by omega) (by omega)
          _ = [(v j).toUInt8] := ih (by omega)
              (fun t ht => hid8 t (by omega)) (fun t ht => hh8 t (by omega))
              (fun t ht => hv8 t (by omega)) (fun t ht => hq8 t (by omega)) j hj'

theorem sof2FinalBlock_slice20 (blk : List UInt8) (mh mv ncomp chan : Nat)
    (hlen : blk.length = 3328) (hmh8 : mh < 256) :
    ((sof2FinalBlock blk mh mv ncomp chan).drop 20).take 1 = encodeLE 1 mh := by
  have h20 : (jbrPatch blk 20 (encodeLE 1 mh)).length = 3328 := by
    rw [sfPatch_length]
    · exact hlen
    · simp [encodeLE_length, hlen]
  have h21 : (jbrPatch (jbrPatch blk 20 (encodeLE 1 mh)) 21 (encodeLE 1 mv)).length = 3328 := by
    rw [sfPatch_length]
    · exact h20
    · simp [encodeLE_length, h20]
  have hslice : ((jbrPatch (jbrPatch blk 20 (encodeLE 1 mh)) 21 (encodeLE 1 mv)).drop 20).take 1 =
      encodeLE 1 mh := by
    rw [patch_slice_outside (buf := jbrPatch blk 20 (encodeLE 1 mh))
      (bs := encodeLE 1 mv) (off := 21) (k := 20) (n := 1)
      (by rw [h20]; omega) (by simp [encodeLE_length, h20])
      (Or.inl (by simp [encodeLE_length]))]
    simpa [encodeLE, Nat.mod_eq_of_lt hmh8] using
      (sf2_patch_at_u8 blk 20 mh (by rw [hlen]; omega) hmh8)
  by_cases hzero : chan = 0
  · simp only [sof2FinalBlock, if_pos hzero]
    rw [patch_slice_outside (buf := jbrPatch (jbrPatch blk 20 (encodeLE 1 mh))
        21 (encodeLE 1 mv)) (bs := encodeLE 1 ncomp) (off := 18) (k := 20) (n := 1)
      (by rw [h21]; omega) (by simp [encodeLE_length, h21])
      (Or.inr (by simp [encodeLE_length]))]
    exact hslice
  · simp only [sof2FinalBlock, if_neg hzero]
    exact hslice

theorem sof2FinalBlock_slice21 (blk : List UInt8) (mh mv ncomp chan : Nat)
    (hlen : blk.length = 3328) (hmv8 : mv < 256) :
    ((sof2FinalBlock blk mh mv ncomp chan).drop 21).take 1 = encodeLE 1 mv := by
  have h20 : (jbrPatch blk 20 (encodeLE 1 mh)).length = 3328 := by
    rw [sfPatch_length]
    · exact hlen
    · simp [encodeLE_length, hlen]
  have h21 : (jbrPatch (jbrPatch blk 20 (encodeLE 1 mh)) 21 (encodeLE 1 mv)).length = 3328 := by
    rw [sfPatch_length]
    · exact h20
    · simp [encodeLE_length, h20]
  have hslice : ((jbrPatch (jbrPatch blk 20 (encodeLE 1 mh)) 21 (encodeLE 1 mv)).drop 21).take 1 =
      encodeLE 1 mv := by
    simpa [encodeLE, Nat.mod_eq_of_lt hmv8] using
      (sf2_patch_at_u8 (jbrPatch blk 20 (encodeLE 1 mh)) 21 mv (by rw [h20]; omega) hmv8)
  by_cases hzero : chan = 0
  · simp only [sof2FinalBlock, if_pos hzero]
    rw [patch_slice_outside (buf := jbrPatch (jbrPatch blk 20 (encodeLE 1 mh))
        21 (encodeLE 1 mv)) (bs := encodeLE 1 ncomp) (off := 18) (k := 21) (n := 1)
      (by rw [h21]; omega) (by simp [encodeLE_length, h21])
      (Or.inr (by simp [encodeLE_length]))]
    exact hslice
  · simp only [sof2FinalBlock, if_neg hzero]
    exact hslice

/-- A component patch only touches bytes 23..34, so it leaves every later
    info field (have_quant at 35 onward) alone. -/
theorem sfCompPatch_after35 (blk : List UInt8) (i id h v q k n : Nat)
    (hlen : blk.length = 3328) (hi : i < 3) (hk : 35 ≤ k) :
    ((sfCompPatch blk i id h v q).drop k).take n = (blk.drop k).take n := by
  have hlen1 : (sfSet blk (23 + i) id).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen]; omega)]
    exact hlen
  have hlen2 : (sfSet (sfSet blk (23 + i) id) (26 + i) h).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen1]; omega)]
    exact hlen1
  have hlen3 : (sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v).length = 3328 := by
    rw [sfSet_length _ _ _ (by rw [hlen2]; omega)]
    exact hlen2
  dsimp [sfCompPatch]
  calc
    ((sfSet (sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v)
        (32 + i) q).drop k).take n
        = ((sfSet (sfSet (sfSet blk (23 + i) id) (26 + i) h) (29 + i) v).drop k).take n :=
      sfSet_after _ (32 + i) k n q (by rw [hlen3]; omega) (by omega)
    _ = ((sfSet (sfSet blk (23 + i) id) (26 + i) h).drop k).take n :=
      sfSet_after _ (29 + i) k n v (by rw [hlen2]; omega) (by omega)
    _ = ((sfSet blk (23 + i) id).drop k).take n :=
      sfSet_after _ (26 + i) k n h (by rw [hlen1]; omega) (by omega)
    _ = (blk.drop k).take n :=
      sfSet_after _ (23 + i) k n id (by rw [hlen]; omega) (by omega)

theorem sfCompsFrom_after35 (blk : List UInt8) (c : Nat) (id h v q : Nat → Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 3) (k n : Nat) (hk : 35 ≤ k) :
    ((sfCompsFrom blk c id h v q).drop k).take n = (blk.drop k).take n := by
  induction c generalizing k n with
  | zero => simp [sfCompsFrom]
  | succ c ih =>
      rw [sfCompsFrom_succ]
      rw [sfCompPatch_after35 (blk := sfCompsFrom blk c id h v q) (i := c)
        (id := id c) (h := h c) (v := v c) (q := q c) (k := k) (n := n)
        (sfCompsFrom_length blk c id h v q hlen (by omega)) (by omega) hk]
      exact ih (by omega) (k := k) (n := n) hk

theorem sfCompsFrom_idSlice (blk : List UInt8) (c : Nat) (id h v q : Nat → Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 3)
    (hid8 : ∀ j, j < c → id j < 256) (hh8 : ∀ j, j < c → h j < 256)
    (hv8 : ∀ j, j < c → v j < 256) (hq8 : ∀ j, j < c → q j < 256)
    (j : Nat) (hj : j < c) :
    ((sfCompsFrom blk c id h v q).drop (23 + j)).take 1 = [(id j).toUInt8] := by
  induction c generalizing j with
  | zero => omega
  | succ c ih =>
      rw [sfCompsFrom_succ]
      by_cases hjEq : j = c
      · subst j
        exact (sfCompPatch_slices (blk := sfCompsFrom blk c id h v q) (i := c)
          (id := id c) (h := h c) (v := v c) (q := q c)
          (sfCompsFrom_length blk c id h v q hlen (by omega)) (by omega)
          (hid8 c (by omega)) (hh8 c (by omega)) (hv8 c (by omega)) (hq8 c (by omega))).1
      · have hj' : j < c := by omega
        calc
          ((sfCompPatch (sfCompsFrom blk c id h v q) c (id c) (h c) (v c) (q c)
              ).drop (23 + j)).take 1
              = ((sfCompsFrom blk c id h v q).drop (23 + j)).take 1 :=
            sfCompPatch_before (blk := sfCompsFrom blk c id h v q) (i := c)
              (id := id c) (h := h c) (v := v c) (q := q c) (k := 23 + j) (n := 1)
              (sfCompsFrom_length blk c id h v q hlen (by omega)) (by omega) (by omega)
          _ = [(id j).toUInt8] := ih (by omega)
              (fun t ht => hid8 t (by omega)) (fun t ht => hh8 t (by omega))
              (fun t ht => hv8 t (by omega)) (fun t ht => hq8 t (by omega)) j hj'

theorem sfCompsFrom_qSlice (blk : List UInt8) (c : Nat) (id h v q : Nat → Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 3)
    (hid8 : ∀ j, j < c → id j < 256) (hh8 : ∀ j, j < c → h j < 256)
    (hv8 : ∀ j, j < c → v j < 256) (hq8 : ∀ j, j < c → q j < 256)
    (j : Nat) (hj : j < c) :
    ((sfCompsFrom blk c id h v q).drop (32 + j)).take 1 = [(q j).toUInt8] := by
  induction c generalizing j with
  | zero => omega
  | succ c ih =>
      rw [sfCompsFrom_succ]
      by_cases hjEq : j = c
      · subst j
        exact (sfCompPatch_slices (blk := sfCompsFrom blk c id h v q) (i := c)
          (id := id c) (h := h c) (v := v c) (q := q c)
          (sfCompsFrom_length blk c id h v q hlen (by omega)) (by omega)
          (hid8 c (by omega)) (hh8 c (by omega)) (hv8 c (by omega)) (hq8 c (by omega))).2.2.2
      · have hj' : j < c := by omega
        calc
          ((sfCompPatch (sfCompsFrom blk c id h v q) c (id c) (h c) (v c) (q c)
              ).drop (32 + j)).take 1
              = ((sfCompsFrom blk c id h v q).drop (32 + j)).take 1 :=
            sfCompPatch_qSlice_ne (blk := sfCompsFrom blk c id h v q) (i := c) (j := j)
              (id := id c) (h := h c) (v := v c) (q := q c)
              (sfCompsFrom_length blk c id h v q hlen (by omega)) (by omega) (by omega) (by omega)
          _ = [(q j).toUInt8] := ih (by omega)
              (fun t ht => hid8 t (by omega)) (fun t ht => hh8 t (by omega))
              (fun t ht => hv8 t (by omega)) (fun t ht => hq8 t (by omega)) j hj'

theorem sof2FinalBlock_before18 (blk : List UInt8) (mh mv ncomp chan k n : Nat)
    (hlen : blk.length = 3328) (hk : k + n ≤ 18) :
    ((sof2FinalBlock blk mh mv ncomp chan).drop k).take n = (blk.drop k).take n := by
  have h20 : (jbrPatch blk 20 (encodeLE 1 mh)).length = 3328 := by
    rw [sfPatch_length]
    · exact hlen
    · simp [encodeLE_length, hlen]
  have h21 : (jbrPatch (jbrPatch blk 20 (encodeLE 1 mh)) 21 (encodeLE 1 mv)).length = 3328 := by
    rw [sfPatch_length]
    · exact h20
    · simp [encodeLE_length, h20]
  by_cases hzero : chan = 0
  · simp only [sof2FinalBlock, if_pos hzero]
    rw [sfPatch_before _ 18 (encodeLE 1 ncomp) k n (by rw [h21]; omega) (by omega)]
    rw [sfPatch_before _ 21 (encodeLE 1 mv) k n (by rw [h20]; omega) (by omega)]
    rw [sfPatch_before _ 20 (encodeLE 1 mh) k n (by rw [hlen]; omega) (by omega)]
  · simp only [sof2FinalBlock, if_neg hzero]
    rw [sfPatch_before _ 21 (encodeLE 1 mv) k n (by rw [h20]; omega) (by omega)]
    rw [sfPatch_before _ 20 (encodeLE 1 mh) k n (by rw [hlen]; omega) (by omega)]

theorem sof2FinalBlock_after22 (blk : List UInt8) (mh mv ncomp chan k n : Nat)
    (hlen : blk.length = 3328) (hk : 22 ≤ k) :
    ((sof2FinalBlock blk mh mv ncomp chan).drop k).take n = (blk.drop k).take n := by
  have h20 : (jbrPatch blk 20 (encodeLE 1 mh)).length = 3328 := by
    rw [sfPatch_length]
    · exact hlen
    · simp [encodeLE_length, hlen]
  have h21 : (jbrPatch (jbrPatch blk 20 (encodeLE 1 mh)) 21 (encodeLE 1 mv)).length = 3328 := by
    rw [sfPatch_length]
    · exact h20
    · simp [encodeLE_length, h20]
  have hk19 : 19 ≤ k := by omega
  have hk21 : 21 ≤ k := by omega
  have hk22 : 22 ≤ k := hk
  by_cases hzero : chan = 0
  · simp only [sof2FinalBlock, if_pos hzero]
    rw [sfPatch_after _ 18 (encodeLE 1 ncomp) k n
      (by rw [h21]; simp [encodeLE_length]) (by simpa [encodeLE_length] using hk19)]
    rw [sfPatch_after _ 21 (encodeLE 1 mv) k n
      (by rw [h20]; simp [encodeLE_length]) (by simpa [encodeLE_length] using hk22)]
    rw [sfPatch_after _ 20 (encodeLE 1 mh) k n
      (by rw [hlen]; simp [encodeLE_length]) (by simpa [encodeLE_length] using hk21)]
  · simp only [sof2FinalBlock, if_neg hzero]
    rw [sfPatch_after _ 21 (encodeLE 1 mv) k n
      (by rw [h20]; simp [encodeLE_length]) (by simpa [encodeLE_length] using hk22)]
    rw [sfPatch_after _ 20 (encodeLE 1 mh) k n
      (by rw [hlen]; simp [encodeLE_length]) (by simpa [encodeLE_length] using hk21)]

theorem sof2FinalBlock_slice18 (blk : List UInt8) (mh mv ncomp chan : Nat)
    (hlen : blk.length = 3328) (hchan8 : chan < 256) (hncomp8 : ncomp < 256)
    (hchan : (blk.drop 18).take 1 = [chan.toUInt8]) :
    ((sof2FinalBlock blk mh mv ncomp chan).drop 18).take 1 =
      [((if chan = 0 then ncomp else chan : Nat)).toUInt8] := by
  have h20 : (jbrPatch blk 20 (encodeLE 1 mh)).length = 3328 := by
    rw [sfPatch_length]
    · exact hlen
    · simp [encodeLE_length, hlen]
  have h21 : (jbrPatch (jbrPatch blk 20 (encodeLE 1 mh)) 21 (encodeLE 1 mv)).length = 3328 := by
    rw [sfPatch_length]
    · exact h20
    · simp [encodeLE_length, h20]
  by_cases hzero : chan = 0
  · simp only [sof2FinalBlock, if_pos hzero]
    rw [sf2_patch_at_u8 (jbrPatch (jbrPatch blk 20 (encodeLE 1 mh)) 21 (encodeLE 1 mv))
      18 ncomp (by rw [h21]; omega) hncomp8]
  · simp only [sof2FinalBlock, if_neg hzero]
    rw [sfPatch_before _ 21 (encodeLE 1 mv) 18 1 (by rw [h20]; omega) (by omega)]
    rw [sfPatch_before _ 20 (encodeLE 1 mh) 18 1 (by rw [hlen]; omega) (by omega)]
    simpa [hzero] using hchan

theorem sof2Prologue_between16_19 (blk : List UInt8) (prec hgt wid ncomp k n : Nat)
    (hlen : blk.length = 3328) (hklo : 16 ≤ k) (hkhi : k + n ≤ 19) :
    ((sof2PrologueBlock blk prec hgt wid ncomp).drop k).take n = (blk.drop k).take n := by
  obtain ⟨h1, h2, h3, h4⟩ := sof2_prologue_lengths blk prec hgt wid ncomp hlen
  dsimp [sof2PrologueBlock]
  rw [sfPatch_before _ 22 (encodeLE 1 ncomp) k n (by rw [h3]; simp [encodeLE_length]) (by omega)]
  rw [sfPatch_after _ 8 (encodeLE 4 wid) k n (by rw [h2]; simp [encodeLE_length])
    (by simpa [encodeLE_length] using (show 12 ≤ k by omega))]
  rw [sfPatch_after _ 12 (encodeLE 4 hgt) k n (by rw [h1]; simp [encodeLE_length])
    (by simpa [encodeLE_length] using hklo)]
  rw [sfSet_before _ 19 k n prec (by rw [hlen]; omega) hkhi]

theorem sof2Prologue_after23 (blk : List UInt8) (prec hgt wid ncomp k n : Nat)
    (hlen : blk.length = 3328) (hk : 23 ≤ k) :
    ((sof2PrologueBlock blk prec hgt wid ncomp).drop k).take n = (blk.drop k).take n := by
  obtain ⟨h1, h2, h3, h4⟩ := sof2_prologue_lengths blk prec hgt wid ncomp hlen
  dsimp [sof2PrologueBlock]
  rw [sfPatch_after _ 22 (encodeLE 1 ncomp) k n (by rw [h3]; simp [encodeLE_length])
    (by simpa [encodeLE_length] using hk)]
  rw [sfPatch_after _ 8 (encodeLE 4 wid) k n (by rw [h2]; simp [encodeLE_length])
    (by simpa [encodeLE_length] using (show 12 ≤ k by omega))]
  rw [sfPatch_after _ 12 (encodeLE 4 hgt) k n (by rw [h1]; simp [encodeLE_length])
    (by simpa [encodeLE_length] using (show 16 ≤ k by omega))]
  rw [sfSet_after _ 19 k n prec (by rw [hlen]; omega) (by omega)]

theorem sof_preserves (blk : List UInt8) (st : JpegSt)
    (prec hgt wid ncomp chan : Nat) (id raw q : Nat → Nat) (mh mv : Nat)
    (h : InfoMatches blk st)
    (hprec8 : prec < 256) (hnc8 : ncomp < 256) (hnc3 : ncomp ≤ 3)
    (hid8 : ∀ j, j < ncomp → id j < 256) (hraw8 : ∀ j, j < ncomp → raw j < 256)
    (hq8 : ∀ j, j < ncomp → q j < 256) (hq3 : ∀ j, j < ncomp → q j ≤ 3)
    (hchan8 : chan < 256) (hchan : (blk.drop 18).take 1 = [chan.toUInt8])
    (hwid32 : wid < 4294967296) (hhgt32 : hgt < 4294967296)
    (hmh8 : mh < 256) (hmv8 : mv < 256) :
    InfoMatches
      (sof2FinalBlock
        (sfCompsFrom (sof2PrologueBlock blk prec hgt wid ncomp) ncomp id
          (fun j => raw j / 16) (fun j => raw j % 16) q) mh mv ncomp chan)
      ({ st with width := wid, height := hgt, precision := prec, channels := (if st.channels = 0 then ncomp else st.channels), sofIds := (List.range ncomp).map id, sofH := (List.range ncomp).map (fun j => raw j / 16), sofV := (List.range ncomp).map (fun j => raw j % 16), sofQ := (List.range ncomp).map q, maxH := mh, maxV := mv } : JpegSt) := by
  let pro := sof2PrologueBlock blk prec hgt wid ncomp
  let comps := sfCompsFrom pro ncomp id (fun j => raw j / 16) (fun j => raw j % 16) q
  let blkF := sof2FinalBlock comps mh mv ncomp chan
  let hf : Nat → Nat := fun j => raw j / 16
  let vf : Nat → Nat := fun j => raw j % 16
  let st' : JpegSt := { st with width := wid, height := hgt, precision := prec, channels := (if st.channels = 0 then ncomp else st.channels), sofIds := (List.range ncomp).map id, sofH := (List.range ncomp).map hf, sofV := (List.range ncomp).map vf, sofQ := (List.range ncomp).map q, maxH := mh, maxV := mv }
  have hchanEq : chan = st.channels := by
    have hb : [chan.toUInt8] = [st.channels.toUInt8] := hchan.symm.trans h.channelsSlice
    have hv := congrArg UInt8.toNat (congrArg (fun l : List UInt8 => l.getD 0 0) hb)
    simpa [Nat.toUInt8, hchan8, h.channels8, Nat.mod_eq_of_lt] using hv
  obtain ⟨hpro1, hpro2, hpro3, hpro4⟩ := sof2_prologue_lengths blk prec hgt wid ncomp h.hlen
  have hlenComps : comps.length = 3328 :=
    sfCompsFrom_length pro ncomp id (fun j => raw j / 16) (fun j => raw j % 16) q hpro4 (by omega)
  have hb20 : (jbrPatch comps 20 (encodeLE 1 mh)).length = 3328 := by
    rw [sfPatch_length]
    · exact hlenComps
    · simp [encodeLE_length, hlenComps]
  have hb21 : (jbrPatch (jbrPatch comps 20 (encodeLE 1 mh)) 21 (encodeLE 1 mv)).length = 3328 := by
    rw [sfPatch_length]
    · exact hb20
    · simp [encodeLE_length, hb20]
  have hlenF : blkF.length = 3328 := by
    dsimp [blkF, sof2FinalBlock]
    by_cases hz : chan = 0
    · simp only [if_pos hz]
      rw [sfPatch_length]
      · exact hb21
      · simp [encodeLE_length, hb21]
    · simp only [if_neg hz]
      exact hb21
  have hfin_before : ∀ k n, k + n ≤ 18 →
      ((blkF.drop k).take n) = ((comps.drop k).take n) := by
    intro k n hk
    dsimp [blkF, sof2FinalBlock]
    by_cases hz : chan = 0
    · simp only [if_pos hz]
      rw [sfPatch_before _ 18 (encodeLE 1 ncomp) k n (by rw [hb21]; omega) hk]
      rw [sfPatch_before _ 21 (encodeLE 1 mv) k n (by rw [hb20]; omega) (by omega)]
      rw [sfPatch_before _ 20 (encodeLE 1 mh) k n (by rw [hlenComps]; omega) (by omega)]
    · simp only [if_neg hz]
      rw [sfPatch_before _ 21 (encodeLE 1 mv) k n (by rw [hb20]; omega) (by omega)]
      rw [sfPatch_before _ 20 (encodeLE 1 mh) k n (by rw [hlenComps]; omega) (by omega)]
  have hfin_after : ∀ k n, 22 ≤ k →
      ((blkF.drop k).take n) = ((comps.drop k).take n) := by
    intro k n hk
    dsimp [blkF, sof2FinalBlock]
    have hk19 : 19 ≤ k := by omega
    have hk21 : 21 ≤ k := by omega
    have hk22 : 22 ≤ k := hk
    by_cases hz : chan = 0
    · simp only [if_pos hz]
      rw [sfPatch_after _ 18 (encodeLE 1 ncomp) k n (by rw [hb21]; simp [encodeLE_length])
        (by simpa [encodeLE_length] using hk19)]
      rw [sfPatch_after _ 21 (encodeLE 1 mv) k n (by rw [hb20]; simp [encodeLE_length])
        (by simpa [encodeLE_length] using hk22)]
      rw [sfPatch_after _ 20 (encodeLE 1 mh) k n (by rw [hlenComps]; simp [encodeLE_length])
        (by simpa [encodeLE_length] using hk21)]
    · simp only [if_neg hz]
      rw [sfPatch_after _ 21 (encodeLE 1 mv) k n (by rw [hb20]; simp [encodeLE_length])
        (by simpa [encodeLE_length] using hk22)]
      rw [sfPatch_after _ 20 (encodeLE 1 mh) k n (by rw [hlenComps]; simp [encodeLE_length])
        (by simpa [encodeLE_length] using hk21)]
  have hcomps_before : ∀ k n, k + n ≤ 23 →
      ((comps.drop k).take n) = ((pro.drop k).take n) := by
    intro k n hk
    dsimp [comps]
    exact sfCompsFrom_before pro ncomp id (fun j => raw j / 16) (fun j => raw j % 16) q
      hpro4 (by omega) k n hk
  have hcomps_after : ∀ k n, 35 ≤ k →
      ((comps.drop k).take n) = ((pro.drop k).take n) := by
    intro k n hk
    dsimp [comps]
    exact sfCompsFrom_after35 pro ncomp id (fun j => raw j / 16) (fun j => raw j % 16) q
      hpro4 (by omega) k n hk
  have hpro_between : ∀ k n, 16 ≤ k → k + n ≤ 19 →
      ((pro.drop k).take n) = ((blk.drop k).take n) := by
    intro k n hklo hkhi
    exact sof2Prologue_between16_19 blk prec hgt wid ncomp k n h.hlen hklo hkhi
  have hpro_after : ∀ k n, 23 ≤ k →
      ((pro.drop k).take n) = ((blk.drop k).take n) := by
    intro k n hk
    exact sof2Prologue_after23 blk prec hgt wid ncomp k n h.hlen hk
  have hwidSlice : ((blkF.drop 8).take 4) = encodeLE 4 wid := by
    rw [hfin_before 8 4 (by omega), hcomps_before 8 4 (by omega)]
    exact sof2_prologue_slice8 blk prec hgt wid ncomp h.hlen hwid32
  have hhgtSlice : ((blkF.drop 12).take 4) = encodeLE 4 hgt := by
    rw [hfin_before 12 4 (by omega), hcomps_before 12 4 (by omega)]
    exact sof2_prologue_slice12 blk prec hgt wid ncomp h.hlen hwid32 hhgt32
  have hst'width : st'.width = wid := rfl
  have hst'height : st'.height = hgt := rfl
  have hst'chan : st'.channels = (if chan = 0 then ncomp else chan) := by
    dsimp [st']
    rw [hchanEq]
  have hst'len : st'.sofIds.length = ncomp := by simp [st']
  have hst'id (j : Nat) (hj : j < st'.sofIds.length) : st'.sofIds.getD j 0 = id j := by
    have hjn : j < ncomp := by simpa [hst'len] using hj
    simp [st', List.getD_eq_getElem?, hjn]
  have hst'q (j : Nat) (hj : j < st'.sofIds.length) : st'.sofQ.getD j 0 = q j := by
    have hjn : j < ncomp := by simpa [hst'len] using hj
    simp [st', List.getD_eq_getElem?, hjn]
  have hUpper : ∀ k n, 295 ≤ k →
      ((blkF.drop k).take n) = ((blk.drop k).take n) := by
    intro k n hk
    rw [hfin_after k n (by omega), hcomps_after k n (by omega), hpro_after k n (by omega)]
  refine ⟨hlenF, by simpa [st'] using hwid32, by simpa [st'] using hhgt32,
    by simpa [st'] using h.restart16, by
      dsimp [st']; by_cases hz : st.channels = 0 <;> simp [hz, hnc8, h.channels8],
    by simpa [st'] using hnc8, by rw [hst'len]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; by_cases hj : j < ncomp
    · have := hid8 j hj
      simpa [st', List.getD_eq_getElem?, hj] using this
    · simp [st', List.getD_eq_getElem?, hj]
  · intro j; by_cases hj : j < ncomp
    · have := hq8 j hj
      simpa [st', List.getD_eq_getElem?, hj] using this
    · simp [st', List.getD_eq_getElem?, hj]
  · intro hw; simpa [hst'width] using hwidSlice
  · intro hh; simpa [hst'height] using hhgtSlice
  · rw [hfin_before 16 2 (by omega), hcomps_before 16 2 (by omega),
      hpro_between 16 2 (by omega) (by omega)]
    simpa [st'] using h.restartSlice
  · have hchanComps : ((comps.drop 18).take 1) = [chan.toUInt8] := by
      rw [hcomps_before 18 1 (by omega), hpro_between 18 1 (by omega) (by omega)]
      exact hchan
    dsimp [blkF]
    rw [sof2FinalBlock_slice18 comps mh mv ncomp chan hlenComps hchan8 hnc8 hchanComps]
    rw [hchanEq]
  · intro hn
    rw [hfin_after 22 1 (by omega), hcomps_before 22 1 (by omega)]
    simpa [pro, hst'len] using sof2_prologue_slice22 blk prec hgt wid ncomp h.hlen hnc8
  · intro j hj
    rw [hfin_after (23 + j) 1 (by omega)]
    dsimp [comps]
    rw [sfCompsFrom_idSlice pro ncomp id (fun j => raw j / 16) (fun j => raw j % 16) q
      hpro4 (by omega) (fun t ht => hid8 t ht) (fun t ht => by have := hraw8 t ht; omega)
      (fun t ht => by have := hraw8 t ht; omega) (fun t ht => hq8 t ht) j
      (by simpa [hst'len] using hj)]
    have hEq : id j = st'.sofIds.getD j 0 := (hst'id j hj).symm
    exact congrArg (fun x : Nat => [x.toUInt8]) hEq
  · intro j hj
    rw [hfin_after (32 + j) 1 (by omega)]
    dsimp [comps]
    rw [sfCompsFrom_qSlice pro ncomp id (fun j => raw j / 16) (fun j => raw j % 16) q
      hpro4 (by omega) (fun t ht => hid8 t ht) (fun t ht => by have := hraw8 t ht; omega)
      (fun t ht => by have := hraw8 t ht; omega) (fun t ht => hq8 t ht) j
      (by simpa [hst'len] using hj)]
    have hEq : q j = st'.sofQ.getD j 0 := (hst'q j hj).symm
    exact congrArg (fun x : Nat => [x.toUInt8]) hEq
  · intro t ht hqt
    rw [hfin_after (35 + t) 1 (by omega), hcomps_after (35 + t) 1 (by omega),
      hpro_after (35 + t) 1 (by omega)]
    simpa [st'] using h.haveQuantSlice t ht (by simpa [st'] using hqt)
  · intro t ht hht
    rw [hfin_after (295 + t) 1 (by omega), hcomps_after (295 + t) 1 (by omega),
      hpro_after (295 + t) 1 (by omega)]
    simpa [st'] using h.haveHuffSlice t ht (by simpa [st'] using hht)
  · rw [hfin_after 3322 1 (by omega), hcomps_after 3322 1 (by omega),
      hpro_after 3322 1 (by omega)]
    simpa [st'] using h.haveRestartSlice
  · intro t ht
    rw [byteAt_of_slice1 (b := blk) (k := 35 + t) (by
      rw [hfin_after (35 + t) 1 (by omega), hcomps_after (35 + t) 1 (by omega),
        hpro_after (35 + t) 1 (by omega)])]
    simpa [st'] using h.haveIff t ht
  · intro t ht j hj
    rw [byteAt_of_slice1 (b := blk) (k := 39 + t * 64 + j) (by
      rw [hfin_after (39 + t * 64 + j) 1 (by omega),
        hcomps_after (39 + t * 64 + j) 1 (by omega),
        hpro_after (39 + t * 64 + j) 1 (by omega)])]
    simpa [st'] using h.quantMatch t ht j hj
  · simpa [st'] using h.haveQuantLen
  · simpa [st'] using h.quantLen
  · intro j hj
    have hjn : j < ncomp := by simpa [st'] using hj
    have := hq3 j hjn
    simpa [st', List.getD_eq_getElem?, hjn] using this
  · refine ⟨by simpa [st'] using hmh8, by simpa [st'] using hmv8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hw
      have hwidne : wid ≠ 0 := by simpa [st'] using hw
      have hs := sof2FinalBlock_slice20 comps mh mv ncomp chan hlenComps hmh8
      exact hs
    · intro hw
      have hwidne : wid ≠ 0 := by simpa [st'] using hw
      exact sof2FinalBlock_slice21 comps mh mv ncomp chan hlenComps hmv8
    · simp [st', List.length_map]
    · simp [st', List.length_map]
    · intro j hj
      have hjn : j < ncomp := by simpa [st'] using hj
      have hr := hraw8 j hjn
      simp [st', List.getD_eq_getElem?, hjn]
      omega
    · intro j hj
      have hjn : j < ncomp := by simpa [st'] using hj
      have hr := hraw8 j hjn
      simp [st', List.getD_eq_getElem?, hjn]
      omega
    · intro j hj
      have hjn : j < ncomp := by simpa [st'] using hj
      have hr := hraw8 j hjn
      rw [hfin_after (26 + j) 1 (by omega)]
      dsimp [comps]
      rw [sfCompsFrom_hSlice pro ncomp id (fun j => raw j / 16) (fun j => raw j % 16) q
        hpro4 (by omega) (fun t ht => hid8 t ht)
        (fun t ht => by have := hraw8 t ht; omega)
        (fun t ht => by have := hraw8 t ht; omega) (fun t ht => hq8 t ht) j hjn]
      have hget : st'.sofH.getD j 1 = raw j / 16 := by
        rw [List.getD_eq_getElem?_getD]
        simp [st', List.getElem?_map, hjn]
        rfl
      rw [hget]
      simp [encodeLE, Nat.mod_eq_of_lt (by omega : raw j / 16 < 256)]
    · intro j hj
      have hjn : j < ncomp := by simpa [st'] using hj
      have hr := hraw8 j hjn
      rw [hfin_after (29 + j) 1 (by omega)]
      dsimp [comps]
      rw [sfCompsFrom_vSlice pro ncomp id (fun j => raw j / 16) (fun j => raw j % 16) q
        hpro4 (by omega) (fun t ht => hid8 t ht)
        (fun t ht => by have := hraw8 t ht; omega)
        (fun t ht => by have := hraw8 t ht; omega) (fun t ht => hq8 t ht) j hjn]
      have hget : st'.sofV.getD j 1 = raw j % 16 := by
        rw [List.getD_eq_getElem?_getD]
        simp [st', List.getElem?_map, hjn]
        rfl
      rw [hget]
      simp [encodeLE, Nat.mod_eq_of_lt (by omega : raw j % 16 < 256)]
    · rw [hUpper 3312 1 (by omega)]
      simpa [st'] using h.layout.nscanSlice
    · simpa [st'] using h.layout.nscanEq
    · simpa [st'] using h.layout.scanDcLen
    · simpa [st'] using h.layout.scanAcLen
    · intro c hc
      simpa [st'] using h.layout.scanCompBound c (by simpa [st'] using hc)
    · intro c hc
      simpa [st'] using h.layout.scanDcBound c (by simpa [st'] using hc)
    · intro c hc
      simpa [st'] using h.layout.scanAcBound c (by simpa [st'] using hc)
    · intro c hc
      have hc' : c < st.nscan := by simpa [st'] using hc
      rw [hUpper (3313 + c) 1 (by omega)]
      simpa [st'] using h.layout.scanCompSlice c hc'
    · intro c hc
      have hc' : c < st.nscan := by simpa [st'] using hc
      rw [hUpper (3316 + c) 1 (by omega)]
      simpa [st'] using h.layout.scanDcSlice c hc'
    · intro c hc
      have hc' : c < st.nscan := by simpa [st'] using hc
      rw [hUpper (3319 + c) 1 (by omega)]
      simpa [st'] using h.layout.scanAcSlice c hc'
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t ht i hi
        rw [hUpper (2480 + t * 34 + 2 * i) 2 (by omega)]
        simpa [st', huffTables] using h.huff.huff.minSlice t ht i hi
      · intro t ht i hi
        rw [hUpper (2752 + t * 36 + 2 * i) 2 (by omega)]
        simpa [st', huffTables] using h.huff.huff.maxSlice t ht i hi
      · intro t ht i hi
        rw [hUpper (3040 + t * 34 + 2 * i) 2 (by omega)]
        simpa [st', huffTables] using h.huff.huff.ptrSlice t ht i hi
      · intro t ht j hj
        rw [byteAt_of_slice1 (b := blk) (k := 431 + t * 256 + j)
          (hUpper (431 + t * 256 + j) 1 (by omega))]
        simpa [st'] using h.huff.huff.valsByte t ht j hj
      · intro t ht j hj
        simpa [st'] using h.huff.huff.valsByteLt t ht j hj
    · intro t ht
      rw [byteAt_of_slice1 (b := blk) (k := 295 + t) (hUpper (295 + t) 1 (by omega))]
      simpa [st'] using h.huff.haveHuffByte t ht
    · intro t ht hh; simpa [st'] using h.huff.huffBitsLen t ht hh
    · intro t ht hh; simpa [st'] using h.huff.huffSumEq t ht hh
    · intro t ht; simpa [st'] using h.huff.huffValsLenPos t ht
    · intro t ht; simpa [st'] using h.huff.huffValsLen256 t ht
    · intro t ht hh; simpa [st'] using h.huff.huffValid t ht hh
  · simpa [st'] using h.haveHuffLen8
  · simpa [st'] using h.huffBitsLen8
  · simpa [st'] using h.huffValsLen8
  · simpa [st'] using h.scanOffset64
  · have hpro0 : ((pro.drop 0).take 8) = ((blk.drop 0).take 8) := by
      dsimp [pro, sof2PrologueBlock]
      obtain ⟨h1, h2, h3, h4⟩ := sof2_prologue_lengths blk prec hgt wid ncomp h.hlen
      rw [patch_slice_outside
        (buf := jbrPatch (jbrPatch (sfSet blk 19 prec) 12 (encodeLE 4 hgt)) 8 (encodeLE 4 wid))
        (bs := encodeLE 1 ncomp) (off := 22) (k := 0) (n := 8)
        (by rw [h3]; omega) (by rw [h3]; simp [encodeLE_length]) (Or.inl (by omega))]
      rw [patch_slice_outside
        (buf := jbrPatch (sfSet blk 19 prec) 12 (encodeLE 4 hgt))
        (bs := encodeLE 4 wid) (off := 8) (k := 0) (n := 8)
        (by rw [h2]; omega) (by rw [h2]; simp [encodeLE_length]) (Or.inl (by omega))]
      rw [patch_slice_outside (buf := sfSet blk 19 prec) (bs := encodeLE 4 hgt) (off := 12)
        (k := 0) (n := 8)
        (by rw [h1]; omega) (by rw [h1]; simp [encodeLE_length]) (Or.inl (by omega))]
      exact sfSet_before blk 19 0 8 prec (by rw [h.hlen]; omega) (by omega)
    rw [hfin_before 0 8 (by omega), hcomps_before 0 8 (by omega), hpro0]
    simpa [st'] using h.scanOffsetSlice

end NANO.C.Proofs.StateInv
