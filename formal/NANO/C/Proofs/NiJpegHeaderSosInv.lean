/-
  `InfoMatches` preservation for the SOS header stage.

  `sosFinalBlock` writes only the scan tables at 3312..3321, the channel count
  at 18, and the scan offset at 0. `InfoMatches` observes offset 18 (channels,
  rewritten with the same `nscan = st.channels` value) and 3322 (have_restart,
  untouched because `nscan ≤ 3`). Everything else is slice-disjoint.
-/
import NANO.C.Proofs.NiJpegHeaderStateInv
import NANO.C.Proofs.NiJpegHeaderSosLoop

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C NANO.C.Proofs.StateInv

/-! ### Byte-level patch helpers -/

private theorem sos_byteAt_patch_before (buf bs : List UInt8) (off j : Nat)
    (hoff : off ≤ buf.length) (hj : j < off) :
    byteAt (jbrPatch buf off bs) j = byteAt buf j := by
  unfold byteAt
  rw [jbrPatch_getD buf bs off j hoff]
  simp [hj]

private theorem sos_byteAt_patch_after (buf bs : List UInt8) (off j : Nat)
    (hoe : off + bs.length ≤ buf.length) (hj : off + bs.length ≤ j) :
    byteAt (jbrPatch buf off bs) j = byteAt buf j := by
  unfold byteAt
  rw [jbrPatch_getD buf bs off j (by omega)]
  have hnot1 : ¬ j < off + bs.length := by omega
  have hnot2 : ¬ j < off := by omega
  simp [hnot1, hnot2]

private theorem sos_byteAt_patch_at_u8 (buf : List UInt8) (off v j : Nat)
    (hoff : off ≤ buf.length) (hv : v < 256) (hj : j = off) :
    byteAt (jbrPatch buf off (encodeLE 1 v)) j = v := by
  subst j
  unfold byteAt
  rw [jbrPatch_getD buf (encodeLE 1 v) off off hoff]
  simp [encodeLE, Nat.mod_eq_of_lt hv]

private theorem sos_slice1_of_byteAt (blk : List UInt8) (i v : Nat)
    (hi : i < blk.length) (hv : v < 256) (hb : byteAt blk i = v) :
    (blk.drop i).take 1 = [v.toUInt8] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]
    omega
  · intro j hj hj'
    have hj0 : j = 0 := by
      have hlenR : [v.toUInt8].length = 1 := by simp
      omega
    subst j
    have hget : ((blk.drop i).take 1).getD 0 0 = blk.getD i 0 :=
      getD_drop_take blk i 1 0 (by omega)
    have hlen1 : ((blk.drop i).take 1).length = 1 := by
      simp [List.length_take, List.length_drop]
      omega
    have hElem : ((blk.drop i).take 1)[0] = ((blk.drop i).take 1).getD 0 0 := by
      simp [List.getD_eq_getElem?_getD, hlen1]
    rw [hElem, hget]
    apply UInt8.ext
    unfold byteAt at hb
    simpa [Nat.toUInt8, Nat.mod_eq_of_lt hv] using hb

/-! ### Slice preservation -/

/-- Above the scan tables (offset 3322), the scan patches leave the block
    unchanged. `nscan ≤ 3` bounds the last write at `3319 + 2 = 3321`. -/
theorem sos_patchesFrom_slice_high (blk : List UInt8) (c : Nat)
    (sofIdx sel : Nat → Nat) (hlen : blk.length = 3328) (hc : c ≤ 3)
    (k n : Nat) (hk : 3322 ≤ k) :
    ((sosPatchesFrom blk c sofIdx sel).drop k).take n = (blk.drop k).take n := by
  induction c with
  | zero => simp [sosPatchesFrom]
  | succ c ih =>
      rw [sos_patchesFrom_succ]
      have hc2 : c ≤ 2 := by omega
      let b := sosPatchesFrom blk c sofIdx sel
      have hb : b.length = 3328 := sos_patchesFrom_length blk c sofIdx sel hlen (by omega)
      have h1 : (jbrPatch b (3313 + c) (encodeLE 1 (sofIdx c))).length = 3328 := by
        rw [sos_patch_length_one]
        · exact hb
        · rw [hb]; omega
      have h2 : (jbrPatch (jbrPatch b (3313 + c) (encodeLE 1 (sofIdx c)))
          (3316 + c) (encodeLE 1 (sel c / 16))).length = 3328 := by
        rw [sos_patch_length_one]
        · exact h1
        · rw [h1]; omega
      dsimp [sosScanPatch]
      rw [patch_slice_outside
        (buf := jbrPatch (jbrPatch b (3313 + c) (encodeLE 1 (sofIdx c)))
          (3316 + c) (encodeLE 1 (sel c / 16)))
        (bs := encodeLE 1 (sel c % 16)) (off := 3319 + c) (k := k) (n := n)
        (by rw [h2]; omega) (by rw [h2]; simp [encodeLE_length]; omega)
        (Or.inr (by simp [encodeLE_length]; omega))]
      rw [patch_slice_outside
        (buf := jbrPatch b (3313 + c) (encodeLE 1 (sofIdx c)))
        (bs := encodeLE 1 (sel c / 16)) (off := 3316 + c) (k := k) (n := n)
        (by rw [h1]; omega) (by rw [h1]; simp [encodeLE_length]; omega)
        (Or.inr (by simp [encodeLE_length]; omega))]
      rw [patch_slice_outside (buf := b) (bs := encodeLE 1 (sofIdx c))
        (off := 3313 + c) (k := k) (n := n)
        (by rw [hb]; omega) (by rw [hb]; simp [encodeLE_length]; omega)
        (Or.inr (by simp [encodeLE_length]; omega))]
      exact ih (by omega)

theorem sosFinalBlock_length (blk : List UInt8) (scanOff nscan : Nat)
    (sofIdx sel : Nat → Nat) (hlen : blk.length = 3328) (hnscan : nscan ≤ 3) :
    (sosFinalBlock blk scanOff nscan sofIdx sel).length = 3328 := by
  dsimp [sosFinalBlock]
  have hb : (sosPatchesFrom blk nscan sofIdx sel).length = 3328 :=
    sos_patchesFrom_length blk nscan sofIdx sel hlen (by omega)
  have h1 : (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)).length = 3328 := by
    rw [sfPatch_length (buf := sosPatchesFrom blk nscan sofIdx sel) (off := 3312)
      (bs := encodeLE 1 nscan) (by rw [hb]; simp [encodeLE_length])]
    exact hb
  have h2 : (jbrPatch (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)) 18 (encodeLE 1 nscan)).length = 3328 := by
    rw [sfPatch_length (buf := jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)) (off := 18) (bs := encodeLE 1 nscan)
      (by rw [h1]; simp [encodeLE_length])]
    exact h1
  rw [sfPatch_length (buf := jbrPatch (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)) 18 (encodeLE 1 nscan)) (off := 0) (bs := encodeLE 8 scanOff)
    (by rw [h2]; simp [encodeLE_length])]
  exact h2

/-- Slice preservation for `sosFinalBlock`. Excludes the two write ranges:
    `[0,8)`, `[18,19)`, and `[3312,3322)`. -/
theorem sosFinalBlock_slice (blk : List UInt8) (scanOff nscan : Nat)
    (sofIdx sel : Nat → Nat) (hlen : blk.length = 3328) (hnscan3 : nscan ≤ 3)
    (k n : Nat) (h8 : 8 ≤ k)
    (hkn : k + n ≤ 3312 ∨ 3322 ≤ k) (h18 : k + n ≤ 18 ∨ 19 ≤ k) :
    ((sosFinalBlock blk scanOff nscan sofIdx sel).drop k).take n =
      (blk.drop k).take n := by
  dsimp [sosFinalBlock]
  have hb : (sosPatchesFrom blk nscan sofIdx sel).length = 3328 :=
    sos_patchesFrom_length blk nscan sofIdx sel hlen (by omega)
  have h1 : (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)).length = 3328 := by
    rw [sfPatch_length (buf := sosPatchesFrom blk nscan sofIdx sel) (off := 3312)
      (bs := encodeLE 1 nscan) (by rw [hb]; simp [encodeLE_length])]
    exact hb
  have h2 : (jbrPatch (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)) 18 (encodeLE 1 nscan)).length = 3328 := by
    rw [sfPatch_length (buf := jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)) (off := 18) (bs := encodeLE 1 nscan)
      (by rw [h1]; simp [encodeLE_length])]
    exact h1
  have hbSlice : ((sosPatchesFrom blk nscan sofIdx sel).drop k).take n =
      (blk.drop k).take n := by
    rcases hkn with hkn | hk
    · exact sos_patchesFrom_slice blk nscan sofIdx sel hlen (by omega) k n (by omega)
    · exact sos_patchesFrom_slice_high blk nscan sofIdx sel hlen (by omega) k n hk
  -- outer patch at 0
  rw [patch_slice_outside (buf := jbrPatch (jbrPatch (sosPatchesFrom blk nscan sofIdx sel)
        3312 (encodeLE 1 nscan)) 18 (encodeLE 1 nscan))
      (bs := encodeLE 8 scanOff) (off := 0) (k := k) (n := n)
      (by rw [h2]; omega) (by rw [h2]; simp [encodeLE_length])
      (Or.inr (by simpa [encodeLE_length] using h8))]
  -- patch at 18
  rw [patch_slice_outside (buf := jbrPatch (sosPatchesFrom blk nscan sofIdx sel)
        3312 (encodeLE 1 nscan)) (bs := encodeLE 1 nscan) (off := 18) (k := k) (n := n)
      (by rw [h1]; omega) (by rw [h1]; simp [encodeLE_length])
      (by simp [encodeLE_length] at h18 ⊢; exact h18)]
  -- patch at 3312
  rw [patch_slice_outside (buf := sosPatchesFrom blk nscan sofIdx sel)
      (bs := encodeLE 1 nscan) (off := 3312) (k := k) (n := n)
      (by rw [hb]; omega) (by rw [hb]; simp [encodeLE_length])
      (by rcases hkn with hkn | hk
          · exact Or.inl (by simpa [encodeLE_length] using hkn)
          · exact Or.inr (by simp [encodeLE_length]; omega))]
  exact hbSlice

theorem sosFinalBlock_byteAt_18 (blk : List UInt8) (scanOff nscan : Nat)
    (sofIdx sel : Nat → Nat) (hlen : blk.length = 3328) (hnscan3 : nscan ≤ 3)
    (hnscan8 : nscan < 256) :
    byteAt (sosFinalBlock blk scanOff nscan sofIdx sel) 18 = nscan := by
  dsimp [sosFinalBlock]
  have hb : (sosPatchesFrom blk nscan sofIdx sel).length = 3328 :=
    sos_patchesFrom_length blk nscan sofIdx sel hlen (by omega)
  have h1 : (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)).length = 3328 := by
    rw [sfPatch_length (buf := sosPatchesFrom blk nscan sofIdx sel) (off := 3312)
      (bs := encodeLE 1 nscan) (by rw [hb]; simp [encodeLE_length])]
    exact hb
  have h2 : (jbrPatch (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)) 18 (encodeLE 1 nscan)).length = 3328 := by
    rw [sfPatch_length (buf := jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)) (off := 18) (bs := encodeLE 1 nscan)
      (by rw [h1]; simp [encodeLE_length])]
    exact h1
  rw [sos_byteAt_patch_after
    (buf := jbrPatch (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)) 18 (encodeLE 1 nscan))
    (bs := encodeLE 8 scanOff) (off := 0) (j := 18)
    (by rw [h2]; simp [encodeLE_length]) (by simp [encodeLE_length])]
  rw [sos_byteAt_patch_at_u8
    (buf := jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312 (encodeLE 1 nscan))
    (off := 18) (v := nscan) (j := 18) (by rw [h1]; omega) hnscan8 rfl]

/-- A successful SOS stage preserves `InfoMatches`. The only observed slice it
    rewrites is the channel count at 18, and `st'.channels = nscan`; `nscan ≤ 3`
    keeps the have-restart byte at 3322 untouched. -/
theorem sos_preserves_info (blk : List UInt8) (scanOff nscan : Nat)
    (sofIdx sel : Nat → Nat) (st st' : JpegSt)
    (h : InfoMatches blk st) (hnscan3 : nscan ≤ 3) (hnscan8 : nscan < 256)
    (hwidth : st'.width = st.width) (hheight : st'.height = st.height)
    (hrestart : st'.restart = st.restart) (hhaveRestart : st'.haveRestart = st.haveRestart)
    (hchannels : st'.channels = nscan)
    (hids : st'.sofIds = st.sofIds) (hqs : st'.sofQ = st.sofQ)
    (hquant : st'.haveQuant = st.haveQuant) (hquantVals : st'.quant = st.quant)
    (hhuff : st'.haveHuff = st.haveHuff) :
    InfoMatches (sosFinalBlock blk scanOff nscan sofIdx sel) st' := by
  have hlenF := sosFinalBlock_length blk scanOff nscan sofIdx sel h.hlen hnscan3
  have hb18 := sosFinalBlock_byteAt_18 blk scanOff nscan sofIdx sel h.hlen hnscan3 hnscan8
  refine ⟨hlenF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hwidth] using h.width32
  · simpa [hheight] using h.height32
  · simpa [hrestart] using h.restart16
  · simpa [hchannels] using hnscan8
  · simpa [hids] using h.ncomp8
  · rw [hids]; exact h.comp3
  · intro j
    simpa [hids] using h.sofId8 j
  · intro j
    simpa [hqs] using h.sofQ8 j
  · intro hw
    rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 8 4
      (by omega) (Or.inl (by omega)) (Or.inl (by omega))]
    simpa [hwidth] using h.widthSlice (by simpa [hwidth] using hw)
  · intro hh
    rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 12 4
      (by omega) (Or.inl (by omega)) (Or.inl (by omega))]
    simpa [hheight] using h.heightSlice (by simpa [hheight] using hh)
  · rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 16 2
      (by omega) (Or.inl (by omega)) (Or.inl (by omega))]
    simpa [hrestart] using h.restartSlice
  · have hs := sos_slice1_of_byteAt (sosFinalBlock blk scanOff nscan sofIdx sel) 18 nscan
      (by rw [hlenF]; omega) hnscan8 hb18
    simpa [hchannels] using hs
  · intro hn
    rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 22 1
      (by omega) (Or.inl (by omega)) (Or.inr (by omega))]
    simpa [hids] using h.ncompSlice (by simpa [hids] using hn)
  · intro j hj
    have hj' : j < st.sofIds.length := by simpa [hids] using hj
    have hj256 : j < 256 := by have := h.ncomp8; omega
    rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 (23 + j) 1
      (by omega) (Or.inl (by omega)) (Or.inr (by omega))]
    simpa [hids] using h.sofIdSlice j hj'
  · intro j hj
    have hj' : j < st.sofIds.length := by simpa [hids] using hj
    have hj256 : j < 256 := by have := h.ncomp8; omega
    rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 (32 + j) 1
      (by omega) (Or.inl (by omega)) (Or.inr (by omega))]
    simpa [hqs] using h.sofQSlice j (by simpa [← hqs] using hj')
  · intro t ht hqt
    rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 (35 + t) 1
      (by omega) (Or.inl (by omega)) (Or.inr (by omega))]
    simpa [hquant] using h.haveQuantSlice t ht (by simpa [← hquant] using hqt)
  · intro t ht hht
    rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 (295 + t) 1
      (by omega) (Or.inl (by omega)) (Or.inr (by omega))]
    simpa [hhuff] using h.haveHuffSlice t ht (by simpa [← hhuff] using hht)
  · rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 3322 1
      (by omega) (Or.inr (by omega)) (Or.inr (by omega))]
    simpa [hhaveRestart] using h.haveRestartSlice
  · intro t ht
    rw [byteAt_of_slice1 (b := blk) (k := 35 + t)
      (sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 (35 + t) 1
        (by omega) (Or.inl (by omega)) (Or.inr (by omega)))]
    simpa [hquant] using h.haveIff t ht
  · intro t ht j hj
    rw [byteAt_of_slice1 (b := blk) (k := 39 + t * 64 + j)
      (sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 (39 + t * 64 + j) 1
        (by omega) (Or.inl (by omega)) (Or.inr (by omega)))]
    simpa [hquantVals] using h.quantMatch t ht j hj
  · rw [hquant]; exact h.haveQuantLen
  · rw [hquantVals]; exact h.quantLen
  · intro j hj
    rw [hqs]
    exact h.sofQ3 j (by simpa [hids] using hj)

end NANO.C.Proofs
