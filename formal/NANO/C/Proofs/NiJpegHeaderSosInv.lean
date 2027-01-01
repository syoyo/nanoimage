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

private theorem jbrPatch_byteAt_other (buf bs : List UInt8) (off j : Nat)
    (hoff : off + bs.length ≤ buf.length)
    (hcase : j < off ∨ off + bs.length ≤ j) :
    byteAt (jbrPatch buf off bs) j = byteAt buf j := by
  rcases hcase with h | h
  · exact sos_byteAt_patch_before buf bs off j (by omega) h
  · exact sos_byteAt_patch_after buf bs off j hoff h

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

private theorem sosScanPatch_byteAt_other (blk : List UInt8) (c v1 v2 v3 j : Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 6)
    (h1 : j < 3313 + c ∨ 3314 + c ≤ j)
    (h2 : j < 3316 + c ∨ 3317 + c ≤ j)
    (h3 : j < 3319 + c ∨ 3320 + c ≤ j) :
    byteAt (sosScanPatch blk c v1 v2 v3) j = byteAt blk j := by
  let b1 := jbrPatch blk (3313 + c) (encodeLE 1 v1)
  let b2 := jbrPatch b1 (3316 + c) (encodeLE 1 v2)
  have hb1 : b1.length = 3328 := by
    dsimp [b1]
    rw [sos_patch_length_one]
    · exact hlen
    · rw [hlen]; omega
  have hb2 : b2.length = 3328 := by
    dsimp [b2]
    rw [sos_patch_length_one]
    · exact hb1
    · rw [hb1]; omega
  dsimp [sosScanPatch]
  change byteAt (jbrPatch b2 (3319 + c) (encodeLE 1 v3)) j = byteAt blk j
  rw [jbrPatch_byteAt_other b2 (encodeLE 1 v3) (3319 + c) j
    (by rw [hb2, encodeLE_length]; omega)
    (by rcases h3 with h | h
        · left; exact h
        · right; simp [encodeLE_length]; omega)]
  change byteAt (jbrPatch b1 (3316 + c) (encodeLE 1 v2)) j = byteAt blk j
  rw [jbrPatch_byteAt_other b1 (encodeLE 1 v2) (3316 + c) j
    (by rw [hb1, encodeLE_length]; omega)
    (by rcases h2 with h | h
        · left; exact h
        · right; simp [encodeLE_length]; omega)]
  change byteAt (jbrPatch blk (3313 + c) (encodeLE 1 v1)) j = byteAt blk j
  rw [jbrPatch_byteAt_other blk (encodeLE 1 v1) (3313 + c) j
    (by rw [hlen, encodeLE_length]; omega)
    (by rcases h1 with h | h
        · left; exact h
        · right; simp [encodeLE_length]; omega)]

private theorem sosScanPatch_byteAt_1 (blk : List UInt8) (c v1 v2 v3 : Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 6) (hv1 : v1 < 256) :
    byteAt (sosScanPatch blk c v1 v2 v3) (3313 + c) = v1 := by
  let b1 := jbrPatch blk (3313 + c) (encodeLE 1 v1)
  let b2 := jbrPatch b1 (3316 + c) (encodeLE 1 v2)
  have hb1 : b1.length = 3328 := by
    dsimp [b1]
    rw [sos_patch_length_one]
    · exact hlen
    · rw [hlen]; omega
  have hb2 : b2.length = 3328 := by
    dsimp [b2]
    rw [sos_patch_length_one]
    · exact hb1
    · rw [hb1]; omega
  dsimp [sosScanPatch]
  change byteAt (jbrPatch b2 (3319 + c) (encodeLE 1 v3)) (3313 + c) = v1
  rw [sos_byteAt_patch_before b2 (encodeLE 1 v3) (3319 + c) (3313 + c) (by rw [hb2]; omega) (by omega)]
  change byteAt (jbrPatch b1 (3316 + c) (encodeLE 1 v2)) (3313 + c) = v1
  rw [sos_byteAt_patch_before b1 (encodeLE 1 v2) (3316 + c) (3313 + c) (by rw [hb1]; omega) (by omega)]
  exact sos_byteAt_patch_at_u8 blk (3313 + c) v1 (3313 + c) (by rw [hlen]; omega) hv1 rfl

private theorem sosScanPatch_byteAt_2 (blk : List UInt8) (c v1 v2 v3 : Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 6) (hv2 : v2 < 256) :
    byteAt (sosScanPatch blk c v1 v2 v3) (3316 + c) = v2 := by
  let b1 := jbrPatch blk (3313 + c) (encodeLE 1 v1)
  let b2 := jbrPatch b1 (3316 + c) (encodeLE 1 v2)
  have hb1 : b1.length = 3328 := by
    dsimp [b1]
    rw [sos_patch_length_one]
    · exact hlen
    · rw [hlen]; omega
  have hb2 : b2.length = 3328 := by
    dsimp [b2]
    rw [sos_patch_length_one]
    · exact hb1
    · rw [hb1]; omega
  dsimp [sosScanPatch]
  change byteAt (jbrPatch b2 (3319 + c) (encodeLE 1 v3)) (3316 + c) = v2
  rw [sos_byteAt_patch_before b2 (encodeLE 1 v3) (3319 + c) (3316 + c) (by rw [hb2]; omega) (by omega)]
  exact sos_byteAt_patch_at_u8 b1 (3316 + c) v2 (3316 + c) (by rw [hb1]; omega) hv2 rfl

private theorem sosScanPatch_byteAt_3 (blk : List UInt8) (c v1 v2 v3 : Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 6) (hv3 : v3 < 256) :
    byteAt (sosScanPatch blk c v1 v2 v3) (3319 + c) = v3 := by
  let b1 := jbrPatch blk (3313 + c) (encodeLE 1 v1)
  let b2 := jbrPatch b1 (3316 + c) (encodeLE 1 v2)
  have hb1 : b1.length = 3328 := by
    dsimp [b1]
    rw [sos_patch_length_one]
    · exact hlen
    · rw [hlen]; omega
  have hb2 : b2.length = 3328 := by
    dsimp [b2]
    rw [sos_patch_length_one]
    · exact hb1
    · rw [hb1]; omega
  dsimp [sosScanPatch]
  change byteAt (jbrPatch b2 (3319 + c) (encodeLE 1 v3)) (3319 + c) = v3
  exact sos_byteAt_patch_at_u8 b2 (3319 + c) v3 (3319 + c) (by rw [hb2]; omega) hv3 rfl

private theorem sosPatchesFrom_byteAt_scan (blk : List UInt8) (nscan : Nat)
    (sofIdx sel : Nat → Nat) (hlen : blk.length = 3328) (hn : nscan ≤ 3)
    (hCompLt : ∀ c, c < nscan → sofIdx c < 256)
    (hDcLt : ∀ c, c < nscan → sel c / 16 < 256)
    (hAcLt : ∀ c, c < nscan → sel c % 16 < 256) :
    ∀ c, c < nscan →
      byteAt (sosPatchesFrom blk nscan sofIdx sel) (3313 + c) = sofIdx c ∧
      byteAt (sosPatchesFrom blk nscan sofIdx sel) (3316 + c) = sel c / 16 ∧
      byteAt (sosPatchesFrom blk nscan sofIdx sel) (3319 + c) = sel c % 16 := by
  induction nscan with
  | zero => intro c hc; omega
  | succ m ih =>
      intro c hc
      have hm : m ≤ 3 := by omega
      have hm6 : m ≤ 6 := by omega
      rw [sos_patchesFrom_succ]
      have hlenM : (sosPatchesFrom blk m sofIdx sel).length = 3328 :=
        sos_patchesFrom_length blk m sofIdx sel hlen (by omega)
      by_cases hcm : c < m
      · obtain ⟨i1, i2, i3⟩ := ih (by omega) (fun c' hc' => hCompLt c' (by omega))
          (fun c' hc' => hDcLt c' (by omega)) (fun c' hc' => hAcLt c' (by omega)) c hcm
        refine ⟨?_, ?_, ?_⟩
        · rw [sosScanPatch_byteAt_other _ m (sofIdx m) (sel m / 16) (sel m % 16) (3313 + c)
            hlenM hm6 (by omega) (by omega) (by omega)]
          exact i1
        · rw [sosScanPatch_byteAt_other _ m (sofIdx m) (sel m / 16) (sel m % 16) (3316 + c)
            hlenM hm6 (by omega) (by omega) (by omega)]
          exact i2
        · rw [sosScanPatch_byteAt_other _ m (sofIdx m) (sel m / 16) (sel m % 16) (3319 + c)
            hlenM hm6 (by omega) (by omega) (by omega)]
          exact i3
      · have hce : c = m := by omega
        subst c
        refine ⟨?_, ?_, ?_⟩
        · exact sosScanPatch_byteAt_1 _ m (sofIdx m) (sel m / 16) (sel m % 16) hlenM hm6
            (hCompLt m hc)
        · exact sosScanPatch_byteAt_2 _ m (sofIdx m) (sel m / 16) (sel m % 16) hlenM hm6
            (hDcLt m hc)
        · exact sosScanPatch_byteAt_3 _ m (sofIdx m) (sel m / 16) (sel m % 16) hlenM hm6
            (hAcLt m hc)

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

private theorem sosFinalBlock_byteAt_3312 (blk : List UInt8) (scanOff nscan : Nat)
    (sofIdx sel : Nat → Nat) (hlen : blk.length = 3328) (hnscan3 : nscan ≤ 3)
    (hnscan8 : nscan < 256) :
    byteAt (sosFinalBlock blk scanOff nscan sofIdx sel) 3312 = nscan := by
  dsimp [sosFinalBlock]
  have hb : (sosPatchesFrom blk nscan sofIdx sel).length = 3328 :=
    sos_patchesFrom_length blk nscan sofIdx sel hlen (by omega)
  have h1 : (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)).length = 3328 := by
    rw [sos_patch_length_one]
    · exact hb
    · rw [hb]; omega
  have h2 : (jbrPatch (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)) 18 (encodeLE 1 nscan)).length = 3328 := by
    rw [sos_patch_length_one]
    · exact h1
    · rw [h1]; omega
  rw [sos_byteAt_patch_after
    (buf := jbrPatch (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)) 18 (encodeLE 1 nscan))
    (bs := encodeLE 8 scanOff) (off := 0) (j := 3312)
    (by rw [h2]; simp [encodeLE_length]) (by simp [encodeLE_length])]
  rw [sos_byteAt_patch_after
    (buf := jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312 (encodeLE 1 nscan))
    (bs := encodeLE 1 nscan) (off := 18) (j := 3312)
    (by rw [h1]; simp [encodeLE_length]) (by simp [encodeLE_length])]
  exact sos_byteAt_patch_at_u8 (sosPatchesFrom blk nscan sofIdx sel) 3312 nscan 3312
    (by rw [hb]; omega) hnscan8 rfl

private theorem sosFinalBlock_byteAt_scan (blk : List UInt8) (scanOff nscan : Nat)
    (sofIdx sel : Nat → Nat) (hlen : blk.length = 3328) (hnscan3 : nscan ≤ 3)
    (hCompLt : ∀ c, c < nscan → sofIdx c < 256)
    (hDcLt : ∀ c, c < nscan → sel c / 16 < 256)
    (hAcLt : ∀ c, c < nscan → sel c % 16 < 256) :
    ∀ c, c < nscan →
      byteAt (sosFinalBlock blk scanOff nscan sofIdx sel) (3313 + c) = sofIdx c ∧
      byteAt (sosFinalBlock blk scanOff nscan sofIdx sel) (3316 + c) = sel c / 16 ∧
      byteAt (sosFinalBlock blk scanOff nscan sofIdx sel) (3319 + c) = sel c % 16 := by
  intro c hc
  dsimp [sosFinalBlock]
  have hb : (sosPatchesFrom blk nscan sofIdx sel).length = 3328 :=
    sos_patchesFrom_length blk nscan sofIdx sel hlen (by omega)
  have h1 : (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)).length = 3328 := by
    rw [sos_patch_length_one]
    · exact hb
    · rw [hb]; omega
  have h2 : (jbrPatch (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
      (encodeLE 1 nscan)) 18 (encodeLE 1 nscan)).length = 3328 := by
    rw [sos_patch_length_one]
    · exact h1
    · rw [h1]; omega
  have hout : ∀ j, 3313 ≤ j → j < 3328 →
      byteAt (jbrPatch (jbrPatch (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
        (encodeLE 1 nscan)) 18 (encodeLE 1 nscan)) 0 (encodeLE 8 scanOff)) j =
      byteAt (sosPatchesFrom blk nscan sofIdx sel) j := by
    intro j hj3313 hj3328
    rw [sos_byteAt_patch_after _ _ 0 j (by rw [h2]; simp [encodeLE_length]) (by simp [encodeLE_length]; omega)]
    rw [sos_byteAt_patch_after _ _ 18 j (by rw [h1]; simp [encodeLE_length]) (by simp [encodeLE_length]; omega)]
    rw [sos_byteAt_patch_after _ _ 3312 j (by rw [hb]; simp [encodeLE_length]) (by simp [encodeLE_length]; omega)]
  obtain ⟨i1, i2, i3⟩ := sosPatchesFrom_byteAt_scan blk nscan sofIdx sel hlen hnscan3
    hCompLt hDcLt hAcLt c hc
  refine ⟨?_, ?_, ?_⟩
  · rw [hout (3313 + c) (by omega) (by omega)]; exact i1
  · rw [hout (3316 + c) (by omega) (by omega)]; exact i2
  · rw [hout (3319 + c) (by omega) (by omega)]; exact i3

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
    (hhuff : st'.haveHuff = st.haveHuff)
    (hmaxH : st'.maxH = st.maxH) (hmaxV : st'.maxV = st.maxV)
    (hsofH : st'.sofH = st.sofH) (hsofV : st'.sofV = st.sofV)
    (hnscan : st'.nscan = nscan)
    (hscanCompLen : st'.scanComp.length = nscan)
    (hscanDcLen : st'.scanDc.length = nscan)
    (hscanAcLen : st'.scanAc.length = nscan)
    (hscanCompGet : ∀ c, c < nscan → st'.scanComp.getD c 0 = sofIdx c)
    (hscanDcGet : ∀ c, c < nscan → st'.scanDc.getD c 0 = sel c / 16)
    (hscanAcGet : ∀ c, c < nscan → st'.scanAc.getD c 0 = sel c % 16)
    (hscanCompLt : ∀ c, c < nscan → sofIdx c < 256)
    (hselDcLt : ∀ c, c < nscan → sel c / 16 < 16)
    (hselAcLt : ∀ c, c < nscan → sel c % 16 < 16)
  (hhuffBits : st'.huffBits = st.huffBits)
  (hhuffVals : st'.huffVals = st.huffVals)
  (hscanOff : st'.scanOffset = scanOff)
  (hscanOff64 : st'.scanOffset < 18446744073709551616) :
  InfoMatches (sosFinalBlock blk scanOff nscan sofIdx sel) st' := by
  have hlenF := sosFinalBlock_length blk scanOff nscan sofIdx sel h.hlen hnscan3
  have hb18 := sosFinalBlock_byteAt_18 blk scanOff nscan sofIdx sel h.hlen hnscan3 hnscan8
  have hslice0 : ((sosFinalBlock blk scanOff nscan sofIdx sel).drop 0).take 8 =
      encodeLE 8 scanOff := by
    dsimp [sosFinalBlock]
    have hb : (sosPatchesFrom blk nscan sofIdx sel).length = 3328 :=
      sos_patchesFrom_length blk nscan sofIdx sel h.hlen (by omega)
    have h1 : (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
        (encodeLE 1 nscan)).length = 3328 := by
      rw [sos_patch_length_one]
      · exact hb
      · rw [hb]; omega
    have h2 : (jbrPatch (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
        (encodeLE 1 nscan)) 18 (encodeLE 1 nscan)).length = 3328 := by
      rw [sos_patch_length_one]
      · exact h1
      · rw [h1]; omega
    have hpatch : jbrPatch (jbrPatch (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
        (encodeLE 1 nscan)) 18 (encodeLE 1 nscan)) 0 (encodeLE 8 scanOff) =
        (encodeLE 8 scanOff) ++
          ((jbrPatch (jbrPatch (sosPatchesFrom blk nscan sofIdx sel) 3312
            (encodeLE 1 nscan)) 18 (encodeLE 1 nscan)).drop (encodeLE 8 scanOff).length) := by
      simp [jbrPatch]
    rw [hpatch, List.drop_zero]
    have h8 : (encodeLE 8 scanOff).length = 8 := encodeLE_length 8 scanOff
    rw [List.take_append_of_le_length (i := 8) (by rw [h8])]
    simp
  refine ⟨hlenF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · refine ⟨by rw [hmaxH]; exact h.layout.maxH8, by rw [hmaxV]; exact h.layout.maxV8,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hw
      rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 20 1
        (by omega) (Or.inl (by omega)) (Or.inr (by omega))]
      rw [hmaxH]
      exact h.layout.maxHSlice (by rw [← hwidth]; exact hw)
    · intro hw
      rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 21 1
        (by omega) (Or.inl (by omega)) (Or.inr (by omega))]
      rw [hmaxV]
      exact h.layout.maxVSlice (by rw [← hwidth]; exact hw)
    · rw [hsofH, hids]; exact h.layout.sofHLength
    · rw [hsofV, hids]; exact h.layout.sofVLength
    · intro j hj
      have hj' : j < st.sofIds.length := by rw [← hids]; exact hj
      rw [hsofH]
      exact h.layout.sofHBound j hj'
    · intro j hj
      have hj' : j < st.sofIds.length := by rw [← hids]; exact hj
      rw [hsofV]
      exact h.layout.sofVBound j hj'
    · intro j hj
      have hj' : j < st.sofIds.length := by rw [← hids]; exact hj
      have hj3 : j < 3 := lt_of_lt_of_le hj' h.comp3
      rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 (26 + j) 1
        (by omega) (by omega) (by omega)]
      rw [hsofH]
      exact h.layout.sofHSlice j hj'
    · intro j hj
      have hj' : j < st.sofIds.length := by rw [← hids]; exact hj
      have hj3 : j < 3 := lt_of_lt_of_le hj' h.comp3
      rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 (29 + j) 1
        (by omega) (by omega) (by omega)]
      rw [hsofV]
      exact h.layout.sofVSlice j hj'
    · have hb := sosFinalBlock_byteAt_3312 blk scanOff nscan sofIdx sel h.hlen hnscan3 hnscan8
      have hs := sos_slice1_of_byteAt (sosFinalBlock blk scanOff nscan sofIdx sel) 3312 nscan
        (by rw [hlenF]; omega) hnscan8 hb
      rw [hnscan]
      simpa [encodeLE, Nat.mod_eq_of_lt hnscan8] using hs
    · rw [hnscan, hscanCompLen]; exact ⟨rfl, hnscan3⟩
    · rw [hscanDcLen, hnscan]
    · rw [hscanAcLen, hnscan]
    · intro c hc
      have hc' : c < nscan := by rw [← hnscan]; exact hc
      rw [hscanCompGet c hc']
      have := hscanCompLt c hc'
      omega
    · intro c hc
      have hc' : c < nscan := by rw [← hnscan]; exact hc
      rw [hscanDcGet c hc']
      exact hselDcLt c hc'
    · intro c hc
      have hc' : c < nscan := by rw [← hnscan]; exact hc
      rw [hscanAcGet c hc']
      exact hselAcLt c hc'
    · intro c hc
      have hc' : c < nscan := by rw [← hnscan]; exact hc
      have hv := hscanCompLt c hc'
      have hb := (sosFinalBlock_byteAt_scan blk scanOff nscan sofIdx sel h.hlen hnscan3
        hscanCompLt (fun c hc => by have := hselDcLt c hc; omega)
        (fun c hc => by have := hselAcLt c hc; omega) c hc').1
      have hs := sos_slice1_of_byteAt (sosFinalBlock blk scanOff nscan sofIdx sel)
        (3313 + c) (sofIdx c) (by rw [hlenF]; omega) hv hb
      rw [hscanCompGet c hc']
      simpa [encodeLE, Nat.mod_eq_of_lt hv] using hs
    · intro c hc
      have hc' : c < nscan := by rw [← hnscan]; exact hc
      have hv := hselDcLt c hc'
      have hb := (sosFinalBlock_byteAt_scan blk scanOff nscan sofIdx sel h.hlen hnscan3
        hscanCompLt (fun c hc => by have := hselDcLt c hc; omega)
        (fun c hc => by have := hselAcLt c hc; omega) c hc').2.1
      have hs := sos_slice1_of_byteAt (sosFinalBlock blk scanOff nscan sofIdx sel)
        (3316 + c) (sel c / 16) (by rw [hlenF]; omega) (by omega) hb
      rw [hscanDcGet c hc']
      simpa [encodeLE, Nat.mod_eq_of_lt (by omega : sel c / 16 < 256)] using hs
    · intro c hc
      have hc' : c < nscan := by rw [← hnscan]; exact hc
      have hv := hselAcLt c hc'
      have hb := (sosFinalBlock_byteAt_scan blk scanOff nscan sofIdx sel h.hlen hnscan3
        hscanCompLt (fun c hc => by have := hselDcLt c hc; omega)
        (fun c hc => by have := hselAcLt c hc; omega) c hc').2.2
      have hs := sos_slice1_of_byteAt (sosFinalBlock blk scanOff nscan sofIdx sel)
        (3319 + c) (sel c % 16) (by rw [hlenF]; omega) (by omega) hb
      rw [hscanAcGet c hc']
      simpa [encodeLE, Nat.mod_eq_of_lt (by omega : sel c % 16 < 256)] using hs
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t ht i hi
        rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 (2480 + t * 34 + 2 * i) 2
          (by omega) (Or.inl (by omega)) (Or.inr (by omega))]
        rw [huffTables_congr hhuff hhuffBits hhuffVals t]
        exact h.huff.huff.minSlice t ht i hi
      · intro t ht i hi
        rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 (2752 + t * 36 + 2 * i) 2
          (by omega) (Or.inl (by omega)) (Or.inr (by omega))]
        rw [huffTables_congr hhuff hhuffBits hhuffVals t]
        exact h.huff.huff.maxSlice t ht i hi
      · intro t ht i hi
        rw [sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 (3040 + t * 34 + 2 * i) 2
          (by omega) (Or.inl (by omega)) (Or.inr (by omega))]
        rw [huffTables_congr hhuff hhuffBits hhuffVals t]
        exact h.huff.huff.ptrSlice t ht i hi
      · intro t ht j hj
        have hjst : j < (st.huffVals.getD t []).length := by rw [← hhuffVals]; exact hj
        have hj256 : j < 256 := lt_of_lt_of_le hjst (h.huff.huffValsLen256 t ht)
        rw [byteAt_of_slice1 (b := blk) (k := 431 + t * 256 + j)
          (sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3
            (431 + t * 256 + j) 1 (by omega) (Or.inl (by omega)) (Or.inr (by omega)))]
        rw [hhuffVals]
        exact h.huff.huff.valsByte t ht j hjst
      · intro t ht j hj
        have hj' : j < (st.huffVals.getD t []).length := by rw [← hhuffVals]; exact hj
        rw [hhuffVals]
        exact h.huff.huff.valsByteLt t ht j hj'
    · intro t ht
      rw [byteAt_of_slice1 (b := blk) (k := 295 + t)
        (sosFinalBlock_slice blk scanOff nscan sofIdx sel h.hlen hnscan3 (295 + t) 1
          (by omega) (Or.inl (by omega)) (Or.inr (by omega)))]
      simpa [hhuff] using h.huff.haveHuffByte t ht
    · intro t ht hh
      have hh' : st.haveHuff.getD t false = true := by rw [← hhuff]; exact hh
      rw [hhuffBits]
      exact h.huff.huffBitsLen t ht hh'
    · intro t ht hh
      have hh' : st.haveHuff.getD t false = true := by rw [← hhuff]; exact hh
      rw [hhuffBits, hhuffVals]
      exact h.huff.huffSumEq t ht hh'
    · intro t ht
      rw [hhuffVals]
      exact h.huff.huffValsLenPos t ht
    · intro t ht
      rw [hhuffVals]
      exact h.huff.huffValsLen256 t ht
    · intro t ht hh
      have hh' : st.haveHuff.getD t false = true := by rw [← hhuff]; exact hh
      rw [hhuffBits]
      exact h.huff.huffValid t ht hh'
  · rw [hhuff]; exact h.haveHuffLen8
  · rw [hhuffBits]; exact h.huffBitsLen8
  · rw [hhuffVals]; exact h.huffValsLen8
  · simpa [hscanOff] using hscanOff64
  · rw [hscanOff]
    exact hslice0

end NANO.C.Proofs
