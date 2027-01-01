/-
  Bounded slice and length bridges for the DHT final stores.

  The DHT segment helper only writes three bytes in its final stage: the two
  bytes of `huff_max[idx][17]` (offset `dhtMaxAddr idx 17`) and the
  `have_huff[idx]` flag (offset `295 + idx`).  Everything the header
  invariant `InfoMatches` observes lies outside that region, except
  `have_huff[idx]` itself, which is written to `1`.

  All length facts here are obtained by induction on the segment list from
  small per-stage length lemmas.  In particular neither the
  `(List.range 3328).map ...` bodies of `dhtBitsWrite`/`dhtValsWrite` nor the
  `dhtMinWrite` build are unfolded by the proofs.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegHeaderStateInv

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C


open StateInv

/-! ### Length facts (no map-body / dhtMinWrite unfolding) -/

theorem dhtSlices_bitsWrite_length (blk d : List UInt8) (idx base : Nat) :
    (dhtBitsWrite blk d idx base).length = 3328 := by
  simp [dhtBitsWrite]

theorem dhtSlices_valsWrite_length (blk d : List UInt8) (idx base count : Nat) :
    (dhtValsWrite blk d idx base count).length = 3328 := by
  simp [dhtValsWrite]

theorem dhtSlices_writeRow_length (blk : List UInt8) (a b c mn mx pt : Nat) :
    (dhtWriteRow blk a b c mn mx pt).length = blk.length := by
  simp [dhtWriteRow]

theorem dhtSlices_writeRows_succ (blk : List UInt8) (idx n : Nat)
    (mn mx ptr : List Nat) :
    dhtWriteRows blk idx (n + 1) mn mx ptr =
      dhtWriteRow (dhtWriteRows blk idx n mn mx ptr)
        (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
        (mn.getD (n + 1) 0) (mx.getD (n + 1) 0) (ptr.getD (n + 1) 0) := by
  simp [dhtWriteRows, List.range_succ]

theorem dhtSlices_writeRows_length (blk : List UInt8) (idx n : Nat)
    (mn mx ptr : List Nat) : (dhtWriteRows blk idx n mn mx ptr).length = blk.length := by
  induction n with
  | zero => simp [dhtWriteRows]
  | succ n ih =>
      rw [dhtSlices_writeRows_succ]
      simp [dhtSlices_writeRow_length, ih]

theorem dhtSlices_minWrite_length (blk : List UInt8) (idx : Nat) (bits : List Nat) :
    (dhtMinWrite blk idx bits).length = blk.length := by
  simp [dhtMinWrite, dhtSlices_writeRows_length]

theorem dhtSlices_finalBlock_length (blk : List UInt8) (idx : Nat) :
    (dhtFinalBlock blk idx).length = blk.length := by
  simp [dhtFinalBlock]

theorem dhtSlices_specSeg_length (blk d : List UInt8) (seg : DhtSegInfo)
    (hlen : blk.length = 3328) : (dhtSpecSeg blk d seg).length = 3328 := by
  dsimp [dhtSpecSeg]
  rw [dhtSlices_finalBlock_length, dhtSlices_minWrite_length,
    dhtSlices_valsWrite_length]

theorem dhtSlices_foldr_length (blk d : List UInt8) (segs : List DhtSegInfo)
    (hlen : blk.length = 3328) :
    (segs.foldr (fun seg b => dhtSpecSeg b d seg) blk).length = 3328 := by
  induction segs with
  | nil => simpa using hlen
  | cons seg segs ih =>
      rw [List.foldr_cons]
      exact dhtSlices_specSeg_length (segs.foldr (fun seg b => dhtSpecSeg b d seg) blk) d seg ih

theorem dhtSlices_specApply_length (blk d : List UInt8) (segs : List DhtSegInfo)
    (hlen : blk.length = 3328) : (dhtSpecApply blk d segs).length = 3328 := by
  simpa [dhtSpecApply] using dhtSlices_foldr_length blk d segs hlen

/-! ### Byte access on `List.set` (bounded, no block unfolding) -/

private theorem dhtSlices_set_eq (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j = base) : byteAt (blk.set base v) j = v.toNat := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_pos (by omega)]
  rfl

private theorem dhtSlices_set_ne (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j ≠ base) : byteAt (blk.set base v) j = byteAt blk j := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_neg (by omega)]
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hj]

theorem dhtSlices_finalBlock_byteAt (blk : List UInt8) (idx j : Nat)
    (hidx : idx < 8) (hj : j < 3328) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) j =
      if j = 295 + idx then 1
      else if j = dhtMaxAddr idx 17 then 255
      else if j = dhtMaxAddr idx 17 + 1 then 255
      else byteAt blk j := by
  let a : Nat := dhtMaxAddr idx 17
  let b : Nat := 295 + idx
  change byteAt (((blk.set a (255 : Nat).toUInt8).set (a + 1) (255 : Nat).toUInt8).set b
      (1 : Nat).toUInt8) j =
      if j = b then 1 else if j = a then 255 else if j = a + 1 then 255 else byteAt blk j
  have ha_lt : a < blk.length := by dsimp [a, dhtMaxAddr]; rw [hlen]; omega
  have ha1_lt : a + 1 < blk.length := by dsimp [a, dhtMaxAddr]; rw [hlen]; omega
  have hb_lt : b < blk.length := by dsimp [b]; rw [hlen]; omega
  have hlenSet1 : (blk.set a (255 : Nat).toUInt8).length = 3328 := by
    rw [List.length_set]; exact hlen
  have hlenSet2 : ((blk.set a (255 : Nat).toUInt8).set (a + 1) (255 : Nat).toUInt8).length = 3328 := by
    rw [List.length_set]; exact hlenSet1
  have ha_lt3328 : a < 3328 := by rw [← hlen]; exact ha_lt
  have ha1_lt3328 : a + 1 < 3328 := by rw [← hlen]; exact ha1_lt
  have hb_lt3328 : b < 3328 := by rw [← hlen]; exact hb_lt
  by_cases hbEq : j = b
  · subst j
    rw [dhtSlices_set_eq
        ((blk.set a (255 : Nat).toUInt8).set (a + 1) (255 : Nat).toUInt8)
        b b (1 : Nat).toUInt8 (by rw [hlenSet2]; exact hb_lt3328) rfl]
    simp
  · by_cases haEq : j = a
    · subst j
      rw [dhtSlices_set_ne
          ((blk.set a (255 : Nat).toUInt8).set (a + 1) (255 : Nat).toUInt8)
          b a (1 : Nat).toUInt8 (by rw [hlenSet2]; exact ha_lt3328)
          (by dsimp [b, a, dhtMaxAddr]; omega)]
      rw [dhtSlices_set_ne (blk.set a (255 : Nat).toUInt8) (a + 1) a
          (255 : Nat).toUInt8 (by rw [hlenSet1]; exact ha_lt3328) (by omega)]
      rw [dhtSlices_set_eq blk a a (255 : Nat).toUInt8 ha_lt rfl]
      simp [hbEq]
    · by_cases ha1Eq : j = a + 1
      · subst j
        rw [dhtSlices_set_ne
            ((blk.set a (255 : Nat).toUInt8).set (a + 1) (255 : Nat).toUInt8)
            b (a + 1) (1 : Nat).toUInt8 (by rw [hlenSet2]; exact ha1_lt3328)
            (by dsimp [b, a, dhtMaxAddr]; omega)]
        rw [dhtSlices_set_eq (blk.set a (255 : Nat).toUInt8) (a + 1) (a + 1)
            (255 : Nat).toUInt8 (by rw [hlenSet1]; exact ha1_lt3328) rfl]
        simp [hbEq, haEq]
      · rw [dhtSlices_set_ne
            ((blk.set a (255 : Nat).toUInt8).set (a + 1) (255 : Nat).toUInt8)
            b j (1 : Nat).toUInt8 (by rw [hlenSet2]; exact hj) hbEq]
        rw [dhtSlices_set_ne (blk.set a (255 : Nat).toUInt8) (a + 1) j
            (255 : Nat).toUInt8 (by rw [hlenSet1]; exact hj) (by omega)]
        rw [dhtSlices_set_ne blk a j (255 : Nat).toUInt8 (by rw [hlen]; exact hj) haEq]
        simp [hbEq, haEq, ha1Eq]

theorem dhtSlices_finalBlock_byteAt_ne (blk : List UInt8) (idx j : Nat)
    (hidx : idx < 8) (hj : j < 3328) (hlen : blk.length = 3328)
    (hb : j ≠ 295 + idx) (ha : j ≠ dhtMaxAddr idx 17)
    (ha1 : j ≠ dhtMaxAddr idx 17 + 1) :
    byteAt (dhtFinalBlock blk idx) j = byteAt blk j := by
  rw [dhtSlices_finalBlock_byteAt blk idx j hidx hj hlen]
  simp [hb, ha, ha1]

/-! ### Byte bridges for every offset used by the header invariant -/

theorem dhtSlices_finalBlock_byteAt_8 (blk : List UInt8) (idx : Nat)
    (hidx : idx < 8) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) 8 = byteAt blk 8 := by
  apply dhtSlices_finalBlock_byteAt_ne blk idx 8 hidx (by omega) hlen <;>
    simp [dhtMaxAddr] <;> omega

theorem dhtSlices_finalBlock_byteAt_12 (blk : List UInt8) (idx : Nat)
    (hidx : idx < 8) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) 12 = byteAt blk 12 := by
  apply dhtSlices_finalBlock_byteAt_ne blk idx 12 hidx (by omega) hlen <;>
    simp [dhtMaxAddr] <;> omega

theorem dhtSlices_finalBlock_byteAt_16 (blk : List UInt8) (idx : Nat)
    (hidx : idx < 8) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) 16 = byteAt blk 16 := by
  apply dhtSlices_finalBlock_byteAt_ne blk idx 16 hidx (by omega) hlen <;>
    simp [dhtMaxAddr] <;> omega

theorem dhtSlices_finalBlock_byteAt_18 (blk : List UInt8) (idx : Nat)
    (hidx : idx < 8) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) 18 = byteAt blk 18 := by
  apply dhtSlices_finalBlock_byteAt_ne blk idx 18 hidx (by omega) hlen <;>
    simp [dhtMaxAddr] <;> omega

theorem dhtSlices_finalBlock_byteAt_22 (blk : List UInt8) (idx : Nat)
    (hidx : idx < 8) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) 22 = byteAt blk 22 := by
  apply dhtSlices_finalBlock_byteAt_ne blk idx 22 hidx (by omega) hlen <;>
    simp [dhtMaxAddr] <;> omega

theorem dhtSlices_finalBlock_byteAt_23 (blk : List UInt8) (idx j : Nat)
    (hidx : idx < 8) (hj : j < 3) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) (23 + j) = byteAt blk (23 + j) := by
  apply dhtSlices_finalBlock_byteAt_ne blk idx (23 + j) hidx (by omega) hlen <;>
    simp [dhtMaxAddr] <;> omega

theorem dhtSlices_finalBlock_byteAt_32 (blk : List UInt8) (idx j : Nat)
    (hidx : idx < 8) (hj : j < 3) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) (32 + j) = byteAt blk (32 + j) := by
  apply dhtSlices_finalBlock_byteAt_ne blk idx (32 + j) hidx (by omega) hlen <;>
    simp [dhtMaxAddr] <;> omega

theorem dhtSlices_finalBlock_byteAt_35 (blk : List UInt8) (idx t : Nat)
    (hidx : idx < 8) (ht : t < 4) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) (35 + t) = byteAt blk (35 + t) := by
  apply dhtSlices_finalBlock_byteAt_ne blk idx (35 + t) hidx (by omega) hlen <;>
    simp [dhtMaxAddr] <;> omega

theorem dhtSlices_finalBlock_haveHuffByte (blk : List UInt8) (idx t : Nat)
    (hidx : idx < 8) (ht : t < 8) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) (295 + t) =
      if t = idx then 1 else byteAt blk (295 + t) := by
  rw [dhtSlices_finalBlock_byteAt blk idx (295 + t) hidx (by omega) hlen]
  by_cases hti : t = idx
  · subst t
    simp
  · have hb : 295 + t ≠ 295 + idx := by omega
    have ha : 295 + t ≠ dhtMaxAddr idx 17 := by simp [dhtMaxAddr]; omega
    have ha1 : 295 + t ≠ dhtMaxAddr idx 17 + 1 := by simp [dhtMaxAddr]; omega
    simp [hti, hb, ha, ha1]

theorem dhtSlices_finalBlock_byteAt_3322 (blk : List UInt8) (idx : Nat)
    (hidx : idx < 8) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) 3322 = byteAt blk 3322 := by
  apply dhtSlices_finalBlock_byteAt_ne blk idx 3322 hidx (by omega) hlen <;>
    simp [dhtMaxAddr] <;> omega

theorem dhtSlices_finalBlock_valsByte (blk : List UInt8) (idx k t : Nat)
    (hidx : idx < 8) (hk : k < 8) (ht : t < 256) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) (dhtValsAddr k t) = byteAt blk (dhtValsAddr k t) := by
  apply dhtSlices_finalBlock_byteAt_ne blk idx (dhtValsAddr k t) hidx (by simp [dhtValsAddr]; omega) hlen <;>
    simp [dhtValsAddr, dhtMaxAddr] <;> omega

theorem dhtSlices_finalBlock_minByte (blk : List UInt8) (idx k t : Nat)
    (hidx : idx < 8) (hk : k < 8) (ht : t < 17) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) (dhtMinAddr k t) = byteAt blk (dhtMinAddr k t) := by
  apply dhtSlices_finalBlock_byteAt_ne blk idx (dhtMinAddr k t) hidx (by simp [dhtMinAddr]; omega) hlen <;>
    simp [dhtMinAddr, dhtMaxAddr] <;> omega

theorem dhtSlices_finalBlock_maxByte (blk : List UInt8) (idx k t : Nat)
    (hidx : idx < 8) (hk : k < 8) (ht : t < 17) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) (dhtMaxAddr k t) = byteAt blk (dhtMaxAddr k t) := by
  apply dhtSlices_finalBlock_byteAt_ne blk idx (dhtMaxAddr k t) hidx (by simp [dhtMaxAddr]; omega) hlen <;>
    simp [dhtMaxAddr] <;> omega

theorem dhtSlices_finalBlock_ptrByte (blk : List UInt8) (idx k t : Nat)
    (hidx : idx < 8) (hk : k < 8) (ht : t < 17) (hlen : blk.length = 3328) :
    byteAt (dhtFinalBlock blk idx) (dhtPtrAddr k t) = byteAt blk (dhtPtrAddr k t) := by
  apply dhtSlices_finalBlock_byteAt_ne blk idx (dhtPtrAddr k t) hidx (by simp [dhtPtrAddr]; omega) hlen <;>
    simp [dhtPtrAddr, dhtMaxAddr] <;> omega

/-! ### Slice bridges.  The three `set`s are converted to `sfSet` (= `jbrPatch`)
    so the bounded `sfSet_before` / `sfSet_after` / `sfSet_at` lemmas apply. -/

private theorem dhtSlices_finalBlock_eq_sfSet (blk : List UInt8) (idx : Nat)
    (hidx : idx < 8) (hlen : blk.length = 3328) :
    dhtFinalBlock blk idx =
      sfSet (sfSet (sfSet blk (dhtMaxAddr idx 17) 255) (dhtMaxAddr idx 17 + 1) 255)
        (295 + idx) 1 := by
  let a : Nat := dhtMaxAddr idx 17
  change ((blk.set a (255 : Nat).toUInt8).set (a + 1) (255 : Nat).toUInt8).set
      (295 + idx) (1 : Nat).toUInt8 =
    sfSet (sfSet (sfSet blk a 255) (a + 1) 255) (295 + idx) 1
  have ha_lt : a < blk.length := by dsimp [a, dhtMaxAddr]; rw [hlen]; omega
  have ha1_lt : a + 1 < blk.length := by dsimp [a, dhtMaxAddr]; rw [hlen]; omega
  have hb_lt : 295 + idx < blk.length := by rw [hlen]; omega
  rw [set_eq_jbrPatch_u8 blk a 255 ha_lt (by omega)]
  have hlen1 : (jbrPatch blk a (encodeLE 1 255)).length = 3328 := by
    rw [sfPatch_length]
    · exact hlen
    · simp [encodeLE_length]
      rw [hlen]
      dsimp [a, dhtMaxAddr]
      omega
  rw [set_eq_jbrPatch_u8 (jbrPatch blk a (encodeLE 1 255)) (a + 1) 255
    (by rw [hlen1]; dsimp [a, dhtMaxAddr]; omega) (by omega)]
  have hlen2 : (jbrPatch (jbrPatch blk a (encodeLE 1 255)) (a + 1)
      (encodeLE 1 255)).length = 3328 := by
    rw [sfPatch_length]
    · exact hlen1
    · simp [encodeLE_length]
      rw [hlen1]
      dsimp [a, dhtMaxAddr]
      omega
  rw [set_eq_jbrPatch_u8 (jbrPatch (jbrPatch blk a (encodeLE 1 255)) (a + 1)
      (encodeLE 1 255)) (295 + idx) 1 (by rw [hlen2]; omega) (by omega)]
  rfl

private theorem dhtSlices_sfSet_slice_ne (buf : List UInt8) (off k n v : Nat)
    (hoff : off + 1 ≤ buf.length) (h : k + n ≤ off ∨ off + 1 ≤ k) :
    ((sfSet buf off v).drop k).take n = (buf.drop k).take n := by
  rcases h with h | h
  · exact sfSet_before buf off k n v (by omega) h
  · exact sfSet_after buf off k n v hoff h

theorem dhtSlices_finalBlock_slice_ne (blk : List UInt8) (idx k n : Nat)
    (hidx : idx < 8) (hlen : blk.length = 3328)
    (hb : k + n ≤ 295 + idx ∨ 295 + idx + 1 ≤ k)
    (ha : k + n ≤ dhtMaxAddr idx 17 ∨ dhtMaxAddr idx 17 + 2 ≤ k) :
    ((dhtFinalBlock blk idx).drop k).take n = (blk.drop k).take n := by
  let a : Nat := dhtMaxAddr idx 17
  let b : Nat := 295 + idx
  rw [dhtSlices_finalBlock_eq_sfSet blk idx hidx hlen]
  have hlen1 : (sfSet blk a 255).length = 3328 := by
    rw [sfSet_length]
    · exact hlen
    · dsimp [a, dhtMaxAddr]; omega
  have hlen2 : (sfSet (sfSet blk a 255) (a + 1) 255).length = 3328 := by
    rw [sfSet_length]
    · exact hlen1
    · rw [hlen1]
      dsimp [a, dhtMaxAddr]
      omega
  have hbDisj : k + n ≤ b ∨ b + 1 ≤ k := by simpa [b] using hb
  have haDisj : k + n ≤ a + 1 ∨ a + 2 ≤ k := by
    rcases ha with ha | ha
    · exact Or.inl (by dsimp [a] at ha ⊢; omega)
    · exact Or.inr (by simpa [a] using ha)
  have haDisj0 : k + n ≤ a ∨ a + 1 ≤ k := by
    rcases ha with ha | ha
    · exact Or.inl (by simpa [a] using ha)
    · exact Or.inr (by dsimp [a] at ha ⊢; omega)
  rw [dhtSlices_sfSet_slice_ne _ b k n 1 (by rw [hlen2]; omega) hbDisj]
  rw [dhtSlices_sfSet_slice_ne _ (a + 1) k n 255
    (by rw [hlen1]; dsimp [a, dhtMaxAddr]; omega) haDisj]
  rw [dhtSlices_sfSet_slice_ne _ a k n 255
    (by rw [hlen]; dsimp [a, dhtMaxAddr]; omega) haDisj0]

theorem dhtSlices_finalBlock_slice_haveHuff (blk : List UInt8) (idx : Nat)
    (hidx : idx < 8) (hlen : blk.length = 3328) :
    ((dhtFinalBlock blk idx).drop (295 + idx)).take 1 = [(1 : Nat).toUInt8] := by
  rw [dhtSlices_finalBlock_eq_sfSet blk idx hidx hlen]
  have hlen1 : (sfSet blk (dhtMaxAddr idx 17) 255).length = 3328 := by
    rw [sfSet_length]
    · exact hlen
    · simp [dhtMaxAddr]
      omega
  have hlen2 : (sfSet (sfSet blk (dhtMaxAddr idx 17) 255)
      (dhtMaxAddr idx 17 + 1) 255).length = 3328 := by
    rw [sfSet_length]
    · exact hlen1
    · rw [hlen1]
      simp [dhtMaxAddr]
      omega
  rw [sfSet_at _ (295 + idx) 1 (by rw [hlen2]; omega) (by omega)]

/-! ### Invariant preservation -/

theorem dht_final_preserves_info (blk : List UInt8) (st st' : JpegSt) (idx : Nat)
    (h : InfoMatches blk st) (hidx : idx < 8)
    (hwidth : st'.width = st.width) (hheight : st'.height = st.height)
    (hrestart : st'.restart = st.restart) (hhaveRestart : st'.haveRestart = st.haveRestart)
    (hchannels : st'.channels = st.channels)
    (hids : st'.sofIds = st.sofIds) (hqs : st'.sofQ = st.sofQ)
    (hquant : st'.haveQuant = st.haveQuant)
    (hquantVals : st'.quant = st.quant)
    (hhuff : ∀ t, t < 8 → st'.haveHuff.getD t false = true →
      t = idx ∨ st.haveHuff.getD t false = true)
    (hlayout : DecodeLayoutMatch (dhtFinalBlock blk idx) st')
    (hhuffState : HuffStateMatch (dhtFinalBlock blk idx) st')
    (hhaveLen8 : 8 ≤ st'.haveHuff.length) (hbitsLen8 : 8 ≤ st'.huffBits.length)
    (hvalsLen8 : 8 ≤ st'.huffVals.length)
    (hscanOffset : st'.scanOffset = st.scanOffset) :
    InfoMatches (dhtFinalBlock blk idx) st' := by
  have hbFar : ∀ k n, k + n ≤ 295 + idx →
      k + n ≤ dhtMaxAddr idx 17 := by
    intro k n hkn
    simp [dhtMaxAddr]
    omega
  have hslen : st.sofIds.length < 256 := h.ncomp8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dhtFinalBlock, h.hlen]
  · simpa [hwidth] using h.width32
  · simpa [hheight] using h.height32
  · simpa [hrestart] using h.restart16
  · simpa [hchannels] using h.channels8
  · simpa [hids] using h.ncomp8
  · rw [hids]; exact h.comp3
  · intro j
    simpa [hids] using h.sofId8 j
  · intro j
    simpa [hqs] using h.sofQ8 j
  · intro hw
    rw [dhtSlices_finalBlock_slice_ne blk idx 8 4 hidx h.hlen
      (Or.inl (by omega)) (Or.inl (by exact hbFar 8 4 (by omega)))]
    simpa [hwidth] using h.widthSlice (by simpa [hwidth] using hw)
  · intro hh
    rw [dhtSlices_finalBlock_slice_ne blk idx 12 4 hidx h.hlen
      (Or.inl (by omega)) (Or.inl (by exact hbFar 12 4 (by omega)))]
    simpa [hheight] using h.heightSlice (by simpa [hheight] using hh)
  · rw [dhtSlices_finalBlock_slice_ne blk idx 16 2 hidx h.hlen
      (Or.inl (by omega)) (Or.inl (by exact hbFar 16 2 (by omega)))]
    simpa [hrestart] using h.restartSlice
  · rw [dhtSlices_finalBlock_slice_ne blk idx 18 1 hidx h.hlen
      (Or.inl (by omega)) (Or.inl (by exact hbFar 18 1 (by omega)))]
    simpa [hchannels] using h.channelsSlice
  · intro hn
    rw [dhtSlices_finalBlock_slice_ne blk idx 22 1 hidx h.hlen
      (Or.inl (by omega)) (Or.inl (by exact hbFar 22 1 (by omega)))]
    simpa [hids] using h.ncompSlice (by simpa [hids] using hn)
  · intro j hj
    have hj' : j < st.sofIds.length := by simpa [hids] using hj
    rw [dhtSlices_finalBlock_slice_ne blk idx (23 + j) 1 hidx h.hlen
      (Or.inl (by omega)) (Or.inl (by exact hbFar (23 + j) 1 (by omega)))]
    simpa [hids] using h.sofIdSlice j hj'
  · intro j hj
    have hj' : j < st.sofIds.length := by simpa [hids] using hj
    rw [dhtSlices_finalBlock_slice_ne blk idx (32 + j) 1 hidx h.hlen
      (Or.inl (by omega)) (Or.inl (by exact hbFar (32 + j) 1 (by omega)))]
    simpa [hqs] using h.sofQSlice j hj'
  · intro t ht hqt
    have hqt' : st.haveQuant.getD t false = true := by simpa [hquant] using hqt
    rw [dhtSlices_finalBlock_slice_ne blk idx (35 + t) 1 hidx h.hlen
      (Or.inl (by omega)) (Or.inl (by exact hbFar (35 + t) 1 (by omega)))]
    simpa [hquant] using h.haveQuantSlice t ht hqt'
  · intro t ht hht
    by_cases hti : t = idx
    · subst t
      rw [dhtSlices_finalBlock_slice_haveHuff blk idx hidx h.hlen]
    · have hhtOld : st.haveHuff.getD t false = true := by
        rcases hhuff t ht hht with heq | hold
        · exact False.elim (hti heq)
        · exact hold
      rw [dhtSlices_finalBlock_slice_ne blk idx (295 + t) 1 hidx h.hlen
        (by omega) (Or.inl (by simp [dhtMaxAddr]; omega))]
      exact h.haveHuffSlice t ht hhtOld
  · rw [dhtSlices_finalBlock_slice_ne blk idx 3322 1 hidx h.hlen
      (Or.inr (by omega))
      (Or.inr (by simp [dhtMaxAddr]; omega))]
    simpa [hhaveRestart] using h.haveRestartSlice
  · intro t ht
    rw [byteAt_of_slice1 (b := blk) (k := 35 + t)
      (dhtSlices_finalBlock_slice_ne blk idx (35 + t) 1 hidx h.hlen
        (Or.inl (by omega)) (Or.inl (hbFar (35 + t) 1 (by omega))))]
    simpa [hquant] using h.haveIff t ht
  · intro t ht j hj
    rw [byteAt_of_slice1 (b := blk) (k := 39 + t * 64 + j)
      (dhtSlices_finalBlock_slice_ne blk idx (39 + t * 64 + j) 1 hidx h.hlen
        (Or.inl (by omega)) (Or.inl (hbFar (39 + t * 64 + j) 1 (by omega))))]
    simpa [hquantVals] using h.quantMatch t ht j hj
  · simpa [hquant] using h.haveQuantLen
  · simpa [hquantVals] using h.quantLen
  · intro j hj
    rw [hqs]
    exact h.sofQ3 j (by simpa [hids] using hj)
  · exact hlayout
  · exact hhuffState
  · exact hhaveLen8
  · exact hbitsLen8
  · exact hvalsLen8
  · simpa [hscanOffset] using h.scanOffset64
  · rw [dhtSlices_finalBlock_slice_ne blk idx 0 8 hidx h.hlen (by omega)
      (by simp [dhtMaxAddr])]
    simpa [hscanOffset] using h.scanOffsetSlice

end NANO.C.Proofs
