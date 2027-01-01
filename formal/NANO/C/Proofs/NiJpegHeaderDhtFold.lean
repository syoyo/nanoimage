/-
  `InfoMatches` preservation across a whole DHT segment list.

  `dhtSpecGo` walks the `DhtSegInfo` list in source order, and `dhtSpecApply`
  over `dhtSegsApply [] segs` builds the same block in the same order. The
  induction below threads both the spec state and the block.
-/
import NANO.C.Proofs.NiJpegHeaderDhtInv

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 300000

namespace NANO.C.Proofs
open NANO NANO.C NANO.C.Proofs.StateInv

/-! ### Local copies of the private DHT bridges -/

private theorem dhtFold_byteAt_drop (d : List UInt8) (off j : Nat) :
    byteAt (d.drop off) j = byteAt d (off + j) := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_drop]

private theorem dhtFold_count_drop (d : List UInt8) (off base : Nat) (n : Nat) :
    dhtCount (d.drop off) base n = dhtCount d (off + base) n := by
  induction n with
  | zero => simp [dhtCount]
  | succ n ih =>
      simp only [dhtCount]
      rw [ih, dhtFold_byteAt_drop]
      congr 2
      omega

private theorem dhtFold_foldl_aux (d : List UInt8) (base n acc : Nat) :
    ((List.range n).map (fun i => byteAt d (base + i))).foldl (fun a b => a + b) acc =
      acc + dhtCount d base n := by
  induction n generalizing acc with
  | zero => simp [dhtCount]
  | succ n ih =>
      rw [show List.range (n + 1) = List.range n ++ [n] by simp [List.range_succ]]
      simp only [List.map_append, List.foldl_append]
      rw [ih]
      simp [dhtCount]
      omega

private theorem dhtFold_foldl_bits (d : List UInt8) (off p : Nat) :
    ((List.range 16).map (fun i => byteAt d (off + p + 1 + i))).foldl
        (fun a b => a + b) 0 = dhtCount d (off + p + 1) 16 := by
  simpa [Nat.add_assoc] using dhtFold_foldl_aux d (off + p + 1) 16 0

private theorem dhtFold_segsGood_length {d : List UInt8} {off sdl p : Nat}
    {segs : List DhtSegInfo} (h : dhtSegsGood d off sdl p segs) :
    p + segs.length ≤ sdl + 1 := by
  induction segs generalizing p with
  | nil =>
      have hp : p = sdl := h
      subst p
      simpa using (Nat.le_succ sdl)
  | cons seg segs ih =>
      rcases h with ⟨hp, hok, hrest⟩
      have hi := ih hrest
      subst p
      simp at hi ⊢
      omega

/-! ### Source-order recursion for `dhtSpecApply` -/

@[simp] theorem dhtSpecApply_nil (blk : List UInt8) (d : List UInt8) :
    dhtSpecApply blk d [] = blk := by simp [dhtSpecApply]

theorem dhtSpecApply_cons_def (blk : List UInt8) (d : List UInt8)
    (seg : DhtSegInfo) (rest : List DhtSegInfo) :
    dhtSpecApply blk d (seg :: rest) = dhtSpecSeg (dhtSpecApply blk d rest) d seg := by
  simp [dhtSpecApply]

private theorem dhtSpecApply_append (blk : List UInt8) (d : List UInt8)
    (l1 l2 : List DhtSegInfo) :
    dhtSpecApply blk d (l1 ++ l2) =
      dhtSpecApply (dhtSpecApply blk d l2) d l1 := by
  induction l1 with
  | nil => simp
  | cons seg segs ih =>
      rw [List.cons_append, dhtSpecApply_cons_def, dhtSpecApply_cons_def, ih]

@[simp] theorem dhtSegsApply_nil (infos : List DhtSegInfo) :
    dhtSegsApply infos [] = infos := by simp [dhtSegsApply]

theorem dhtSegsApply_cons (infos : List DhtSegInfo) (seg : DhtSegInfo)
    (segs : List DhtSegInfo) :
    dhtSegsApply infos (seg :: segs) = dhtSegsApply (seg :: infos) segs := by
  simp [dhtSegsApply]

private theorem dhtSegsApply_eq (infos : List DhtSegInfo) (segs : List DhtSegInfo) :
    dhtSegsApply infos segs = segs.reverse ++ infos := by
  induction segs generalizing infos with
  | nil => simp
  | cons seg segs ih =>
      rw [dhtSegsApply_cons, ih, List.reverse_cons]
      simp [List.append_assoc]

theorem dhtSpecApply_cons (blk : List UInt8) (d : List UInt8) (seg : DhtSegInfo)
    (rest : List DhtSegInfo) :
    dhtSpecApply blk d (dhtSegsApply [] (seg :: rest)) =
      dhtSpecApply (dhtSpecSeg blk d seg) d (dhtSegsApply [] rest) := by
  rw [dhtSegsApply_eq, List.reverse_cons]
  simp only [List.append_nil]
  rw [dhtSpecApply_append (blk := blk) (d := d) (l1 := rest.reverse) (l2 := [seg])]
  rw [dhtSpecApply_cons_def, dhtSpecApply_nil]
  rw [dhtSegsApply_eq [] rest]
  simp

private theorem getD_set_bool_ne (l : List Bool) (i j : Nat) (h : j ≠ i) :
    (l.set i true).getD j false = l.getD j false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hj : j < l.length
  · rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
    rw [List.getElem_set (by rw [List.length_set]; exact hj)]
    rw [if_neg (by omega)]
    rw [List.getElem?_eq_getElem hj]
  · rw [List.getElem?_eq_none (by rw [List.length_set]; omega)]
    rw [List.getElem?_eq_none (by omega)]

private theorem getD_set_self {α : Type} (l : List α) (i : Nat) (v d : α)
    (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD]
  have hlen : i < (l.set i v).length := by rw [List.length_set]; exact hi
  rw [List.getElem?_eq_getElem hlen]
  rw [List.getElem_set hlen]
  simp

private theorem dhtFold_getD_set_ne {α : Type} (l : List α) (i j : Nat) (v d : α) (h : j ≠ i) :
    (l.set i v).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hj : j < l.length
  · rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
    rw [List.getElem?_eq_getElem hj]
    rw [List.getElem_set (by rw [List.length_set]; exact hj)]
    have hij : i ≠ j := fun h' => h h'.symm
    simp [hij]
  · rw [List.getElem?_eq_none (by rw [List.length_set]; omega)]
    rw [List.getElem?_eq_none (by omega)]

/-! ### Fold over segments -/

theorem dhtSpecGo_segs_info (d : List UInt8) (off sdl p : Nat) (st : JpegSt)
    (blk : List UInt8) (segs : List DhtSegInfo)
    (hsegs : dhtSegsGood d off sdl p segs) (n : Nat) (hn : segs.length ≤ n)
    (hinfo : InfoMatches blk st) :
    ∃ stF blkF, dhtSpecGo d sdl off n p st = .ok stF ∧
      blkF = dhtSpecApply blk (d.drop off) (dhtSegsApply [] segs) ∧
      InfoMatches blkF stF := by
  induction segs generalizing p st blk n with
  | nil =>
      have hp : p = sdl := hsegs
      subst p
      refine ⟨st, blk, ?_, ?_, hinfo⟩
      · cases n <;> simp [dhtSpecGo]
      · simp [dhtSpecApply, dhtSegsApply]
  | cons seg segs ih =>
      rcases hsegs with ⟨hp, hok, hrest⟩
      subst p
      cases n with
      | zero => simp at hn
      | succ n =>
          have hn' : segs.length ≤ n := by simp at hn; omega
          let bitsF := (List.range 16).map (fun i => byteAt d (off + seg.p + 1 + i))
          let valsF := (List.range seg.count).map (fun i => byteAt d (off + seg.p + 17 + i))
          let st' : JpegSt :=
            { st with huffBits := st.huffBits.set seg.idx bitsF,
                      huffVals := st.huffVals.set seg.idx valsF,
                      haveHuff := st.haveHuff.set seg.idx true }
          have hcntF :
              ((List.range 16).map (fun i => byteAt d (off + seg.p + 1 + i))).foldl
                (fun a b => a + b) 0 = seg.count := by
            rw [dhtFold_foldl_bits]
            rw [show off + seg.p + 1 = off + (seg.p + 1) by omega]
            rw [← dhtFold_count_drop d off (seg.p + 1) 16]
            exact hok.hcnt.symm
          have hidx : seg.idx < 8 := by
            rw [hok.hidxEq]
            have h1 : byteAt d (off + seg.p) % 16 ≤ 3 := by
              have := hok.hgate26
              omega
            have h2 : byteAt d (off + seg.p) / 16 ≤ 1 := by
              have := hok.hgate26
              omega
            omega
          have hhuff : ∀ t, t < 8 → st'.haveHuff.getD t false = true →
              t = seg.idx ∨ st.haveHuff.getD t false = true := by
            intro t ht hget
            by_cases hti : t = seg.idx
            · exact Or.inl hti
            · right
              have hset : st'.haveHuff = st.haveHuff.set seg.idx true := rfl
              rw [hset] at hget
              rwa [getD_set_bool_ne _ _ _ hti] at hget
          have hbitsEq' : seg.bits = bitsF := by
            rw [hok.hbitsEq]
            dsimp [bitsF, dhtSegBits]
            congr 1
            funext i
            rw [dhtFold_byteAt_drop]
            congr 1
            omega
          have hvalsEq' :
              (List.range seg.count).map (fun i => byteAt (d.drop off) (seg.p + 17 + i)) = valsF := by
            dsimp [valsF]
            congr 1
            funext i
            rw [dhtFold_byteAt_drop]
            congr 1
            omega
          have hsumBits' : seg.bits.foldl (fun a b => a + b) 0 = seg.count := by
            rw [hbitsEq']
            exact hcntF
          have hbitsIdx' : st'.huffBits.getD seg.idx [] = seg.bits := by
            have hget : st'.huffBits.getD seg.idx [] = bitsF := by
              dsimp [st']
              exact getD_set_self st.huffBits seg.idx bitsF [] (by have := hinfo.huffBitsLen8; omega)
            rw [hget, ← hbitsEq']
          have hvalsIdx' : st'.huffVals.getD seg.idx [] =
              (List.range seg.count).map (fun i => byteAt (d.drop off) (seg.p + 17 + i)) := by
            have hget : st'.huffVals.getD seg.idx [] = valsF := by
              dsimp [st']
              exact getD_set_self st.huffVals seg.idx valsF [] (by have := hinfo.huffValsLen8; omega)
            rw [hget, hvalsEq']
          have hhaveIdx' : st'.haveHuff.getD seg.idx false = true := by
            dsimp [st']
            exact getD_set_self st.haveHuff seg.idx true false (by have := hinfo.haveHuffLen8; omega)
          have hbitsNe' : ∀ t, t < 8 → t ≠ seg.idx →
              st'.huffBits.getD t [] = st.huffBits.getD t [] := by
            intro t ht hti
            dsimp [st']
            exact dhtFold_getD_set_ne st.huffBits seg.idx t bitsF [] hti
          have hvalsNe' : ∀ t, t < 8 → t ≠ seg.idx →
              st'.huffVals.getD t [] = st.huffVals.getD t [] := by
            intro t ht hti
            dsimp [st']
            exact dhtFold_getD_set_ne st.huffVals seg.idx t valsF [] hti
          have hhaveNe' : ∀ t, t < 8 → t ≠ seg.idx →
              st'.haveHuff.getD t false = st.haveHuff.getD t false := by
            intro t ht hti
            dsimp [st']
            exact getD_set_bool_ne st.haveHuff seg.idx t hti
          have hhaveLen8' : 8 ≤ st'.haveHuff.length := by
            dsimp [st']; rw [List.length_set]; exact hinfo.haveHuffLen8
          have hbitsLen8' : 8 ≤ st'.huffBits.length := by
            dsimp [st']; rw [List.length_set]; exact hinfo.huffBitsLen8
          have hvalsLen8' : 8 ≤ st'.huffVals.length := by
            dsimp [st']; rw [List.length_set]; exact hinfo.huffValsLen8
          have hsegInfo : InfoMatches (dhtSpecSeg blk (d.drop off) seg) st' :=
            dht_seg_preserves_info blk (d.drop off) seg st st' hinfo hidx hok.hcnt256
              rfl rfl rfl rfl rfl rfl rfl rfl rfl hhuff
              rfl rfl rfl rfl rfl rfl rfl rfl
              hok.hbitsEq hsumBits' hok.hcnt_ne0 hok.hbuild
              hbitsIdx' hvalsIdx' hhaveIdx' hbitsNe' hvalsNe' hhaveNe'
              hhaveLen8' hbitsLen8' hvalsLen8' rfl
          obtain ⟨stF, blkF, hgo, hblkEq, hinfoF⟩ :=
            ih (seg.p + 17 + seg.count) st' (dhtSpecSeg blk (d.drop off) seg)
              hrest n hn' hsegInfo
          refine ⟨stF, blkF, ?_, ?_, hinfoF⟩
          · have hgoal := hgo
            simp [dhtSpecGo, hok.hp, hok.hgate25, hok.hgate26, hcntF,
              hok.hcnt_ne0, hok.hcnt256, hok.hgate28, bitsF, valsF, st',
              hok.hidxEq] at hgoal ⊢
            have hcnt256 := hok.hcnt256
            have hnot : ¬ 256 < seg.count := by omega
            simp [hnot]
            exact hgoal
          · rw [hblkEq, dhtSpecApply_cons]

/-- The DHT segment helper's spec state and block preserve `InfoMatches`. -/
theorem dhtSpecApply_preserves_info (d : List UInt8) (off sdl : Nat)
    (segs : List DhtSegInfo) (hsegs : dhtSegsGood d off sdl 0 segs)
    (st : JpegSt) (blk : List UInt8) (hinfo : InfoMatches blk st) :
    ∃ stF, jpegDHT d sdl off st = .ok stF ∧
      InfoMatches (dhtSpecApply blk (d.drop off) (dhtSegsApply [] segs)) stF := by
  have hlen : segs.length ≤ sdl + 1 := by
    have := dhtFold_segsGood_length hsegs
    omega
  obtain ⟨stF, blkF, hgo, hblk, hinfoF⟩ :=
    dhtSpecGo_segs_info d off sdl 0 st blk segs hsegs (sdl + 1) hlen hinfo
  exact ⟨stF, by rwa [jpegDHT_eq_dhtSpecGo], by rwa [← hblk]⟩

end NANO.C.Proofs
