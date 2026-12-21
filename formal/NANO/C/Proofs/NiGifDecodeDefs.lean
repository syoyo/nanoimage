/-
  Shared definitions and memory helpers for the GIF LZW decode refinement
  (`ni_gif_decode_into`, fid 28).
-/
import NANO.C.Proofs.NiGifHeaderDesc
import NANO.GifLzw

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- The 40-byte `ni_gif_info` block written by `ni_gif_header`. -/
def gifInfoBlock (h : GifInfo) : List UInt8 :=
  encodeLE 8 h.outputSize ++ encodeLE 8 h.colorOffset ++
    encodeLE 8 h.colorEntries ++ encodeLE 8 h.dataOffset ++
    encodeLE 2 h.width ++ encodeLE 2 h.height ++
    [h.minCodeSize.toUInt8, h.transparentIndex.toUInt8,
      h.hasTransparent.toUInt8, h.interlaced.toUInt8]

@[simp] theorem gifInfoBlock_length (h : GifInfo) : (gifInfoBlock h).length = 40 := by
  simp [gifInfoBlock, encodeLE_length]

theorem gifInfoBlock_u64_0 (h : GifInfo) :
    ((gifInfoBlock h).drop 0).take 8 = encodeLE 8 h.outputSize := by
  simp [gifInfoBlock, encodeLE_length]

theorem gifInfoBlock_u64_8 (h : GifInfo) :
    ((gifInfoBlock h).drop 8).take 8 = encodeLE 8 h.colorOffset := by
  simp [gifInfoBlock, encodeLE_length]

theorem gifInfoBlock_u64_16 (h : GifInfo) :
    ((gifInfoBlock h).drop 16).take 8 = encodeLE 8 h.colorEntries := by
  simp [gifInfoBlock, encodeLE_length, List.drop_append, List.take_append,
    List.drop_of_length_le, List.take_left, List.drop_left]

theorem gifInfoBlock_u64_24 (h : GifInfo) :
    ((gifInfoBlock h).drop 24).take 8 = encodeLE 8 h.dataOffset := by
  simp [gifInfoBlock, encodeLE_length, List.drop_append, List.take_append,
    List.drop_of_length_le, List.take_left, List.drop_left]

theorem gifInfoBlock_u16_32 (h : GifInfo) :
    ((gifInfoBlock h).drop 32).take 2 = encodeLE 2 h.width := by
  simp [gifInfoBlock, encodeLE_length, List.drop_append, List.take_append,
    List.drop_of_length_le, List.take_left, List.drop_left]

theorem gifInfoBlock_u16_34 (h : GifInfo) :
    ((gifInfoBlock h).drop 34).take 2 = encodeLE 2 h.height := by
  simp [gifInfoBlock, encodeLE_length, List.drop_append, List.take_append,
    List.drop_of_length_le, List.take_left, List.drop_left]

theorem gifInfoBlock_u8_36 (h : GifInfo) (hv : h.minCodeSize < 256) :
    byteAt (gifInfoBlock h) 36 = h.minCodeSize := by
  simp [gifInfoBlock, byteAt, encodeLE_length, encodeLE, Nat.toUInt8, UInt8.toNat_ofNat,
    Nat.mod_eq_of_lt hv]

theorem gifInfoBlock_u8_37 (h : GifInfo) (hv : h.transparentIndex < 256) :
    byteAt (gifInfoBlock h) 37 = h.transparentIndex := by
  simp [gifInfoBlock, byteAt, encodeLE_length, encodeLE, Nat.toUInt8, UInt8.toNat_ofNat,
    Nat.mod_eq_of_lt hv]

theorem gifInfoBlock_u8_38 (h : GifInfo) (hv : h.hasTransparent < 256) :
    byteAt (gifInfoBlock h) 38 = h.hasTransparent := by
  simp [gifInfoBlock, byteAt, encodeLE_length, encodeLE, Nat.toUInt8, UInt8.toNat_ofNat,
    Nat.mod_eq_of_lt hv]

theorem gifInfoBlock_u8_39 (h : GifInfo) (hv : h.interlaced < 256) :
    byteAt (gifInfoBlock h) 39 = h.interlaced := by
  simp [gifInfoBlock, byteAt, encodeLE_length, encodeLE, Nat.toUInt8, UInt8.toNat_ofNat,
    Nat.mod_eq_of_lt hv]

/-- Numeric bounds for the fields stored in the 40-byte GIF info block. -/
def GifInfoBounds (h : GifInfo) : Prop :=
  h.outputSize < 18446744073709551616 ∧
  h.colorOffset < 18446744073709551616 ∧
  h.colorEntries < 18446744073709551616 ∧
  h.dataOffset < 18446744073709551616 ∧
  h.width < 65536 ∧ h.height < 65536 ∧
  h.minCodeSize < 256 ∧ h.transparentIndex < 256 ∧
  h.hasTransparent < 256 ∧ h.interlaced < 256

/-- Load a `u8` from `.ptr b off`. -/
theorem gif_load_u8 (m : Mem) (b off v : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 1 ≤ blk.length)
    (hv : byteAt blk off = v) :
    load m (.int ⟨8, false⟩) (.ptr b off) = .ok (.int ⟨8, false⟩ v) := by
  have hbytes : IntTy.bytes ⟨8, false⟩ = 1 := rfl
  have hsz : (Ty.int ⟨8, false⟩).size = 1 := rfl
  simp only [load, readBytes, hm, hsz, hbytes]
  rw [ite_eq_left ho]
  simp [decodeLE_take_one_drop blk off (by omega), hv]

/-- Load a `u16` from `.ptr b off` given its encoded slice. -/
theorem gif_load_u16 (m : Mem) (b off v : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 2 ≤ blk.length)
    (hsl : (blk.drop off).take 2 = encodeLE 2 v) (hv : v < 65536) :
    load m (.int ⟨16, false⟩) (.ptr b off) = .ok (.int ⟨16, false⟩ v) := by
  have hbytes : IntTy.bytes ⟨16, false⟩ = 2 := rfl
  have hsz : (Ty.int ⟨16, false⟩).size = 2 := rfl
  simp only [load, readBytes, hm, hsz, hbytes]
  rw [ite_eq_left ho]
  rw [hsl]
  simp [decodeLE_encodeLE, Nat.mod_eq_of_lt hv]

/-- Load a `u64` from `.ptr b off` given its encoded slice. -/
theorem gif_load_u64 (m : Mem) (b off v : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 8 ≤ blk.length)
    (hsl : (blk.drop off).take 8 = encodeLE 8 v) (hv : v < 18446744073709551616) :
    load m (.int ⟨64, false⟩) (.ptr b off) = .ok (.int ⟨64, false⟩ v) := by
  have hbytes : IntTy.bytes ⟨64, false⟩ = 8 := rfl
  have hsz : (Ty.int ⟨64, false⟩).size = 8 := rfl
  simp only [load, readBytes, hm, hsz, hbytes]
  rw [ite_eq_left ho]
  rw [hsl]
  simp [decodeLE_encodeLE, Nat.mod_eq_of_lt hv]

/-- Store a `u8` into an arbitrary-length block. -/
theorem gif_store_u8 (m : Mem) (b : Nat) (obl : List UInt8) (hm : m b = some obl)
    (off v : Nat) (ho : off + 1 ≤ obl.length) (hv : v < 256) :
    store m (.int ⟨8, false⟩) (.ptr b off) (.int ⟨8, false⟩ v) =
      .ok (m.upd b (obl.take off ++ encodeLE 1 v ++ obl.drop (off + 1))) := by
  have hbytes : IntTy.bytes ⟨8, false⟩ = 1 := rfl
  have hlen : (encodeLE 1 v).length = 1 := encodeLE_length 1 v
  simp only [store, writeBytes, hm, hbytes, hlen]
  rw [ite_eq_left ho]
  simp

private theorem gif_take_append_single_drop {α : Type} (l : List α) (i : Nat)
    (a : α) (hi : i < l.length) :
    l.take i ++ [a] ++ l.drop (i + 1) = l.set i a := by
  induction l generalizing i with
  | nil => cases hi
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ k =>
          have hk : k < xs.length := by simpa using hi
          simp [ih k hk, List.set_cons_succ]

/-- Store a `u8` as a list `set` (used for the four output byte stores). -/
theorem gif_store_u8_set (m : Mem) (b : Nat) (obl : List UInt8) (hm : m b = some obl)
    (off v : Nat) (ho : off < obl.length) (hv : v < 256) :
    store m (.int ⟨8, false⟩) (.ptr b off) (.int ⟨8, false⟩ v) =
      .ok (m.upd b (obl.set off v.toUInt8)) := by
  rw [gif_store_u8 m b obl hm off v (by omega) hv]
  have hblock : obl.take off ++ encodeLE 1 v ++ obl.drop (off + 1) =
      obl.set off v.toUInt8 := by
    rw [show encodeLE 1 v = [v.toUInt8] by
      simp [encodeLE, Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hv]]
    exact gif_take_append_single_drop obl off v.toUInt8 ho
  rw [hblock]

/-- Store a `u16` into an arbitrary-length block. -/
theorem gif_store_u16 (m : Mem) (b : Nat) (obl : List UInt8) (hm : m b = some obl)
    (off v : Nat) (ho : off + 2 ≤ obl.length) (hv : v < 65536) :
    store m (.int ⟨16, false⟩) (.ptr b off) (.int ⟨16, false⟩ v) =
      .ok (m.upd b (obl.take off ++ encodeLE 2 v ++ obl.drop (off + 2))) := by
  have hbytes : IntTy.bytes ⟨16, false⟩ = 2 := rfl
  have hlen : (encodeLE 2 v).length = 2 := encodeLE_length 2 v
  simp only [store, writeBytes, hm, hbytes, hlen]
  rw [ite_eq_left ho]
  simp

/-- Store a `u64` into an arbitrary-length block. -/
theorem gif_store_u64 (m : Mem) (b : Nat) (obl : List UInt8) (hm : m b = some obl)
    (off v : Nat) (ho : off + 8 ≤ obl.length) (hv : v < 18446744073709551616) :
    store m (.int ⟨64, false⟩) (.ptr b off) (.int ⟨64, false⟩ v) =
      .ok (m.upd b (obl.take off ++ encodeLE 8 v ++ obl.drop (off + 8))) := by
  have hbytes : IntTy.bytes ⟨64, false⟩ = 8 := rfl
  have hlen : (encodeLE 8 v).length = 8 := encodeLE_length 8 v
  simp only [store, writeBytes, hm, hbytes, hlen]
  rw [ite_eq_left ho]
  simp

/-- Fixed dictionary/stack block byte sizes. -/
def gifPrefixSize : Nat := 8192
def gifSuffixSize : Nat := 4096
def gifStackSize : Nat := 4096

/-! ### Dictionary and stack memory invariants -/

/-- Prefix table bytes agree with the prefix values at every live index. -/
def GifPrefixMem (blk : List UInt8) (vals : List Nat) : Prop :=
  blk.length = gifPrefixSize ∧ vals.length ≤ 4096 ∧
    ∀ j, j < vals.length →
      (blk.drop (2 * j)).take 2 = encodeLE 2 (vals.getD j 0) ∧
      vals.getD j 0 < 65536

/-- Suffix table bytes agree with the suffix byte values at every live index. -/
def GifSuffixMem (blk : List UInt8) (vals : List UInt8) : Prop :=
  blk.length = gifSuffixSize ∧ vals.length ≤ 4096 ∧
    ∀ j, j < vals.length → byteAt blk j = (vals.getD j 0).toNat

/-- Stack bytes below `stk.length` equal the reverse of the LIFO stack. -/
def GifStackMem (blk : List UInt8) (stk : List UInt8) : Prop :=
  blk.length = gifStackSize ∧ stk.length ≤ 4096 ∧
    ∀ j, j < stk.length → byteAt blk j = (stk.reverse.getD j 0).toNat

private theorem gif_getD_append_lt {α : Type} (l l' : List α) (d : α) {j : Nat}
    (hj : j < l.length) : (l ++ l').getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append]
  simp [hj]

private theorem gif_getD_append_at {α : Type} (l l' : List α) (d : α) :
    (l ++ l').getD l.length d = l'.getD 0 d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append]
  simp

private theorem gif_getD_take_lt {α : Type} (l : List α) (d : α) {j k : Nat}
    (h : j < k) : (l.take k).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  simp [h]

private theorem gif_take_drop_append {α : Type} (a b : List α) {i k : Nat}
    (h : i + k ≤ a.length) :
    ((a ++ b).drop i).take k = (a.drop i).take k := by
  have hia : i ≤ a.length := by omega
  rw [List.drop_append_of_le_length hia]
  have hk : k ≤ (a.drop i).length := by
    simp [List.length_drop]
    omega
  rw [List.take_append_of_le_length hk]

private theorem gif_drop_take_take {α : Type} (l : List α) {i k off : Nat}
    (h : i + k ≤ off) :
    ((l.take off).drop i).take k = (l.drop i).take k := by
  rw [List.drop_take, List.take_take]
  have hmin : min k (off - i) = k := by omega
  rw [hmin]

private theorem gif_byteAt_append_lt (a b : List UInt8) {j : Nat}
    (hj : j < a.length) : byteAt (a ++ b) j = byteAt a j := by
  unfold byteAt
  rw [gif_getD_append_lt a b 0 hj]

private theorem gif_byteAt_encode1_head (v : Nat) (rest : List UInt8) (hv : v < 256) :
    byteAt (encodeLE 1 v ++ rest) 0 = v := by
  unfold byteAt
  rw [gif_getD_append_lt (encodeLE 1 v) rest 0 (by simp [encodeLE_length])]
  simp [encodeLE, Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hv]

private theorem gif_byteAt_take_lt (blk : List UInt8) {j k : Nat} (hj : j < k) :
    byteAt (blk.take k) j = byteAt blk j := by
  unfold byteAt
  rw [gif_getD_take_lt blk 0 hj]

theorem gifPrefixMem_append_store (blk : List UInt8) (vals : List Nat) (v len : Nat)
    (hm : GifPrefixMem blk vals) (hlen : vals.length = len) (hlt : len < 4096)
    (hv : v < 65536) :
    GifPrefixMem (blk.take (2 * len) ++ encodeLE 2 v ++ blk.drop (2 * len + 2))
      (vals ++ [v]) := by
  have hblen : blk.length = gifPrefixSize := hm.1
  have h2len : 2 * len ≤ blk.length := by rw [hblen]; simp [gifPrefixSize]; omega
  have htake_len : (blk.take (2 * len)).length = 2 * len := by
    rw [List.length_take, Nat.min_eq_left h2len]
  have hnewlen :
      (blk.take (2 * len) ++ encodeLE 2 v ++ blk.drop (2 * len + 2)).length =
        gifPrefixSize := by
    simp only [List.length_append, htake_len, List.length_drop, encodeLE_length,
      hblen, gifPrefixSize]
    omega
  have hvlen : (vals ++ [v]).length ≤ 4096 := by simp [hlen]; omega
  refine ⟨hnewlen, hvlen, ?_⟩
  intro j hj
  have hj' : j < len + 1 := by simpa [hlen] using hj
  by_cases hjl : j < len
  · have hget : (vals ++ [v]).getD j 0 = vals.getD j 0 :=
      gif_getD_append_lt vals [v] 0 (by omega)
    have hslice :
        ((blk.take (2 * len) ++ encodeLE 2 v ++ blk.drop (2 * len + 2)).drop
          (2 * j)).take 2 = (blk.drop (2 * j)).take 2 := by
      rw [List.append_assoc]
      rw [gif_take_drop_append (blk.take (2 * len))
        (encodeLE 2 v ++ blk.drop (2 * len + 2))
        (by rw [htake_len]; omega)]
      exact gif_drop_take_take blk (by omega)
    have hold := hm.2.2 j (by omega)
    exact ⟨by rw [hslice, hold.1, hget], by rw [hget]; exact hold.2⟩
  · have hjeq : j = len := by omega
    subst j
    have hget : (vals ++ [v]).getD len 0 = v := by
      rw [← hlen]
      rw [gif_getD_append_at vals [v] 0]
      simp
    refine ⟨?_, by rw [hget]; exact hv⟩
    rw [hget]
    rw [List.append_assoc]
    have hdrop :
        (blk.take (2 * len) ++ (encodeLE 2 v ++ blk.drop (2 * len + 2))).drop
          (2 * len) = encodeLE 2 v ++ blk.drop (2 * len + 2) := by
      have h := List.drop_left (l₁ := blk.take (2 * len))
        (l₂ := encodeLE 2 v ++ blk.drop (2 * len + 2))
      rwa [htake_len] at h
    rw [hdrop]
    have htake : (encodeLE 2 v ++ blk.drop (2 * len + 2)).take 2 = encodeLE 2 v := by
      have h := List.take_left (l₁ := encodeLE 2 v) (l₂ := blk.drop (2 * len + 2))
      rwa [encodeLE_length 2 v] at h
    exact htake

theorem gifSuffixMem_append_store (blk : List UInt8) (vals : List UInt8) (v len : Nat)
    (hm : GifSuffixMem blk vals) (hlen : vals.length = len) (hlt : len < 4096)
    (hv : v < 256) :
    GifSuffixMem (blk.take len ++ encodeLE 1 v ++ blk.drop (len + 1))
      (vals ++ [v.toUInt8]) := by
  have hblen : blk.length = gifSuffixSize := hm.1
  have hle : len ≤ blk.length := by rw [hblen]; simp [gifSuffixSize]; omega
  have htake_len : (blk.take len).length = len := by
    rw [List.length_take, Nat.min_eq_left hle]
  have hnewlen :
      (blk.take len ++ encodeLE 1 v ++ blk.drop (len + 1)).length =
        gifSuffixSize := by
    simp only [List.length_append, htake_len, List.length_drop, encodeLE_length,
      hblen, gifSuffixSize]
    omega
  have hvlen : (vals ++ [v.toUInt8]).length ≤ 4096 := by simp [hlen]; omega
  refine ⟨hnewlen, hvlen, ?_⟩
  intro j hj
  have hj' : j < len + 1 := by simpa [hlen] using hj
  by_cases hjl : j < len
  · have hget : (vals ++ [v.toUInt8]).getD j 0 = vals.getD j 0 :=
      gif_getD_append_lt vals [v.toUInt8] 0 (by omega)
    rw [hget]
    have hbyte :
        byteAt (blk.take len ++ encodeLE 1 v ++ blk.drop (len + 1)) j =
          byteAt blk j := by
      rw [List.append_assoc]
      rw [gif_byteAt_append_lt (blk.take len) (encodeLE 1 v ++ blk.drop (len + 1))
        (by rw [htake_len]; omega)]
      rw [gif_byteAt_take_lt blk (by omega)]
    rw [hbyte]
    exact hm.2.2 j (by omega)
  · have hjeq : j = len := by omega
    subst j
    have hget : (vals ++ [v.toUInt8]).getD len 0 = v.toUInt8 := by
      rw [← hlen]
      rw [gif_getD_append_at vals [v.toUInt8] 0]
      simp
    rw [hget]
    have hbyte :
        byteAt (blk.take len ++ encodeLE 1 v ++ blk.drop (len + 1)) len = v := by
      have hhead := gif_byteAt_encode1_head v (blk.drop (len + 1)) hv
      rw [List.append_assoc]
      have h' : (blk.take len ++ (encodeLE 1 v ++ blk.drop (len + 1))).getD len 0 =
          (encodeLE 1 v ++ blk.drop (len + 1)).getD 0 0 := by
        have h := gif_getD_append_at (blk.take len) (encodeLE 1 v ++ blk.drop (len + 1)) 0
        rwa [htake_len] at h
      unfold byteAt
      rw [h']
      exact hhead
    rw [hbyte]
    simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem gifStackMem_push (blk : List UInt8) (stk : List UInt8) (v len : Nat)
    (hm : GifStackMem blk stk) (hlen : stk.length = len) (hlt : len < 4096)
    (hv : v < 256) :
    GifStackMem (blk.take len ++ encodeLE 1 v ++ blk.drop (len + 1))
      (v.toUInt8 :: stk) := by
  have hblen : blk.length = gifStackSize := hm.1
  have hle : len ≤ blk.length := by rw [hblen]; simp [gifStackSize]; omega
  have htake_len : (blk.take len).length = len := by
    rw [List.length_take, Nat.min_eq_left hle]
  have hnewlen :
      (blk.take len ++ encodeLE 1 v ++ blk.drop (len + 1)).length =
        gifStackSize := by
    simp only [List.length_append, htake_len, List.length_drop, encodeLE_length,
      hblen, gifStackSize]
    omega
  have hvlen : (v.toUInt8 :: stk).length ≤ 4096 := by simp [hlen]; omega
  refine ⟨hnewlen, hvlen, ?_⟩
  intro j hj
  have hj' : j < len + 1 := by simpa [hlen] using hj
  by_cases hjl : j < len
  · have hrev : (v.toUInt8 :: stk).reverse.getD j 0 = stk.reverse.getD j 0 := by
      rw [List.reverse_cons]
      exact gif_getD_append_lt stk.reverse [v.toUInt8] 0 (by simp [hlen]; omega)
    rw [hrev]
    have hbyte :
        byteAt (blk.take len ++ encodeLE 1 v ++ blk.drop (len + 1)) j =
          byteAt blk j := by
      rw [List.append_assoc]
      rw [gif_byteAt_append_lt (blk.take len) (encodeLE 1 v ++ blk.drop (len + 1))
        (by rw [htake_len]; omega)]
      rw [gif_byteAt_take_lt blk (by omega)]
    rw [hbyte]
    exact hm.2.2 j (by omega)
  · have hjeq : j = len := by omega
    subst j
    have hrev : (((v.toUInt8 :: stk).reverse.getD len 0).toNat) = v := by
      rw [← hlen, List.reverse_cons]
      have hlr : stk.reverse.length = stk.length := List.length_reverse
      rw [← hlr, gif_getD_append_at stk.reverse [v.toUInt8] 0]
      simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hv]
    rw [hrev]
    have hbyte :
        byteAt (blk.take len ++ encodeLE 1 v ++ blk.drop (len + 1)) len = v := by
      have hhead := gif_byteAt_encode1_head v (blk.drop (len + 1)) hv
      rw [List.append_assoc]
      have h' : (blk.take len ++ (encodeLE 1 v ++ blk.drop (len + 1))).getD len 0 =
          (encodeLE 1 v ++ blk.drop (len + 1)).getD 0 0 := by
        have h := gif_getD_append_at (blk.take len) (encodeLE 1 v ++ blk.drop (len + 1)) 0
        rwa [htake_len] at h
      unfold byteAt
      rw [h']
      exact hhead
    exact hbyte

theorem gifStackMem_pop (blk : List UInt8) (x : UInt8) (rest : List UInt8)
    (hm : GifStackMem blk (x :: rest)) :
    GifStackMem blk rest ∧ byteAt blk rest.length = x.toNat := by
  have hlen : (x :: rest).length ≤ 4096 := hm.2.1
  have hblen : blk.length = gifStackSize := hm.1
  have hrev : (x :: rest).reverse = rest.reverse ++ [x] := List.reverse_cons
  refine ⟨⟨hblen, by simp at hlen; omega, ?_⟩, ?_⟩
  · intro j hj
    have hmem := hm.2.2 j (by simp; omega)
    rw [hrev] at hmem
    rw [hmem]
    have hlt : j < rest.reverse.length := by simpa using hj
    rw [gif_getD_append_lt rest.reverse [x] 0 hlt]
  · have hmem := hm.2.2 rest.length (by simp)
    rw [hrev] at hmem
    rw [hmem]
    have hlr : rest.reverse.length = rest.length := List.length_reverse
    rw [← hlr, gif_getD_append_at rest.reverse [x] 0]
    simp
/-! ### Named loop bodies (definitionally equal to `Gen.ni_gif_decode_into_*`) -/

def gifDecodeLoop0Body : Stmt :=
  (.ite (.land (.bin .lt (some ⟨32,false⟩) (.var 37) (.const (.int ⟨32,false⟩ 3))) (.bin .lt (some ⟨64,false⟩) (.bin .add (some ⟨64,false⟩) (.var 34) (.cast ⟨64,false⟩ (.var 37))) (.var 2))) (.set 36 (.cast ⟨32,false⟩ (.bin .bor (some ⟨32,false⟩) (.cast ⟨32,false⟩ (.var 36)) (.cast ⟨32,false⟩ (.bin .shl (some ⟨32,false⟩) (.cast ⟨32,false⟩ (.load (.int ⟨8,false⟩) (.index (.var 1) (.bin .add (some ⟨64,false⟩) (.var 34) (.cast ⟨64,false⟩ (.var 37))) 1))) (.bin .mul (some ⟨32,false⟩) (.const (.int ⟨32,false⟩ 8)) (.var 37))))))) .brk)

def gifDecodeLoop0Step : Stmt :=
  (.set 37 (.cast ⟨32,false⟩ (.bin .add (some ⟨32,false⟩) (.cast ⟨32,false⟩ (.var 37)) (.const (.int ⟨32,false⟩ 1)))))

def gifDecodeLoop1Body : Stmt :=
  (.ite (.bin .ge (some ⟨32,true⟩) (.cast ⟨32,true⟩ (.var 30)) (.cast ⟨32,true⟩ (.var 23))) (.seq (.ite (.lor (.bin .ge (some ⟨32,true⟩) (.cast ⟨32,true⟩ (.var 30)) (.cast ⟨32,true⟩ (.var 25))) (.bin .ge (some ⟨64,false⟩) (.var 32) (.cast ⟨64,false⟩ (.const (.int ⟨32,false⟩ 4096))))) (.ret (some (.const (.int ⟨32,true⟩ 15)))) .skip) (.seq (.store (.int ⟨8,false⟩) (.index (.var 8) (.var 32) 1) (.load (.int ⟨8,false⟩) (.index (.var 7) (.var 30) 1))) (.seq (.set 32 (.bin .add (some ⟨64,false⟩) (.var 32) (.cast ⟨64,false⟩ (.const (.int ⟨32,false⟩ 1))))) (.set 30 (.load (.int ⟨16,false⟩) (.index (.var 6) (.var 30) 2)))))) .brk)

def gifDecodeLoop1Step : Stmt :=
  .skip

def gifDecodeLoop2Body : Stmt :=
  (.ite (.land (.bin .lt (some ⟨32,false⟩) (.var 18) (.const (.int ⟨32,false⟩ 4))) (.bin .ge (some ⟨32,false⟩) (.var 17) (.var 15))) (.seq (.set 18 (.cast ⟨32,false⟩ (.bin .add (some ⟨32,false⟩) (.cast ⟨32,false⟩ (.var 18)) (.const (.int ⟨32,false⟩ 1))))) (.seq (.ite (.bin .ge (some ⟨32,false⟩) (.var 18) (.const (.int ⟨32,false⟩ 4))) .brk .skip) (.set 17 (.cond (.bin .eq (some ⟨32,false⟩) (.var 18) (.const (.int ⟨32,false⟩ 1))) (.const (.int ⟨32,false⟩ 4)) (.cond (.bin .eq (some ⟨32,false⟩) (.var 18) (.const (.int ⟨32,false⟩ 2))) (.const (.int ⟨32,false⟩ 2)) (.const (.int ⟨32,false⟩ 1))))))) .brk)

def gifDecodeLoop2Step : Stmt :=
  .skip

theorem gifDecodeLoop0_eq :
    Gen.ni_gif_decode_into_loop0 = .loop gifDecodeLoop0Body gifDecodeLoop0Step := rfl

theorem gifDecodeLoop1_eq :
    Gen.ni_gif_decode_into_loop1 = .loop gifDecodeLoop1Body gifDecodeLoop1Step := rfl

theorem gifDecodeLoop2_eq :
    Gen.ni_gif_decode_into_loop2 = .loop gifDecodeLoop2Body gifDecodeLoop2Step := rfl

def gifDecodeLoop3Body : Stmt :=
  match Gen.ni_gif_decode_into_loop3 with
  | .loop b _ => b
  | _ => .skip

def gifDecodeLoop3Step : Stmt :=
  match Gen.ni_gif_decode_into_loop3 with
  | .loop _ s => s
  | _ => .skip

theorem gifDecodeLoop3_eq :
    Gen.ni_gif_decode_into_loop3 = .loop gifDecodeLoop3Body gifDecodeLoop3Step := rfl

end NANO.C.Proofs
