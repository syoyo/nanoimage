import NANO.C.Proofs.NiJpegIdctArith

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- The 64 signed int16 input words starting at byte offset `off`. -/
def jpegWords16 (blk : List UInt8) (off : Nat) : List Int :=
  (List.range 64).map (fun i =>
    IntTy.toInt ⟨16, true⟩ (decodeLE ((blk.drop (off + i * 2)).take 2)))

/-- Little-endian materialization of signed int64 temporary values. -/
def jpegEncodeI64 (xs : List Int) : List UInt8 :=
  xs.flatMap (fun x => encodeLE 8 (IntTy.wrap ⟨64, true⟩ x))

/-- The exact byte update performed by an in-bounds MiniC store. -/
def jpegPatch (buf : List UInt8) (off : Nat) (bs : List UInt8) : List UInt8 :=
  buf.take off ++ bs ++ buf.drop (off + bs.length)

theorem list_foldl_add_shift {α : Type} (l : List α) (a : Int) (f : α → Int) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, List.foldl_cons]
    simp only [zero_add]
    rw [ih (a + f x), ih (f x)]
    omega

theorem jpegWords16_length (blk : List UInt8) (off : Nat) :
    (jpegWords16 blk off).length = 64 := by
  simp [jpegWords16]

theorem jpegWords16_getD (blk : List UInt8) (off i : Nat) (hi : i < 64)
    (hoff : off + i * 2 + 2 ≤ blk.length) :
    (jpegWords16 blk off).getD i 0 =
      IntTy.toInt ⟨16, true⟩ (decodeLE ((blk.drop (off + i * 2)).take 2)) := by
  rw [List.getD_eq_getElem?_getD]
  simp [jpegWords16, hi]

theorem jpegEncodeI64_length (xs : List Int) : (jpegEncodeI64 xs).length = xs.length * 8 := by
  induction xs with
  | nil => simp [jpegEncodeI64]
  | cons x xs ih =>
    simp [jpegEncodeI64, encodeLE_length, ih, Nat.add_mul, Nat.add_comm]

theorem jpegPatch_length (buf : List UInt8) (off : Nat) (bs : List UInt8)
    (h : off + bs.length ≤ buf.length) : (jpegPatch buf off bs).length = buf.length := by
  simp [jpegPatch, List.length_append, List.length_take, List.length_drop]
  omega

/-- First-pass sums are bounded by eight products of magnitude `2^39`. -/
theorem jpegIdctAccIn_bound (inp : List Int) (u y : Nat) (hu : u < 8) (hy : y < 8)
    (hin : ∀ j, j < 64 → -32768 ≤ inp.getD j 0 ∧ inp.getD j 0 ≤ 32767) :
    -(2 : Int) ^ 42 ≤ jpegIdctAccIn inp u y ∧
      jpegIdctAccIn inp u y ≤ (2 : Int) ^ 42 := by
  have hterm : ∀ v ∈ List.range 8,
      -(2 : Int) ^ 39 ≤ jpegC v * inp.getD (v * 8 + u) 0 * jpegCos v y ∧
      jpegC v * inp.getD (v * 8 + u) 0 * jpegCos v y ≤ (2 : Int) ^ 39 := by
    intro v hv
    have hv8 : v < 8 := by simpa using hv
    have hidx : v * 8 + u < 64 := by omega
    have hi := hin (v * 8 + u) hidx
    have hc := jpegC_bound v
    have hco := jpegCos_bound v y
    have hp := idct_prod_bound_general (jpegC v) (inp.getD (v * 8 + u) 0)
      (jpegCos v y) 32768 hc.1 hc.2 hi.1 (by omega) hco.1 hco.2
    norm_num at hp ⊢
    exact hp
  have hfold : ∀ l : List Nat,
      (∀ v ∈ l,
        -(2 : Int) ^ 39 ≤ jpegC v * inp.getD (v * 8 + u) 0 * jpegCos v y ∧
        jpegC v * inp.getD (v * 8 + u) 0 * jpegCos v y ≤ (2 : Int) ^ 39) →
      -(l.length * (2 : Int) ^ 39) ≤ l.foldl
        (fun acc v => acc + jpegC v * inp.getD (v * 8 + u) 0 * jpegCos v y) 0 ∧
      l.foldl (fun acc v => acc + jpegC v * inp.getD (v * 8 + u) 0 * jpegCos v y) 0
        ≤ l.length * (2 : Int) ^ 39 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have ha := h a (by simp)
      have hl := ih (fun v hv => h v (by simp [hv]))
      rw [List.foldl_cons, zero_add,
        list_foldl_add_shift l (jpegC a * inp.getD (a * 8 + u) 0 * jpegCos a y)]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> nlinarith [ha.1, ha.2, hl.1, hl.2]
  have h := hfold (List.range 8) hterm
  norm_num [jpegIdctAccIn] at h ⊢
  exact h

/-- Arithmetic right shift by 12 preserves the first-pass bound. -/
theorem jpegAshr12_bound (x : Int) (h1 : -(2 : Int) ^ 42 ≤ x) (h2 : x ≤ (2 : Int) ^ 42) :
    -(2 : Int) ^ 30 ≤ jpegAshr x 12 ∧ jpegAshr x 12 ≤ (2 : Int) ^ 30 := by
  have hd : 0 < (2 : Int) ^ 12 := by norm_num
  have hlo := Int.ediv_le_ediv hd h1
  have hhi := Int.ediv_le_ediv hd h2
  norm_num [jpegAshr] at hlo hhi ⊢
  exact ⟨hlo, hhi⟩

theorem jpegIdctTmpList_getD (inp : List Int) (i : Nat) (hi : i < 64) :
    (jpegIdctTmpList inp).getD i 0 =
      jpegAshr (jpegIdctAccIn inp (i / 8) (i % 8)) 12 := by
  rw [List.getD_eq_getElem?_getD]
  simp [jpegIdctTmpList, hi]

theorem jpegIdctTmpList_bound (inp : List Int)
    (hin : ∀ j, j < 64 → -32768 ≤ inp.getD j 0 ∧ inp.getD j 0 ≤ 32767) :
    ∀ i, i < 64 → -(2 : Int) ^ 30 ≤ (jpegIdctTmpList inp).getD i 0 ∧
      (jpegIdctTmpList inp).getD i 0 ≤ (2 : Int) ^ 30 := by
  intro i hi
  rw [jpegIdctTmpList_getD inp i hi]
  have hu : i / 8 < 8 := by omega
  have hy : i % 8 < 8 := by omega
  exact jpegAshr12_bound _ (jpegIdctAccIn_bound inp (i / 8) (i % 8) hu hy hin).1
    (jpegIdctAccIn_bound inp (i / 8) (i % 8) hu hy hin).2

/-- Second-pass sums are bounded by eight products of magnitude `2^54`. -/
theorem jpegIdctAccTmp_bound (tmp : List Int) (y x : Nat) (hy : y < 8) (hx : x < 8)
    (htmp : ∀ j, j < 64 → -(2 : Int) ^ 30 ≤ tmp.getD j 0 ∧ tmp.getD j 0 ≤ (2 : Int) ^ 30) :
    -(2 : Int) ^ 57 ≤ jpegIdctAccTmp tmp y x ∧ jpegIdctAccTmp tmp y x ≤ (2 : Int) ^ 57 := by
  have hterm : ∀ u ∈ List.range 8,
      -(2 : Int) ^ 54 ≤ jpegC u * tmp.getD (u * 8 + y) 0 * jpegCos u x ∧
      jpegC u * tmp.getD (u * 8 + y) 0 * jpegCos u x ≤ (2 : Int) ^ 54 := by
    intro u hu
    have hu8 : u < 8 := by simpa using hu
    have hidx : u * 8 + y < 64 := by omega
    have hi := htmp (u * 8 + y) hidx
    have hc := jpegC_bound u
    have hco := jpegCos_bound u x
    have hp := idct_prod_bound_general (jpegC u) (tmp.getD (u * 8 + y) 0)
      (jpegCos u x) ((2 : Int) ^ 30) hc.1 hc.2 hi.1 hi.2 hco.1 hco.2
    norm_num at hp ⊢
    exact hp
  have hfold : ∀ l : List Nat,
      (∀ u ∈ l,
        -(2 : Int) ^ 54 ≤ jpegC u * tmp.getD (u * 8 + y) 0 * jpegCos u x ∧
        jpegC u * tmp.getD (u * 8 + y) 0 * jpegCos u x ≤ (2 : Int) ^ 54) →
      -(l.length * (2 : Int) ^ 54) ≤ l.foldl
        (fun acc u => acc + jpegC u * tmp.getD (u * 8 + y) 0 * jpegCos u x) 0 ∧
      l.foldl (fun acc u => acc + jpegC u * tmp.getD (u * 8 + y) 0 * jpegCos u x) 0
        ≤ l.length * (2 : Int) ^ 54 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have ha := h a (by simp)
      have hl := ih (fun u hu => h u (by simp [hu]))
      rw [List.foldl_cons, zero_add,
        list_foldl_add_shift l (jpegC a * tmp.getD (a * 8 + y) 0 * jpegCos a x)]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> nlinarith [ha.1, ha.2, hl.1, hl.2]
  have h := hfold (List.range 8) hterm
  norm_num [jpegIdctAccTmp] at h ⊢
  exact h

end NANO.C.Proofs
