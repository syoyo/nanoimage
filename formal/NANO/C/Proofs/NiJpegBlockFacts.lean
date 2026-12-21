/-
  Small list/wrapping facts used to connect the JPEG block spec to the
  concrete zero/DC/AC/IDCT stages.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegAcSpec
import NANO.C.Proofs.NiJpegBlockWords
import NANO.C.Proofs.NiJpegBlockIdct

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

theorem jpegWrapI16_idem (x : Int) :
    jpegWrapI16 (jpegWrapI16 x) = jpegWrapI16 x := by
  rw [jpegWrapI16_eq_toInt_wrap, jpegWrapI16_wrap, ← jpegWrapI16_eq_toInt_wrap]

theorem jpegWrapI16_zero : jpegWrapI16 (0 : Int) = 0 := by
  rw [jpegWrapI16_eq_toInt_wrap]
  have hw : IntTy.wrap (⟨16, true⟩ : IntTy) (0 : Int) = 0 := by
    simp [IntTy.wrap, IntTy.modulus]
  rw [hw]
  simp [IntTy.toInt, IntTy.modulus, IntTy.width, IntTy.signed]

theorem list_getD_set_eq {α : Type} [Inhabited α] (l : List α) (i : Nat) (v d : α)
    (hi : i < l.length) : (l.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  simp [hi]

theorem list_getD_set_ne {α : Type} [Inhabited α] (l : List α) (i j : Nat) (v d : α)
    (h : j ≠ i) : (l.set i v).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  have hji : i ≠ j := by omega
  rw [if_neg hji]

def jpegZeroedBlocks (dj : DJ) (base : Nat) : List Int :=
  (List.range 64).foldl (fun b k => b.set (base + k) 0) dj.blocks

def jpegZeroDJ (dj : DJ) (base : Nat) : DJ :=
  { dj with blocks := jpegZeroedBlocks dj base }

@[simp] theorem jpegZeroDJ_blocks (dj : DJ) (base : Nat) :
    (jpegZeroDJ dj base).blocks = jpegZeroedBlocks dj base := by
  simp [jpegZeroDJ]

@[simp] theorem jpegZeroDJ_dec (dj : DJ) (base : Nat) :
    (jpegZeroDJ dj base).dec = dj.dec := by
  simp [jpegZeroDJ]

@[simp] theorem jpegZeroDJ_br (dj : DJ) (base : Nat) :
    (jpegZeroDJ dj base).br = dj.br := by
  simp [jpegZeroDJ]

theorem foldl_set_length (l : List Nat) (b : List Int) (base : Nat) :
    (l.foldl (fun b k => b.set (base + k) 0) b).length = b.length := by
  induction l generalizing b with
  | nil => rfl
  | cons k l ih =>
      rw [List.foldl_cons, ih, List.length_set]

theorem jpegZeroedBlocks_length (dj : DJ) (base : Nat) :
    (jpegZeroedBlocks dj base).length = dj.blocks.length := by
  simpa [jpegZeroedBlocks] using foldl_set_length (List.range 64) dj.blocks base

/-- Every entry of a block range is already its own signed i16 wrap. -/
def JpegRangeWrapped (ws : List Int) (base : Nat) : Prop :=
  ∀ i, i < 64 → ws.getD (base + i) 0 = jpegWrapI16 (ws.getD (base + i) 0)

theorem jpegRangeWrapped_set (ws : List Int) (base : Nat)
    (hlen : base + 64 ≤ ws.length) (hw : JpegRangeWrapped ws base)
    (z : Nat) (hz : z < 64) (w : Int) :
    JpegRangeWrapped (ws.set (base + z) (jpegWrapI16 w)) base := by
  intro i hi
  by_cases hzi : i = z
  · subst i
    have hlt : base + z < ws.length := by omega
    rw [list_getD_set_eq ws (base + z) (jpegWrapI16 w) 0 hlt]
    exact (jpegWrapI16_idem w).symm
  · have hne : base + i ≠ base + z := by omega
    rw [list_getD_set_ne ws (base + z) (base + i) (jpegWrapI16 w) 0 hne]
    exact hw i hi

theorem list_getD_set_eq_default {α : Type} [Inhabited α] (l : List α) (i : Nat) (v d : α) :
    (l.set i v).getD i d = if i < l.length then v else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i < l.length <;> simp [h]

theorem jpegZeroAt_below (ws : List Int) (a d j : Nat) (hj : j < a) :
    (jpegZeroAt ws a d).getD j 0 = ws.getD j 0 := by
  induction d generalizing ws a with
  | zero => rfl
  | succ d ih =>
      change (jpegZeroAt (ws.set a 0) (a + 1) d).getD j 0 = ws.getD j 0
      rw [ih (ws.set a 0) (a + 1) (by omega)]
      exact list_getD_set_ne ws a j 0 0 (by omega)

theorem jpegZeroAt_range (ws : List Int) (a d j : Nat) (hj1 : a ≤ j) (hj2 : j < a + d) :
    (jpegZeroAt ws a d).getD j 0 = 0 := by
  induction d generalizing ws a with
  | zero => omega
  | succ d ih =>
      by_cases hja : j = a
      · subst j
        change (jpegZeroAt (ws.set a 0) (a + 1) d).getD a 0 = 0
        rw [jpegZeroAt_below (ws.set a 0) (a + 1) d a (by omega)]
        rw [list_getD_set_eq_default]
        by_cases h : a < ws.length <;> simp [h]
      · have hgt : a + 1 ≤ j := by omega
        change (jpegZeroAt (ws.set a 0) (a + 1) d).getD j 0 = 0
        exact ih (ws.set a 0) (a + 1) hgt (by omega)

theorem jpegZeroedBlocks_range_getD_zero (dj : DJ) (base : Nat) (i : Nat) (hi : i < 64) :
    (jpegZeroedBlocks dj base).getD (base + i) 0 = 0 := by
  have hfold := jpegZeroAt_eq_foldl dj.blocks base 64
  have hz : (jpegZeroedBlocks dj base) = jpegZeroAt dj.blocks base 64 := by
    rw [jpegZeroedBlocks, hfold]
  rw [hz]
  exact jpegZeroAt_range dj.blocks base 64 (base + i) (by omega) (by omega)

theorem jpegZeroedBlocks_wrapped (dj : DJ) (base : Nat) :
    JpegRangeWrapped (jpegZeroedBlocks dj base) base := by
  intro i hi
  rw [jpegZeroedBlocks_range_getD_zero dj base i hi, jpegWrapI16_zero]

theorem jpegPatch_getD (buf out : List UInt8) (off i : Nat)
    (ho : off + out.length ≤ buf.length) :
    (jpegPatch buf off out).getD i 0 =
      if off ≤ i ∧ i < off + out.length then out.getD (i - off) 0 else buf.getD i 0 := by
  unfold jpegPatch
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_drop,
    List.getElem?_take, List.length_take, List.length_append]
  by_cases hi1 : i < off
  · have hi3 : i < off + out.length := by omega
    have hnot : ¬ (off ≤ i ∧ i < off + out.length) := by omega
    have hmin : min off buf.length = off := Nat.min_eq_left (by omega : off ≤ buf.length)
    simp [hi1, hi3, hnot, hmin]
  · by_cases hi2 : i < off + out.length
    · have hle : off ≤ i := by omega
      have h1 : i - min off buf.length < out.length := by
        rw [Nat.min_eq_left (by omega : off ≤ buf.length)]; omega
      have h2 : ¬ i < min off buf.length := by
        rw [Nat.min_eq_left (by omega : off ≤ buf.length)]; omega
      simp [hi1, hi2, hle, h1, h2, Nat.min_eq_left (by omega : off ≤ buf.length)]
    · have hnot : ¬ (off ≤ i ∧ i < off + out.length) := by omega
      have hmin : min off buf.length = off := Nat.min_eq_left (by omega : off ≤ buf.length)
      have hnotout : ¬ i - off < out.length := by omega
      have hidx : off + out.length + (i - (off + out.length)) = i := by omega
      simp [hi1, hi2, hnot, hnotout, hmin, hidx]

theorem foldl_range_set_length_u8 (buf out : List UInt8) (base N : Nat) :
    ((List.range N).foldl (fun b k => b.set (base + k) (out.getD k 0)) buf).length =
      buf.length := by
  induction N generalizing buf with
  | zero => rfl
  | succ N ih =>
      rw [List.range_succ, List.foldl_append]
      change (((List.range N).foldl (fun b k => b.set (base + k) (out.getD k 0)) buf).set
        (base + N) (out.getD N 0)).length = buf.length
      rw [List.length_set, ih]

theorem foldl_range_set_getD (buf out : List UInt8) (base N i : Nat)
    (hN : base + N ≤ buf.length) :
    (((List.range N).foldl (fun b k => b.set (base + k) (out.getD k 0)) buf).getD i 0) =
      if base ≤ i ∧ i < base + N then out.getD (i - base) 0 else buf.getD i 0 := by
  induction N generalizing buf with
  | zero => simp
  | succ N ih =>
      have hNle : base + N ≤ buf.length := by omega
      have ih' := ih buf hNle
      rw [List.range_succ, List.foldl_append]
      change ((((List.range N).foldl (fun b k => b.set (base + k) (out.getD k 0)) buf).set
        (base + N) (out.getD N 0)).getD i 0) = _
      have hprevlen := foldl_range_set_length_u8 buf out base N
      by_cases hitarget : i = base + N
      · subst i
        have hlt : base + N <
            ((List.range N).foldl (fun b k => b.set (base + k) (out.getD k 0)) buf).length := by
          rw [hprevlen]; omega
        rw [list_getD_set_eq _ (base + N) (out.getD N 0) 0 hlt]
        have hcond : base ≤ base + N ∧ base + N < base + (N + 1) := by omega
        rw [if_pos hcond, show base + N - base = N by omega]
      · have hne : i ≠ base + N := hitarget
        rw [list_getD_set_ne _ (base + N) i (out.getD N 0) 0 hne, ih']
        by_cases hcond : base ≤ i ∧ i < base + N
        · have hcond' : base ≤ i ∧ i < base + (N + 1) := by omega
          rw [if_pos hcond, if_pos hcond']
        · by_cases hcond' : base ≤ i ∧ i < base + (N + 1)
          · omega
          · rw [if_neg hcond, if_neg hcond']

theorem dec_foldl_eq_patch (dec out : List UInt8) (base : Nat)
    (hout : out.length = 64) (hlen : base + 64 ≤ dec.length) :
    (List.range 64).foldl (fun b i => b.set (base + i) (out.getD i 0)) dec =
      jpegPatch dec base out := by
  generalize hl : ((List.range 64).foldl (fun b i => b.set (base + i) (out.getD i 0)) dec) = l
  have hllen : l.length = dec.length := by
    rw [← hl]
    exact foldl_range_set_length_u8 dec out base 64
  have hgetl : ∀ i, i < l.length →
      l.getD i 0 = if base ≤ i ∧ i < base + 64 then out.getD (i - base) 0 else dec.getD i 0 := by
    intro i hi
    rw [← hl]
    exact foldl_range_set_getD dec out base 64 i hlen
  apply List.ext_getElem
  · rw [hllen, jpegPatch_length dec base out (by rw [hout]; exact hlen)]
  · intro i hi1 hi2
    have h1 : l[i] = l.getD i 0 := (List.getD_eq_getElem (l := l) (d := 0) (n := i) hi1).symm
    have h2 : (jpegPatch dec base out)[i] = (jpegPatch dec base out).getD i 0 :=
      (List.getD_eq_getElem (l := jpegPatch dec base out) (d := 0) (n := i) hi2).symm
    rw [h1, h2, hgetl i hi1, jpegPatch_getD dec out base i (by rw [hout]; exact hlen), hout]

theorem jpegIdctAccIn_congr (inp1 inp2 : List Int)
    (h : ∀ i, i < 64 → inp1.getD i 0 = inp2.getD i 0)
    (u y : Nat) (hu : u < 8) (hy : y < 8) :
    jpegIdctAccIn inp1 u y = jpegIdctAccIn inp2 u y := by
  unfold jpegIdctAccIn
  let f1 : Nat → Int := fun v => jpegC v * inp1.getD (v * 8 + u) 0 * jpegCos v y
  let f2 : Nat → Int := fun v => jpegC v * inp2.getD (v * 8 + u) 0 * jpegCos v y
  have hfg : ∀ v ∈ List.range 8, f1 v = f2 v := by
    intro v hv
    have hv8 : v < 8 := by simpa using hv
    have hidx : v * 8 + u < 64 := by omega
    change jpegC v * inp1.getD (v * 8 + u) 0 * jpegCos v y =
      jpegC v * inp2.getD (v * 8 + u) 0 * jpegCos v y
    rw [h (v * 8 + u) hidx]
  have hfold : ∀ (l : List Nat) (acc : Int), (∀ v ∈ l, f1 v = f2 v) →
      l.foldl (fun a v => a + f1 v) acc = l.foldl (fun a v => a + f2 v) acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons x xs ih =>
        intro acc hl
        rw [List.foldl_cons, List.foldl_cons]
        have hx : f1 x = f2 x := hl x (by simp)
        have hxs : ∀ v ∈ xs, f1 v = f2 v := fun v hv => hl v (by simp [hv])
        rw [hx]
        exact ih (acc + f2 x) hxs
  exact hfold (List.range 8) 0 hfg

theorem jpegIdctTmpList_congr (inp1 inp2 : List Int)
    (h : ∀ i, i < 64 → inp1.getD i 0 = inp2.getD i 0) :
    jpegIdctTmpList inp1 = jpegIdctTmpList inp2 := by
  apply List.ext_getElem
  · simp [jpegIdctTmpList_length]
  · intro i hi1 hi2
    have hi : i < 64 := by simpa [jpegIdctTmpList_length] using hi1
    have hget1 : (jpegIdctTmpList inp1)[i] = (jpegIdctTmpList inp1).getD i 0 :=
      (List.getD_eq_getElem _ _ hi1).symm
    have hget2 : (jpegIdctTmpList inp2)[i] = (jpegIdctTmpList inp2).getD i 0 :=
      (List.getD_eq_getElem _ _ hi2).symm
    calc
      (jpegIdctTmpList inp1)[i] = (jpegIdctTmpList inp1).getD i 0 := hget1
      _ = jpegAshr (jpegIdctAccIn inp1 (i / 8) (i % 8)) 12 :=
        jpegIdctTmpList_getD inp1 i hi
      _ = jpegAshr (jpegIdctAccIn inp2 (i / 8) (i % 8)) 12 := by
        rw [jpegIdctAccIn_congr inp1 inp2 h (i / 8) (i % 8) (by omega) (by omega)]
      _ = (jpegIdctTmpList inp2).getD i 0 := (jpegIdctTmpList_getD inp2 i hi).symm
      _ = (jpegIdctTmpList inp2)[i] := hget2.symm

theorem jpegIdct_congr (inp1 inp2 : List Int)
    (h : ∀ i, i < 64 → inp1.getD i 0 = inp2.getD i 0) :
    jpegIdct inp1 = jpegIdct inp2 := by
  have htmp := jpegIdctTmpList_congr inp1 inp2 h
  simp [jpegIdct, htmp]

theorem jpegWords16_eq_range_getD (ws : List Int) (base : Nat)
    (hlen : base + 64 ≤ ws.length) (hw : JpegRangeWrapped ws base) :
    jpegWords16 (jpegBlockWordsBytes ws) (base * 2) =
      (List.range 64).map (fun i => ws.getD (base + i) 0) := by
  apply List.ext_getElem
  · simp [jpegWords16_length]
  · intro i hi1 hi2
    have hi : i < 64 := by simpa [jpegWords16_length] using hi1
    have hL : (jpegWords16 (jpegBlockWordsBytes ws) (base * 2))[i] =
        (jpegWords16 (jpegBlockWordsBytes ws) (base * 2)).getD i 0 :=
      (List.getD_eq_getElem _ _ hi1).symm
    have hget := jpegWords16_jpegBlockWordsBytes_getD ws base i hi hlen
    have hR : ((List.range 64).map (fun i => ws.getD (base + i) 0))[i] =
        ws.getD (base + i) 0 := by
      simp [List.getElem_map, hi]
    calc
      (jpegWords16 (jpegBlockWordsBytes ws) (base * 2))[i] =
          (jpegWords16 (jpegBlockWordsBytes ws) (base * 2)).getD i 0 := hL
      _ = jpegWrapI16 (ws.getD (base + i) 0) := hget
      _ = ws.getD (base + i) 0 := (hw i hi).symm
      _ = ((List.range 64).map (fun i => ws.getD (base + i) 0))[i] := hR.symm

theorem jpegZeroedBlocks_eq_foldl (dj : DJ) (base : Nat) :
    jpegZeroedBlocks dj base =
      (List.range 64).foldl (fun b k => b.set (base + k) 0) dj.blocks := rfl

theorem jpegZeroDJ_eq_foldl (dj : DJ) (base : Nat) :
    jpegZeroDJ dj base =
      { dj with blocks :=
        (List.range 64).foldl (fun b k => b.set (base + k) 0) dj.blocks } := by
  rw [jpegZeroDJ, jpegZeroedBlocks_eq_foldl]

attribute [irreducible] jpegZeroedBlocks

end NANO.C.Proofs
