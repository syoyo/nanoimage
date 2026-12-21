/-
  Block-word byte lemmas for the concrete JPEG block refinement.

  These connect the spec's `jpegBlockWordsBytes`, the machine zero/DC word
  stores, and the IDCT input words `jpegWords16` read at a block base offset.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiJpegDecodeBlock
import NANO.C.Proofs.NiJpegIdctSpec
import NANO.C.Proofs.NiJpegAcSpec

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Front-recursive range zeroing of block words. -/
def jpegZeroAt (ws : List Int) (base n : Nat) : List Int :=
  match n with
  | 0 => ws
  | n + 1 => jpegZeroAt (ws.set base 0) (base + 1) n

theorem jpegZeroAt_eq_foldl (ws : List Int) (base n : Nat) :
    jpegZeroAt ws base n =
      (List.range n).foldl (fun b j => b.set (base + j) 0) ws := by
  induction n generalizing ws base with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ_eq_map]
      change jpegZeroAt (ws.set base 0) (base + 1) n =
        List.foldl (fun b j => b.set (base + j) 0)
          (ws.set (base + 0) 0) (List.map Nat.succ (List.range n))
      rw [List.foldl_map]
      have hfun : (fun (b : List Int) (j : Nat) =>
            b.set (base + Nat.succ j) 0) =
          (fun (b : List Int) (j : Nat) => b.set ((base + 1) + j) 0) := by
        funext b j
        have h : base + (j + 1) = (base + 1) + j := by omega
        rw [h]
      rw [hfun]
      exact ih (ws.set base 0) (base + 1)

/-- The zeroing loop on block words materialized as bytes matches the spec's
    zeroed word list. -/
theorem zblkBytes_eq_jpegBlockWordsBytes (ws : List Int) (base k d : Nat)
    (hlen : base + k + d ≤ ws.length) :
    zblkBytes (jpegBlockWordsBytes ws) base k d =
      jpegBlockWordsBytes (jpegZeroAt ws (base + k) d) := by
  induction d generalizing ws k with
  | zero => rfl
  | succ d ih =>
      have hklt : base + k < ws.length := by omega
      have hp := jpegBlockWordsBytes_patch ws (base + k) hklt 0
      have hwrap0 : jpegWrapI16 (0 : Int) = 0 := by
        simp [jpegWrapI16, jpegFloorDiv]
      have hz : encodeLE 2 (IntTy.wrap ⟨16, true⟩ (0 : Int)) = encodeLE 2 0 := by
        have hw : IntTy.wrap ⟨16, true⟩ (0 : Int) = 0 := by
          simp [IntTy.wrap, IntTy.modulus]
        rw [hw]
      have hp' : jpegPatch (jpegBlockWordsBytes ws) ((base + k) * 2) (encodeLE 2 0) =
          jpegBlockWordsBytes (ws.set (base + k) 0) := by
        simpa [hwrap0, hz] using hp
      rw [show jpegZeroAt ws (base + k) (d + 1) =
          jpegZeroAt (ws.set (base + k) 0) (base + k + 1) d from rfl]
      have hlen' : base + (k + 1) + d ≤ (ws.set (base + k) 0).length := by
        rw [List.length_set]
        omega
      simp only [zblkBytes]
      change zblkBytes (jpegPatch (jpegBlockWordsBytes ws) ((base + k) * 2) (encodeLE 2 0))
          base (k + 1) d = _
      rw [hp']
      exact ih (ws.set (base + k) 0) (k + 1) hlen'

/-- The spec's zeroed block list (foldl over `[0..64)`) is the same as
    `jpegZeroAt` at the block base. -/
theorem jpegZeroAt64_eq_zeroBlock (ws : List Int) (base : Nat) :
    jpegZeroAt ws base 64 =
      (List.range 64).foldl (fun b k => b.set (base + k) 0) ws := by
  rw [jpegZeroAt_eq_foldl]

/-- Patching one DC word using a 16-bit wrapped `dc` value. -/
theorem jpegBlockWordsBytes_patch_dc (ws : List Int) (i : Nat)
    (hi : i < ws.length) (x : Int) (dc : Nat)
    (hdc : IntTy.wrap ⟨16, true⟩ x = dc) :
    jpegPatch (jpegBlockWordsBytes ws) (i * 2) (encodeLE 2 dc) =
      jpegBlockWordsBytes (ws.set i (jpegWrapI16 x)) := by
  rw [← hdc]
  exact jpegBlockWordsBytes_patch ws i hi x

/-- The 64 IDCT input words read from a materialized block at byte offset
    `base*2` are the wrapped block words at indices `base..base+63`. -/
theorem jpegWords16_jpegBlockWordsBytes_getD (ws : List Int) (base i : Nat)
    (hi : i < 64) (hlen : base + 64 ≤ ws.length) :
    (jpegWords16 (jpegBlockWordsBytes ws) (base * 2)).getD i 0 =
      jpegWrapI16 (ws.getD (base + i) 0) := by
  have hoff : base * 2 + i * 2 + 2 ≤ (jpegBlockWordsBytes ws).length := by
    rw [jpegBlockWordsBytes_length]
    omega
  rw [jpegWords16_getD (jpegBlockWordsBytes ws) (base * 2) i hi hoff]
  have hslice : ((jpegBlockWordsBytes ws).drop (base * 2 + i * 2)).take 2 =
      encodeLE 2 (IntTy.wrap ⟨16, true⟩ (ws.getD (base + i) 0)) := by
    have hbeq : base * 2 + i * 2 = (base + i) * 2 := by omega
    rw [hbeq]
    exact jpegBlockWordsBytes_slice ws (base + i) (by omega)
  rw [hslice, decodeLE_encodeLE]
  have hwrapLt : IntTy.wrap ⟨16, true⟩ (ws.getD (base + i) 0) < 65536 := by
    unfold IntTy.wrap IntTy.modulus
    simp only [IntTy.width]
    have h0 : 0 ≤ ws.getD (base + i) 0 % (65536 : Int) :=
      Int.emod_nonneg _ (by norm_num)
    have h1 : ws.getD (base + i) 0 % (65536 : Int) < 65536 :=
      Int.emod_lt_of_pos _ (by norm_num)
    have hto : ((ws.getD (base + i) 0 % (65536 : Int)).toNat : Int) =
        ws.getD (base + i) 0 % (65536 : Int) := Int.toNat_of_nonneg h0
    omega
  rw [show (256 : Nat) ^ 2 = 65536 by norm_num, Nat.mod_eq_of_lt hwrapLt]
  exact (jpegWrapI16_eq_toInt_wrap (ws.getD (base + i) 0)).symm

/-- Little-endian decoding of a block word gives back the wrapped word. -/
theorem decodeLE_encodeLE2 (n : Nat) (hn : n < 65536) :
    decodeLE (encodeLE 2 n) = n := by
  rw [decodeLE_encodeLE, Nat.mod_eq_of_lt hn]

end NANO.C.Proofs
