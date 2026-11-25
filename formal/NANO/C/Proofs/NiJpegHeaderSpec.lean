/-
  Shared low-level helpers for the JPEG header refinements.

  Helper theorems are stated against an arbitrary 3328-byte `ni_jpeg_info`
  block.  Their hypotheses include the exact little-endian slices at the
  fields they inspect; the marker-walk composition supplies those slices from
  its canonical block invariant.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegBrFill

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Exactly `n` bytes from a list of naturals, zero-padded on the right. -/
def jpegBytesPad (n : Nat) (xs : List Nat) : List UInt8 :=
  ((xs.take n ++ List.replicate n 0).take n).map (fun x => (x % 256).toUInt8)

@[simp] theorem jpegBytesPad_length (n : Nat) (xs : List Nat) :
    (jpegBytesPad n xs).length = n := by
  simp [jpegBytesPad]

theorem jhLoadU32 {m : Mem} {b v off : Nat} {blk : List UInt8}
    (hm : m b = some blk) (hs : (blk.drop off).take 4 = encodeLE 4 v)
    (hoff : off + 4 ≤ blk.length) (hv : v < 4294967296) :
    load m (.int ⟨32, false⟩) (.ptr b off) = .ok (.int ⟨32, false⟩ v) := by
  simp [load, readBytes, Ty.size, IntTy.bytes, hm, hs, hoff, decodeLE_encodeLE, Nat.mod_eq_of_lt hv]

theorem jhLoadU16 {m : Mem} {b v off : Nat} {blk : List UInt8}
    (hm : m b = some blk) (hs : (blk.drop off).take 2 = encodeLE 2 v)
    (hoff : off + 2 ≤ blk.length) (hv : v < 65536) :
    load m (.int ⟨16, false⟩) (.ptr b off) = .ok (.int ⟨16, false⟩ v) := by
  simp [load, readBytes, Ty.size, IntTy.bytes, hm, hs, hoff, decodeLE_encodeLE, Nat.mod_eq_of_lt hv]

theorem jhLoadU8 {m : Mem} {b v off : Nat} {blk : List UInt8}
    (hm : m b = some blk) (hs : (blk.drop off).take 1 = [v.toUInt8])
    (hoff : off + 1 ≤ blk.length) (hv : v < 256) :
    load m (.int ⟨8, false⟩) (.ptr b off) = .ok (.int ⟨8, false⟩ v) := by
  simp [load, readBytes, Ty.size, IntTy.bytes, hm, hs, hoff, decodeLE, Nat.mod_eq_of_lt hv]

theorem jhStoreU8 {m : Mem} {b off v : Nat} {blk : List UInt8}
    (hm : m b = some blk) (ho : off + 1 ≤ blk.length) (hv : v < 256) :
    store m (.int ⟨8, false⟩) (.ptr b off) (.int ⟨8, false⟩ v) =
      .ok (m.upd b (jbrPatch blk off (encodeLE 1 v))) := by
  have hb : (IntTy.bytes ⟨8, false⟩) = 1 := rfl
  simp [store, writeBytes, jbrPatch, hm, hb, ho, encodeLE]

theorem jhStoreU16 {m : Mem} {b off v : Nat} {blk : List UInt8}
    (hm : m b = some blk) (ho : off + 2 ≤ blk.length) (hv : v < 65536) :
    store m (.int ⟨16, false⟩) (.ptr b off) (.int ⟨16, false⟩ v) =
      .ok (m.upd b (jbrPatch blk off (encodeLE 2 v))) := by
  have hb : (IntTy.bytes ⟨16, false⟩) = 2 := rfl
  have hl : (encodeLE 2 v).length = 2 := encodeLE_length 2 v
  simp [store, writeBytes, jbrPatch, hm, hb, hl, ho]

theorem jhStoreU32 {m : Mem} {b off v : Nat} {blk : List UInt8}
    (hm : m b = some blk) (ho : off + 4 ≤ blk.length) (hv : v < 4294967296) :
    store m (.int ⟨32, false⟩) (.ptr b off) (.int ⟨32, false⟩ v) =
      .ok (m.upd b (jbrPatch blk off (encodeLE 4 v))) := by
  have hb : (IntTy.bytes ⟨32, false⟩) = 4 := rfl
  have hl : (encodeLE 4 v).length = 4 := encodeLE_length 4 v
  simp [store, writeBytes, jbrPatch, hm, hb, hl, ho]

theorem jhStoreU64 {m : Mem} {b off v : Nat} {blk : List UInt8}
    (hm : m b = some blk) (ho : off + 8 ≤ blk.length) (hv : v < 18446744073709551616) :
    store m (.int ⟨64, false⟩) (.ptr b off) (.int ⟨64, false⟩ v) =
      .ok (m.upd b (jbrPatch blk off (encodeLE 8 v))) := by
  have hb : (IntTy.bytes ⟨64, false⟩) = 8 := rfl
  have hl : (encodeLE 8 v).length = 8 := encodeLE_length 8 v
  simp [store, writeBytes, jbrPatch, hm, hb, hl, ho]

end NANO.C.Proofs
