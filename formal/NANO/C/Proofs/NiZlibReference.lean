import NANO.C.Proofs.NiZlibFrame

namespace NANO.C.Proofs.Inflate
open NANO NANO.C NiZlib
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def deflatePayload (d : Block) := (d.drop 2).take (d.length-6)

private theorem subrange (d : Block) :
    (listToByteArray d).extract 2 ((listToByteArray d).size-4) =
      listToByteArray (deflatePayload d) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [ByteArray.data_extract,Array.toList_extract,List.extract_eq_drop_take,
    listToByteArray,ByteArray.size,deflatePayload,Nat.sub_sub]

private theorem atByte (d : Block) (i : Nat) (fit : i < d.length) :
    (listToByteArray d)[i]!.toNat = byteAt d i := by
  rw [getElem!_pos _ _ (by simpa [listToByteArray,ByteArray.size] using fit)]
  change (d.toArray[i]'(by simpa using fit)).toNat = _
  simp [byteAt,List.getD,List.getElem?_eq_getElem fit]

private theorem flags (x y : UInt8) :
    ((x.toUInt16 * 256 + y.toUInt16) % 31 != 0) = true ↔
      (x.toNat * 256 + y.toNat)%31 ≠ 0 := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  rw [bne_iff_ne,ne_eq,← UInt16.toNat_inj,UInt16.toNat_mod,UInt16.toNat_add,UInt16.toNat_mul,
    UInt8.toNat_toUInt16,UInt8.toNat_toUInt16]
  change ((x.toNat * 256 % 65536 + y.toNat) % 65536) % 31 ≠ 0 ↔ _
  rw [Nat.mod_eq_of_lt (by omega : x.toNat * 256 < 65536),
    Nat.mod_eq_of_lt (by omega : x.toNat * 256 + y.toNat < 65536)]

private theorem trailerValue (d : Block) (big : 6 ≤ d.length) :
    let b := listToByteArray d
    ((b[b.size-4]!.toUInt32 <<< 24) ||| (b[b.size-3]!.toUInt32 <<< 16) |||
      (b[b.size-2]!.toUInt32 <<< 8) ||| b[b.size-1]!.toUInt32).toNat = trailer d := by
  have len : (listToByteArray d).size = d.length := by simp [listToByteArray,ByteArray.size]
  simp only [len,UInt32.toNat_or,UInt32.toNat_shiftLeft,UInt8.toNat_toUInt32,Nat.shiftLeft_eq,
    atByte d (d.length-4) (by omega),atByte d (d.length-3) (by omega),
    atByte d (d.length-2) (by omega),atByte d (d.length-1) (by omega)]
  rfl

/-- Agreement on success and rejection. Raw errors retain the native status,
    while the reference adapter returns a diagnostic string. -/
theorem zlib_reference (d p : Block) (cap code : Nat)
    (raw : zHeader d → ∀ q, niZlibInflateRaw (deflatePayload d) cap = .ok q ↔
      code = 0 ∧ p = q) (q : Block) :
    niZlibInflateStored d cap = .ok q ↔ zStatus d p code = 0 ∧ p = q := by
  have len : (listToByteArray d).size = d.length := by simp [listToByteArray,ByteArray.size]
  unfold niZlibInflateStored zStatus
  dsimp only
  by_cases short : d.length < 6
  · simp [len,short]
  have zero := atByte d 0 (by omega)
  have one := atByte d 1 (by omega)
  have method (x : UInt8) : (x &&& 15 != 8) = true ↔ x.toNat &&& 15 ≠ 8 := by
    rw [bne_iff_ne,ne_eq,← UInt8.toNat_inj,UInt8.toNat_and]
    rfl
  have window (x : UInt8) : x >>> 4 > 7 ↔ x.toNat / 16 > 7 := by
    rw [gt_iff_lt,UInt8.lt_iff_toNat_lt,UInt8.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
    rfl
  have dict (x : UInt8) : (x &&& 32 != 0) = true ↔ x.toNat &&& 32 ≠ 0 := by
    rw [bne_iff_ne,ne_eq,← UInt8.toNat_inj,UInt8.toNat_and]
    rfl
  rw [ite_eq_right (show ¬ (listToByteArray d).size < 6 by omega),ite_eq_right short]
  simp only [flags,method,window,dict,zero,one]
  by_cases good : zHeader d
  case neg =>
    unfold zHeader at good
    by_cases bad : byteAt d 0 &&& 15 ≠ 8 ∨ byteAt d 0 / 16 > 7
    · rw [ite_eq_left bad]
      split
      · simp
      split
      · simp
      split
      · simp
      omega
    rw [ite_eq_right bad]
    by_cases invalid : (byteAt d 0 * 256 + byteAt d 1) % 31 ≠ 0
    · rw [ite_eq_left invalid,ite_eq_left invalid]; simp
    have preset : byteAt d 1 &&& 32 ≠ 0 := by omega
    have methodOK : ¬ byteAt d 0 &&& 15 ≠ 8 := by omega
    have windowOK : ¬ byteAt d 0 / 16 > 7 := by omega
    simp only [ite_eq_right invalid,ite_eq_right methodOK,ite_eq_right windowOK,ite_eq_left preset]
    simp
  obtain ⟨big,cm,win,fl,preset⟩ := good
  have agree := raw ⟨big,cm,win,fl,preset⟩
  have hwin : ¬ byteAt d 0 / 16 > 7 := by omega
  simp only [cm,win,fl,preset,hwin,ne_eq,not_true_eq_false,ite_false,false_or]
  rw [subrange]
  unfold niZlibInflateRaw at agree
  cases r : Zip.Native.Inflate.inflateReference (listToByteArray (deflatePayload d)) cap with
  | error e =>
    have bad : code ≠ 0 := by
      intro he
      have same := (agree p).mpr ⟨he,rfl⟩
      rw [r] at same
      contradiction
    simp [bad]
  | ok out =>
    have same := (agree (byteArrayToList out)).mp (by rw [r])
    obtain ⟨rfl,rfl⟩ := same
    simp only [bne_iff_ne,ne_eq,← UInt32.toNat_inj,trailerValue d big,checksum,
      listToByteArray_byteArrayToList,not_true_eq_false,ite_false]
    split <;> simp

end NANO.C.Proofs.Inflate
