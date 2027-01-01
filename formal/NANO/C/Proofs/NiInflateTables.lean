import NANO.C.Proofs.NiZlib
import NANO.C.Proofs.Core

namespace NANO.C.Proofs.Inflate
open NANO.C Zip.Native.Inflate
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

theorem ni_inflate_order_exact (m : Mem) (i : Nat) (hi : i < 19) :
    callFunc Gen.prog 100 Gen.fid_ni_inflate_order [.int i32 i] m =
      .ok (some (.int i32 (codeLengthOrder[i]'(by simpa using hi))),m) := by
  iterate 19 (cases i; · rfl
              rename_i i)
  omega

theorem ni_inflate_length_extra_exact (m : Mem) (i : Nat) (hi : i < 29) :
    callFunc Gen.prog 100 Gen.fid_ni_inflate_length_extra [.int i32 i] m =
      .ok (some (.int i32 (lengthExtra[i]'(by simpa using hi)).toNat),m) := by
  iterate 29 (cases i; · rfl
              rename_i i)
  omega

theorem ni_inflate_dist_extra_exact (m : Mem) (i : Nat) (hi : i < 30) :
    callFunc Gen.prog 100 Gen.fid_ni_inflate_dist_extra [.int i32 i] m =
      .ok (some (.int i32 (distExtra[i]'(by simpa using hi)).toNat),m) := by
  iterate 30 (cases i; · rfl
              rename_i i)
  omega

theorem ni_inflate_length_base_exact (m : Mem) (i : Nat) (hi : i < 29) :
    callFunc Gen.prog 100 Gen.fid_ni_inflate_length_base [.int i32 i] m =
      .ok (some (.int i32 (lengthBase[i]'(by simpa using hi)).toNat),m) := by
  iterate 29 (cases i; · rfl
              rename_i i)
  omega

theorem ni_inflate_dist_base_exact (m : Mem) (i : Nat) (hi : i < 30) :
    callFunc Gen.prog 100 Gen.fid_ni_inflate_dist_base [.int i32 i] m =
      .ok (some (.int i32 (distBase[i]'(by simpa using hi)).toNat),m) := by
  iterate 30 (cases i; · rfl
              rename_i i)
  omega

end NANO.C.Proofs.Inflate
