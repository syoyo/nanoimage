/-
  Groundwork for refining the DHT segment helper `ni_jpeg_header_dht` (fid 51).

  Address/evaluation lemmas for the 16-byte code-length loop
  (`ni_jpeg_header_dht_loop0`): the address of `huff_bits[idx][i]` and a byte
  load from `bytes[off + p + i]`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegPure

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Address of `huff_bits[idx][i]`. -/
def dhtBitsAddr (idx i : Nat) : Nat := 303 + idx * 16 + i

/-- Encode a list of signed 16-bit table values as little-endian bytes. -/
def dhtWordBytes (xs : List Int) (n : Nat) : List UInt8 :=
  (List.range n).flatMap (fun i =>
    let w := (xs.getD i 0).toNat % 65536
    [(w % 256).toUInt8, (w / 256).toUInt8])

@[simp] theorem dhtWordBytes_length (xs : List Int) (n : Nat) :
    (dhtWordBytes xs n).length = 2 * n := by
  simp [dhtWordBytes]
  omega

private theorem dht_ptrAddN {m : Mem} {b o k : Nat} {blk : List UInt8}
    (hm : m b = some blk) (hk : o + k ≤ blk.length) :
    ptrAddN m (.ptr b o) k = .ok (.ptr b (o + k)) := by
  simp [ptrAddN, hm, ite_eq_left_iff]
  omega

/-- Evaluate `&info->huff_bits[idx][i]` when locals 9 and 10 hold `i`, `idx`. -/
theorem dht_field303_index {s : State} {ip idx i : Nat} {blk : List UInt8}
    (hm : s.mem ip = some blk) (hl : s.locals 1 = some (.ptr ip 0))
    (h9 : s.locals 9 = some (.int ⟨32, true⟩ i))
    (h10 : s.locals 10 = some (.int ⟨8, false⟩ idx))
    (hlen : blk.length = 3328) (hidx : idx < 8) (hi : i < 16) :
    EvE Gen.prog s
      (.index (.index (.field (.var 1) 303) (.var 10) 16) (.var 9) 1)
      (.ptr ip (dhtBitsAddr idx i)) := by
  have hf : EvE Gen.prog s (.field (.var 1) 303) (.ptr ip 303) :=
    EvE.field (EvE.var hl) (dht_ptrAddN hm (by omega))
  have hd : EvE Gen.prog s (.var 10) (.int ⟨8, false⟩ idx) := EvE.var h10
  have hiE : EvE Gen.prog s (.var 9) (.int ⟨32, true⟩ i) := EvE.var h9
  have hidxE : EvE Gen.prog s
      (.index (.field (.var 1) 303) (.var 10) 16) (.ptr ip (303 + idx * 16)) := by
    refine EvE.index hf hd ?_
    simp [ptrAddN, hm]
    omega
  refine EvE.index hidxE hiE ?_
  simp only [IntTy.signed, Bool.true_eq, if_true]
  rw [toInt_i32_small (by omega : i < 2147483648)]
  have hcond : 0 ≤ (303 + idx * 16 : Int) + (i : Int) ∧
      (303 + idx * 16 : Int) + (i : Int) ≤ (blk.length : Int) := by
    rw [hlen]
    omega
  simp [ptrAdd, hm]
  rw [if_pos hcond]
  simp [dhtBitsAddr]
  omega

/-- Evaluate `bytes[base + i]` when local 9 holds `i`. -/
theorem dht_bytes_index {s : State} {bd base i : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl2 : s.locals 2 = some (.int u64 (base - i)))
    (h9 : s.locals 9 = some (.int ⟨32, true⟩ i)) (hi : base < d.length)
    (hile : i ≤ base) (hi31 : i < 2147483648)
    (hlen : d.length < 18446744073709551616) :
    EvE Gen.prog s (.load (.int ⟨8, false⟩)
      (.index (.var 0) (.bin .add (some u64) (.var 2) (.cast u64 (.var 9))) 1))
      (.int ⟨8, false⟩ (byteAt d base)) := by
  have hti : IntTy.toInt ⟨32, true⟩ i = (i : Int) := toInt_i32_small hi31
  have hcast : evalCast u64 (.int ⟨32, true⟩ i) = .ok (.int u64 i) := by
    simp [evalCast, IntTy.modulus, hti, Nat.mod_eq_of_lt (by omega : i < 18446744073709551616)]
  have hc : EvE Gen.prog s (.cast u64 (.var 9)) (.int u64 i) := EvE.cast (EvE.var h9) hcast
  have hadd : EvE Gen.prog s
      (.bin .add (some u64) (.var 2) (.cast u64 (.var 9))) (.int u64 base) := by
    have ho : base - i + i = base := by omega
    have h := EvE.bin (EvE.var hl2) hc (by rw [bin_u64_add (base - i) i]; omega)
    simpa [ho] using h
  have hp : EvE Gen.prog s
      (.index (.var 0) (.bin .add (some u64) (.var 2) (.cast u64 (.var 9))) 1)
      (.ptr bd base) := by
    refine EvE.index (EvE.var hl0) hadd ?_
    simp [ptrAddN, hm]
    omega
  exact EvE.load hp (load_u8_at s.mem bd base d hm hi)



end NANO.C.Proofs
