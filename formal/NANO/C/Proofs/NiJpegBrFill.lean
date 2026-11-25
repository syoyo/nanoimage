/-
  Refinement of `ni_jpeg_br_fill` (fid 39) against `NANO.jpegBrFill`.

  The C helper keeps the bit-reader state in a caller-owned struct.  We model
  that struct as a little-endian block `jbrBlock`:
      0  : data pointer (8 bytes)
      8  : size         (8 bytes)
      16 : byte_pos     (8 bytes)
      24 : bitbuf       (4 bytes)
      28 : bitcount     (4 bytes)
      32 : saw_marker   (4 bytes)
      >=36: untouched tail bytes

  The main theorem proves that, from a state whose local 0 is a pointer to such
  a block (and local 1 is `need`), the generated MiniC function either returns
  0 with the spec returning `none`, or returns 1 with the spec returning the
  final `JBr`, whose fields are exactly the fields stored in memory.  The loop
  is handled by induction on the remaining spec fuel.

  The refinement condition `hnw` says that the u32 `bitbuf` never wraps during
  the fill: `(bitbuf + 1) * 2^(8 * ceil((need - bitcount)/8)) ≤ 2^32`.  Without
  it the C code truncates modulo 2^32 while the spec keeps an unbounded Nat, so
  the two disagree after four consumed bytes.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiBmpLoop
import NANO.C.Proofs.NiGeometryTail

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 1500000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ## Block model -/

/-- The bit-reader struct materialized as a byte block. -/
def jbrBlock (bd esize bytePos bitbuf bitcount saw : Nat) (tail : List UInt8) : List UInt8 :=
  encodeLE 8 (ptrPack (.ptr bd 0)) ++ encodeLE 8 esize ++ encodeLE 8 bytePos ++
  encodeLE 4 bitbuf ++ encodeLE 4 bitcount ++ encodeLE 4 saw ++ tail

/-- Splice `bs` into `buf` at byte offset `off`. -/
def jbrPatch (buf : List UInt8) (off : Nat) (bs : List UInt8) : List UInt8 :=
  buf.take off ++ bs ++ buf.drop (off + bs.length)

/-- Number of bytes the bit reader still has to consume. -/
def brSteps (need bc : Nat) : Nat := (need - bc + 7) / 8

@[simp] theorem jbrBlock_length (bd esize bp bb bc saw : Nat) (tail : List UInt8) :
    (jbrBlock bd esize bp bb bc saw tail).length = 36 + tail.length := by
  simp [jbrBlock, encodeLE_length]
  omega

theorem jbrBlock_load_data (m : Mem) (brPtr bd esize bp bb bc saw : Nat) (tail : List UInt8)
    (hm : m brPtr = some (jbrBlock bd esize bp bb bc saw tail))
    (hbd : bd < 4294967296) :
    load m Ty.ptr (.ptr brPtr 0) = .ok (.ptr bd 0) := by
  simp only [load, Ty.size, readBytes, hm]
  change Res.bind
    (if 0 + 8 ≤ (jbrBlock bd esize bp bb bc saw tail).length
     then Res.ok ((jbrBlock bd esize bp bb bc saw tail).take (0 + 8)) else Res.ub)
    (fun bs => Res.ok (ptrUnpack (decodeLE bs))) = .ok (.ptr bd 0)
  rw [if_pos (show 0 + 8 ≤ (jbrBlock bd esize bp bb bc saw tail).length from by simp [jbrBlock])]
  change Res.ok (ptrUnpack (decodeLE ((jbrBlock bd esize bp bb bc saw tail).take 8))) = .ok (.ptr bd 0)
  have htake : (jbrBlock bd esize bp bb bc saw tail).take 8 = encodeLE 8 (1 + bd * 4294967296) := by
    simp [jbrBlock, ptrPack]
  rw [htake, decodeLE_encodeLE]
  have hv : (1 + bd * 4294967296) % 256 ^ 8 = 1 + bd * 4294967296 := by
    rw [Nat.mod_eq_of_lt]
    omega
  rw [hv]
  simp [ptrUnpack, hbd]

/-! ## Generic load/store helpers at a static offset -/

theorem load_u64_at (m : Mem) (b off v : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 8 ≤ blk.length)
    (hs : (blk.drop off).take 8 = encodeLE 8 v) (hv : v < 18446744073709551616) :
    load m (.int ⟨64, false⟩) (.ptr b off) = .ok (.int ⟨64, false⟩ v) := by
  simp only [load, Ty.size]
  simp only [readBytes]
  rw [hm]
  have hsz : IntTy.bytes ⟨64, false⟩ = 8 := rfl
  simp only [hsz]
  change Res.bind
    (if off + 8 ≤ blk.length then Res.ok ((blk.drop off).take 8) else Res.ub)
    (fun bs => Res.ok (Val.int ⟨64, false⟩ (decodeLE bs))) = .ok (Val.int ⟨64, false⟩ v)
  rw [if_pos ho]
  simp
  rw [hs]
  simp [decodeLE_encodeLE, Nat.mod_eq_of_lt hv]

theorem load_u32_at (m : Mem) (b off v : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 4 ≤ blk.length)
    (hs : (blk.drop off).take 4 = encodeLE 4 v) (hv : v < 4294967296) :
    load m (.int ⟨32, false⟩) (.ptr b off) = .ok (.int ⟨32, false⟩ v) := by
  simp only [load, Ty.size]
  simp only [readBytes]
  rw [hm]
  have hsz : IntTy.bytes ⟨32, false⟩ = 4 := rfl
  simp only [hsz]
  change Res.bind
    (if off + 4 ≤ blk.length then Res.ok ((blk.drop off).take 4) else Res.ub)
    (fun bs => Res.ok (Val.int ⟨32, false⟩ (decodeLE bs))) = .ok (Val.int ⟨32, false⟩ v)
  rw [if_pos ho]
  simp
  rw [hs]
  simp [decodeLE_encodeLE, Nat.mod_eq_of_lt hv]

theorem load_u8_at (m : Mem) (b off : Nat) (ent : List UInt8)
    (hm : m b = some ent) (hoff : off < ent.length) :
    load m (.int ⟨8, false⟩) (.ptr b off) = .ok (.int ⟨8, false⟩ (byteAt ent off)) := by
  simp only [load, Ty.size]
  simp only [readBytes]
  rw [hm]
  change Res.bind
    (if off + 1 ≤ ent.length then Res.ok ((ent.drop off).take 1) else Res.ub)
    (fun bs => Res.ok (Val.int ⟨8, false⟩ (decodeLE bs))) = .ok (Val.int ⟨8, false⟩ (byteAt ent off))
  rw [if_pos (by omega)]
  change Res.ok (Val.int ⟨8, false⟩ (decodeLE ((ent.drop off).take 1))) = .ok (Val.int ⟨8, false⟩ (byteAt ent off))
  rw [decodeLE_take_one_drop ent off hoff]

theorem store_u64_at (m : Mem) (b off v : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 8 ≤ blk.length) (hv : v < 18446744073709551616) :
    store m (.int ⟨64, false⟩) (.ptr b off) (.int ⟨64, false⟩ v) =
      .ok (m.upd b (jbrPatch blk off (encodeLE 8 v))) := by
  have hbytes : IntTy.bytes ⟨64, false⟩ = 8 := rfl
  have hlen : (encodeLE 8 v).length = 8 := encodeLE_length 8 v
  simp only [store, writeBytes, jbrPatch, hm, hbytes, hlen]
  rw [if_pos ho]
  simp

theorem store_u32_at (m : Mem) (b off v : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 4 ≤ blk.length) (hv : v < 4294967296) :
    store m (.int ⟨32, false⟩) (.ptr b off) (.int ⟨32, false⟩ v) =
      .ok (m.upd b (jbrPatch blk off (encodeLE 4 v))) := by
  have hbytes : IntTy.bytes ⟨32, false⟩ = 4 := rfl
  have hlen : (encodeLE 4 v).length = 4 := encodeLE_length 4 v
  simp only [store, writeBytes, jbrPatch, hm, hbytes, hlen]
  rw [if_pos ho]
  simp

theorem store_i32_at (m : Mem) (b off v : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 4 ≤ blk.length) (hv : v < 4294967296) :
    store m (.int ⟨32, true⟩) (.ptr b off) (.int ⟨32, true⟩ v) =
      .ok (m.upd b (jbrPatch blk off (encodeLE 4 v))) := by
  have hbytes : IntTy.bytes ⟨32, true⟩ = 4 := rfl
  have hlen : (encodeLE 4 v).length = 4 := encodeLE_length 4 v
  simp only [store, writeBytes, jbrPatch, hm, hbytes, hlen]
  rw [if_pos ho]
  simp

/-! ## Field slices and field stores of `jbrBlock` -/

theorem jbrBlock_slice_size (bd esize bp bb bc saw : Nat) (tail : List UInt8) :
    ((jbrBlock bd esize bp bb bc saw tail).drop 8).take 8 = encodeLE 8 esize := by
  simp [jbrBlock, encodeLE_length, List.take_append, List.take_append_of_le_length,
        List.drop_append, List.drop_of_length_le, List.take_of_length_le]

theorem jbrBlock_slice_bp (bd esize bp bb bc saw : Nat) (tail : List UInt8) :
    ((jbrBlock bd esize bp bb bc saw tail).drop 16).take 8 = encodeLE 8 bp := by
  simp [jbrBlock, encodeLE_length, List.take_append, List.take_append_of_le_length,
        List.drop_append, List.drop_of_length_le, List.take_of_length_le]

theorem jbrBlock_slice_bb (bd esize bp bb bc saw : Nat) (tail : List UInt8) :
    ((jbrBlock bd esize bp bb bc saw tail).drop 24).take 4 = encodeLE 4 bb := by
  simp [jbrBlock, encodeLE_length, List.take_append, List.take_append_of_le_length,
        List.drop_append, List.drop_of_length_le, List.take_of_length_le]

theorem jbrBlock_slice_bc (bd esize bp bb bc saw : Nat) (tail : List UInt8) :
    ((jbrBlock bd esize bp bb bc saw tail).drop 28).take 4 = encodeLE 4 bc := by
  simp [jbrBlock, encodeLE_length, List.take_append, List.take_append_of_le_length,
        List.drop_append, List.drop_of_length_le, List.take_of_length_le]

theorem jbrPatch_bp (bd esize bp bb bc saw bp' : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlock bd esize bp bb bc saw tail) 16 (encodeLE 8 bp') =
      jbrBlock bd esize bp' bb bc saw tail := by
  simp [jbrPatch, jbrBlock, encodeLE_length, List.take_append,
        List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
        List.drop_append_of_le_length, List.take_of_length_le]

theorem jbrPatch_bb (bd esize bp bb bc saw bb' : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlock bd esize bp bb bc saw tail) 24 (encodeLE 4 bb') =
      jbrBlock bd esize bp bb' bc saw tail := by
  simp [jbrPatch, jbrBlock, encodeLE_length, List.take_append,
        List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
        List.drop_append_of_le_length, List.take_of_length_le]

theorem jbrPatch_bc (bd esize bp bb bc saw bc' : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlock bd esize bp bb bc saw tail) 28 (encodeLE 4 bc') =
      jbrBlock bd esize bp bb bc' saw tail := by
  simp [jbrPatch, jbrBlock, encodeLE_length, List.take_append,
        List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
        List.drop_append_of_le_length, List.take_of_length_le]

theorem jbrPatch_saw (bd esize bp bb bc saw sw' : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlock bd esize bp bb bc saw tail) 32 (encodeLE 4 sw') =
      jbrBlock bd esize bp bb bc sw' tail := by
  simp [jbrPatch, jbrBlock, encodeLE_length, List.take_append,
        List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
        List.drop_append_of_le_length, List.take_of_length_le]

theorem store_jbr_bp (m : Mem) (brPtr bd esize bp bb bc saw bp' : Nat) (tail : List UInt8)
    (hm : m brPtr = some (jbrBlock bd esize bp bb bc saw tail))
    (hv : bp' < 18446744073709551616) :
    store m (.int ⟨64, false⟩) (.ptr brPtr 16) (.int ⟨64, false⟩ bp') =
      .ok (m.upd brPtr (jbrBlock bd esize bp' bb bc saw tail)) := by
  rw [store_u64_at m brPtr 16 bp' _ hm (by simp [jbrBlock] <;> omega) hv]
  rw [jbrPatch_bp]

theorem store_jbr_bb (m : Mem) (brPtr bd esize bp bb bc saw bb' : Nat) (tail : List UInt8)
    (hm : m brPtr = some (jbrBlock bd esize bp bb bc saw tail))
    (hv : bb' < 4294967296) :
    store m (.int ⟨32, false⟩) (.ptr brPtr 24) (.int ⟨32, false⟩ bb') =
      .ok (m.upd brPtr (jbrBlock bd esize bp bb' bc saw tail)) := by
  rw [store_u32_at m brPtr 24 bb' _ hm (by simp [jbrBlock] <;> omega) hv]
  rw [jbrPatch_bb]

theorem store_jbr_bc (m : Mem) (brPtr bd esize bp bb bc saw bc' : Nat) (tail : List UInt8)
    (hm : m brPtr = some (jbrBlock bd esize bp bb bc saw tail))
    (hv : bc' < 4294967296) :
    store m (.int ⟨32, false⟩) (.ptr brPtr 28) (.int ⟨32, false⟩ bc') =
      .ok (m.upd brPtr (jbrBlock bd esize bp bb bc' saw tail)) := by
  rw [store_u32_at m brPtr 28 bc' _ hm (by simp [jbrBlock] <;> omega) hv]
  rw [jbrPatch_bc]

theorem store_jbr_saw (m : Mem) (brPtr bd esize bp bb bc saw : Nat) (tail : List UInt8)
    (hm : m brPtr = some (jbrBlock bd esize bp bb bc saw tail)) :
    store m (.int ⟨32, true⟩) (.ptr brPtr 32) (.int ⟨32, true⟩ 1) =
      .ok (m.upd brPtr (jbrBlock bd esize bp bb bc 1 tail)) := by
  rw [store_i32_at m brPtr 32 1 _ hm (by simp [jbrBlock] <;> omega) (by omega : 1 < 4294967296)]
  rw [jbrPatch_saw]

/-! ## Loop invariant -/

/-- Invariant of the fill loop at remaining spec fuel `k`. -/
structure JBrInv (s : State) (brPtr bd : Nat) (ent : List UInt8) (esize need : Nat)
    (bp0 bb0 bc0 : Nat) (k bp bb bc saw : Nat) (tail : List UInt8) : Prop where
  loc0 : s.locals 0 = some (.ptr brPtr 0)
  loc1 : s.locals 1 = some (.int ⟨32, false⟩ need)
  mbr : s.mem brPtr = some (jbrBlock bd esize bp bb bc saw tail)
  mbd : s.mem bd = some ent
  ro : s.ro = false
  bple : bp ≤ esize
  bblt : bb < 4294967296
  bclt : bc < 4294967296
  sawlt : saw < 4294967296
  fuel : esize + 2 + bp0 ≤ k + bp
  nowrap : (bb + 1) * 2 ^ (8 * brSteps need bc) ≤ 4294967296
  spec : jpegBrFill.go ent esize need (esize + 2) ⟨bp0, bb0, bc0⟩ =
    jpegBrFill.go ent esize need k ⟨bp, bb, bc⟩

theorem brSteps_succ (need bc : Nat) (hbc : bc < need) :
    brSteps need (bc + 8) = brSteps need bc - 1 := by
  unfold brSteps
  have hsub : need - (bc + 8) = need - bc - 8 := by omega
  rw [hsub]
  omega

theorem brSteps_pos (need bc : Nat) (hbc : bc < need) : 1 ≤ brSteps need bc := by
  unfold brSteps
  omega

theorem br_no_wrap (need bb b bc : Nat) (hbc : bc < need) (hb : b < 256)
    (hnw : (bb + 1) * 2 ^ (8 * brSteps need bc) ≤ 4294967296) :
    bb * 256 + b < 4294967296 := by
  have hs := brSteps_pos need bc hbc
  have hpow : 256 ≤ 2 ^ (8 * brSteps need bc) := by
    have hle : 8 ≤ 8 * brSteps need bc := by omega
    have hp := Nat.pow_le_pow_right (by norm_num : 0 < 2) hle
    norm_num at hp ⊢
    exact hp
  nlinarith

theorem br_no_wrap_step (need bb b bc : Nat) (hbc : bc < need) (hb : b < 256)
    (hnw : (bb + 1) * 2 ^ (8 * brSteps need bc) ≤ 4294967296) :
    (bb * 256 + b + 1) * 2 ^ (8 * brSteps need (bc + 8)) ≤ 4294967296 := by
  rw [brSteps_succ need bc hbc]
  have hs := brSteps_pos need bc hbc
  have hpow : 2 ^ (8 * brSteps need bc) = 2 ^ (8 * (brSteps need bc - 1)) * 256 := by
    have hmul : 8 * brSteps need bc = 8 * (brSteps need bc - 1) + 8 := by omega
    rw [hmul, pow_add]
    norm_num
  rw [hpow] at hnw
  have hbnd : bb * 256 + b + 1 ≤ (bb + 1) * 256 := by omega
  nlinarith [Nat.mul_le_mul_right (2 ^ (8 * (brSteps need bc - 1))) hbnd]

/-! ## The loop body, one iteration at a time -/

theorem eval_data_ptr (s : State) (brPtr bd : Nat) (ent : List UInt8) (esize bp bb bc saw : Nat)
    (tail : List UInt8) (hent : s.mem brPtr = some (jbrBlock bd esize bp bb bc saw tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hbd : bd < 4294967296) :
    EvE Gen.prog s (.load Ty.ptr (.field (.var 0) 0)) (.ptr bd 0) := by
  have hf : EvE Gen.prog s (.field (.var 0) 0) (.ptr brPtr 0) :=
    EvE.field (EvE.var hl0) (ptrAddN_ok hent (by simp [jbrBlock] <;> omega))
  exact EvE.load hf (jbrBlock_load_data s.mem brPtr bd esize bp bb bc saw tail hent hbd)

theorem eval_field_bp (s : State) (brPtr bd : Nat) (ent : List UInt8) (esize bp bb bc saw : Nat)
    (tail : List UInt8) (hent : s.mem brPtr = some (jbrBlock bd esize bp bb bc saw tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hv : bp < 18446744073709551616) :
    EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) (.int ⟨64, false⟩ bp) := by
  have hf : EvE Gen.prog s (.field (.var 0) 16) (.ptr brPtr 16) :=
    EvE.field (EvE.var hl0) (ptrAddN_ok hent (by simp [jbrBlock] <;> omega))
  exact EvE.load hf (load_u64_at s.mem brPtr 16 bp _ hent (by simp [jbrBlock] <;> omega)
    (jbrBlock_slice_bp bd esize bp bb bc saw tail) hv)

theorem eval_field_size (s : State) (brPtr bd : Nat) (ent : List UInt8) (esize bp bb bc saw : Nat)
    (tail : List UInt8) (hent : s.mem brPtr = some (jbrBlock bd esize bp bb bc saw tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hv : esize < 18446744073709551616) :
    EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 8)) (.int ⟨64, false⟩ esize) := by
  have hf : EvE Gen.prog s (.field (.var 0) 8) (.ptr brPtr 8) :=
    EvE.field (EvE.var hl0) (ptrAddN_ok hent (by simp [jbrBlock] <;> omega))
  exact EvE.load hf (load_u64_at s.mem brPtr 8 esize _ hent (by simp [jbrBlock] <;> omega)
    (jbrBlock_slice_size bd esize bp bb bc saw tail) hv)

theorem eval_field_bb (s : State) (brPtr bd : Nat) (ent : List UInt8) (esize bp bb bc saw : Nat)
    (tail : List UInt8) (hent : s.mem brPtr = some (jbrBlock bd esize bp bb bc saw tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hv : bb < 4294967296) :
    EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 24)) (.int ⟨32, false⟩ bb) := by
  have hf : EvE Gen.prog s (.field (.var 0) 24) (.ptr brPtr 24) :=
    EvE.field (EvE.var hl0) (ptrAddN_ok hent (by simp [jbrBlock] <;> omega))
  exact EvE.load hf (load_u32_at s.mem brPtr 24 bb _ hent (by simp [jbrBlock] <;> omega)
    (jbrBlock_slice_bb bd esize bp bb bc saw tail) hv)

theorem eval_field_bc (s : State) (brPtr bd : Nat) (ent : List UInt8) (esize bp bb bc saw : Nat)
    (tail : List UInt8) (hent : s.mem brPtr = some (jbrBlock bd esize bp bb bc saw tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hv : bc < 4294967296) :
    EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 28)) (.int ⟨32, false⟩ bc) := by
  have hf : EvE Gen.prog s (.field (.var 0) 28) (.ptr brPtr 28) :=
    EvE.field (EvE.var hl0) (ptrAddN_ok hent (by simp [jbrBlock] <;> omega))
  exact EvE.load hf (load_u32_at s.mem brPtr 28 bc _ hent (by simp [jbrBlock] <;> omega)
    (jbrBlock_slice_bc bd esize bp bb bc saw tail) hv)

theorem eval_data_byte (s : State) (brPtr bd : Nat) (ent : List UInt8) (esize bp bb bc saw : Nat)
    (tail : List UInt8) (hent : s.mem brPtr = some (jbrBlock bd esize bp bb bc saw tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hbd : bd < 4294967296)
    (hmdata : s.mem bd = some ent) (hbp_lt : bp < ent.length)
    (hv64 : bp < 18446744073709551616) :
    EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.load Ty.ptr (.field (.var 0) 0))
        (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1))
      (.int ⟨8, false⟩ (byteAt ent bp)) := by
  have hptr := eval_data_ptr s brPtr bd ent esize bp bb bc saw tail hent hl0 hbd
  have hidx := eval_field_bp s brPtr bd ent esize bp bb bc saw tail hent hl0 hv64
  have hIdx : EvE Gen.prog s
      (.index (.load Ty.ptr (.field (.var 0) 0))
        (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1) (.ptr bd bp) := by
    refine EvE.index hptr hidx ?_
    simp [ptrAddN, hmdata, Nat.mul_one, Nat.le_of_lt hbp_lt]
  exact EvE.load hIdx (load_u8_at s.mem bd bp ent hmdata hbp_lt)

/-- The value stored into `bitbuf`: `(bitbuf << 8) | b`, without u32 wrap. -/
theorem eval_new_bitbuf (s : State) (b bb : Nat)
    (hb : b < 256) (hl2 : s.locals 2 = some (.int ⟨8, false⟩ b))
    (hnw : bb * 256 + b < 4294967296)
    (hloadbb : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 24)) (.int ⟨32, false⟩ bb)) :
    EvE Gen.prog s
      (.bin .bor (some ⟨32, false⟩)
        (.bin .shl (some ⟨32, false⟩)
          (.load (.int ⟨32, false⟩) (.field (.var 0) 24))
          (.const (.int ⟨32, false⟩ 8)))
        (.cast ⟨32, false⟩ (.var 2)))
      (.int ⟨32, false⟩ (bb * 256 + b)) := by
  have hshl : EvE Gen.prog s
      (.bin .shl (some ⟨32, false⟩)
        (.load (.int ⟨32, false⟩) (.field (.var 0) 24)) (.const (.int ⟨32, false⟩ 8)))
      (.int ⟨32, false⟩ (bb * 256 % 4294967296)) := by
    refine EvE.bin hloadbb (EvE.const _) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, IntTy.toInt, C.guard]
  have hmod : bb * 256 % 4294967296 = bb * 256 := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hshl
  have hcast : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 2)) (.int ⟨32, false⟩ b) := by
    refine EvE.cast (EvE.var hl2) ?_
    simp [evalCast, IntTy.modulus, show b < 4294967296 by omega]
  refine EvE.bin hshl hcast ?_
  simp [evalBin, evalBinInt, binInt, intOf, isPtr]
  have hlor : (bb * 256) ||| b = bb * 256 + b := by
    have ht : b ||| bb * 256 = b + bb * 256 := by
      simpa using (or_mul_two_pow (a := b) (b := bb) (k := 8) (by omega))
    rw [Nat.lor_comm]
    rw [ht]
    omega
  rw [hlor]

/-- The value stored into `bitcount`: `bc + 8` as u32. -/
theorem eval_new_bitcount (s : State) (bc : Nat) (h : bc + 8 < 4294967296)
    (hload : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 28)) (.int ⟨32, false⟩ bc)) :
    EvE Gen.prog s
      (.cast ⟨32, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
      (.int ⟨32, false⟩ (bc + 8)) := by
  have hcast64 : EvE Gen.prog s
      (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
      (.int ⟨64, false⟩ bc) := EvE.cast hload (u32_u64_cast bc (by omega))
  have hc8 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))
      (.int ⟨64, false⟩ 8) := EvE.cast (EvE.const _) (u32_u64_cast 8 (by omega))
  have hadd : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
      (.int ⟨64, false⟩ (bc + 8)) := by
    refine EvE.bin hcast64 hc8 ?_
    exact bin_u64_add bc 8 (by omega)
  exact EvE.cast hadd (u64_u32_trunc_cast (bc + 8) h)

/-- The value stored into `byte_pos`: `bp + 1` as u64. -/
theorem eval_bp_plus_one (s : State) (bp : Nat) (h : bp + 1 < 18446744073709551616)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) (.int ⟨64, false⟩ bp)) :
    EvE Gen.prog s
      (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))))
      (.int ⟨64, false⟩ (bp + 1)) := by
  have hc64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
      (.int ⟨64, false⟩ bp) := EvE.cast hload (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : bp < 18446744073709551616)])
  have hc1a : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))) (.int ⟨64, false⟩ 1) :=
    EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
  have hc1b : EvE Gen.prog s (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.int ⟨64, false⟩ 1) :=
    EvE.cast hc1a (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : 1 < 18446744073709551616)])
  have hadd : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))
      (.int ⟨64, false⟩ (bp + 1)) := by
    refine EvE.bin hc64 hc1b ?_
    exact bin_u64_add bp 1 h
  exact EvE.cast hadd (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h])

/-- The value stored into `byte_pos` on the marker path: `(bp+1) - 1 = bp`. -/
theorem eval_bp_minus_one (s : State) (bp : Nat)
    (hv64 : bp < 18446744073709551616) (hv64succ : bp + 1 < 18446744073709551616)
    (hload : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) (.int ⟨64, false⟩ (bp + 1))) :
    EvE Gen.prog s
      (.cast ⟨64, false⟩ (.bin .sub (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))))
      (.int ⟨64, false⟩ bp) := by
  have hc64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
      (.int ⟨64, false⟩ (bp + 1)) := EvE.cast hload (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hv64succ])
  have hc1a : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))) (.int ⟨64, false⟩ 1) :=
    EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
  have hc1b : EvE Gen.prog s (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.int ⟨64, false⟩ 1) :=
    EvE.cast hc1a (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : 1 < 18446744073709551616)])
  have hsub : EvE Gen.prog s
      (.bin .sub (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))
      (.int ⟨64, false⟩ bp) := by
    refine EvE.bin hc64 hc1b ?_
    exact bin_u64_sub (bp + 1) 1 (by omega)
  exact EvE.cast hsub (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hv64])

/-! ## Loop induction -/

/-- What the loop leaves behind.  On success `saw_marker` is unchanged. -/
def JBrLoopDone (s0 s' : State) (brPtr bd : Nat) (ent : List UInt8) (esize need : Nat)
    (bp0 bb0 bc0 saw0 : Nat) (tail : List UInt8) (o : Outcome) : Prop :=
  let spec := jpegBrFill.go ent esize need (esize + 2) ⟨bp0, bb0, bc0⟩
  (o = .normal ∧ ∃ bp bb bc : Nat,
      spec = some ⟨bp, bb, bc⟩ ∧
      s'.mem brPtr = some (jbrBlock bd esize bp bb bc saw0 tail) ∧
      (∀ j, j ≠ brPtr → s'.mem j = s0.mem j)) ∨
  (o = .ret (some (.int ⟨32, true⟩ 0)) ∧
      spec = none ∧
      ∃ bp bb bc saw : Nat,
      s'.mem brPtr = some (jbrBlock bd esize bp bb bc saw tail) ∧
      (∀ j, j ≠ brPtr → s'.mem j = s0.mem j))

theorem jbrLoopDone_rebase (sbase sBC s' : State) (brPtr bd : Nat) (ent : List UInt8)
    (esize need bp0 bb0 bc0 saw : Nat) (tail : List UInt8) (o : Outcome)
    (hmem : ∀ j, j ≠ brPtr → sBC.mem j = sbase.mem j) :
    JBrLoopDone sBC s' brPtr bd ent esize need bp0 bb0 bc0 saw tail o →
    JBrLoopDone sbase s' brPtr bd ent esize need bp0 bb0 bc0 saw tail o := by
  dsimp [JBrLoopDone]
  intro h
  rcases h with h | h
  · left
    rcases h with ⟨ho, bp, bb, bc, hspec, hm, hother⟩
    exact ⟨ho, bp, bb, bc, hspec, hm, fun j hj => by rw [hother j hj, hmem j hj]⟩
  · right
    rcases h with ⟨ho, hspec, bp, bb, bc, sw, hm, hother⟩
    exact ⟨ho, hspec, bp, bb, bc, sw, hm, fun j hj => by rw [hother j hj, hmem j hj]⟩

theorem jpegBrFill_go_some_of_ge (ent : List UInt8) (esize need k bp bb bc : Nat)
    (h : bc ≥ need) (hk : 0 < k) :
    jpegBrFill.go ent esize need k ⟨bp, bb, bc⟩ = some ⟨bp, bb, bc⟩ := by
  cases k with
  | zero => omega
  | succ k' => simp [jpegBrFill.go, h]

theorem jpegBrFill_go_none_of_ge (ent : List UInt8) (esize need k bp bb bc : Nat)
    (hbc : ¬ bc ≥ need) (hbp : bp ≥ esize) (hk : 0 < k) :
    jpegBrFill.go ent esize need k ⟨bp, bb, bc⟩ = none := by
  cases k with
  | zero => omega
  | succ k' => simp [jpegBrFill.go, hbc, hbp]

/-! ## Explicit statement aliases for the generated loop body -/

def brFillCond : Expr :=
  .bin .lt (some ⟨32, false⟩) (.load (.int ⟨32, false⟩) (.field (.var 0) 28)) (.var 1)
def brFillGate : Expr :=
  .bin .ge (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 16))
    (.load (.int ⟨64, false⟩) (.field (.var 0) 8))
def brFillRet0 : Stmt := .ret (some (.const (.int ⟨32, true⟩ 0)))
def brFillSet2 : Stmt :=
  .set 2 (.load (.int ⟨8, false⟩) (.index (.load Ty.ptr (.field (.var 0) 0))
    (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1))
def brFillIncBp : Stmt :=
  .store (.int ⟨64, false⟩) (.field (.var 0) 16)
    (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
      (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))))
def brFillIsFF : Expr :=
  .bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 2)) (.const (.int ⟨32, false⟩ 255))
def brFillSetSaw : Stmt :=
  .store (.int ⟨32, true⟩) (.field (.var 0) 32) (.const (.int ⟨32, true⟩ 1))
def brFillDecBp : Stmt :=
  .store (.int ⟨64, false⟩) (.field (.var 0) 16)
    (.cast ⟨64, false⟩ (.bin .sub (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
      (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))))
def brFillIsZero : Expr :=
  .bin .eq (some ⟨32, false⟩)
    (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.load Ty.ptr (.field (.var 0) 0))
      (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1)))
    (.const (.int ⟨32, false⟩ 0))
def brFillStoreBB : Stmt :=
  .store (.int ⟨32, false⟩) (.field (.var 0) 24)
    (.bin .bor (some ⟨32, false⟩)
      (.bin .shl (some ⟨32, false⟩) (.load (.int ⟨32, false⟩) (.field (.var 0) 24))
        (.const (.int ⟨32, false⟩ 8))) (.cast ⟨32, false⟩ (.var 2)))
def brFillStoreBC : Stmt :=
  .store (.int ⟨32, false⟩) (.field (.var 0) 28)
    (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 8)))))

def brFillSuffixDecBp : Stmt := .seq brFillSetSaw (.seq brFillDecBp brFillRet0)
def brFillSuffixMarker : Stmt := .ite brFillIsZero brFillIncBp brFillSuffixDecBp
def brFillSuffixFF : Stmt :=
  .seq (.ite brFillGate (.seq brFillSetSaw brFillRet0) .skip) brFillSuffixMarker
def brFillSuffixTail : Stmt := .seq brFillStoreBB brFillStoreBC
def brFillSuffix3 : Stmt := .seq (.ite brFillIsFF brFillSuffixFF .skip) brFillSuffixTail
def brFillSuffix2 : Stmt := .seq brFillIncBp brFillSuffix3
def brFillSuffix1 : Stmt := .seq (.ite brFillGate brFillRet0 .skip) (.seq brFillSet2 brFillSuffix2)
def brFillBody : Stmt := .ite brFillCond brFillSuffix1 .brk
def brFillLoop : Stmt := .loop brFillBody .skip

theorem brFillLoop_eq : brFillLoop = Gen.ni_jpeg_br_fill_loop0 := rfl

/-- The bitcount store uses u32 arithmetic in the generated code. -/
theorem eval_new_bitcount_u32 (s : State) (bc : Nat) (h : bc + 8 < 4294967296)
    (hload : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 28)) (.int ⟨32, false⟩ bc)) :
    EvE Gen.prog s
      (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 8)))))
      (.int ⟨32, false⟩ (bc + 8)) := by
  have hc1 : EvE Gen.prog s
      (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
      (.int ⟨32, false⟩ bc) := EvE.cast hload (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (show bc < 4294967296 by omega)])
  have hc8 : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 8)))
      (.int ⟨32, false⟩ 8) := EvE.cast (EvE.const _) (by simp [evalCast, IntTy.modulus])
  have hadd : EvE Gen.prog s
      (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 8))))
      (.int ⟨32, false⟩ (bc + 8)) := by
    refine EvE.bin hc1 hc8 ?_
    exact bin_u32_add bc 8 h
  exact EvE.cast hadd (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h])

/-! ## One step of the loop body -/

theorem ni_jpeg_br_fill_step_exs (s0 : State) (brPtr bd : Nat) (ent : List UInt8)
    (esize need bp0 bb0 bc0 : Nat) (bp bb bc saw k : Nat) (tail : List UInt8)
    (hbd : bd < 4294967296) (hbdne : bd ≠ brPtr) (hmdata : s0.mem bd = some ent)
    (hesize : esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
    (hneedtop : need + 8 ≤ 4294967296)
    (hinv : JBrInv s0 brPtr bd ent esize need bp0 bb0 bc0 k bp bb bc saw tail)
    (hbc_lt : ¬ bc ≥ need) (hbp_lt : ¬ bp ≥ esize) :
    ∃ (s1 : State) (o₁ : Outcome), ExS Gen.prog s0 brFillBody o₁ s1 ∧
      ((o₁ = .normal ∧ ∃ bp' bb' bc' : Nat,
          JBrInv s1 brPtr bd ent esize need bp0 bb0 bc0 (k - 1) bp' bb' bc' saw tail ∧
          (∀ j, j ≠ brPtr → s1.mem j = s0.mem j)) ∨
       (o₁ = .ret (some (.int ⟨32, true⟩ 0)) ∧
          jpegBrFill.go ent esize need k ⟨bp, bb, bc⟩ = none ∧
          ∃ bp' bb' bc' saw' : Nat,
            s1.mem brPtr = some (jbrBlock bd esize bp' bb' bc' saw' tail) ∧
            (∀ j, j ≠ brPtr → s1.mem j = s0.mem j))) := by
  have hl0 := hinv.loc0
  have hl1 := hinv.loc1
  have hmbr := hinv.mbr
  have hro := hinv.ro
  have hbp_le := hinv.bple
  have hbb := hinv.bblt
  have hbc := hinv.bclt
  have hsaw := hinv.sawlt
  have hnw := hinv.nowrap
  have hspec := hinv.spec
  have hbp64 : bp < 18446744073709551616 := by omega
  have hbclt : bc < need := by omega
  have hbc8 : bc + 8 < 4294967296 := by omega
  have hkpos : 0 < k := by have hf := hinv.fuel; omega
  have hkdec : k - 1 + 1 = k := by omega
  -- loop guard and size gate
  have hCondTrue : EvE Gen.prog s0 brFillCond (boolVal true) := by
    have hf := eval_field_bc s0 brPtr bd ent esize bp bb bc saw tail hmbr hl0 hbc
    have hdec : decide (bc < need) = true := decide_eq_true hbclt
    exact EvE.bin hf (EvE.var hl1) (by rw [bin_u32_lt, hdec])
  have hGeFalse : EvE Gen.prog s0 brFillGate (boolVal false) := by
    have hf1 := eval_field_bp s0 brPtr bd ent esize bp bb bc saw tail hmbr hl0 hbp64
    have hf2 := eval_field_size s0 brPtr bd ent esize bp bb bc saw tail hmbr hl0 hesize64
    have hbin : EvE Gen.prog s0 brFillGate (boolVal (decide (bp ≥ esize))) := by
      refine EvE.bin hf1 hf2 ?_
      rw [bin_u64_ge]
    rw [show decide (bp ≥ esize) = false from decide_eq_false hbp_lt] at hbin
    exact hbin
  have hGateEx : ExS Gen.prog s0 (.ite brFillGate brFillRet0 .skip) .normal s0 :=
    ExS.ite (p := Gen.prog) (s := s0) (c := brFillGate) (a := brFillRet0) (b := .skip)
      (vc := boolVal false) (bc := false) (r := .normal) (s' := s0)
      hGeFalse (truthy_boolVal false) (by simpa using ExS.skip)
  -- read the byte
  have hLoadByte := eval_data_byte s0 brPtr bd ent esize bp bb bc saw tail hmbr hl0 hbd hmdata
    (by omega) hbp64
  let sSet : State := ⟨s0.locals.upd 2 (.int ⟨8, false⟩ (byteAt ent bp)), s0.mem, s0.ro⟩
  have hSet2Ex : ExS Gen.prog s0 brFillSet2 .normal sSet := by
    exact ExS.set (p := Gen.prog) (s := s0) (i := 2) (e := (.load (.int ⟨8, false⟩)
      (.index (.load Ty.ptr (.field (.var 0) 0)) (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1)))
      (v := (.int ⟨8, false⟩ (byteAt ent bp))) hLoadByte
  have hl2Set : sSet.locals 2 = some (.int ⟨8, false⟩ (byteAt ent bp)) := rfl
  have hl0Set : sSet.locals 0 = some (.ptr brPtr 0) := hl0
  -- increment byte_pos
  have hBpExpr := eval_bp_plus_one sSet bp (by omega)
    (eval_field_bp sSet brPtr bd ent esize bp bb bc saw tail hmbr hl0Set hbp64)
  let sBp : State := ⟨sSet.locals, Mem.upd sSet.mem brPtr (jbrBlock bd esize (bp+1) bb bc saw tail), sSet.ro⟩
  have hIncBpEx : ExS Gen.prog sSet brFillIncBp .normal sBp := by
    have hf : EvE Gen.prog sSet (.field (.var 0) 16) (.ptr brPtr 16) :=
      EvE.field (EvE.var hl0Set) (ptrAddN_ok hmbr (by simp [jbrBlock] <;> omega))
    exact ExS.store (p := Gen.prog) (s := sSet)
      (ty := (.int ⟨64, false⟩)) (a := (.field (.var 0) 16)) (e := (.cast ⟨64, false⟩
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
          (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))))
      (pa := (.ptr brPtr 16)) (v := (.int ⟨64, false⟩ (bp+1)))
      (m' := Mem.upd sSet.mem brPtr (jbrBlock bd esize (bp+1) bb bc saw tail))
      hf hBpExpr (by change sSet.ro = false; exact hro)
      (store_jbr_bp sSet.mem brPtr bd esize bp bb bc saw (bp+1) tail hmbr (by omega))
  have hmBp : sBp.mem brPtr = some (jbrBlock bd esize (bp+1) bb bc saw tail) := by simp [sBp, Mem.upd]
  have hl0Bp : sBp.locals 0 = some (.ptr brPtr 0) := hl0Set
  have hl1Bp : sBp.locals 1 = some (.int ⟨32, false⟩ need) := hl1
  have hl2Bp : sBp.locals 2 = some (.int ⟨8, false⟩ (byteAt ent bp)) := hl2Set
  have hroBp : sBp.ro = false := hro
  have hmbdBp : sBp.mem bd = some ent := by
    rw [show sBp.mem = Mem.upd sSet.mem brPtr _ from rfl]
    simpa [Mem.upd, hbdne] using hmdata
  -- check if the byte is 0xFF
  have hIsFF : EvE Gen.prog sBp brFillIsFF (boolVal (decide (byteAt ent bp = 255))) := by
    have hc : EvE Gen.prog sBp (.cast ⟨32, false⟩ (.var 2))
        (.int ⟨32, false⟩ (byteAt ent bp)) := by
      refine EvE.cast (EvE.var hl2Bp) ?_
      simp [evalCast, IntTy.modulus, show byteAt ent bp < 4294967296 from by have := byteAt_lt ent bp; omega]
    exact EvE.bin hc (EvE.const _) (by rw [bin_u32_eq])
  by_cases hb255 : byteAt ent bp = 255
  · have hIsFFTrue : EvE Gen.prog sBp brFillIsFF (boolVal true) := by
      simpa [hb255] using hIsFF
    -- gate after the FF: is byte_pos now at end?
    have hGeBp : EvE Gen.prog sBp brFillGate (boolVal (decide (bp+1 ≥ esize))) := by
      have hf1 := eval_field_bp sBp brPtr bd ent esize (bp+1) bb bc saw tail hmBp hl0Bp (by omega)
      have hf2 := eval_field_size sBp brPtr bd ent esize (bp+1) bb bc saw tail hmBp hl0Bp hesize64
      refine EvE.bin hf1 hf2 ?_
      rw [bin_u64_ge]
    by_cases hbp1ge_yes : bp + 1 ≥ esize
    · -- marker at end: saw_marker = 1, return 0
      have hGeBpTrue : EvE Gen.prog sBp brFillGate (boolVal true) := by
        rw [show decide (bp+1 ≥ esize) = true from decide_eq_true hbp1ge_yes] at hGeBp
        exact hGeBp
      have hSetSawEx : ExS Gen.prog sBp brFillSetSaw .normal
          ⟨sBp.locals, Mem.upd sBp.mem brPtr (jbrBlock bd esize (bp+1) bb bc 1 tail), sBp.ro⟩ := by
        have hf : EvE Gen.prog sBp (.field (.var 0) 32) (.ptr brPtr 32) :=
          EvE.field (EvE.var hl0Bp) (ptrAddN_ok hmBp (by simp [jbrBlock] <;> omega))
        exact ExS.store (p := Gen.prog) (s := sBp) (ty := (.int ⟨32, true⟩)) (a := (.field (.var 0) 32))
          (e := (.const (.int ⟨32, true⟩ 1))) (pa := (.ptr brPtr 32)) (v := (.int ⟨32, true⟩ 1))
          (m' := Mem.upd sBp.mem brPtr (jbrBlock bd esize (bp+1) bb bc 1 tail))
          hf (EvE.const _) hroBp (store_jbr_saw sBp.mem brPtr bd esize (bp+1) bb bc saw tail hmBp)
      let sEnd : State := ⟨sBp.locals, Mem.upd sBp.mem brPtr (jbrBlock bd esize (bp+1) bb bc 1 tail), sBp.ro⟩
      have hmEnd : sEnd.mem brPtr = some (jbrBlock bd esize (bp+1) bb bc 1 tail) := by simp [sEnd, Mem.upd]
      have hRet0Ex : ExS Gen.prog sEnd brFillRet0 (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
        ExS.ret (EvE.const _)
      have hSawEx : ExS Gen.prog sBp (.seq brFillSetSaw brFillRet0) (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
        ExS.seq (p := Gen.prog) (s := sBp) (a := brFillSetSaw) (b := brFillRet0)
          (s1 := sEnd) (r := .ret (some (.int ⟨32, true⟩ 0))) (s2 := sEnd) hSetSawEx hRet0Ex
      have hGate2Ex : ExS Gen.prog sBp (.ite brFillGate (.seq brFillSetSaw brFillRet0) .skip)
          (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
        ExS.ite (p := Gen.prog) (s := sBp) (c := brFillGate) (a := (.seq brFillSetSaw brFillRet0)) (b := .skip)
          (vc := boolVal true) (bc := true) (r := .ret (some (.int ⟨32, true⟩ 0))) (s' := sEnd)
          hGeBpTrue (truthy_boolVal true) hSawEx
      have hFFEx : ExS Gen.prog sBp brFillSuffixFF (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
        ExS.seq_ret (p := Gen.prog) (s := sBp) (a := (.ite brFillGate (.seq brFillSetSaw brFillRet0) .skip))
          (b := brFillSuffixMarker) (s1 := sEnd) (v := some (.int ⟨32, true⟩ 0)) hGate2Ex
      have hIsFFIteEx : ExS Gen.prog sBp (.ite brFillIsFF brFillSuffixFF .skip)
          (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
        ExS.ite (p := Gen.prog) (s := sBp) (c := brFillIsFF) (a := brFillSuffixFF) (b := .skip)
          (vc := boolVal true) (bc := true) (r := .ret (some (.int ⟨32, true⟩ 0))) (s' := sEnd)
          hIsFFTrue (truthy_boolVal true) hFFEx
      have hSuf3 : ExS Gen.prog sBp brFillSuffix3 (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
        ExS.seq_ret (p := Gen.prog) (s := sBp) (a := (.ite brFillIsFF brFillSuffixFF .skip))
          (b := brFillSuffixTail) (s1 := sEnd) (v := some (.int ⟨32, true⟩ 0)) hIsFFIteEx
      have hSuf2 : ExS Gen.prog sSet brFillSuffix2 (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
        ExS.seq (p := Gen.prog) (s := sSet) (a := brFillIncBp) (b := brFillSuffix3)
          (s1 := sBp) (r := .ret (some (.int ⟨32, true⟩ 0))) (s2 := sEnd) hIncBpEx hSuf3
      have hSuf0 : ExS Gen.prog s0 (.seq brFillSet2 brFillSuffix2)
          (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
        ExS.seq (p := Gen.prog) (s := s0) (a := brFillSet2) (b := brFillSuffix2)
          (s1 := sSet) (r := .ret (some (.int ⟨32, true⟩ 0))) (s2 := sEnd) hSet2Ex hSuf2
      have hSuf1 : ExS Gen.prog s0 brFillSuffix1 (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
        ExS.seq (p := Gen.prog) (s := s0) (a := (.ite brFillGate brFillRet0 .skip))
          (b := (.seq brFillSet2 brFillSuffix2)) (s1 := s0)
          (r := .ret (some (.int ⟨32, true⟩ 0))) (s2 := sEnd) hGateEx hSuf0
      have hBodyEx : ExS Gen.prog s0 brFillBody (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
        ExS.ite (p := Gen.prog) (s := s0) (c := brFillCond) (a := brFillSuffix1) (b := .brk)
          (vc := boolVal true) (bc := true) (r := .ret (some (.int ⟨32, true⟩ 0))) (s' := sEnd)
          hCondTrue (truthy_boolVal true) hSuf1
      refine ⟨sEnd, .ret (some (.int ⟨32, true⟩ 0)), hBodyEx, ?_⟩
      right
      refine ⟨rfl, ?_, bp+1, bb, bc, 1, hmEnd, ?_⟩
      · rw [show k = (k - 1) + 1 from hkdec.symm]
        simp [jpegBrFill.go, hbc_lt, hbp_lt, hb255, hbp1ge_yes]
      · intro j hj
        simp [sEnd, sBp, sSet, Mem.upd, hj]
    · -- marker with a following byte
      have hbp1lt : bp + 1 < esize := by omega
      have hGeBpFalse : EvE Gen.prog sBp brFillGate (boolVal false) := by
        rw [show decide (bp+1 ≥ esize) = false from decide_eq_false hbp1ge_yes] at hGeBp
        exact hGeBp
      have hNextByte : EvE Gen.prog sBp
          (.load (.int ⟨8, false⟩) (.index (.load Ty.ptr (.field (.var 0) 0))
            (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1))
          (.int ⟨8, false⟩ (byteAt ent (bp+1))) := by
        have hdp := eval_data_ptr sBp brPtr bd ent esize (bp+1) bb bc saw tail hmBp hl0Bp hbd
        have hidx := eval_field_bp sBp brPtr bd ent esize (bp+1) bb bc saw tail hmBp hl0Bp (by omega)
        have hI : EvE Gen.prog sBp
            (.index (.load Ty.ptr (.field (.var 0) 0)) (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1)
            (.ptr bd (bp+1)) := by
          refine EvE.index hdp hidx ?_
          simp [ptrAddN, hmbdBp, Nat.mul_one, Nat.le_of_lt (show bp+1 < ent.length by omega)]
        exact EvE.load hI (load_u8_at sBp.mem bd (bp+1) ent hmbdBp (by omega))
      have hIsZero : EvE Gen.prog sBp brFillIsZero (boolVal (decide (byteAt ent (bp+1) = 0))) := by
        have hc : EvE Gen.prog sBp (.cast ⟨32, false⟩
            (.load (.int ⟨8, false⟩) (.index (.load Ty.ptr (.field (.var 0) 0))
              (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1)))
            (.int ⟨32, false⟩ (byteAt ent (bp+1))) := by
          refine EvE.cast hNextByte ?_
          simp [evalCast, IntTy.modulus, show byteAt ent (bp+1) < 4294967296 from by have := byteAt_lt ent (bp+1); omega]
        exact EvE.bin hc (EvE.const _) (by rw [bin_u32_eq])
      by_cases hz : byteAt ent (bp+1) = 0
      · -- stuffed 0xFF00: consume extra byte, continue
        have hIsZeroTrue : EvE Gen.prog sBp brFillIsZero (boolVal true) := by simpa [hz] using hIsZero
        have hBp2Expr := eval_bp_plus_one sBp (bp+1) (by omega)
          (eval_field_bp sBp brPtr bd ent esize (bp+1) bb bc saw tail hmBp hl0Bp (by omega))
        let sA : State := ⟨sBp.locals, Mem.upd sBp.mem brPtr (jbrBlock bd esize (bp+2) bb bc saw tail), sBp.ro⟩
        have hIncBp2Ex : ExS Gen.prog sBp brFillIncBp .normal sA := by
          have hf : EvE Gen.prog sBp (.field (.var 0) 16) (.ptr brPtr 16) :=
            EvE.field (EvE.var hl0Bp) (ptrAddN_ok hmBp (by simp [jbrBlock] <;> omega))
          exact ExS.store (p := Gen.prog) (s := sBp) (ty := (.int ⟨64, false⟩)) (a := (.field (.var 0) 16))
            (e := (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
              (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
              (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))))
            (pa := (.ptr brPtr 16)) (v := (.int ⟨64, false⟩ (bp+2)))
            (m' := Mem.upd sBp.mem brPtr (jbrBlock bd esize (bp+2) bb bc saw tail))
            hf hBp2Expr hroBp (store_jbr_bp sBp.mem brPtr bd esize (bp+1) bb bc saw (bp+2) tail hmBp (by omega))
        have hmA : sA.mem brPtr = some (jbrBlock bd esize (bp+2) bb bc saw tail) := by simp [sA, Mem.upd]
        have hl0A : sA.locals 0 = some (.ptr brPtr 0) := hl0Bp
        have hl1A : sA.locals 1 = some (.int ⟨32, false⟩ need) := hl1Bp
        have hl2A : sA.locals 2 = some (.int ⟨8, false⟩ (byteAt ent bp)) := hl2Bp
        have hmbdA : sA.mem bd = some ent := by
          rw [show sA.mem = Mem.upd sBp.mem brPtr _ from rfl]
          simpa [Mem.upd, hbdne] using hmbdBp
        have hGate2FalseEx : ExS Gen.prog sBp
            (.ite brFillGate (.seq brFillSetSaw brFillRet0) .skip) .normal sBp :=
          ExS.ite (p := Gen.prog) (s := sBp) (c := brFillGate) (a := (.seq brFillSetSaw brFillRet0)) (b := .skip)
            (vc := boolVal false) (bc := false) (r := .normal) (s' := sBp)
            hGeBpFalse (truthy_boolVal false) (by simpa using ExS.skip)
        have hMarkerEx : ExS Gen.prog sBp brFillSuffixMarker .normal sA :=
          ExS.ite (p := Gen.prog) (s := sBp) (c := brFillIsZero) (a := brFillIncBp) (b := brFillSuffixDecBp)
            (vc := boolVal true) (bc := true) (r := .normal) (s' := sA)
            hIsZeroTrue (truthy_boolVal true) hIncBp2Ex
        have hFFEx : ExS Gen.prog sBp brFillSuffixFF .normal sA :=
          ExS.seq (p := Gen.prog) (s := sBp) (a := (.ite brFillGate (.seq brFillSetSaw brFillRet0) .skip))
            (b := brFillSuffixMarker) (s1 := sBp) (r := .normal) (s2 := sA) hGate2FalseEx hMarkerEx
        -- accumulator stores
        have hbbnew : bb * 256 + 255 < 4294967296 := br_no_wrap need bb 255 bc hbclt (by omega) hnw
        have hEvalBB := eval_new_bitbuf sA 255 bb (by omega) (by rw [hl2A, hb255]) hbbnew
          (eval_field_bb sA brPtr bd ent esize (bp+2) bb bc saw tail hmA hl0A hbb)
        let sBB : State := ⟨sA.locals, Mem.upd sA.mem brPtr (jbrBlock bd esize (bp+2) (bb*256+255) bc saw tail), sA.ro⟩
        have hBBEx : ExS Gen.prog sA brFillStoreBB .normal sBB := by
          have hf : EvE Gen.prog sA (.field (.var 0) 24) (.ptr brPtr 24) :=
            EvE.field (EvE.var hl0A) (ptrAddN_ok hmA (by simp [jbrBlock] <;> omega))
          exact ExS.store (p := Gen.prog) (s := sA) (ty := (.int ⟨32, false⟩)) (a := (.field (.var 0) 24))
            (e := (.bin .bor (some ⟨32, false⟩) (.bin .shl (some ⟨32, false⟩)
              (.load (.int ⟨32, false⟩) (.field (.var 0) 24)) (.const (.int ⟨32, false⟩ 8)))
              (.cast ⟨32, false⟩ (.var 2))))
            (pa := (.ptr brPtr 24)) (v := (.int ⟨32, false⟩ (bb*256+255)))
            (m' := Mem.upd sA.mem brPtr (jbrBlock bd esize (bp+2) (bb*256+255) bc saw tail))
            hf hEvalBB (by change sA.ro = false; exact hro) (store_jbr_bb sA.mem brPtr bd esize (bp+2) bb bc saw (bb*256+255) tail hmA hbbnew)
        have hmBB : sBB.mem brPtr = some (jbrBlock bd esize (bp+2) (bb*256+255) bc saw tail) := by simp [sBB, Mem.upd]
        have hl0BB : sBB.locals 0 = some (.ptr brPtr 0) := hl0A
        have hEvalBC := eval_new_bitcount_u32 sBB bc (by omega)
          (eval_field_bc sBB brPtr bd ent esize (bp+2) (bb*256+255) bc saw tail hmBB hl0BB hbc)
        let sBC : State := ⟨sBB.locals, Mem.upd sBB.mem brPtr (jbrBlock bd esize (bp+2) (bb*256+255) (bc+8) saw tail), sBB.ro⟩
        have hBCEx : ExS Gen.prog sBB brFillStoreBC .normal sBC := by
          have hf : EvE Gen.prog sBB (.field (.var 0) 28) (.ptr brPtr 28) :=
            EvE.field (EvE.var hl0BB) (ptrAddN_ok hmBB (by simp [jbrBlock] <;> omega))
          exact ExS.store (p := Gen.prog) (s := sBB) (ty := (.int ⟨32, false⟩)) (a := (.field (.var 0) 28))
            (e := (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
              (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
              (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 8))))))
            (pa := (.ptr brPtr 28)) (v := (.int ⟨32, false⟩ (bc+8)))
            (m' := Mem.upd sBB.mem brPtr (jbrBlock bd esize (bp+2) (bb*256+255) (bc+8) saw tail))
            hf hEvalBC (by change sBB.ro = false; exact hro) (store_jbr_bc sBB.mem brPtr bd esize (bp+2) (bb*256+255) bc saw (bc+8) tail hmBB (by omega))
        have hTailEx : ExS Gen.prog sA brFillSuffixTail .normal sBC :=
          ExS.seq (p := Gen.prog) (s := sA) (a := brFillStoreBB) (b := brFillStoreBC)
            (s1 := sBB) (r := .normal) (s2 := sBC) hBBEx hBCEx
        have hSuf3 : ExS Gen.prog sBp brFillSuffix3 .normal sBC :=
          ExS.seq (p := Gen.prog) (s := sBp) (a := (.ite brFillIsFF brFillSuffixFF .skip)) (b := brFillSuffixTail)
            (s1 := sA) (r := .normal) (s2 := sBC) (ExS.ite (p := Gen.prog) (s := sBp)
              (c := brFillIsFF) (a := brFillSuffixFF) (b := .skip) (vc := boolVal true) (bc := true)
              (r := .normal) (s' := sA) hIsFFTrue (truthy_boolVal true) hFFEx) hTailEx
        have hSuf2 : ExS Gen.prog sSet brFillSuffix2 .normal sBC :=
          ExS.seq (p := Gen.prog) (s := sSet) (a := brFillIncBp) (b := brFillSuffix3)
            (s1 := sBp) (r := .normal) (s2 := sBC) hIncBpEx hSuf3
        have hSuf0 : ExS Gen.prog s0 (.seq brFillSet2 brFillSuffix2) .normal sBC :=
          ExS.seq (p := Gen.prog) (s := s0) (a := brFillSet2) (b := brFillSuffix2)
            (s1 := sSet) (r := .normal) (s2 := sBC) hSet2Ex hSuf2
        have hSuf1 : ExS Gen.prog s0 brFillSuffix1 .normal sBC :=
          ExS.seq (p := Gen.prog) (s := s0) (a := (.ite brFillGate brFillRet0 .skip))
            (b := (.seq brFillSet2 brFillSuffix2)) (s1 := s0) (r := .normal) (s2 := sBC) hGateEx hSuf0
        have hBodyEx : ExS Gen.prog s0 brFillBody .normal sBC :=
          ExS.ite (p := Gen.prog) (s := s0) (c := brFillCond) (a := brFillSuffix1) (b := .brk)
            (vc := boolVal true) (bc := true) (r := .normal) (s' := sBC)
            hCondTrue (truthy_boolVal true) hSuf1
        refine ⟨sBC, .normal, hBodyEx, ?_⟩
        left
        refine ⟨rfl, bp+2, bb*256+255, bc+8, ?_, ?_⟩
        · have hmbdBB : sBB.mem bd = some ent := by
            rw [show sBB.mem = Mem.upd sA.mem brPtr _ from rfl]
            simpa [Mem.upd, hbdne] using hmbdA
          have hmbdBC : sBC.mem bd = some ent := by
            rw [show sBC.mem = Mem.upd sBB.mem brPtr _ from rfl]
            simpa [Mem.upd, hbdne] using hmbdBB
          have hmBC : sBC.mem brPtr = some (jbrBlock bd esize (bp+2) (bb*256+255) (bc+8) saw tail) := by simp [sBC, Mem.upd]
          have hnwBC := br_no_wrap_step need bb 255 bc hbclt (by omega) hnw
          have hspecBC : jpegBrFill.go ent esize need (esize+2) ⟨bp0,bb0,bc0⟩ =
              jpegBrFill.go ent esize need (k-1) ⟨bp+2, bb*256+255, bc+8⟩ := by
            rw [hspec]
            rw [show k = (k-1)+1 from hkdec.symm]
            simp [jpegBrFill.go, hbc_lt, hbp_lt, hb255, hbp1ge_yes, hz]
          have hfuel : esize + 2 + bp0 ≤ (k - 1) + (bp + 2) := by
            have hf := hinv.fuel
            omega
          refine ⟨hl0A, hl1A, hmBC, hmbdBC, hro, by omega, hbbnew, by omega, hsaw, hfuel, hnwBC, hspecBC⟩
        · intro j hj
          simp [sBC, sBB, sA, sBp, sSet, Mem.upd, hj]
      · -- genuine marker: saw_marker = 1, rewind, return 0
        have hIsZeroFalse : EvE Gen.prog sBp brFillIsZero (boolVal false) := by simpa [hz] using hIsZero
        have hSetSawEx : ExS Gen.prog sBp brFillSetSaw .normal
            ⟨sBp.locals, Mem.upd sBp.mem brPtr (jbrBlock bd esize (bp+1) bb bc 1 tail), sBp.ro⟩ := by
          have hf : EvE Gen.prog sBp (.field (.var 0) 32) (.ptr brPtr 32) :=
            EvE.field (EvE.var hl0Bp) (ptrAddN_ok hmBp (by simp [jbrBlock] <;> omega))
          exact ExS.store (p := Gen.prog) (s := sBp) (ty := (.int ⟨32, true⟩)) (a := (.field (.var 0) 32))
            (e := (.const (.int ⟨32, true⟩ 1))) (pa := (.ptr brPtr 32)) (v := (.int ⟨32, true⟩ 1))
            (m' := Mem.upd sBp.mem brPtr (jbrBlock bd esize (bp+1) bb bc 1 tail))
            hf (EvE.const _) hroBp (store_jbr_saw sBp.mem brPtr bd esize (bp+1) bb bc saw tail hmBp)
        let sM : State := ⟨sBp.locals, Mem.upd sBp.mem brPtr (jbrBlock bd esize (bp+1) bb bc 1 tail), sBp.ro⟩
        have hmM : sM.mem brPtr = some (jbrBlock bd esize (bp+1) bb bc 1 tail) := by simp [sM, Mem.upd]
        have hf16M : EvE Gen.prog sM (.field (.var 0) 16) (.ptr brPtr 16) :=
          EvE.field (EvE.var hl0Bp) (ptrAddN_ok hmM (by simp [jbrBlock] <;> omega))
        have hLoadM : EvE Gen.prog sM (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) (.int ⟨64, false⟩ (bp+1)) :=
          EvE.load hf16M (load_u64_at sM.mem brPtr 16 (bp+1) _ hmM (by simp [jbrBlock] <;> omega)
            (by simp [jbrBlock, encodeLE_length, List.take_append, List.take_append_of_le_length,
              List.drop_append, List.drop_of_length_le, List.take_of_length_le]) (by omega))
        have hRewind := eval_bp_minus_one sM bp (by omega) (by omega) hLoadM
        let sEnd : State := ⟨sM.locals, Mem.upd sM.mem brPtr (jbrBlock bd esize bp bb bc 1 tail), sM.ro⟩
        have hDecEx : ExS Gen.prog sM brFillDecBp .normal sEnd := by
          exact ExS.store (p := Gen.prog) (s := sM) (ty := (.int ⟨64, false⟩)) (a := (.field (.var 0) 16))
            (e := (.cast ⟨64, false⟩ (.bin .sub (some ⟨64, false⟩)
              (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
              (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))))
            (pa := (.ptr brPtr 16)) (v := (.int ⟨64, false⟩ bp))
            (m' := Mem.upd sM.mem brPtr (jbrBlock bd esize bp bb bc 1 tail))
            hf16M hRewind (by change sM.ro = false; exact hro)
            (store_jbr_bp sM.mem brPtr bd esize (bp+1) bb bc 1 bp tail hmM (by omega))
        have hRet0Ex : ExS Gen.prog sEnd brFillRet0 (.ret (some (.int ⟨32, true⟩ 0))) sEnd := ExS.ret (EvE.const _)
        have hDecSufEx' : ExS Gen.prog sBp brFillSuffixDecBp (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
          ExS.seq (p := Gen.prog) (s := sBp) (a := brFillSetSaw) (b := (.seq brFillDecBp brFillRet0))
            (s1 := sM) (r := .ret (some (.int ⟨32, true⟩ 0))) (s2 := sEnd)
            hSetSawEx (ExS.seq (p := Gen.prog) (s := sM) (a := brFillDecBp) (b := brFillRet0)
              (s1 := sEnd) (r := .ret (some (.int ⟨32, true⟩ 0))) (s2 := sEnd) hDecEx hRet0Ex)
        have hMarkerEx : ExS Gen.prog sBp brFillSuffixMarker (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
          ExS.ite (p := Gen.prog) (s := sBp) (c := brFillIsZero) (a := brFillIncBp) (b := brFillSuffixDecBp)
            (vc := boolVal false) (bc := false) (r := .ret (some (.int ⟨32, true⟩ 0))) (s' := sEnd)
            hIsZeroFalse (truthy_boolVal false) hDecSufEx'
        have hGate2SkipEx : ExS Gen.prog sBp
            (.ite brFillGate (.seq brFillSetSaw brFillRet0) .skip) .normal sBp :=
          ExS.ite (p := Gen.prog) (s := sBp) (c := brFillGate) (a := (.seq brFillSetSaw brFillRet0)) (b := .skip)
            (vc := boolVal false) (bc := false) (r := .normal) (s' := sBp)
            hGeBpFalse (truthy_boolVal false) (by simpa using ExS.skip)
        have hFFEx : ExS Gen.prog sBp brFillSuffixFF (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
          ExS.seq (p := Gen.prog) (s := sBp) (a := (.ite brFillGate (.seq brFillSetSaw brFillRet0) .skip))
            (b := brFillSuffixMarker) (s1 := sBp) (r := .ret (some (.int ⟨32, true⟩ 0))) (s2 := sEnd)
            hGate2SkipEx hMarkerEx
        have hIsFFIteEx : ExS Gen.prog sBp (.ite brFillIsFF brFillSuffixFF .skip)
            (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
          ExS.ite (p := Gen.prog) (s := sBp) (c := brFillIsFF) (a := brFillSuffixFF) (b := .skip)
            (vc := boolVal true) (bc := true) (r := .ret (some (.int ⟨32, true⟩ 0))) (s' := sEnd)
            hIsFFTrue (truthy_boolVal true) hFFEx
        have hSuf3 : ExS Gen.prog sBp brFillSuffix3 (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
          ExS.seq_ret (p := Gen.prog) (s := sBp) (a := (.ite brFillIsFF brFillSuffixFF .skip))
            (b := brFillSuffixTail) (s1 := sEnd) (v := some (.int ⟨32, true⟩ 0)) hIsFFIteEx
        have hSuf2 : ExS Gen.prog sSet brFillSuffix2 (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
          ExS.seq (p := Gen.prog) (s := sSet) (a := brFillIncBp) (b := brFillSuffix3)
            (s1 := sBp) (r := .ret (some (.int ⟨32, true⟩ 0))) (s2 := sEnd) hIncBpEx hSuf3
        have hSuf0 : ExS Gen.prog s0 (.seq brFillSet2 brFillSuffix2)
            (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
          ExS.seq (p := Gen.prog) (s := s0) (a := brFillSet2) (b := brFillSuffix2)
            (s1 := sSet) (r := .ret (some (.int ⟨32, true⟩ 0))) (s2 := sEnd) hSet2Ex hSuf2
        have hSuf1 : ExS Gen.prog s0 brFillSuffix1 (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
          ExS.seq (p := Gen.prog) (s := s0) (a := (.ite brFillGate brFillRet0 .skip))
            (b := (.seq brFillSet2 brFillSuffix2)) (s1 := s0)
            (r := .ret (some (.int ⟨32, true⟩ 0))) (s2 := sEnd) hGateEx hSuf0
        have hBodyEx : ExS Gen.prog s0 brFillBody (.ret (some (.int ⟨32, true⟩ 0))) sEnd :=
          ExS.ite (p := Gen.prog) (s := s0) (c := brFillCond) (a := brFillSuffix1) (b := .brk)
            (vc := boolVal true) (bc := true) (r := .ret (some (.int ⟨32, true⟩ 0))) (s' := sEnd)
            hCondTrue (truthy_boolVal true) hSuf1
        refine ⟨sEnd, .ret (some (.int ⟨32, true⟩ 0)), hBodyEx, ?_⟩
        right
        refine ⟨rfl, ?_, bp, bb, bc, 1, ?_, ?_⟩
        · rw [show k = (k-1)+1 from hkdec.symm]
          simp [jpegBrFill.go, hbc_lt, hbp_lt, hb255, hbp1ge_yes, hz]
        · simp [sEnd, Mem.upd]
        · intro j hj
          simp [sEnd, sM, sBp, sSet, Mem.upd, hj]
  · -- ordinary byte: consume one byte, update bitbuf/bitcount, continue
    have hIsFFFalse : EvE Gen.prog sBp brFillIsFF (boolVal false) := by simpa [hb255] using hIsFF
    have hFFSkipEx : ExS Gen.prog sBp (.ite brFillIsFF brFillSuffixFF .skip) .normal sBp :=
      ExS.ite (p := Gen.prog) (s := sBp) (c := brFillIsFF) (a := brFillSuffixFF) (b := .skip)
        (vc := boolVal false) (bc := false) (r := .normal) (s' := sBp)
        hIsFFFalse (truthy_boolVal false) (by simpa using ExS.skip)
    have hbval : byteAt ent bp < 256 := byteAt_lt ent bp
    have hbbnew : bb * 256 + byteAt ent bp < 4294967296 := br_no_wrap need bb (byteAt ent bp) bc hbclt hbval hnw
    have hEvalBB := eval_new_bitbuf sBp (byteAt ent bp) bb hbval hl2Bp hbbnew
      (eval_field_bb sBp brPtr bd ent esize (bp+1) bb bc saw tail hmBp hl0Bp hbb)
    let sBB : State := ⟨sBp.locals, Mem.upd sBp.mem brPtr (jbrBlock bd esize (bp+1) (bb*256+byteAt ent bp) bc saw tail), sBp.ro⟩
    have hBBEx : ExS Gen.prog sBp brFillStoreBB .normal sBB := by
      have hf : EvE Gen.prog sBp (.field (.var 0) 24) (.ptr brPtr 24) :=
        EvE.field (EvE.var hl0Bp) (ptrAddN_ok hmBp (by simp [jbrBlock] <;> omega))
      exact ExS.store (p := Gen.prog) (s := sBp) (ty := (.int ⟨32, false⟩)) (a := (.field (.var 0) 24))
        (e := (.bin .bor (some ⟨32, false⟩) (.bin .shl (some ⟨32, false⟩)
          (.load (.int ⟨32, false⟩) (.field (.var 0) 24)) (.const (.int ⟨32, false⟩ 8)))
          (.cast ⟨32, false⟩ (.var 2))))
        (pa := (.ptr brPtr 24)) (v := (.int ⟨32, false⟩ (bb*256+byteAt ent bp)))
        (m' := Mem.upd sBp.mem brPtr (jbrBlock bd esize (bp+1) (bb*256+byteAt ent bp) bc saw tail))
        hf hEvalBB hroBp (store_jbr_bb sBp.mem brPtr bd esize (bp+1) bb bc saw (bb*256+byteAt ent bp) tail hmBp hbbnew)
    have hmBB : sBB.mem brPtr = some (jbrBlock bd esize (bp+1) (bb*256+byteAt ent bp) bc saw tail) := by simp [sBB, Mem.upd]
    have hl0BB : sBB.locals 0 = some (.ptr brPtr 0) := hl0Bp
    have hEvalBC := eval_new_bitcount_u32 sBB bc (by omega)
      (eval_field_bc sBB brPtr bd ent esize (bp+1) (bb*256+byteAt ent bp) bc saw tail hmBB hl0BB hbc)
    let sBC : State := ⟨sBB.locals, Mem.upd sBB.mem brPtr (jbrBlock bd esize (bp+1) (bb*256+byteAt ent bp) (bc+8) saw tail), sBB.ro⟩
    have hBCEx : ExS Gen.prog sBB brFillStoreBC .normal sBC := by
      have hf : EvE Gen.prog sBB (.field (.var 0) 28) (.ptr brPtr 28) :=
        EvE.field (EvE.var hl0BB) (ptrAddN_ok hmBB (by simp [jbrBlock] <;> omega))
      exact ExS.store (p := Gen.prog) (s := sBB) (ty := (.int ⟨32, false⟩)) (a := (.field (.var 0) 28))
        (e := (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 8))))))
        (pa := (.ptr brPtr 28)) (v := (.int ⟨32, false⟩ (bc+8)))
        (m' := Mem.upd sBB.mem brPtr (jbrBlock bd esize (bp+1) (bb*256+byteAt ent bp) (bc+8) saw tail))
        hf hEvalBC (by change sBB.ro = false; exact hro) (store_jbr_bc sBB.mem brPtr bd esize (bp+1) (bb*256+byteAt ent bp) bc saw (bc+8) tail hmBB (by omega))
    have hTailEx : ExS Gen.prog sBp brFillSuffixTail .normal sBC :=
      ExS.seq (p := Gen.prog) (s := sBp) (a := brFillStoreBB) (b := brFillStoreBC)
        (s1 := sBB) (r := .normal) (s2 := sBC) hBBEx hBCEx
    have hSuf3 : ExS Gen.prog sBp brFillSuffix3 .normal sBC :=
      ExS.seq (p := Gen.prog) (s := sBp) (a := (.ite brFillIsFF brFillSuffixFF .skip)) (b := brFillSuffixTail)
        (s1 := sBp) (r := .normal) (s2 := sBC) hFFSkipEx hTailEx
    have hSuf2 : ExS Gen.prog sSet brFillSuffix2 .normal sBC :=
      ExS.seq (p := Gen.prog) (s := sSet) (a := brFillIncBp) (b := brFillSuffix3)
        (s1 := sBp) (r := .normal) (s2 := sBC) hIncBpEx hSuf3
    have hSuf0 : ExS Gen.prog s0 (.seq brFillSet2 brFillSuffix2) .normal sBC :=
      ExS.seq (p := Gen.prog) (s := s0) (a := brFillSet2) (b := brFillSuffix2)
        (s1 := sSet) (r := .normal) (s2 := sBC) hSet2Ex hSuf2
    have hSuf1 : ExS Gen.prog s0 brFillSuffix1 .normal sBC :=
      ExS.seq (p := Gen.prog) (s := s0) (a := (.ite brFillGate brFillRet0 .skip))
        (b := (.seq brFillSet2 brFillSuffix2)) (s1 := s0) (r := .normal) (s2 := sBC) hGateEx hSuf0
    have hBodyEx : ExS Gen.prog s0 brFillBody .normal sBC :=
      ExS.ite (p := Gen.prog) (s := s0) (c := brFillCond) (a := brFillSuffix1) (b := .brk)
        (vc := boolVal true) (bc := true) (r := .normal) (s' := sBC)
        hCondTrue (truthy_boolVal true) hSuf1
    refine ⟨sBC, .normal, hBodyEx, ?_⟩
    left
    refine ⟨rfl, bp+1, bb*256+byteAt ent bp, bc+8, ?_, ?_⟩
    · have hmbdBB : sBB.mem bd = some ent := by
        rw [show sBB.mem = Mem.upd sBp.mem brPtr _ from rfl]
        simpa [Mem.upd, hbdne] using hmbdBp
      have hmbdBC : sBC.mem bd = some ent := by
        rw [show sBC.mem = Mem.upd sBB.mem brPtr _ from rfl]
        simpa [Mem.upd, hbdne] using hmbdBB
      have hmBC : sBC.mem brPtr = some (jbrBlock bd esize (bp+1) (bb*256+byteAt ent bp) (bc+8) saw tail) := by simp [sBC, Mem.upd]
      have hnwBC := br_no_wrap_step need bb (byteAt ent bp) bc hbclt hbval hnw
      have hspecBC : jpegBrFill.go ent esize need (esize+2) ⟨bp0,bb0,bc0⟩ =
          jpegBrFill.go ent esize need (k-1) ⟨bp+1, bb*256+byteAt ent bp, bc+8⟩ := by
        rw [hspec]
        rw [show k = (k-1)+1 from hkdec.symm]
        simp [jpegBrFill.go, hbc_lt, hbp_lt, hb255]
      have hfuel : esize + 2 + bp0 ≤ (k - 1) + (bp + 1) := by
        have hf := hinv.fuel
        omega
      refine ⟨hl0Bp, hl1Bp, hmBC, hmbdBC, hro, by omega, hbbnew, by omega, hsaw, hfuel, hnwBC, hspecBC⟩
    · intro j hj
      simp [sBC, sBB, sBp, sSet, Mem.upd, hj]

/-
  Complete loop induction: structural recursion on the remaining fuel.
-/
theorem ni_jpeg_br_fill_loop_exs (s0 : State) (brPtr bd : Nat) (ent : List UInt8)
    (esize need bp0 bb0 bc0 : Nat) (bp bb bc saw k : Nat) (tail : List UInt8)
    (hbd : bd < 4294967296) (hbdne : bd ≠ brPtr) (hmdata : s0.mem bd = some ent)
    (hesize : esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
    (hneedtop : need + 8 ≤ 4294967296)
    (hinv : JBrInv s0 brPtr bd ent esize need bp0 bb0 bc0 k bp bb bc saw tail) :
    ∃ s' o, ExS Gen.prog s0 brFillLoop o s' ∧
      JBrLoopDone s0 s' brPtr bd ent esize need bp0 bb0 bc0 saw tail o := by
  revert s0 bp bb bc saw hmdata hinv
  induction k with
  | zero =>
      intro s0 bp bb bc saw hmdata hinv
      have hf := hinv.fuel
      have hle := hinv.bple
      omega
  | succ k ih =>
      intro s0 bp bb bc saw hmdata hinv
      have hl0 := hinv.loc0
      have hl1 := hinv.loc1
      have hmbr := hinv.mbr
      have hbp_le := hinv.bple
      have hbc := hinv.bclt
      have hspec := hinv.spec
      have hbp64 : bp < 18446744073709551616 := by omega
      have hf_bc := eval_field_bc s0 brPtr bd ent esize bp bb bc saw tail hmbr hl0 hbc
      have hf_bp := eval_field_bp s0 brPtr bd ent esize bp bb bc saw tail hmbr hl0 hbp64
      have hf_size := eval_field_size s0 brPtr bd ent esize bp bb bc saw tail hmbr hl0 hesize64
      have hGeBin : EvE Gen.prog s0 brFillGate (boolVal (decide (bp ≥ esize))) := by
        refine EvE.bin hf_bp hf_size ?_
        rw [bin_u64_ge]
      by_cases hbcge : bc ≥ need
      · have hCondFalse : EvE Gen.prog s0 brFillCond (boolVal false) := by
          have hdec : decide (bc < need) = false := decide_eq_false (by omega)
          exact EvE.bin hf_bc (EvE.var hl1) (by rw [bin_u32_lt, hdec])
        refine ⟨s0, .normal, ?_, ?_⟩
        · dsimp [brFillLoop]
          exact ExS.loop_brk (body := brFillBody) (step := .skip)
            (ExS.ite (p := Gen.prog) (s := s0) (c := brFillCond) (a := brFillSuffix1) (b := .brk)
              (vc := boolVal false) (bc := false) (r := .brk) (s' := s0)
              hCondFalse (truthy_boolVal false) (by simpa using ExS.brk))
        · left
          refine ⟨rfl, bp, bb, bc, ?_, hmbr, ?_⟩
          · rw [hspec]
            exact jpegBrFill_go_some_of_ge ent esize need (k+1) bp bb bc hbcge (by omega)
          · intro j hj
            rfl
      · by_cases hbpge : bp ≥ esize
        · have hCondTrue : EvE Gen.prog s0 brFillCond (boolVal true) := by
            have hdec : decide (bc < need) = true := decide_eq_true (by omega)
            exact EvE.bin hf_bc (EvE.var hl1) (by rw [bin_u32_lt, hdec])
          have hgeTrue : EvE Gen.prog s0 brFillGate (boolVal true) := by
            rw [show decide (bp ≥ esize) = true from decide_eq_true hbpge] at hGeBin
            exact hGeBin
          refine ⟨s0, .ret (some (.int ⟨32, true⟩ 0)), ?_, ?_⟩
          · dsimp [brFillLoop]
            exact ExS.loop_ret (body := brFillBody) (step := .skip)
              (ExS.ite (p := Gen.prog) (s := s0) (c := brFillCond) (a := brFillSuffix1) (b := .brk)
                (vc := boolVal true) (bc := true) (r := .ret (some (.int ⟨32, true⟩ 0))) (s' := s0)
                hCondTrue (truthy_boolVal true)
                (ExS.seq_ret (p := Gen.prog) (s := s0) (a := (.ite brFillGate brFillRet0 .skip))
                  (b := (.seq brFillSet2 brFillSuffix2)) (s1 := s0) (v := some (.int ⟨32, true⟩ 0))
                  (ExS.ite (p := Gen.prog) (s := s0) (c := brFillGate) (a := brFillRet0) (b := .skip)
                    (vc := boolVal true) (bc := true) (r := .ret (some (.int ⟨32, true⟩ 0))) (s' := s0)
                    hgeTrue (truthy_boolVal true) (ExS.ret (EvE.const _)))))
          · right
            refine ⟨rfl, ?_, bp, bb, bc, saw, hmbr, ?_⟩
            · rw [hspec]
              exact jpegBrFill_go_none_of_ge ent esize need (k+1) bp bb bc (by omega) hbpge (by omega)
            · intro j hj
              rfl
        · obtain ⟨s1, o1, hstep, hdone1⟩ :=
            ni_jpeg_br_fill_step_exs s0 brPtr bd ent esize need bp0 bb0 bc0 bp bb bc saw (k+1) tail
              hbd hbdne hmdata hesize hesize64 hneedtop hinv (by omega) (by omega)
          rcases hdone1 with hnorm | hret
          · rcases hnorm with ⟨ho1, bp', bb', bc', hinv1, hmem1⟩
            obtain ⟨s', o, hrec, hdone_rec⟩ := ih s1 bp' bb' bc' saw (hinv1.mbd) hinv1
            refine ⟨s', o, ?_, jbrLoopDone_rebase s0 s1 s' brPtr bd ent esize need bp0 bb0 bc0 saw tail o hmem1 hdone_rec⟩
            dsimp [brFillLoop]
            exact ExS.loop_next (p := Gen.prog) (s := s0) (body := brFillBody) (step := .skip)
              (s1 := s1) (s2 := s1) (r := o) (o := .normal)
              (by rw [← ho1]; exact hstep) (Or.inl rfl) (by simpa using ExS.skip) hrec
          · rcases hret with ⟨ho1, hspecnone, bp', bb', bc', saw', hm1, hmem1⟩
            refine ⟨s1, .ret (some (.int ⟨32, true⟩ 0)), ?_, ?_⟩
            · dsimp [brFillLoop]
              exact ExS.loop_ret (body := brFillBody) (step := .skip) (by rw [← ho1]; exact hstep)
            · right
              refine ⟨rfl, ?_, bp', bb', bc', saw', hm1, hmem1⟩
              rw [hspec]
              exact hspecnone

theorem ni_jpeg_br_fill_exs (m : Mem) (brPtr bd : Nat) (ent : List UInt8)
    (esize : Nat) (hesize : esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
    (bytePos bitbuf bitcount : Nat) (hbp : bytePos ≤ esize)
    (hbb : bitbuf < 4294967296) (hbc : bitcount < 4294967296)
    (saw : Nat) (hsaw : saw < 4294967296)
    (tail : List UInt8)
    (hent : m brPtr = some (jbrBlock bd esize bytePos bitbuf bitcount saw tail))
    (hbd : bd < 4294967296) (hbdne : bd ≠ brPtr) (hmdata : m bd = some ent)
    (need : Nat) (hneed : need < 4294967296) (hneedtop : need + 8 ≤ 4294967296)
    (hnw : (bitbuf + 1) * 2 ^ (8 * brSteps need bitcount) ≤ 4294967296)
    (ro : Bool) (hro : ro = false) :
    ∃ s' o, ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ need], m, ro⟩
      Gen.ni_jpeg_br_fill.body o s' ∧
      ((o = .ret (some (.int ⟨32, true⟩ 0)) ∧
          jpegBrFill ent esize need ⟨bytePos, bitbuf, bitcount⟩ = none ∧
          ∃ bp bb bc sw : Nat,
            s'.mem brPtr = some (jbrBlock bd esize bp bb bc sw tail) ∧
            (∀ j, j ≠ brPtr → s'.mem j = m j)) ∨
       (∃ br' : JBr, o = .ret (some (.int ⟨32, true⟩ 1)) ∧
          jpegBrFill ent esize need ⟨bytePos, bitbuf, bitcount⟩ = some br' ∧
          s'.mem brPtr = some (jbrBlock bd esize br'.bytePos br'.bitbuf br'.bitcount saw tail) ∧
          (∀ j, j ≠ brPtr → s'.mem j = m j))) := by
  let s0 : State := ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ need], m, ro⟩
  have hl0 : s0.locals 0 = some (.ptr brPtr 0) := rfl
  have hl1 : s0.locals 1 = some (.int ⟨32, false⟩ need) := rfl
  have hinv : JBrInv s0 brPtr bd ent esize need bytePos bitbuf bitcount
      (esize + 2) bytePos bitbuf bitcount saw tail := by
    refine ⟨hl0, hl1, hent, hmdata, hro, hbp, hbb, hbc, hsaw, by omega, hnw, ?_⟩
    rfl
  obtain ⟨s', o, hloop, hdone⟩ :=
    ni_jpeg_br_fill_loop_exs s0 brPtr bd ent esize need bytePos bitbuf bitcount
      bytePos bitbuf bitcount saw (esize + 2) tail hbd hbdne hmdata hesize hesize64 hneedtop hinv
  dsimp [JBrLoopDone] at hdone
  rcases hdone with hbrk | hfail
  · rcases hbrk with ⟨ho, bp, bb, bc, hspec, hm, hother⟩
    refine ⟨s', .ret (some (.int ⟨32, true⟩ 1)), ?_, ?_⟩
    · dsimp [Gen.ni_jpeg_br_fill]
      rw [← brFillLoop_eq]
      have hloopbrk : ExS Gen.prog s0 brFillLoop .normal s' := by
        rw [← ho]
        exact hloop
      exact ExS.seq hloopbrk (ExS.ret (EvE.const _))
    · right
      refine ⟨⟨bp, bb, bc⟩, rfl, ?_, ?_, ?_⟩
      · change jpegBrFill.go ent esize need (esize + 2) ⟨bytePos, bitbuf, bitcount⟩ = some ⟨bp, bb, bc⟩
        rw [hspec]
      · simpa using hm
      · intro j hj
        exact hother j hj
  · rcases hfail with ⟨ho, hspec, bp, bb, bc, sw, hm, hother⟩
    refine ⟨s', .ret (some (.int ⟨32, true⟩ 0)), ?_, ?_⟩
    · dsimp [Gen.ni_jpeg_br_fill]
      rw [← brFillLoop_eq]
      have hloop0 : ExS Gen.prog s0 brFillLoop (.ret (some (.int ⟨32, true⟩ 0))) s' := by
        rw [← ho]
        exact hloop
      exact ExS.seq_ret hloop0
    · left
      refine ⟨rfl, ?_, bp, bb, bc, sw, hm, ?_⟩
      · change jpegBrFill.go ent esize need (esize + 2) ⟨bytePos, bitbuf, bitcount⟩ = none
        rw [hspec]
      · intro j hj
        exact hother j hj

end NANO.C.Proofs
