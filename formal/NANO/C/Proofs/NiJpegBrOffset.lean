/-
  Offset-generalized bit-reader refinement wrappers.

  The decode prologue materializes the bit-reader block as
  `jbrBlock' bd off ... tail`, whose data-pointer field is `.ptr bd off`.
  The existing `NiJpegBrFill` / `NiJpegBrGetBits` / `NiJpegHuffman` proofs
  cover `.ptr bd 0`; this module generalizes them to an arbitrary data offset
  `off`, matching the specification on `tail.drop off`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegBrGetBits
import NANO.C.Proofs.NiJpegHuffman
import NANO.C.Proofs.NiJpegHuffmanTop
import NANO.C.Proofs.NiJpegDecodeEntry

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ## Offset bit-reader block model -/

/-- The bit-reader struct materialized as a byte block, with the data pointer
    field encoding `.ptr bd off`. -/
def jbrBlockO (bd off esize bytePos bitbuf bitcount saw : Nat) (tail : List UInt8) : List UInt8 :=
  encodeLE 8 (ptrPack (.ptr bd off)) ++ encodeLE 8 esize ++ encodeLE 8 bytePos ++
  encodeLE 4 bitbuf ++ encodeLE 4 bitcount ++ encodeLE 4 saw ++ tail

/-- Extended offset block with the `value` (u32) and `sym` (u8) fields. -/
def jbrBlockVO (bd off esize bp bb bc saw val sym : Nat) (tail : List UInt8) : List UInt8 :=
  jbrBlockO bd off esize bp bb bc saw (encodeLE 4 val ++ encodeLE 1 sym ++ tail)

@[simp] theorem jbrBlockO_length (bd off esize bp bb bc saw : Nat) (tail : List UInt8) :
    (jbrBlockO bd off esize bp bb bc saw tail).length = 36 + tail.length := by
  simp [jbrBlockO, encodeLE_length]
  omega

@[simp] theorem jbrBlockVO_length (bd off esize bp bb bc saw val sym : Nat) (tail : List UInt8) :
    (jbrBlockVO bd off esize bp bb bc saw val sym tail).length = 41 + tail.length := by
  simp [jbrBlockVO, jbrBlockO, encodeLE_length]
  omega

/-- Bridge to the prologue's block representation. -/
theorem jbrBlockO_eq_jbrBlock' (bd off esize bp bb bc saw : Nat) (tail : List UInt8) :
    jbrBlockO bd off esize bp bb bc saw tail =
      jbrBlock' bd off esize bp bb bc saw tail := rfl

theorem jbrBlockO_off_zero (bd esize bp bb bc saw : Nat) (tail : List UInt8) :
    jbrBlockO bd 0 esize bp bb bc saw tail =
      jbrBlock bd esize bp bb bc saw tail := rfl

theorem jbrBlockVO_off_zero (bd esize bp bb bc saw val sym : Nat) (tail : List UInt8) :
    jbrBlockVO bd 0 esize bp bb bc saw val sym tail =
      jbrBlockV bd esize bp bb bc saw val sym tail := rfl

/-- Reading a byte from `d.drop off` at relative position `i` equals reading
    it from `d` at absolute position `off + i`. -/
@[simp] theorem byteAt_drop (d : List UInt8) (off i : Nat) :
    byteAt (d.drop off) i = byteAt d (off + i) := by
  unfold byteAt
  have h : (d.drop off).getD i 0 = d.getD (off + i) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]
  rw [h]

theorem jbrBlockO_load_data (m : Mem) (brPtr bd off esize bp bb bc saw : Nat)
    (tail : List UInt8)
    (hm : m brPtr = some (jbrBlockO bd off esize bp bb bc saw tail))
    (hbd : bd < 4294967296) (hoff : off < 4294967295) :
    load m Ty.ptr (.ptr brPtr 0) = .ok (.ptr bd off) := by
  simp only [load, Ty.size, readBytes, hm]
  change Res.bind
    (if 0 + 8 ≤ (jbrBlockO bd off esize bp bb bc saw tail).length
     then Res.ok ((jbrBlockO bd off esize bp bb bc saw tail).take (0 + 8)) else Res.ub)
    (fun bs => Res.ok (ptrUnpack (decodeLE bs))) = .ok (.ptr bd off)
  rw [if_pos (show 0 + 8 ≤ (jbrBlockO bd off esize bp bb bc saw tail).length from by simp [jbrBlockO])]
  change Res.ok (ptrUnpack (decodeLE ((jbrBlockO bd off esize bp bb bc saw tail).take 8))) =
    .ok (.ptr bd off)
  have htake : (jbrBlockO bd off esize bp bb bc saw tail).take 8 =
      encodeLE 8 (1 + bd * 4294967296 + off) := by
    simp [jbrBlockO, ptrPack]
  rw [htake, decodeLE_encodeLE]
  have hv : (1 + bd * 4294967296 + off) % 256 ^ 8 = 1 + bd * 4294967296 + off := by
    rw [Nat.mod_eq_of_lt]
    omega
  rw [hv]
  have hne : 1 + bd * 4294967296 + off ≠ 0 := by omega
  have hsub : 1 + bd * 4294967296 + off - 1 = bd * 4294967296 + off := by omega
  have hdiv : (1 + bd * 4294967296 + off - 1) / 4294967296 = bd := by
    rw [hsub, Nat.mul_comm bd 4294967296,
      Nat.mul_add_div (by norm_num : 0 < 4294967296),
      Nat.div_eq_of_lt (show off < 4294967296 by omega)]
    omega
  have hmod : (1 + bd * 4294967296 + off - 1) % 4294967296 = off := by
    rw [hsub, Nat.mul_comm bd 4294967296, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (show off < 4294967296 by omega)]
  rw [ptrUnpack]
  simp only [hne, ↓reduceIte]
  rw [hdiv, hmod]

/-! ## Field slices and patch/store lemmas -/

theorem jbrBlockO_slice_size (bd off esize bp bb bc saw : Nat) (tail : List UInt8) :
    ((jbrBlockO bd off esize bp bb bc saw tail).drop 8).take 8 = encodeLE 8 esize := by
  simp [jbrBlockO, encodeLE_length, List.take_append, List.take_append_of_le_length,
        List.drop_append, List.drop_of_length_le, List.take_of_length_le]

theorem jbrBlockO_slice_bp (bd off esize bp bb bc saw : Nat) (tail : List UInt8) :
    ((jbrBlockO bd off esize bp bb bc saw tail).drop 16).take 8 = encodeLE 8 bp := by
  simp [jbrBlockO, encodeLE_length, List.take_append, List.take_append_of_le_length,
        List.drop_append, List.drop_of_length_le, List.take_of_length_le]

theorem jbrBlockO_slice_bb (bd off esize bp bb bc saw : Nat) (tail : List UInt8) :
    ((jbrBlockO bd off esize bp bb bc saw tail).drop 24).take 4 = encodeLE 4 bb := by
  simp [jbrBlockO, encodeLE_length, List.take_append, List.take_append_of_le_length,
        List.drop_append, List.drop_of_length_le, List.take_of_length_le]

theorem jbrBlockO_slice_bc (bd off esize bp bb bc saw : Nat) (tail : List UInt8) :
    ((jbrBlockO bd off esize bp bb bc saw tail).drop 28).take 4 = encodeLE 4 bc := by
  simp [jbrBlockO, encodeLE_length, List.take_append, List.take_append_of_le_length,
        List.drop_append, List.drop_of_length_le, List.take_of_length_le]

theorem jbrPatchO_bp (bd off esize bp bb bc saw bp' : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlockO bd off esize bp bb bc saw tail) 16 (encodeLE 8 bp') =
      jbrBlockO bd off esize bp' bb bc saw tail := by
  simp [jbrPatch, jbrBlockO, encodeLE_length, List.take_append,
        List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
        List.drop_append_of_le_length, List.take_of_length_le]

theorem jbrPatchO_bb (bd off esize bp bb bc saw bb' : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlockO bd off esize bp bb bc saw tail) 24 (encodeLE 4 bb') =
      jbrBlockO bd off esize bp bb' bc saw tail := by
  simp [jbrPatch, jbrBlockO, encodeLE_length, List.take_append,
        List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
        List.drop_append_of_le_length, List.take_of_length_le]

theorem jbrPatchO_bc (bd off esize bp bb bc saw bc' : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlockO bd off esize bp bb bc saw tail) 28 (encodeLE 4 bc') =
      jbrBlockO bd off esize bp bb bc' saw tail := by
  simp [jbrPatch, jbrBlockO, encodeLE_length, List.take_append,
        List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
        List.drop_append_of_le_length, List.take_of_length_le]

theorem jbrPatchO_saw (bd off esize bp bb bc saw sw' : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlockO bd off esize bp bb bc saw tail) 32 (encodeLE 4 sw') =
      jbrBlockO bd off esize bp bb bc sw' tail := by
  simp [jbrPatch, jbrBlockO, encodeLE_length, List.take_append,
        List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
        List.drop_append_of_le_length, List.take_of_length_le]

theorem store_jbrO_bp (m : Mem) (brPtr bd off esize bp bb bc saw bp' : Nat)
    (tail : List UInt8)
    (hm : m brPtr = some (jbrBlockO bd off esize bp bb bc saw tail))
    (hv : bp' < 18446744073709551616) :
    store m (.int ⟨64, false⟩) (.ptr brPtr 16) (.int ⟨64, false⟩ bp') =
      .ok (m.upd brPtr (jbrBlockO bd off esize bp' bb bc saw tail)) := by
  rw [store_u64_at m brPtr 16 bp' _ hm (by simp [jbrBlockO] <;> omega) hv]
  rw [jbrPatchO_bp]

theorem store_jbrO_bb (m : Mem) (brPtr bd off esize bp bb bc saw bb' : Nat)
    (tail : List UInt8)
    (hm : m brPtr = some (jbrBlockO bd off esize bp bb bc saw tail))
    (hv : bb' < 4294967296) :
    store m (.int ⟨32, false⟩) (.ptr brPtr 24) (.int ⟨32, false⟩ bb') =
      .ok (m.upd brPtr (jbrBlockO bd off esize bp bb' bc saw tail)) := by
  rw [store_u32_at m brPtr 24 bb' _ hm (by simp [jbrBlockO] <;> omega) hv]
  rw [jbrPatchO_bb]

theorem store_jbrO_bc (m : Mem) (brPtr bd off esize bp bb bc saw bc' : Nat)
    (tail : List UInt8)
    (hm : m brPtr = some (jbrBlockO bd off esize bp bb bc saw tail))
    (hv : bc' < 4294967296) :
    store m (.int ⟨32, false⟩) (.ptr brPtr 28) (.int ⟨32, false⟩ bc') =
      .ok (m.upd brPtr (jbrBlockO bd off esize bp bb bc' saw tail)) := by
  rw [store_u32_at m brPtr 28 bc' _ hm (by simp [jbrBlockO] <;> omega) hv]
  rw [jbrPatchO_bc]

theorem store_jbrO_saw (m : Mem) (brPtr bd off esize bp bb bc saw : Nat)
    (tail : List UInt8)
    (hm : m brPtr = some (jbrBlockO bd off esize bp bb bc saw tail)) :
    store m (.int ⟨32, true⟩) (.ptr brPtr 32) (.int ⟨32, true⟩ 1) =
      .ok (m.upd brPtr (jbrBlockO bd off esize bp bb bc 1 tail)) := by
  rw [store_i32_at m brPtr 32 1 _ hm (by simp [jbrBlockO] <;> omega)
    (by omega : 1 < 4294967296)]
  rw [jbrPatchO_saw]

/-! ## Extended offset block slices and field stores -/

theorem jbrBlockVO_slice_val (bd off esize bp bb bc saw val sym : Nat) (tail : List UInt8) :
    ((jbrBlockVO bd off esize bp bb bc saw val sym tail).drop 36).take 4 =
      encodeLE 4 val := by
  simp [jbrBlockVO, jbrBlockO, encodeLE_length, List.take_append,
    List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
    List.take_of_length_le]

theorem jbrBlockVO_slice_sym (bd off esize bp bb bc saw val sym : Nat) (tail : List UInt8) :
    ((jbrBlockVO bd off esize bp bb bc saw val sym tail).drop 40).take 1 =
      encodeLE 1 sym := by
  simp [jbrBlockVO, jbrBlockO, encodeLE_length, List.take_append,
    List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
    List.take_of_length_le]

theorem jbrPatchVO_val (bd off esize bp bb bc saw val sym val' : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlockVO bd off esize bp bb bc saw val sym tail) 36 (encodeLE 4 val') =
      jbrBlockVO bd off esize bp bb bc saw val' sym tail := by
  simp [jbrPatch, jbrBlockVO, jbrBlockO, encodeLE_length, List.take_append,
    List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
    List.drop_append_of_le_length, List.take_of_length_le]

theorem jbrPatchVO_sym (bd off esize bp bb bc saw val sym sym' : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlockVO bd off esize bp bb bc saw val sym tail) 40 (encodeLE 1 sym') =
      jbrBlockVO bd off esize bp bb bc saw val sym' tail := by
  simp [jbrPatch, jbrBlockVO, jbrBlockO, encodeLE_length, List.take_append,
    List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
    List.drop_append_of_le_length, List.take_of_length_le]

theorem store_jbrVO_val (m : Mem) (brPtr bd off esize bp bb bc saw val sym val' : Nat)
    (tail : List UInt8)
    (hm : m brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail))
    (hv : val' < 4294967296) :
    store m (.int ⟨32, false⟩) (.ptr brPtr 36) (.int ⟨32, false⟩ val') =
      .ok (m.upd brPtr (jbrBlockVO bd off esize bp bb bc saw val' sym tail)) := by
  have ho : 36 + 4 ≤ (jbrBlockVO bd off esize bp bb bc saw val sym tail).length := by
    simp [jbrBlockVO, jbrBlockO] <;> omega
  have hst := store_u32_at m brPtr 36 val' _ hm ho hv
  rw [hst]
  rw [jbrPatchVO_val]

theorem store_jbrVO_sym (m : Mem) (brPtr bd off esize bp bb bc saw val sym sym' : Nat)
    (tail : List UInt8)
    (hm : m brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail))
    (hv : sym' < 256) :
    store m (.int ⟨8, false⟩) (.ptr brPtr 40) (.int ⟨8, false⟩ sym') =
      .ok (m.upd brPtr (jbrBlockVO bd off esize bp bb bc saw val sym' tail)) := by
  have hbytes : IntTy.bytes ⟨8, false⟩ = 1 := rfl
  have hlen : (encodeLE 1 sym').length = 1 := encodeLE_length 1 sym'
  simp only [store, writeBytes, jbrPatch, hm, hbytes, hlen]
  have ho : 40 + 1 ≤ (jbrBlockVO bd off esize bp bb bc saw val sym tail).length := by
    simp [jbrBlockVO, jbrBlockO] <;> omega
  rw [if_pos ho]
  simp only [if_true]
  congr 1

theorem jbrBlockVO_eq_O (bd off esize bp bb bc saw val sym : Nat) (tail : List UInt8) :
    jbrBlockVO bd off esize bp bb bc saw val sym tail =
      jbrBlockO bd off esize bp bb bc saw (encodeLE 4 val ++ encodeLE 1 sym ++ tail) := rfl

theorem store_jbrVO_bb (m : Mem) (brPtr bd off esize bp bb bc saw val sym bb' : Nat)
    (tail : List UInt8)
    (hm : m brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail))
    (hv : bb' < 4294967296) :
    store m (.int ⟨32, false⟩) (.ptr brPtr 24) (.int ⟨32, false⟩ bb') =
      .ok (m.upd brPtr (jbrBlockVO bd off esize bp bb' bc saw val sym tail)) := by
  simpa [jbrBlockVO] using
    (store_jbrO_bb m brPtr bd off esize bp bb bc saw bb'
      (encodeLE 4 val ++ encodeLE 1 sym ++ tail) hm hv)

theorem store_jbrVO_bc (m : Mem) (brPtr bd off esize bp bb bc saw val sym bc' : Nat)
    (tail : List UInt8)
    (hm : m brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail))
    (hv : bc' < 4294967296) :
    store m (.int ⟨32, false⟩) (.ptr brPtr 28) (.int ⟨32, false⟩ bc') =
      .ok (m.upd brPtr (jbrBlockVO bd off esize bp bb bc' saw val sym tail)) := by
  simpa [jbrBlockVO] using
    (store_jbrO_bc m brPtr bd off esize bp bb bc saw bc'
      (encodeLE 4 val ++ encodeLE 1 sym ++ tail) hm hv)
/-! ## Loop invariant -/

/-- Invariant of the offset fill loop at remaining spec fuel `k`. -/
structure JBrInvO (s : State) (brPtr bd off : Nat) (ent : List UInt8) (esize need : Nat)
    (bp0 bb0 bc0 : Nat) (k bp bb bc saw : Nat) (tail : List UInt8) : Prop where
  loc0 : s.locals 0 = some (.ptr brPtr 0)
  loc1 : s.locals 1 = some (.int ⟨32, false⟩ need)
  mbr : s.mem brPtr = some (jbrBlockO bd off esize bp bb bc saw tail)
  mbd : s.mem bd = some ent
  ro : s.ro = false
  bple : bp ≤ esize
  bblt : bb < 4294967296
  bclt : bc < 4294967296
  sawlt : saw < 4294967296
  fuel : esize + 2 + bp0 ≤ k + bp
  nowrap : (bb + 1) * 2 ^ (8 * brSteps need bc) ≤ 4294967296
  spec : jpegBrFill.go (ent.drop off) esize need (esize + 2) ⟨bp0, bb0, bc0⟩ =
    jpegBrFill.go (ent.drop off) esize need k ⟨bp, bb, bc⟩

theorem eval_data_ptrO (s : State) (brPtr bd off : Nat) (ent : List UInt8) (esize bp bb bc saw : Nat)
    (tail : List UInt8) (hent : s.mem brPtr = some (jbrBlockO bd off esize bp bb bc saw tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hbd : bd < 4294967296)
    (hoff32 : off < 4294967295) :
    EvE Gen.prog s (.load Ty.ptr (.field (.var 0) 0)) (.ptr bd off) := by
  have hf : EvE Gen.prog s (.field (.var 0) 0) (.ptr brPtr 0) :=
    EvE.field (EvE.var hl0) (ptrAddN_ok hent (by simp [jbrBlockO] <;> omega))
  exact EvE.load hf (jbrBlockO_load_data s.mem brPtr bd off esize bp bb bc saw tail hent hbd hoff32)

theorem eval_field_bpO (s : State) (brPtr bd off : Nat) (ent : List UInt8) (esize bp bb bc saw : Nat)
    (tail : List UInt8) (hent : s.mem brPtr = some (jbrBlockO bd off esize bp bb bc saw tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hv : bp < 18446744073709551616) :
    EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) (.int ⟨64, false⟩ bp) := by
  have hf : EvE Gen.prog s (.field (.var 0) 16) (.ptr brPtr 16) :=
    EvE.field (EvE.var hl0) (ptrAddN_ok hent (by simp [jbrBlockO] <;> omega))
  exact EvE.load hf (load_u64_at s.mem brPtr 16 bp _ hent (by simp [jbrBlockO] <;> omega)
    (jbrBlockO_slice_bp bd off esize bp bb bc saw tail) hv)

theorem eval_field_sizeO (s : State) (brPtr bd off : Nat) (ent : List UInt8) (esize bp bb bc saw : Nat)
    (tail : List UInt8) (hent : s.mem brPtr = some (jbrBlockO bd off esize bp bb bc saw tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hv : esize < 18446744073709551616) :
    EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 8)) (.int ⟨64, false⟩ esize) := by
  have hf : EvE Gen.prog s (.field (.var 0) 8) (.ptr brPtr 8) :=
    EvE.field (EvE.var hl0) (ptrAddN_ok hent (by simp [jbrBlockO] <;> omega))
  exact EvE.load hf (load_u64_at s.mem brPtr 8 esize _ hent (by simp [jbrBlockO] <;> omega)
    (jbrBlockO_slice_size bd off esize bp bb bc saw tail) hv)

theorem eval_field_bbO (s : State) (brPtr bd off : Nat) (ent : List UInt8) (esize bp bb bc saw : Nat)
    (tail : List UInt8) (hent : s.mem brPtr = some (jbrBlockO bd off esize bp bb bc saw tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hv : bb < 4294967296) :
    EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 24)) (.int ⟨32, false⟩ bb) := by
  have hf : EvE Gen.prog s (.field (.var 0) 24) (.ptr brPtr 24) :=
    EvE.field (EvE.var hl0) (ptrAddN_ok hent (by simp [jbrBlockO] <;> omega))
  exact EvE.load hf (load_u32_at s.mem brPtr 24 bb _ hent (by simp [jbrBlockO] <;> omega)
    (jbrBlockO_slice_bb bd off esize bp bb bc saw tail) hv)

theorem eval_field_bcO (s : State) (brPtr bd off : Nat) (ent : List UInt8) (esize bp bb bc saw : Nat)
    (tail : List UInt8) (hent : s.mem brPtr = some (jbrBlockO bd off esize bp bb bc saw tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hv : bc < 4294967296) :
    EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 28)) (.int ⟨32, false⟩ bc) := by
  have hf : EvE Gen.prog s (.field (.var 0) 28) (.ptr brPtr 28) :=
    EvE.field (EvE.var hl0) (ptrAddN_ok hent (by simp [jbrBlockO] <;> omega))
  exact EvE.load hf (load_u32_at s.mem brPtr 28 bc _ hent (by simp [jbrBlockO] <;> omega)
    (jbrBlockO_slice_bc bd off esize bp bb bc saw tail) hv)

theorem eval_data_byteO (s : State) (brPtr bd off : Nat) (ent : List UInt8) (esize bp bb bc saw : Nat)
    (tail : List UInt8) (hent : s.mem brPtr = some (jbrBlockO bd off esize bp bb bc saw tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hbd : bd < 4294967296)
    (hmdata : s.mem bd = some ent) (hbp_lt : off + bp < ent.length)
    (hv64 : bp < 18446744073709551616) (hoff32 : off < 4294967295) :
    EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.load Ty.ptr (.field (.var 0) 0))
        (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1))
      (.int ⟨8, false⟩ (byteAt ent (off + bp))) := by
  have hptr := eval_data_ptrO s brPtr bd off ent esize bp bb bc saw tail hent hl0 hbd hoff32
  have hidx := eval_field_bpO s brPtr bd off ent esize bp bb bc saw tail hent hl0 hv64
  have hIdx : EvE Gen.prog s
      (.index (.load Ty.ptr (.field (.var 0) 0))
        (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1) (.ptr bd (off + bp)) := by
    refine EvE.index hptr hidx ?_
    simp [ptrAddN, hmdata, Nat.mul_one, Nat.le_of_lt hbp_lt]
  exact EvE.load hIdx (load_u8_at s.mem bd (off + bp) ent hmdata hbp_lt)

/-! ## Loop induction -/

/-- What the loop leaves behind.  On success `saw_marker` is unchanged. -/
def JBrLoopDoneO (s0 s' : State) (brPtr bd off : Nat) (ent : List UInt8) (esize need : Nat)
    (bp0 bb0 bc0 saw0 : Nat) (tail : List UInt8) (o : Outcome) : Prop :=
  let spec := jpegBrFill.go (ent.drop off) esize need (esize + 2) ⟨bp0, bb0, bc0⟩
  (o = .normal ∧ ∃ bp bb bc : Nat,
      spec = some ⟨bp, bb, bc⟩ ∧
      s'.mem brPtr = some (jbrBlockO bd off esize bp bb bc saw0 tail) ∧
      (∀ j, j ≠ brPtr → s'.mem j = s0.mem j)) ∨
  (o = .ret (some (.int ⟨32, true⟩ 0)) ∧
      spec = none ∧
      ∃ bp bb bc saw : Nat,
      s'.mem brPtr = some (jbrBlockO bd off esize bp bb bc saw tail) ∧
      (∀ j, j ≠ brPtr → s'.mem j = s0.mem j))

theorem jbrLoopDone_rebaseO (sbase sBC s' : State) (brPtr bd off : Nat) (ent : List UInt8)
    (esize need bp0 bb0 bc0 saw : Nat) (tail : List UInt8) (o : Outcome)
    (hmem : ∀ j, j ≠ brPtr → sBC.mem j = sbase.mem j) :
    JBrLoopDoneO sBC s' brPtr bd off ent esize need bp0 bb0 bc0 saw tail o →
    JBrLoopDoneO sbase s' brPtr bd off ent esize need bp0 bb0 bc0 saw tail o := by
  dsimp [JBrLoopDoneO]
  intro h
  rcases h with h | h
  · left
    rcases h with ⟨ho, bp, bb, bc, hspec, hm, hother⟩
    exact ⟨ho, bp, bb, bc, hspec, hm, fun j hj => by rw [hother j hj, hmem j hj]⟩
  · right
    rcases h with ⟨ho, hspec, bp, bb, bc, sw, hm, hother⟩
    exact ⟨ho, hspec, bp, bb, bc, sw, hm, fun j hj => by rw [hother j hj, hmem j hj]⟩

/-! ## One step of the loop body -/

theorem ni_jpeg_br_fill_step_exsO (s0 : State) (brPtr bd off : Nat) (ent : List UInt8)
    (esize need bp0 bb0 bc0 : Nat) (bp bb bc saw k : Nat) (tail : List UInt8)
    (hbd : bd < 4294967296) (hoff32 : off < 4294967295) (hbdne : bd ≠ brPtr) (hmdata : s0.mem bd = some ent)
    (hesize : off + esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
    (hneedtop : need + 8 ≤ 4294967296)
    (hinv : JBrInvO s0 brPtr bd off ent esize need bp0 bb0 bc0 k bp bb bc saw tail)
    (hbc_lt : ¬ bc ≥ need) (hbp_lt : ¬ bp ≥ esize) :
    ∃ (s1 : State) (o₁ : Outcome), ExS Gen.prog s0 brFillBody o₁ s1 ∧
      ((o₁ = .normal ∧ ∃ bp' bb' bc' : Nat,
          JBrInvO s1 brPtr bd off ent esize need bp0 bb0 bc0 (k - 1) bp' bb' bc' saw tail ∧
          (∀ j, j ≠ brPtr → s1.mem j = s0.mem j)) ∨
       (o₁ = .ret (some (.int ⟨32, true⟩ 0)) ∧
          jpegBrFill.go (ent.drop off) esize need k ⟨bp, bb, bc⟩ = none ∧
          ∃ bp' bb' bc' saw' : Nat,
            s1.mem brPtr = some (jbrBlockO bd off esize bp' bb' bc' saw' tail) ∧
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
    have hf := eval_field_bcO s0 brPtr bd off ent esize bp bb bc saw tail hmbr hl0 hbc
    have hdec : decide (bc < need) = true := decide_eq_true hbclt
    exact EvE.bin hf (EvE.var hl1) (by rw [bin_u32_lt, hdec])
  have hGeFalse : EvE Gen.prog s0 brFillGate (boolVal false) := by
    have hf1 := eval_field_bpO s0 brPtr bd off ent esize bp bb bc saw tail hmbr hl0 hbp64
    have hf2 := eval_field_sizeO s0 brPtr bd off ent esize bp bb bc saw tail hmbr hl0 hesize64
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
  have hLoadByte := eval_data_byteO s0 brPtr bd off ent esize bp bb bc saw tail hmbr hl0 hbd hmdata
    (by omega) hbp64 hoff32
  let sSet : State := ⟨s0.locals.upd 2 (.int ⟨8, false⟩ (byteAt ent (off + bp))), s0.mem, s0.ro⟩
  have hSet2Ex : ExS Gen.prog s0 brFillSet2 .normal sSet := by
    exact ExS.set (p := Gen.prog) (s := s0) (i := 2) (e := (.load (.int ⟨8, false⟩)
      (.index (.load Ty.ptr (.field (.var 0) 0)) (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1)))
      (v := (.int ⟨8, false⟩ (byteAt ent (off + bp)))) hLoadByte
  have hl2Set : sSet.locals 2 = some (.int ⟨8, false⟩ (byteAt ent (off + bp))) := rfl
  have hl0Set : sSet.locals 0 = some (.ptr brPtr 0) := hl0
  -- increment byte_pos
  have hBpExpr := eval_bp_plus_one sSet bp (by omega)
    (eval_field_bpO sSet brPtr bd off ent esize bp bb bc saw tail hmbr hl0Set hbp64)
  let sBp : State := ⟨sSet.locals, Mem.upd sSet.mem brPtr (jbrBlockO bd off esize (bp+1) bb bc saw tail), sSet.ro⟩
  have hIncBpEx : ExS Gen.prog sSet brFillIncBp .normal sBp := by
    have hf : EvE Gen.prog sSet (.field (.var 0) 16) (.ptr brPtr 16) :=
      EvE.field (EvE.var hl0Set) (ptrAddN_ok hmbr (by simp [jbrBlockO] <;> omega))
    exact ExS.store (p := Gen.prog) (s := sSet)
      (ty := (.int ⟨64, false⟩)) (a := (.field (.var 0) 16)) (e := (.cast ⟨64, false⟩
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
          (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))))
      (pa := (.ptr brPtr 16)) (v := (.int ⟨64, false⟩ (bp+1)))
      (m' := Mem.upd sSet.mem brPtr (jbrBlockO bd off esize (bp+1) bb bc saw tail))
      hf hBpExpr (by change sSet.ro = false; exact hro)
      (store_jbrO_bp sSet.mem brPtr bd off esize bp bb bc saw (bp+1) tail hmbr (by omega))
  have hmBp : sBp.mem brPtr = some (jbrBlockO bd off esize (bp+1) bb bc saw tail) := by simp [sBp, Mem.upd]
  have hl0Bp : sBp.locals 0 = some (.ptr brPtr 0) := hl0Set
  have hl1Bp : sBp.locals 1 = some (.int ⟨32, false⟩ need) := hl1
  have hl2Bp : sBp.locals 2 = some (.int ⟨8, false⟩ (byteAt ent (off + bp))) := hl2Set
  have hroBp : sBp.ro = false := hro
  have hmbdBp : sBp.mem bd = some ent := by
    rw [show sBp.mem = Mem.upd sSet.mem brPtr _ from rfl]
    simpa [Mem.upd, hbdne] using hmdata
  -- check if the byte is 0xFF
  have hIsFF : EvE Gen.prog sBp brFillIsFF (boolVal (decide (byteAt ent (off + bp) = 255))) := by
    have hc : EvE Gen.prog sBp (.cast ⟨32, false⟩ (.var 2))
        (.int ⟨32, false⟩ (byteAt ent (off + bp))) := by
      refine EvE.cast (EvE.var hl2Bp) ?_
      simp [evalCast, IntTy.modulus, show byteAt ent (off + bp) < 4294967296 from by have := byteAt_lt ent (off + bp); omega]
    exact EvE.bin hc (EvE.const _) (by rw [bin_u32_eq])
  by_cases hb255 : byteAt ent (off + bp) = 255
  · have hIsFFTrue : EvE Gen.prog sBp brFillIsFF (boolVal true) := by
      simpa [hb255] using hIsFF
    -- gate after the FF: is byte_pos now at end?
    have hGeBp : EvE Gen.prog sBp brFillGate (boolVal (decide (bp+1 ≥ esize))) := by
      have hf1 := eval_field_bpO sBp brPtr bd off ent esize (bp+1) bb bc saw tail hmBp hl0Bp (by omega)
      have hf2 := eval_field_sizeO sBp brPtr bd off ent esize (bp+1) bb bc saw tail hmBp hl0Bp hesize64
      refine EvE.bin hf1 hf2 ?_
      rw [bin_u64_ge]
    by_cases hbp1ge_yes : bp + 1 ≥ esize
    · -- marker at end: saw_marker = 1, return 0
      have hGeBpTrue : EvE Gen.prog sBp brFillGate (boolVal true) := by
        rw [show decide (bp+1 ≥ esize) = true from decide_eq_true hbp1ge_yes] at hGeBp
        exact hGeBp
      have hSetSawEx : ExS Gen.prog sBp brFillSetSaw .normal
          ⟨sBp.locals, Mem.upd sBp.mem brPtr (jbrBlockO bd off esize (bp+1) bb bc 1 tail), sBp.ro⟩ := by
        have hf : EvE Gen.prog sBp (.field (.var 0) 32) (.ptr brPtr 32) :=
          EvE.field (EvE.var hl0Bp) (ptrAddN_ok hmBp (by simp [jbrBlockO] <;> omega))
        exact ExS.store (p := Gen.prog) (s := sBp) (ty := (.int ⟨32, true⟩)) (a := (.field (.var 0) 32))
          (e := (.const (.int ⟨32, true⟩ 1))) (pa := (.ptr brPtr 32)) (v := (.int ⟨32, true⟩ 1))
          (m' := Mem.upd sBp.mem brPtr (jbrBlockO bd off esize (bp+1) bb bc 1 tail))
          hf (EvE.const _) hroBp (store_jbrO_saw sBp.mem brPtr bd off esize (bp+1) bb bc saw tail hmBp)
      let sEnd : State := ⟨sBp.locals, Mem.upd sBp.mem brPtr (jbrBlockO bd off esize (bp+1) bb bc 1 tail), sBp.ro⟩
      have hmEnd : sEnd.mem brPtr = some (jbrBlockO bd off esize (bp+1) bb bc 1 tail) := by simp [sEnd, Mem.upd]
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
          (.int ⟨8, false⟩ (byteAt ent (off + (bp+1)))) := by
        have hdp := eval_data_ptrO sBp brPtr bd off ent esize (bp+1) bb bc saw tail hmBp hl0Bp hbd hoff32
        have hidx := eval_field_bpO sBp brPtr bd off ent esize (bp+1) bb bc saw tail hmBp hl0Bp (by omega)
        have hI : EvE Gen.prog sBp
            (.index (.load Ty.ptr (.field (.var 0) 0)) (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1)
            (.ptr bd (off + (bp+1))) := by
          refine EvE.index hdp hidx ?_
          simp [ptrAddN, hmbdBp, Nat.mul_one, show off + (bp+1) ≤ ent.length by omega]
        exact EvE.load hI (load_u8_at sBp.mem bd (off + (bp+1)) ent hmbdBp (by omega))
      have hIsZero : EvE Gen.prog sBp brFillIsZero (boolVal (decide (byteAt ent (off + (bp+1)) = 0))) := by
        have hc : EvE Gen.prog sBp (.cast ⟨32, false⟩
            (.load (.int ⟨8, false⟩) (.index (.load Ty.ptr (.field (.var 0) 0))
              (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1)))
            (.int ⟨32, false⟩ (byteAt ent (off + (bp+1)))) := by
          refine EvE.cast hNextByte ?_
          simp [evalCast, IntTy.modulus, show byteAt ent (off + (bp+1)) < 4294967296 from by have := byteAt_lt ent (off + (bp+1)); omega]
        exact EvE.bin hc (EvE.const _) (by rw [bin_u32_eq])
      by_cases hz : byteAt ent (off + (bp+1)) = 0
      · -- stuffed 0xFF00: consume extra byte, continue
        have hIsZeroTrue : EvE Gen.prog sBp brFillIsZero (boolVal true) := by simpa [hz] using hIsZero
        have hBp2Expr := eval_bp_plus_one sBp (bp+1) (by omega)
          (eval_field_bpO sBp brPtr bd off ent esize (bp+1) bb bc saw tail hmBp hl0Bp (by omega))
        let sA : State := ⟨sBp.locals, Mem.upd sBp.mem brPtr (jbrBlockO bd off esize (bp+2) bb bc saw tail), sBp.ro⟩
        have hIncBp2Ex : ExS Gen.prog sBp brFillIncBp .normal sA := by
          have hf : EvE Gen.prog sBp (.field (.var 0) 16) (.ptr brPtr 16) :=
            EvE.field (EvE.var hl0Bp) (ptrAddN_ok hmBp (by simp [jbrBlockO] <;> omega))
          exact ExS.store (p := Gen.prog) (s := sBp) (ty := (.int ⟨64, false⟩)) (a := (.field (.var 0) 16))
            (e := (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
              (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
              (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))))
            (pa := (.ptr brPtr 16)) (v := (.int ⟨64, false⟩ (bp+2)))
            (m' := Mem.upd sBp.mem brPtr (jbrBlockO bd off esize (bp+2) bb bc saw tail))
            hf hBp2Expr hroBp (store_jbrO_bp sBp.mem brPtr bd off esize (bp+1) bb bc saw (bp+2) tail hmBp (by omega))
        have hmA : sA.mem brPtr = some (jbrBlockO bd off esize (bp+2) bb bc saw tail) := by simp [sA, Mem.upd]
        have hl0A : sA.locals 0 = some (.ptr brPtr 0) := hl0Bp
        have hl1A : sA.locals 1 = some (.int ⟨32, false⟩ need) := hl1Bp
        have hl2A : sA.locals 2 = some (.int ⟨8, false⟩ (byteAt ent (off + bp))) := hl2Bp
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
          (eval_field_bbO sA brPtr bd off ent esize (bp+2) bb bc saw tail hmA hl0A hbb)
        let sBB : State := ⟨sA.locals, Mem.upd sA.mem brPtr (jbrBlockO bd off esize (bp+2) (bb*256+255) bc saw tail), sA.ro⟩
        have hBBEx : ExS Gen.prog sA brFillStoreBB .normal sBB := by
          have hf : EvE Gen.prog sA (.field (.var 0) 24) (.ptr brPtr 24) :=
            EvE.field (EvE.var hl0A) (ptrAddN_ok hmA (by simp [jbrBlockO] <;> omega))
          exact ExS.store (p := Gen.prog) (s := sA) (ty := (.int ⟨32, false⟩)) (a := (.field (.var 0) 24))
            (e := (.bin .bor (some ⟨32, false⟩) (.bin .shl (some ⟨32, false⟩)
              (.load (.int ⟨32, false⟩) (.field (.var 0) 24)) (.const (.int ⟨32, false⟩ 8)))
              (.cast ⟨32, false⟩ (.var 2))))
            (pa := (.ptr brPtr 24)) (v := (.int ⟨32, false⟩ (bb*256+255)))
            (m' := Mem.upd sA.mem brPtr (jbrBlockO bd off esize (bp+2) (bb*256+255) bc saw tail))
            hf hEvalBB (by change sA.ro = false; exact hro) (store_jbrO_bb sA.mem brPtr bd off esize (bp+2) bb bc saw (bb*256+255) tail hmA hbbnew)
        have hmBB : sBB.mem brPtr = some (jbrBlockO bd off esize (bp+2) (bb*256+255) bc saw tail) := by simp [sBB, Mem.upd]
        have hl0BB : sBB.locals 0 = some (.ptr brPtr 0) := hl0A
        have hEvalBC := eval_new_bitcount_u32 sBB bc (by omega)
          (eval_field_bcO sBB brPtr bd off ent esize (bp+2) (bb*256+255) bc saw tail hmBB hl0BB hbc)
        let sBC : State := ⟨sBB.locals, Mem.upd sBB.mem brPtr (jbrBlockO bd off esize (bp+2) (bb*256+255) (bc+8) saw tail), sBB.ro⟩
        have hBCEx : ExS Gen.prog sBB brFillStoreBC .normal sBC := by
          have hf : EvE Gen.prog sBB (.field (.var 0) 28) (.ptr brPtr 28) :=
            EvE.field (EvE.var hl0BB) (ptrAddN_ok hmBB (by simp [jbrBlockO] <;> omega))
          exact ExS.store (p := Gen.prog) (s := sBB) (ty := (.int ⟨32, false⟩)) (a := (.field (.var 0) 28))
            (e := (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
              (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
              (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 8))))))
            (pa := (.ptr brPtr 28)) (v := (.int ⟨32, false⟩ (bc+8)))
            (m' := Mem.upd sBB.mem brPtr (jbrBlockO bd off esize (bp+2) (bb*256+255) (bc+8) saw tail))
            hf hEvalBC (by change sBB.ro = false; exact hro) (store_jbrO_bc sBB.mem brPtr bd off esize (bp+2) (bb*256+255) bc saw (bc+8) tail hmBB (by omega))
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
          have hmBC : sBC.mem brPtr = some (jbrBlockO bd off esize (bp+2) (bb*256+255) (bc+8) saw tail) := by simp [sBC, Mem.upd]
          have hnwBC := br_no_wrap_step need bb 255 bc hbclt (by omega) hnw
          have hspecBC : jpegBrFill.go (ent.drop off) esize need (esize+2) ⟨bp0,bb0,bc0⟩ =
              jpegBrFill.go (ent.drop off) esize need (k-1) ⟨bp+2, bb*256+255, bc+8⟩ := by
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
            ⟨sBp.locals, Mem.upd sBp.mem brPtr (jbrBlockO bd off esize (bp+1) bb bc 1 tail), sBp.ro⟩ := by
          have hf : EvE Gen.prog sBp (.field (.var 0) 32) (.ptr brPtr 32) :=
            EvE.field (EvE.var hl0Bp) (ptrAddN_ok hmBp (by simp [jbrBlockO] <;> omega))
          exact ExS.store (p := Gen.prog) (s := sBp) (ty := (.int ⟨32, true⟩)) (a := (.field (.var 0) 32))
            (e := (.const (.int ⟨32, true⟩ 1))) (pa := (.ptr brPtr 32)) (v := (.int ⟨32, true⟩ 1))
            (m' := Mem.upd sBp.mem brPtr (jbrBlockO bd off esize (bp+1) bb bc 1 tail))
            hf (EvE.const _) hroBp (store_jbrO_saw sBp.mem brPtr bd off esize (bp+1) bb bc saw tail hmBp)
        let sM : State := ⟨sBp.locals, Mem.upd sBp.mem brPtr (jbrBlockO bd off esize (bp+1) bb bc 1 tail), sBp.ro⟩
        have hmM : sM.mem brPtr = some (jbrBlockO bd off esize (bp+1) bb bc 1 tail) := by simp [sM, Mem.upd]
        have hf16M : EvE Gen.prog sM (.field (.var 0) 16) (.ptr brPtr 16) :=
          EvE.field (EvE.var hl0Bp) (ptrAddN_ok hmM (by simp [jbrBlockO] <;> omega))
        have hLoadM : EvE Gen.prog sM (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) (.int ⟨64, false⟩ (bp+1)) :=
          EvE.load hf16M (load_u64_at sM.mem brPtr 16 (bp+1) _ hmM (by simp [jbrBlockO] <;> omega)
            (by simp [jbrBlockO, encodeLE_length, List.take_append, List.take_append_of_le_length,
              List.drop_append, List.drop_of_length_le, List.take_of_length_le]) (by omega))
        have hRewind := eval_bp_minus_one sM bp (by omega) (by omega) hLoadM
        let sEnd : State := ⟨sM.locals, Mem.upd sM.mem brPtr (jbrBlockO bd off esize bp bb bc 1 tail), sM.ro⟩
        have hDecEx : ExS Gen.prog sM brFillDecBp .normal sEnd := by
          exact ExS.store (p := Gen.prog) (s := sM) (ty := (.int ⟨64, false⟩)) (a := (.field (.var 0) 16))
            (e := (.cast ⟨64, false⟩ (.bin .sub (some ⟨64, false⟩)
              (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
              (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))))))
            (pa := (.ptr brPtr 16)) (v := (.int ⟨64, false⟩ bp))
            (m' := Mem.upd sM.mem brPtr (jbrBlockO bd off esize bp bb bc 1 tail))
            hf16M hRewind (by change sM.ro = false; exact hro)
            (store_jbrO_bp sM.mem brPtr bd off esize (bp+1) bb bc 1 bp tail hmM (by omega))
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
    have hbval : byteAt ent (off + bp) < 256 := byteAt_lt ent (off + bp)
    have hbbnew : bb * 256 + byteAt ent (off + bp) < 4294967296 := br_no_wrap need bb (byteAt ent (off + bp)) bc hbclt hbval hnw
    have hEvalBB := eval_new_bitbuf sBp (byteAt ent (off + bp)) bb hbval hl2Bp hbbnew
      (eval_field_bbO sBp brPtr bd off ent esize (bp+1) bb bc saw tail hmBp hl0Bp hbb)
    let sBB : State := ⟨sBp.locals, Mem.upd sBp.mem brPtr (jbrBlockO bd off esize (bp+1) (bb*256+byteAt ent (off + bp)) bc saw tail), sBp.ro⟩
    have hBBEx : ExS Gen.prog sBp brFillStoreBB .normal sBB := by
      have hf : EvE Gen.prog sBp (.field (.var 0) 24) (.ptr brPtr 24) :=
        EvE.field (EvE.var hl0Bp) (ptrAddN_ok hmBp (by simp [jbrBlockO] <;> omega))
      exact ExS.store (p := Gen.prog) (s := sBp) (ty := (.int ⟨32, false⟩)) (a := (.field (.var 0) 24))
        (e := (.bin .bor (some ⟨32, false⟩) (.bin .shl (some ⟨32, false⟩)
          (.load (.int ⟨32, false⟩) (.field (.var 0) 24)) (.const (.int ⟨32, false⟩ 8)))
          (.cast ⟨32, false⟩ (.var 2))))
        (pa := (.ptr brPtr 24)) (v := (.int ⟨32, false⟩ (bb*256+byteAt ent (off + bp))))
        (m' := Mem.upd sBp.mem brPtr (jbrBlockO bd off esize (bp+1) (bb*256+byteAt ent (off + bp)) bc saw tail))
        hf hEvalBB hroBp (store_jbrO_bb sBp.mem brPtr bd off esize (bp+1) bb bc saw (bb*256+byteAt ent (off + bp)) tail hmBp hbbnew)
    have hmBB : sBB.mem brPtr = some (jbrBlockO bd off esize (bp+1) (bb*256+byteAt ent (off + bp)) bc saw tail) := by simp [sBB, Mem.upd]
    have hl0BB : sBB.locals 0 = some (.ptr brPtr 0) := hl0Bp
    have hEvalBC := eval_new_bitcount_u32 sBB bc (by omega)
      (eval_field_bcO sBB brPtr bd off ent esize (bp+1) (bb*256+byteAt ent (off + bp)) bc saw tail hmBB hl0BB hbc)
    let sBC : State := ⟨sBB.locals, Mem.upd sBB.mem brPtr (jbrBlockO bd off esize (bp+1) (bb*256+byteAt ent (off + bp)) (bc+8) saw tail), sBB.ro⟩
    have hBCEx : ExS Gen.prog sBB brFillStoreBC .normal sBC := by
      have hf : EvE Gen.prog sBB (.field (.var 0) 28) (.ptr brPtr 28) :=
        EvE.field (EvE.var hl0BB) (ptrAddN_ok hmBB (by simp [jbrBlockO] <;> omega))
      exact ExS.store (p := Gen.prog) (s := sBB) (ty := (.int ⟨32, false⟩)) (a := (.field (.var 0) 28))
        (e := (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 8))))))
        (pa := (.ptr brPtr 28)) (v := (.int ⟨32, false⟩ (bc+8)))
        (m' := Mem.upd sBB.mem brPtr (jbrBlockO bd off esize (bp+1) (bb*256+byteAt ent (off + bp)) (bc+8) saw tail))
        hf hEvalBC (by change sBB.ro = false; exact hro) (store_jbrO_bc sBB.mem brPtr bd off esize (bp+1) (bb*256+byteAt ent (off + bp)) bc saw (bc+8) tail hmBB (by omega))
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
    refine ⟨rfl, bp+1, bb*256+byteAt ent (off + bp), bc+8, ?_, ?_⟩
    · have hmbdBB : sBB.mem bd = some ent := by
        rw [show sBB.mem = Mem.upd sBp.mem brPtr _ from rfl]
        simpa [Mem.upd, hbdne] using hmbdBp
      have hmbdBC : sBC.mem bd = some ent := by
        rw [show sBC.mem = Mem.upd sBB.mem brPtr _ from rfl]
        simpa [Mem.upd, hbdne] using hmbdBB
      have hmBC : sBC.mem brPtr = some (jbrBlockO bd off esize (bp+1) (bb*256+byteAt ent (off + bp)) (bc+8) saw tail) := by simp [sBC, Mem.upd]
      have hnwBC := br_no_wrap_step need bb (byteAt ent (off + bp)) bc hbclt hbval hnw
      have hspecBC : jpegBrFill.go (ent.drop off) esize need (esize+2) ⟨bp0,bb0,bc0⟩ =
          jpegBrFill.go (ent.drop off) esize need (k-1) ⟨bp+1, bb*256+byteAt ent (off + bp), bc+8⟩ := by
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
theorem ni_jpeg_br_fill_loop_exsO (s0 : State) (brPtr bd off : Nat) (ent : List UInt8)
    (esize need bp0 bb0 bc0 : Nat) (bp bb bc saw k : Nat) (tail : List UInt8)
    (hbd : bd < 4294967296) (hoff32 : off < 4294967295) (hbdne : bd ≠ brPtr) (hmdata : s0.mem bd = some ent)
    (hesize : off + esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
    (hneedtop : need + 8 ≤ 4294967296)
    (hinv : JBrInvO s0 brPtr bd off ent esize need bp0 bb0 bc0 k bp bb bc saw tail) :
    ∃ s' o, ExS Gen.prog s0 brFillLoop o s' ∧
      JBrLoopDoneO s0 s' brPtr bd off ent esize need bp0 bb0 bc0 saw tail o := by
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
      have hf_bc := eval_field_bcO s0 brPtr bd off ent esize bp bb bc saw tail hmbr hl0 hbc
      have hf_bp := eval_field_bpO s0 brPtr bd off ent esize bp bb bc saw tail hmbr hl0 hbp64
      have hf_size := eval_field_sizeO s0 brPtr bd off ent esize bp bb bc saw tail hmbr hl0 hesize64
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
            exact jpegBrFill_go_some_of_ge (ent.drop off) esize need (k+1) bp bb bc hbcge (by omega)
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
              exact jpegBrFill_go_none_of_ge (ent.drop off) esize need (k+1) bp bb bc (by omega) hbpge (by omega)
            · intro j hj
              rfl
        · obtain ⟨s1, o1, hstep, hdone1⟩ :=
            ni_jpeg_br_fill_step_exsO s0 brPtr bd off ent esize need bp0 bb0 bc0 bp bb bc saw (k+1) tail
              hbd hoff32 hbdne hmdata hesize hesize64 hneedtop hinv (by omega) (by omega)
          rcases hdone1 with hnorm | hret
          · rcases hnorm with ⟨ho1, bp', bb', bc', hinv1, hmem1⟩
            obtain ⟨s', o, hrec, hdone_rec⟩ := ih s1 bp' bb' bc' saw (hinv1.mbd) hinv1
            refine ⟨s', o, ?_, jbrLoopDone_rebaseO s0 s1 s' brPtr bd off ent esize need bp0 bb0 bc0 saw tail o hmem1 hdone_rec⟩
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

/-- Offset-generalized fill refinement with a separate data block `ent` and
    struct suffix `tail` (the data pointer field encodes `.ptr bd off`). -/
theorem ni_jpeg_br_fill_exs_off_gen (m : Mem) (brPtr bd off : Nat) (ent : List UInt8)
    (esize : Nat) (hesize : off + esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
    (bytePos bitbuf bitcount : Nat) (hbp : bytePos ≤ esize)
    (hbb : bitbuf < 4294967296) (hbc : bitcount < 4294967296)
    (saw : Nat) (hsaw : saw < 4294967296)
    (tail : List UInt8)
    (hent : m brPtr = some (jbrBlockO bd off esize bytePos bitbuf bitcount saw tail))
    (hbd : bd < 4294967296) (hoff32 : off < 4294967295)
    (hbdne : bd ≠ brPtr) (hmdata : m bd = some ent)
    (need : Nat) (hneed : need < 4294967296) (hneedtop : need + 8 ≤ 4294967296)
    (hnw : (bitbuf + 1) * 2 ^ (8 * brSteps need bitcount) ≤ 4294967296)
    (ro : Bool) (hro : ro = false) :
    ∃ s' o, ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ need], m, ro⟩
      Gen.ni_jpeg_br_fill.body o s' ∧
      ((o = .ret (some (.int ⟨32, true⟩ 0)) ∧
          jpegBrFill (ent.drop off) esize need ⟨bytePos, bitbuf, bitcount⟩ = none ∧
          ∃ bp bb bc sw : Nat,
            s'.mem brPtr = some (jbrBlockO bd off esize bp bb bc sw tail) ∧
            (∀ j, j ≠ brPtr → s'.mem j = m j)) ∨
       (∃ br' : JBr, o = .ret (some (.int ⟨32, true⟩ 1)) ∧
          jpegBrFill (ent.drop off) esize need ⟨bytePos, bitbuf, bitcount⟩ = some br' ∧
          s'.mem brPtr = some (jbrBlockO bd off esize br'.bytePos br'.bitbuf br'.bitcount saw tail) ∧
          (∀ j, j ≠ brPtr → s'.mem j = m j))) := by
  let s0 : State := ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ need], m, ro⟩
  have hl0 : s0.locals 0 = some (.ptr brPtr 0) := rfl
  have hl1 : s0.locals 1 = some (.int ⟨32, false⟩ need) := rfl
  have hinv : JBrInvO s0 brPtr bd off ent esize need bytePos bitbuf bitcount
      (esize + 2) bytePos bitbuf bitcount saw tail := by
    refine ⟨hl0, hl1, hent, hmdata, hro, hbp, hbb, hbc, hsaw, by omega, hnw, ?_⟩
    rfl
  obtain ⟨s', o, hloop, hdone⟩ :=
    ni_jpeg_br_fill_loop_exsO s0 brPtr bd off ent esize need bytePos bitbuf bitcount
      bytePos bitbuf bitcount saw (esize + 2) tail hbd hoff32 hbdne hmdata hesize hesize64
      hneedtop hinv
  dsimp [JBrLoopDoneO] at hdone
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
      · change jpegBrFill.go (ent.drop off) esize need (esize + 2)
          ⟨bytePos, bitbuf, bitcount⟩ = some ⟨bp, bb, bc⟩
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
      · change jpegBrFill.go (ent.drop off) esize need (esize + 2)
          ⟨bytePos, bitbuf, bitcount⟩ = none
        rw [hspec]
      · intro j hj
        exact hother j hj

/-- Offset-generalized fill refinement with separate data block `ent` and
    bit-reader struct suffix `tail`. -/
theorem ni_jpeg_br_fill_exs_off (m : Mem) (brPtr bd off : Nat)
    (ent tail : List UInt8) (esize : Nat)
    (hesize : off + esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
    (bytePos bitbuf bitcount : Nat) (hbp : bytePos ≤ esize)
    (hbb : bitbuf < 4294967296) (hbc : bitcount < 4294967296)
    (saw : Nat) (hsaw : saw < 4294967296)
    (hent : m brPtr = some (jbrBlockO bd off esize bytePos bitbuf bitcount saw tail))
    (hbd : bd < 4294967296) (hoff32 : off < 4294967295)
    (hbdne : bd ≠ brPtr) (hmdata : m bd = some ent)
    (need : Nat) (hneed : need < 4294967296) (hneedtop : need + 8 ≤ 4294967296)
    (hnw : (bitbuf + 1) * 2 ^ (8 * brSteps need bitcount) ≤ 4294967296)
    (ro : Bool) (hro : ro = false) :
    ∃ s' o, ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ need], m, ro⟩
      Gen.ni_jpeg_br_fill.body o s' ∧
      ((o = .ret (some (.int ⟨32, true⟩ 0)) ∧
          jpegBrFill (ent.drop off) esize need ⟨bytePos, bitbuf, bitcount⟩ = none ∧
          ∃ bp bb bc sw : Nat,
            s'.mem brPtr = some (jbrBlockO bd off esize bp bb bc sw tail) ∧
            (∀ j, j ≠ brPtr → s'.mem j = m j)) ∨
       (∃ br' : JBr, o = .ret (some (.int ⟨32, true⟩ 1)) ∧
          jpegBrFill (ent.drop off) esize need ⟨bytePos, bitbuf, bitcount⟩ = some br' ∧
          s'.mem brPtr = some (jbrBlockO bd off esize br'.bytePos br'.bitbuf br'.bitcount saw tail) ∧
          (∀ j, j ≠ brPtr → s'.mem j = m j))) := by
  exact ni_jpeg_br_fill_exs_off_gen m brPtr bd off ent esize hesize hesize64
    bytePos bitbuf bitcount hbp hbb hbc saw hsaw tail hent hbd hoff32 hbdne hmdata
    need hneed hneedtop hnw ro hro
theorem eval_vfield_bcO (s : State) (brPtr bd off esize bp bb bc saw val sym : Nat) (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hv : bc < 4294967296) :
    EvE Gen.prog s gbBC (.int ⟨32, false⟩ bc) := by
  unfold gbBC
  exact eval_field_bcO s brPtr bd off [] esize bp bb bc saw (encodeLE 4 val ++ encodeLE 1 sym ++ tail)
    (by simpa [jbrBlockVO] using hm) hl0 hv

theorem eval_vfield_bbO (s : State) (brPtr bd off esize bp bb bc saw val sym : Nat) (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hv : bb < 4294967296) :
    EvE Gen.prog s gbBB (.int ⟨32, false⟩ bb) := by
  unfold gbBB
  exact eval_field_bbO s brPtr bd off [] esize bp bb bc saw (encodeLE 4 val ++ encodeLE 1 sym ++ tail)
    (by simpa [jbrBlockVO] using hm) hl0 hv

theorem eval_bc_sub_bitsO (s : State) (brPtr bd off esize bp bb bc saw val sym bits : Nat) (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hl1 : s.locals 1 = some (.int ⟨32, false⟩ bits))
    (hbc : bc < 4294967296) (hge : bits ≤ bc) :
    EvE Gen.prog s gbBCsub (.int ⟨32, false⟩ (bc - bits)) := by
  unfold gbBCsub
  refine EvE.bin (eval_vfield_bcO s brPtr bd off esize bp bb bc saw val sym tail hm hl0 hbc)
    (EvE.var hl1) ?_
  exact bin_u32_sub_exact bc bits hge

theorem eval_valueO (s : State) (brPtr bd off esize bp bb bc saw val sym bits : Nat) (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hl1 : s.locals 1 = some (.int ⟨32, false⟩ bits))
    (hbb : bb < 4294967296) (hbc : bc < 4294967296)
    (hbits1 : 1 ≤ bits) (hbits16 : bits ≤ 16) (hge : bits ≤ bc) (hsmall : bc - bits < 32) :
    EvE Gen.prog s gbValueExpr (.int ⟨32, false⟩ ((bb / 2 ^ (bc - bits)) % 2 ^ bits)) := by
  unfold gbValueExpr
  have hshr : EvE Gen.prog s
      (.bin .shr (some ⟨32, false⟩) gbBB gbBCsub)
      (.int ⟨32, false⟩ (bb / 2 ^ (bc - bits))) := by
    refine EvE.bin (eval_vfield_bbO s brPtr bd off esize bp bb bc saw val sym tail hm hl0 hbb)
      (eval_bc_sub_bitsO s brPtr bd off esize bp bb bc saw val sym bits tail hm hl0 hl1 hbc hge) ?_
    exact bin_u32_shr bb (bc - bits) hsmall
  have hshl : EvE Gen.prog s
      (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 1))
      (.int ⟨32, false⟩ (2 ^ bits)) := by
    refine EvE.bin (EvE.const _) (EvE.var hl1) ?_
    exact bin_u32_shl_one bits (by omega)
  have hsub : EvE Gen.prog s
      (.bin .sub (some ⟨32, false⟩)
        (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1)) (.var 1))
        (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (2 ^ bits - 1)) := by
    refine EvE.bin hshl (EvE.const _) ?_
    exact bin_u32_sub_exact (2 ^ bits) 1 (by
      have h : 0 < 2 ^ bits := by positivity
      omega)
  refine EvE.bin hshr hsub ?_
  rw [bin_u32_band, land_mask]

theorem eval_store_bc_exprO (s : State) (brPtr bd off esize bp bb bc saw val sym bits : Nat) (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hl1 : s.locals 1 = some (.int ⟨32, false⟩ bits))
    (hbc : bc < 4294967296) (hge : bits ≤ bc) :
    EvE Gen.prog s
      (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ gbBC) (.cast ⟨32, false⟩ (.var 1))))
      (.int ⟨32, false⟩ (bc - bits)) := by
  unfold gbBC
  have hc : EvE Gen.prog s (.cast ⟨32, false⟩
      (.load (.int ⟨32, false⟩) (.field (.var 0) 28))) (.int ⟨32, false⟩ bc) := by
    refine EvE.cast (eval_field_bcO s brPtr bd off [] esize bp bb bc saw
      (encodeLE 4 val ++ encodeLE 1 sym ++ tail) (by simpa [jbrBlockVO] using hm) hl0 hbc) ?_
    exact cast_u32_self bc hbc
  have hb : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 1)) (.int ⟨32, false⟩ bits) := by
    refine EvE.cast (EvE.var hl1) ?_
    exact cast_u32_self bits (by omega)
  have hbin : EvE Gen.prog s
      (.bin .sub (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ gbBC) (.cast ⟨32, false⟩ (.var 1)))
      (.int ⟨32, false⟩ (bc - bits)) := by
    refine EvE.bin (va := .int ⟨32, false⟩ bc) (vb := .int ⟨32, false⟩ bits)
      (v := .int ⟨32, false⟩ (bc - bits)) hc hb ?_
    exact bin_u32_sub_exact bc bits hge
  exact EvE.cast (va := .int ⟨32, false⟩ (bc - bits))
    (v := .int ⟨32, false⟩ (bc - bits)) hbin
    (cast_u32_self (bc - bits) (by omega))

theorem eval_mask_exprO (s : State) (brPtr bd off esize bp bb bc saw val sym : Nat) (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0))
    (hbc : bc < 4294967296) (hsmall : bc < 32) :
    EvE Gen.prog s gbMaskExpr (.int ⟨32, false⟩ (2 ^ bc - 1)) := by
  unfold gbMaskExpr gbBC
  have hshl : EvE Gen.prog s
      (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
        (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
      (.int ⟨32, false⟩ (2 ^ bc)) := by
    refine EvE.bin (EvE.const _) (eval_field_bcO s brPtr bd off [] esize bp bb bc saw
      (encodeLE 4 val ++ encodeLE 1 sym ++ tail) (by simpa [jbrBlockVO] using hm) hl0 hbc) ?_
    exact bin_u32_shl_one bc hsmall
  have hsub : EvE Gen.prog s
      (.bin .sub (some ⟨32, false⟩)
        (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
          (.load (.int ⟨32, false⟩) (.field (.var 0) 28)))
        (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (2 ^ bc - 1)) := by
    refine EvE.bin hshl (EvE.const _) ?_
    exact bin_u32_sub_exact (2 ^ bc) 1 (by
      have h : 0 < 2 ^ bc := by positivity
      omega)
  exact EvE.cast hsub (cast_u32_self (2 ^ bc - 1) (by
    have hle : 2 ^ bc ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega : bc ≤ 31)
    omega))

theorem eval_bb_maskedO (s : State) (brPtr bd off esize bp bb bc saw val sym : Nat) (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0))
    (hbb : bb < 4294967296) (hbc : bc < 4294967296) (hsmall : bc < 32) :
    EvE Gen.prog s
      (.cast ⟨32, false⟩ (.bin .band (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ gbBB) gbMaskExpr))
      (.int ⟨32, false⟩ (bb % 2 ^ bc)) := by
  unfold gbBB
  have hc : EvE Gen.prog s (.cast ⟨32, false⟩
      (.load (.int ⟨32, false⟩) (.field (.var 0) 24))) (.int ⟨32, false⟩ bb) := by
    refine EvE.cast (eval_field_bbO s brPtr bd off [] esize bp bb bc saw
      (encodeLE 4 val ++ encodeLE 1 sym ++ tail) (by simpa [jbrBlockVO] using hm) hl0 hbb) ?_
    exact cast_u32_self bb hbb
  have hband : EvE Gen.prog s
      (.bin .band (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ gbBB) gbMaskExpr)
      (.int ⟨32, false⟩ (bb % 2 ^ bc)) := by
    refine EvE.bin (va := .int ⟨32, false⟩ bb) (vb := .int ⟨32, false⟩ (2 ^ bc - 1))
      (v := .int ⟨32, false⟩ (bb % 2 ^ bc)) hc
      (eval_mask_exprO s brPtr bd off esize bp bb bc saw val sym tail hm hl0 hbc hsmall) ?_
    rw [bin_u32_band, land_mask]
  exact EvE.cast (va := .int ⟨32, false⟩ (bb % 2 ^ bc))
    (v := .int ⟨32, false⟩ (bb % 2 ^ bc)) hband
    (cast_u32_self (bb % 2 ^ bc) (by
      have hlt : 2 ^ bc ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega : bc ≤ 31)
      have hmod : bb % 2 ^ bc < 2 ^ bc := Nat.mod_lt _ (by positivity)
      omega))

/-! ## The straight-line tail after a successful fill -/

theorem gb_tail_success_exsO (s : State) (brPtr bd off esize bp bb bc bits saw val sym : Nat)
    (tail : List UInt8)
    (hl0 : s.locals 0 = some (.ptr brPtr 0))
    (hl1 : s.locals 1 = some (.int ⟨32, false⟩ bits))
    (hm : s.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail))
    (hro : s.ro = false)
    (hbb : bb < 4294967296) (hbc : bc < 4294967296)
    (hbits1 : 1 ≤ bits) (hbits16 : bits ≤ 16)
    (hge : bits ≤ bc) (hsmall : bc - bits < 32) :
    ∃ s' : State, ExS Gen.prog s gbTail (.ret (some (.int ⟨32, true⟩ 1))) s' ∧
      s'.mem brPtr = some (jbrBlockVO bd off esize bp
        (if bc - bits = 0 then 0 else bb % 2 ^ (bc - bits)) (bc - bits) saw
        ((bb / 2 ^ (bc - bits)) % 2 ^ bits) sym tail) ∧
      (∀ j, j ≠ brPtr → s'.mem j = s.mem j) := by
  let bc' := bc - bits
  let vv := (bb / 2 ^ bc') % 2 ^ bits
  have hbc'lt : bc' < 4294967296 := by omega
  have hvvlt : vv < 4294967296 := by
    have hmod : vv < 2 ^ bits := Nat.mod_lt _ (by positivity)
    have hp : 2 ^ bits ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hbits16
    omega
  let sVal : State := ⟨s.locals,
    Mem.upd s.mem brPtr (jbrBlockVO bd off esize bp bb bc saw vv sym tail), s.ro⟩
  have hmVal : sVal.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw vv sym tail) := by
    simp [sVal, Mem.upd]
  have hValEx : ExS Gen.prog s gbStoreVal .normal sVal := by
    unfold gbStoreVal
    have hf : EvE Gen.prog s (.field (.var 0) 36) (.ptr brPtr 36) :=
      EvE.field (EvE.var hl0) (ptrAddN_ok hm (by simp [jbrBlockVO] <;> omega))
    have hvEx : EvE Gen.prog s gbValueExpr (.int ⟨32, false⟩ vv) := by
      simpa [vv, bc'] using
        (eval_valueO s brPtr bd off esize bp bb bc saw val sym bits tail
          hm hl0 hl1 hbb hbc hbits1 hbits16 hge hsmall)
    have hst : store s.mem (.int ⟨32, false⟩) (.ptr brPtr 36) (.int ⟨32, false⟩ vv) =
        .ok (Mem.upd s.mem brPtr (jbrBlockVO bd off esize bp bb bc saw vv sym tail)) := by
      simpa [jbrBlockVO] using
        (store_jbrVO_val s.mem brPtr bd off esize bp bb bc saw val sym vv tail hm hvvlt)
    exact ExS.store (p := Gen.prog) (s := s) (ty := (.int ⟨32, false⟩))
      (a := (.field (.var 0) 36)) (e := gbValueExpr)
      (pa := (.ptr brPtr 36)) (v := (.int ⟨32, false⟩ vv))
      (m' := Mem.upd s.mem brPtr (jbrBlockVO bd off esize bp bb bc saw vv sym tail))
      hf hvEx (by simpa [sVal] using hro) hst
  let sBC : State := ⟨sVal.locals,
    Mem.upd sVal.mem brPtr (jbrBlockVO bd off esize bp bb bc' saw vv sym tail), sVal.ro⟩
  have hmBC : sBC.mem brPtr = some (jbrBlockVO bd off esize bp bb bc' saw vv sym tail) := by
    simp [sBC, Mem.upd]
  have hl0Val : sVal.locals 0 = some (.ptr brPtr 0) := hl0
  have hl1Val : sVal.locals 1 = some (.int ⟨32, false⟩ bits) := hl1
  have hBCEx : ExS Gen.prog sVal gbStoreBC .normal sBC := by
    unfold gbStoreBC
    have hf : EvE Gen.prog sVal (.field (.var 0) 28) (.ptr brPtr 28) :=
      EvE.field (EvE.var hl0Val) (ptrAddN_ok hmVal (by simp [jbrBlockVO] <;> omega))
    have hvEx : EvE Gen.prog sVal
        (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ gbBC) (.cast ⟨32, false⟩ (.var 1))))
        (.int ⟨32, false⟩ bc') := by
      simpa [bc'] using (eval_store_bc_exprO sVal brPtr bd off esize bp bb bc saw vv sym bits
        tail hmVal hl0Val hl1Val hbc hge)
    have hst : store sVal.mem (.int ⟨32, false⟩) (.ptr brPtr 28) (.int ⟨32, false⟩ bc') =
        .ok (Mem.upd sVal.mem brPtr (jbrBlockVO bd off esize bp bb bc' saw vv sym tail)) := by
      simpa [bc'] using (store_jbrVO_bc sVal.mem brPtr bd off esize bp bb bc saw
        vv sym bc' tail (by simpa [jbrBlockVO] using hmVal) hbc'lt)
    exact ExS.store (p := Gen.prog) (s := sVal) (ty := (.int ⟨32, false⟩))
      (a := (.field (.var 0) 28))
      (e := (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ gbBC) (.cast ⟨32, false⟩ (.var 1)))))
      (pa := (.ptr brPtr 28)) (v := (.int ⟨32, false⟩ bc'))
      (m' := Mem.upd sVal.mem brPtr (jbrBlockVO bd off esize bp bb bc' saw vv sym tail))
      hf hvEx (by simpa [sBC] using hro) hst

  have hl0BC : sBC.locals 0 = some (.ptr brPtr 0) := hl0Val
  have hBCeq : EvE Gen.prog sBC gbBCeq0 (boolVal (decide (bc' = 0))) := by
    unfold gbBCeq0
    have hload := eval_vfield_bcO sBC brPtr bd off esize bp bb bc' saw vv sym tail hmBC hl0BC hbc'lt
    refine EvE.bin hload (EvE.const _) ?_
    rw [bin_u32_eq]
  by_cases hz : bc' = 0
  · have hBCeqTrue : EvE Gen.prog sBC gbBCeq0 (boolVal true) := by
      simpa [hz] using hBCeq
    let sBB : State := ⟨sBC.locals,
      Mem.upd sBC.mem brPtr (jbrBlockVO bd off esize bp 0 bc' saw vv sym tail), sBC.ro⟩
    have hmBB : sBB.mem brPtr = some (jbrBlockVO bd off esize bp 0 bc' saw vv sym tail) := by
      simp [sBB, Mem.upd]
    have hBBEx : ExS Gen.prog sBC gbStoreBBzero .normal sBB := by
      unfold gbStoreBBzero
      have hf : EvE Gen.prog sBC (.field (.var 0) 24) (.ptr brPtr 24) :=
        EvE.field (EvE.var hl0BC) (ptrAddN_ok hmBC (by simp [jbrBlockVO] <;> omega))
      have hst : store sBC.mem (.int ⟨32, false⟩) (.ptr brPtr 24) (.int ⟨32, false⟩ 0) =
          .ok (Mem.upd sBC.mem brPtr (jbrBlockVO bd off esize bp 0 bc' saw vv sym tail)) := by
        simpa using (store_jbrVO_bb sBC.mem brPtr bd off esize bp bb bc' saw
          vv sym 0 tail (by simpa [jbrBlockVO] using hmBC)
          (by omega : 0 < 4294967296))
      exact ExS.store (p := Gen.prog) (s := sBC) (ty := (.int ⟨32, false⟩))
        (a := (.field (.var 0) 24)) (e := (.const (.int ⟨32, false⟩ 0)))
        (pa := (.ptr brPtr 24)) (v := (.int ⟨32, false⟩ 0))
        (m' := Mem.upd sBC.mem brPtr (jbrBlockVO bd off esize bp 0 bc' saw vv sym tail))
        hf (EvE.const _) (by simpa [sBB] using hro) hst
    have hIteEx : ExS Gen.prog sBC (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) .normal sBB :=
      ExS.ite (p := Gen.prog) (s := sBC) (c := gbBCeq0) (a := gbStoreBBzero) (b := gbStoreBBmask)
        (vc := boolVal true) (bc := true) (r := .normal) (s' := sBB)
        hBCeqTrue (truthy_boolVal true) hBBEx
    have hRestEx : ExS Gen.prog sBC
        (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1)
        (.ret (some (.int ⟨32, true⟩ 1))) sBB :=
      ExS.seq (p := Gen.prog) (s := sBC) (a := (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask))
        (b := gbRet1) (s1 := sBB) (r := .ret (some (.int ⟨32, true⟩ 1))) (s2 := sBB)
        hIteEx (ExS.ret (EvE.const _))
    refine ⟨sBB, ?_, ?_, ?_⟩
    · have h1 : ExS Gen.prog sVal
          (.seq gbStoreBC (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1))
          (.ret (some (.int ⟨32, true⟩ 1))) sBB :=
        ExS.seq (p := Gen.prog) (s := sVal) (a := gbStoreBC)
          (b := (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1))
          (s1 := sBC) (r := .ret (some (.int ⟨32, true⟩ 1))) (s2 := sBB) hBCEx hRestEx
      exact ExS.seq (p := Gen.prog) (s := s) (a := gbStoreVal)
        (b := (.seq gbStoreBC (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1)))
        (s1 := sVal) (r := .ret (some (.int ⟨32, true⟩ 1))) (s2 := sBB) hValEx h1
    · simpa [hz, sBB, sBC, sVal, Mem.upd, bc', vv]
    · intro j hj
      simp [sBB, sBC, sVal, Mem.upd, hj]
  · have hBCeqFalse : EvE Gen.prog sBC gbBCeq0 (boolVal false) := by
      simpa [hz] using hBCeq
    have hbbmodlt : bb % 2 ^ bc' < 4294967296 := by
      have hlt : 2 ^ bc' ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega : bc' ≤ 31)
      have hmod : bb % 2 ^ bc' < 2 ^ bc' := Nat.mod_lt _ (by positivity)
      omega
    let sBB : State := ⟨sBC.locals,
      Mem.upd sBC.mem brPtr (jbrBlockVO bd off esize bp (bb % 2 ^ bc') bc' saw vv sym tail), sBC.ro⟩
    have hmBB : sBB.mem brPtr = some (jbrBlockVO bd off esize bp (bb % 2 ^ bc') bc' saw vv sym tail) := by
      simp [sBB, Mem.upd]
    have hBBEx : ExS Gen.prog sBC gbStoreBBmask .normal sBB := by
      unfold gbStoreBBmask
      have hf : EvE Gen.prog sBC (.field (.var 0) 24) (.ptr brPtr 24) :=
        EvE.field (EvE.var hl0BC) (ptrAddN_ok hmBC (by simp [jbrBlockVO] <;> omega))
      have hvEx : EvE Gen.prog sBC
          (.cast ⟨32, false⟩ (.bin .band (some ⟨32, false⟩)
            (.cast ⟨32, false⟩ gbBB) gbMaskExpr))
          (.int ⟨32, false⟩ (bb % 2 ^ bc')) := by
        simpa [bc'] using (eval_bb_maskedO sBC brPtr bd off esize bp bb bc' saw vv sym tail
          hmBC hl0BC hbb hbc'lt (by simpa [bc'] using hsmall))
      have hst : store sBC.mem (.int ⟨32, false⟩) (.ptr brPtr 24) (.int ⟨32, false⟩ (bb % 2 ^ bc')) =
          .ok (Mem.upd sBC.mem brPtr (jbrBlockVO bd off esize bp (bb % 2 ^ bc') bc' saw vv sym tail)) := by
        simpa [bc'] using (store_jbrVO_bb sBC.mem brPtr bd off esize bp bb bc' saw
          vv sym (bb % 2 ^ bc') tail (by simpa [jbrBlockVO] using hmBC) hbbmodlt)
      exact ExS.store (p := Gen.prog) (s := sBC) (ty := (.int ⟨32, false⟩))
        (a := (.field (.var 0) 24)) (e := (.cast ⟨32, false⟩ (.bin .band (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ gbBB) gbMaskExpr)))
        (pa := (.ptr brPtr 24)) (v := (.int ⟨32, false⟩ (bb % 2 ^ bc')))
        (m' := Mem.upd sBC.mem brPtr (jbrBlockVO bd off esize bp (bb % 2 ^ bc') bc' saw vv sym tail))
        hf hvEx (by simpa [sBB] using hro) hst

    have hIteEx : ExS Gen.prog sBC (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) .normal sBB :=
      ExS.ite (p := Gen.prog) (s := sBC) (c := gbBCeq0) (a := gbStoreBBzero) (b := gbStoreBBmask)
        (vc := boolVal false) (bc := false) (r := .normal) (s' := sBB)
        hBCeqFalse (truthy_boolVal false) hBBEx
    have hRestEx : ExS Gen.prog sBC
        (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1)
        (.ret (some (.int ⟨32, true⟩ 1))) sBB :=
      ExS.seq (p := Gen.prog) (s := sBC) (a := (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask))
        (b := gbRet1) (s1 := sBB) (r := .ret (some (.int ⟨32, true⟩ 1))) (s2 := sBB)
        hIteEx (ExS.ret (EvE.const _))
    refine ⟨sBB, ?_, ?_, ?_⟩
    · have h1 : ExS Gen.prog sVal
          (.seq gbStoreBC (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1))
          (.ret (some (.int ⟨32, true⟩ 1))) sBB :=
        ExS.seq (p := Gen.prog) (s := sVal) (a := gbStoreBC)
          (b := (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1))
          (s1 := sBC) (r := .ret (some (.int ⟨32, true⟩ 1))) (s2 := sBB) hBCEx hRestEx
      exact ExS.seq (p := Gen.prog) (s := s) (a := gbStoreVal)
        (b := (.seq gbStoreBC (.seq (.ite gbBCeq0 gbStoreBBzero gbStoreBBmask) gbRet1)))
        (s1 := sVal) (r := .ret (some (.int ⟨32, true⟩ 1))) (s2 := sBB) hValEx h1
    · simpa [hz, sBB, sBC, sVal, Mem.upd, bc', vv]
    · intro j hj
      simp [sBB, sBC, sVal, Mem.upd, hj]

/-! ## Main refinement theorem -/

/-- Offset-generalized `ni_jpeg_br_get_bits` refinement with a separate data
    block `ent` and struct suffix `tail`. -/
theorem ni_jpeg_br_get_bits_exs_off_gen (m : Mem) (brPtr bd off : Nat) (ent : List UInt8)
    (esize : Nat) (hesize : off + esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
    (bytePos bitbuf bitcount bits val sym : Nat) (tail : List UInt8)
    (hbp : bytePos ≤ esize) (hbb : bitbuf < 4294967296) (hbc : bitcount < 4294967296)
    (hsaw : saw < 4294967296) (hval : val < 4294967296) (hsym : sym < 256)
    (hent : m brPtr = some (jbrBlockVO bd off esize bytePos bitbuf bitcount saw val sym tail))
    (hbd : bd < 4294967296) (hoff32 : off < 4294967295)
    (hbdne : bd ≠ brPtr) (hmdata : m bd = some ent)
    (hbits32 : bits < 4294967296)
    (hnw : (bitbuf + 1) * 2 ^ (8 * brSteps bits bitcount) ≤ 4294967296)
    (hneedtop : bits + 8 ≤ 4294967296)
    (hbc32 : bitcount ≤ 31)
    (ro : Bool) (hro : ro = false) :
    ∃ s' o, ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ bits], m, ro⟩
      Gen.ni_jpeg_br_get_bits.body o s' ∧
      ((o = .ret (some (.int ⟨32, true⟩ 0)) ∧ (bits = 0 ∨ bits > 16) ∧
          s' = ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ bits], m, ro⟩) ∨
       (o = .ret (some (.int ⟨32, true⟩ 0)) ∧
          jpegGetBits (ent.drop off) esize bits ⟨bytePos, bitbuf, bitcount⟩ = none ∧
          ∃ bp bb bc sw : Nat,
            s'.mem brPtr = some (jbrBlockVO bd off esize bp bb bc sw val sym tail) ∧
            (∀ j, j ≠ brPtr → s'.mem j = m j)) ∨
       (o = .ret (some (.int ⟨32, true⟩ 1)) ∧
          ∃ r : Nat × JBr, jpegGetBits (ent.drop off) esize bits ⟨bytePos, bitbuf, bitcount⟩ = some r ∧
            s'.mem brPtr = some (jbrBlockVO bd off esize r.2.bytePos r.2.bitbuf r.2.bitcount
              saw r.1 sym tail) ∧
            (∀ j, j ≠ brPtr → s'.mem j = m j))) := by
  let s0 : State := ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ bits], m, ro⟩
  have hl0 : s0.locals 0 = some (.ptr brPtr 0) := rfl
  have hl1 : s0.locals 1 = some (.int ⟨32, false⟩ bits) := rfl
  by_cases hinvalid : bits = 0 ∨ bits > 16
  · have hCondTrue : EvE Gen.prog s0 gbCond (boolVal true) := by
      unfold gbCond
      rcases hinvalid with hzero | hgt
      · have heqT : EvE Gen.prog s0
            (.bin .eq (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 0)))
            (boolVal true) := by
          refine EvE.bin (EvE.var hl1) (EvE.const _) ?_
          rw [bin_u32_eq, decide_eq_true hzero]
        exact EvE.lor_true heqT (truthy_boolVal true)
      · have heqF : EvE Gen.prog s0
            (.bin .eq (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 0)))
            (boolVal false) := by
          refine EvE.bin (EvE.var hl1) (EvE.const _) ?_
          rw [bin_u32_eq, decide_eq_false]
          omega
        have hgtT : EvE Gen.prog s0
            (.bin .gt (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 16)))
            (boolVal true) := by
          refine EvE.bin (EvE.var hl1) (EvE.const _) ?_
          rw [bin_u32_gt, decide_eq_true hgt]
        exact EvE.lor_false heqF (truthy_boolVal false) hgtT (truthy_boolVal true)
    have hIte : ExS Gen.prog s0 (.ite gbCond gbRet0 .skip)
        (.ret (some (.int ⟨32, true⟩ 0))) s0 :=
      ExS.ite (p := Gen.prog) (s := s0) (c := gbCond) (a := gbRet0) (b := .skip)
        (vc := boolVal true) (bc := true) (r := .ret (some (.int ⟨32, true⟩ 0))) (s' := s0)
        hCondTrue (truthy_boolVal true) (ExS.ret (EvE.const _))
    have hBody : ExS Gen.prog s0 gbBody (.ret (some (.int ⟨32, true⟩ 0))) s0 :=
      ExS.seq_ret (p := Gen.prog) (s := s0) (a := (.ite gbCond gbRet0 .skip))
        (b := (.seq gbCallFill (.seq (.ite gbOkZero gbRet0 .skip) gbTail)))
        (s1 := s0) (v := some (.int ⟨32, true⟩ 0)) hIte
    refine ⟨s0, .ret (some (.int ⟨32, true⟩ 0)), ?_, ?_⟩
    · rw [← gbBody_eq]
      exact hBody
    · left
      exact ⟨rfl, hinvalid, rfl⟩
  · have hbits1 : 1 ≤ bits := by omega
    have hbits16 : bits ≤ 16 := by omega
    have heqF : EvE Gen.prog s0
        (.bin .eq (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 0)))
        (boolVal false) := by
      refine EvE.bin (EvE.var hl1) (EvE.const _) ?_
      rw [bin_u32_eq, decide_eq_false]
      omega
    have hgtF : EvE Gen.prog s0
        (.bin .gt (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 16)))
        (boolVal false) := by
      refine EvE.bin (EvE.var hl1) (EvE.const _) ?_
      rw [bin_u32_gt, decide_eq_false]
      omega
    have hCondFalse : EvE Gen.prog s0 gbCond (boolVal false) :=
      EvE.lor_false heqF (truthy_boolVal false) hgtF (truthy_boolVal false)
    have hIteSkip : ExS Gen.prog s0 (.ite gbCond gbRet0 .skip) .normal s0 :=
      ExS.ite (p := Gen.prog) (s := s0) (c := gbCond) (a := gbRet0) (b := .skip)
        (vc := boolVal false) (bc := false) (r := .normal) (s' := s0)
        hCondFalse (truthy_boolVal false) (by simpa using ExS.skip)
    have hargs : EvArgs Gen.prog s0 [(.var 0), (.var 1)]
        [.ptr brPtr 0, .int ⟨32, false⟩ bits] :=
      EvArgs.cons (EvE.var hl0) (EvArgs.cons (EvE.var hl1) EvArgs.nil)
    have hprog : Gen.prog 39 = some Gen.ni_jpeg_br_fill := rfl
    have hlen : Gen.ni_jpeg_br_fill.params.length =
        [Val.ptr brPtr 0, Val.int ⟨32, false⟩ bits].length := rfl
    obtain ⟨sf, of, hfillEx, hfillDone⟩ :=
      ni_jpeg_br_fill_exs_off_gen m brPtr bd off ent esize hesize hesize64
        bytePos bitbuf bitcount hbp hbb hbc saw hsaw
        (encodeLE 4 val ++ encodeLE 1 sym ++ tail)
        (by simpa [jbrBlockVO] using hent) hbd hoff32 hbdne hmdata bits hbits32 hneedtop hnw ro hro
    rcases hfillDone with hfail | hsuccess
    · rcases hfail with ⟨hof, hspecNone, bp, bb, bc, sw, hmF, hotherF⟩
      have hfillEx0 : ExS Gen.prog
          ⟨frameLocals Gen.ni_jpeg_br_fill.params [.ptr brPtr 0, .int ⟨32, false⟩ bits],
            m, ro⟩ Gen.ni_jpeg_br_fill.body (.ret (some (.int ⟨32, true⟩ 0))) sf := by
        rw [← hof]
        exact hfillEx
      let sCall : State := ⟨s0.locals.upd 2 (.int ⟨32, true⟩ 0), sf.mem, s0.ro⟩
      have hcallEx : ExS Gen.prog s0 gbCallFill .normal sCall := by
        unfold gbCallFill
        exact ExS.call_dst (p := Gen.prog) (d := 2) (f := 39)
          (args := [(.var 0), (.var 1)])
          (vs := [.ptr brPtr 0, .int ⟨32, false⟩ bits])
          (fn := Gen.ni_jpeg_br_fill) (v := .int ⟨32, true⟩ 0) (s' := sf)
          hargs hprog hlen hfillEx0
      have hl2Call : sCall.locals 2 = some (.int ⟨32, true⟩ 0) := by simp [sCall]
      have hOkTrue : EvE Gen.prog sCall gbOkZero (boolVal true) := by
        unfold gbOkZero
        refine EvE.bin (EvE.var hl2Call) (EvE.const _) ?_
        rw [bin_i32_eq, decide_eq_true rfl]
      have hOkIte : ExS Gen.prog sCall (.ite gbOkZero gbRet0 .skip)
          (.ret (some (.int ⟨32, true⟩ 0))) sCall :=
        ExS.ite (p := Gen.prog) (s := sCall) (c := gbOkZero) (a := gbRet0) (b := .skip)
          (vc := boolVal true) (bc := true) (r := .ret (some (.int ⟨32, true⟩ 0)))
          (s' := sCall) hOkTrue (truthy_boolVal true) (ExS.ret (EvE.const _))
      have hRest : ExS Gen.prog sCall
          (.seq (.ite gbOkZero gbRet0 .skip) gbTail)
          (.ret (some (.int ⟨32, true⟩ 0))) sCall :=
        ExS.seq_ret (p := Gen.prog) (s := sCall) (a := (.ite gbOkZero gbRet0 .skip))
          (b := gbTail) (s1 := sCall) (v := some (.int ⟨32, true⟩ 0)) hOkIte
      have hBody : ExS Gen.prog s0 gbBody (.ret (some (.int ⟨32, true⟩ 0))) sCall := by
        unfold gbBody
        exact ExS.seq hIteSkip (ExS.seq hcallEx hRest)
      refine ⟨sCall, .ret (some (.int ⟨32, true⟩ 0)), ?_, ?_⟩
      · rw [← gbBody_eq]
        exact hBody
      · right; left
        refine ⟨rfl, ?_, bp, bb, bc, sw, ?_, ?_⟩
        · have hb0 : bits ≠ 0 := by omega
          have hb16 : ¬ bits > 16 := by omega
          simpa [jpegGetBits, hb0, hb16, hspecNone]
        · simpa [sCall, jbrBlockVO] using hmF
        · intro j hj
          simpa [sCall, Mem.upd, hj] using hotherF j hj
    · rcases hsuccess with ⟨br', hof, hspecSome, hmF, hotherF⟩
      let bp := br'.bytePos
      let bb := br'.bitbuf
      let bc := br'.bitcount
      let bc' := bc - bits
      let vv := (bb / 2 ^ bc') % 2 ^ bits
      have hmFV : sf.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail) := by
        simpa [jbrBlockVO, bp, bb, bc] using hmF
      have hprops := jpegBrFill_some_props (ent.drop off) esize bits
        ⟨bytePos, bitbuf, bitcount⟩ br' hspecSome
      have hbcge : bits ≤ bc := by simpa [bc] using hprops.1
      have hbb_lt : bb < 4294967296 := by
        simpa [bb] using
          (jpegBrFill_some_bitbuf_lt (ent.drop off) esize bits
            ⟨bytePos, bitbuf, bitcount⟩ br' hnw hspecSome)
      have hbc_lt : bc < 4294967296 := by
        rcases hprops.2 with heq | hlt
        · simp [bc] at heq ⊢
          omega
        · simp [bc] at hlt ⊢
          omega
      have hsmall : bc - bits < 32 := by
        rcases hprops.2 with heq | hlt
        · simp [bc] at heq ⊢
          omega
        · simp [bc] at hlt ⊢
          omega
      have hfillEx1 : ExS Gen.prog
          ⟨frameLocals Gen.ni_jpeg_br_fill.params [.ptr brPtr 0, .int ⟨32, false⟩ bits],
            m, ro⟩ Gen.ni_jpeg_br_fill.body (.ret (some (.int ⟨32, true⟩ 1))) sf := by
        rw [← hof]
        exact hfillEx
      let sCall : State := ⟨s0.locals.upd 2 (.int ⟨32, true⟩ 1), sf.mem, s0.ro⟩
      have hcallEx : ExS Gen.prog s0 gbCallFill .normal sCall := by
        unfold gbCallFill
        exact ExS.call_dst (p := Gen.prog) (d := 2) (f := 39)
          (args := [(.var 0), (.var 1)])
          (vs := [.ptr brPtr 0, .int ⟨32, false⟩ bits])
          (fn := Gen.ni_jpeg_br_fill) (v := .int ⟨32, true⟩ 1) (s' := sf)
          hargs hprog hlen hfillEx1
      have hl0Call : sCall.locals 0 = some (.ptr brPtr 0) := by simpa [sCall] using hl0
      have hl1Call : sCall.locals 1 = some (.int ⟨32, false⟩ bits) := by simpa [sCall] using hl1
      have hl2Call : sCall.locals 2 = some (.int ⟨32, true⟩ 1) := by simp [sCall]
      have hOkFalse : EvE Gen.prog sCall gbOkZero (boolVal false) := by
        unfold gbOkZero
        refine EvE.bin (EvE.var hl2Call) (EvE.const _) ?_
        rw [bin_i32_eq, decide_eq_false]
        decide
      have hOkSkip : ExS Gen.prog sCall (.ite gbOkZero gbRet0 .skip) .normal sCall :=
        ExS.ite (p := Gen.prog) (s := sCall) (c := gbOkZero) (a := gbRet0) (b := .skip)
          (vc := boolVal false) (bc := false) (r := .normal) (s' := sCall)
          hOkFalse (truthy_boolVal false) (by simpa using ExS.skip)
      obtain ⟨sFinal, htailEx, hmFinal, hotherFinal⟩ :=
        gb_tail_success_exsO sCall brPtr bd off esize bp bb bc bits saw val sym tail
          hl0Call hl1Call (by simpa [sCall] using hmFV) (by simpa [sCall] using hro)
          hbb_lt hbc_lt hbits1 hbits16 hbcge hsmall
      have hAfterOk : ExS Gen.prog sCall
          (.seq (.ite gbOkZero gbRet0 .skip) gbTail)
          (.ret (some (.int ⟨32, true⟩ 1))) sFinal :=
        ExS.seq hOkSkip htailEx
      have hBody : ExS Gen.prog s0 gbBody (.ret (some (.int ⟨32, true⟩ 1))) sFinal := by
        unfold gbBody
        exact ExS.seq hIteSkip (ExS.seq hcallEx hAfterOk)
      refine ⟨sFinal, .ret (some (.int ⟨32, true⟩ 1)), ?_, ?_⟩
      · rw [← gbBody_eq]
        exact hBody
      · right; right
        let r : Nat × JBr := (vv, { br' with bitcount := bc', bitbuf := if bc' = 0 then 0 else bb % 2 ^ bc' })
        refine ⟨rfl, r, ?_, ?_, ?_⟩
        · dsimp [r, vv, bc', bp, bb, bc]
          have hb0 : bits ≠ 0 := by omega
          have hb16 : ¬ bits > 16 := by omega
          simp [jpegGetBits, hb0, hb16, hspecSome]
        · simpa [r, vv, bc', bp, bb, bc] using hmFinal
        · intro j hj
          have hotherCall : ∀ j, j ≠ brPtr → sCall.mem j = m j := by
            intro j hj
            simpa [sCall, Mem.upd, hj] using hotherF j hj
          rw [hotherFinal j hj]
          exact hotherCall j hj

/-- Offset-generalized `ni_jpeg_br_get_bits` refinement with separate data
    block `ent` and bit-reader struct suffix `tail`. -/
theorem ni_jpeg_br_get_bits_exs_off (m : Mem) (brPtr bd off : Nat) (ent tail : List UInt8)
    (esize : Nat) (hesize : off + esize ≤ ent.length)
    (hesize64 : esize < 18446744073709551616)
    (bytePos bitbuf bitcount bits val sym : Nat)
    (hbp : bytePos ≤ esize) (hbb : bitbuf < 4294967296) (hbc : bitcount < 4294967296)
    (hsaw : saw < 4294967296) (hval : val < 4294967296) (hsym : sym < 256)
    (hent : m brPtr = some (jbrBlockVO bd off esize bytePos bitbuf bitcount saw val sym tail))
    (hbd : bd < 4294967296) (hoff32 : off < 4294967295)
    (hbdne : bd ≠ brPtr) (hmdata : m bd = some ent)
    (hbits32 : bits < 4294967296)
    (hnw : (bitbuf + 1) * 2 ^ (8 * brSteps bits bitcount) ≤ 4294967296)
    (hneedtop : bits + 8 ≤ 4294967296)
    (hbc32 : bitcount ≤ 31)
    (ro : Bool) (hro : ro = false) :
    ∃ s' o, ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ bits], m, ro⟩
      Gen.ni_jpeg_br_get_bits.body o s' ∧
      ((o = .ret (some (.int ⟨32, true⟩ 0)) ∧ (bits = 0 ∨ bits > 16) ∧
          s' = ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ bits], m, ro⟩) ∨
       (o = .ret (some (.int ⟨32, true⟩ 0)) ∧
          jpegGetBits (ent.drop off) esize bits ⟨bytePos, bitbuf, bitcount⟩ = none ∧
          ∃ bp bb bc sw : Nat,
            s'.mem brPtr = some (jbrBlockVO bd off esize bp bb bc sw val sym tail) ∧
            (∀ j, j ≠ brPtr → s'.mem j = m j)) ∨
       (o = .ret (some (.int ⟨32, true⟩ 1)) ∧
          ∃ r : Nat × JBr, jpegGetBits (ent.drop off) esize bits
            ⟨bytePos, bitbuf, bitcount⟩ = some r ∧
            s'.mem brPtr = some (jbrBlockVO bd off esize r.2.bytePos r.2.bitbuf r.2.bitcount
              saw r.1 sym tail) ∧
            (∀ j, j ≠ brPtr → s'.mem j = m j))) := by
  exact ni_jpeg_br_get_bits_exs_off_gen m brPtr bd off ent esize hesize hesize64
    bytePos bitbuf bitcount bits val sym tail hbp hbb hbc hsaw hval hsym
    hent hbd hoff32 hbdne hmdata hbits32 hnw hneedtop hbc32 ro hro

end NANO.C.Proofs
