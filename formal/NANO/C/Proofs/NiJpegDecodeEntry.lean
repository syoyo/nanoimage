/-
  Entry (prologue) of `ni_jpeg_decode_into` (fid 43).

  This file proves the straight-line prefix of the generated function: the
  null checks, the reads of `width`/`height`/`channels`/`restart`/
  `have_restart`/`max_h`/`max_v` from the caller's `ni_jpeg_info`, the pixel
  geometry/capacity/restart gates, the MCU geometry computations, and the
  initialization of the caller's `ni_jpeg_bit_reader`.  The engine state
  after this prefix is exactly the state used by the MCU engine loops; the
  remaining body is `ni_jpeg_decode_into_loop8; return 0`.

  Nothing here depends on the entropy (Huffman / bit-get) proofs.  All spec
  data comes from `st : JpegSt`, the state produced by `jpegHeaderSt`, with
  explicit field hypotheses on the materialized info block.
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
import NANO.C.Proofs.NiJpegBrFill

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ## Generic memory helpers -/

theorem jpeg_load_u16_at (m : Mem) (b off v : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 2 ≤ blk.length)
    (hs : (blk.drop off).take 2 = encodeLE 2 v) (hv : v < 65536) :
    load m (.int ⟨16, false⟩) (.ptr b off) = .ok (.int ⟨16, false⟩ v) := by
  simp only [load, Ty.size]
  simp only [readBytes]
  rw [hm]
  have hsz : IntTy.bytes ⟨16, false⟩ = 2 := rfl
  simp only [hsz]
  change Res.bind
    (if off + 2 ≤ blk.length then Res.ok ((blk.drop off).take 2) else Res.ub)
    (fun bs => Res.ok (Val.int ⟨16, false⟩ (decodeLE bs))) = .ok (Val.int ⟨16, false⟩ v)
  rw [if_pos ho]
  simp
  rw [hs]
  simp [decodeLE_encodeLE, Nat.mod_eq_of_lt hv]

theorem jpeg_load_u8_at (m : Mem) (b off v : Nat) (blk : List UInt8)
    (hm : m b = some blk) (hoff : off < blk.length)
    (hs : (blk.drop off).take 1 = encodeLE 1 v) (hv : v < 256) :
    load m (.int ⟨8, false⟩) (.ptr b off) = .ok (.int ⟨8, false⟩ v) := by
  simp only [load, Ty.size]
  simp only [readBytes]
  rw [hm]
  have hsz : IntTy.bytes ⟨8, false⟩ = 1 := rfl
  simp only [hsz]
  change Res.bind
    (if off + 1 ≤ blk.length then Res.ok ((blk.drop off).take 1) else Res.ub)
    (fun bs => Res.ok (Val.int ⟨8, false⟩ (decodeLE bs))) = .ok (Val.int ⟨8, false⟩ v)
  rw [if_pos (by omega)]
  simp
  rw [hs]
  simp [decodeLE_encodeLE, Nat.mod_eq_of_lt hv]

theorem jpeg_store_ptr_at (m : Mem) (b off pb po : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 8 ≤ blk.length)
    (hpb : pb < 4294967296) (hpo : po < 4294967295) :
    store m Ty.ptr (.ptr b off) (.ptr pb po) =
      .ok (m.upd b (jbrPatch blk off (encodeLE 8 (ptrPack (.ptr pb po))))) := by
  simp only [store, writeBytes, jbrPatch]
  rw [hm]
  change (if off + 8 ≤ blk.length then
      Res.ok (m.upd b (blk.take off ++ encodeLE 8 (ptrPack (.ptr pb po)) ++ blk.drop (off + 8)))
    else Res.ub) =
    Res.ok (m.upd b (blk.take off ++ encodeLE 8 (ptrPack (.ptr pb po)) ++ blk.drop (off + 8)))
  rw [if_pos ho]

/-- Bit-reader block with an explicit data offset (the freshly initialized
    reader points at `bytes + scan_offset`). -/
def jbrBlock' (bd off esize bp bb bc saw : Nat) (tail : List UInt8) : List UInt8 :=
  encodeLE 8 (ptrPack (.ptr bd off)) ++ encodeLE 8 esize ++ encodeLE 8 bp ++
  encodeLE 4 bb ++ encodeLE 4 bc ++ encodeLE 4 saw ++ tail

theorem jbrBlock'_eq (bd esize bp bb bc saw : Nat) (tail : List UInt8) :
    jbrBlock' bd 0 esize bp bb bc saw tail = jbrBlock bd esize bp bb bc saw tail := by
  rfl

theorem jbrPatch_data' (bd0 esize0 bp bb bc saw bd off : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlock bd0 esize0 bp bb bc saw tail) 0 (encodeLE 8 (ptrPack (.ptr bd off))) =
      jbrBlock' bd off esize0 bp bb bc saw tail := by
  simp [jbrPatch, jbrBlock, jbrBlock', encodeLE_length, List.take_append,
        List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
        List.take_of_length_le]

theorem jbrPatch_size' (bd off esize0 bp bb bc saw esize : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlock' bd off esize0 bp bb bc saw tail) 8 (encodeLE 8 esize) =
      jbrBlock' bd off esize bp bb bc saw tail := by
  simp [jbrPatch, jbrBlock', encodeLE_length, List.take_append,
        List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
        List.drop_append_of_le_length, List.take_of_length_le]

theorem jbrPatch_bp0' (bd off esize bp bb bc saw : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlock' bd off esize bp bb bc saw tail) 16 (encodeLE 8 0) =
      jbrBlock' bd off esize 0 bb bc saw tail := by
  simp [jbrPatch, jbrBlock', encodeLE_length, List.take_append,
        List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
        List.drop_append_of_le_length, List.take_of_length_le]

theorem jbrPatch_bb0' (bd off esize bp bb bc saw : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlock' bd off esize bp bb bc saw tail) 24 (encodeLE 4 0) =
      jbrBlock' bd off esize bp 0 bc saw tail := by
  simp [jbrPatch, jbrBlock', encodeLE_length, List.take_append,
        List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
        List.drop_append_of_le_length, List.take_of_length_le]

theorem jbrPatch_bc0' (bd off esize bp bb bc saw : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlock' bd off esize bp bb bc saw tail) 28 (encodeLE 4 0) =
      jbrBlock' bd off esize bp bb 0 saw tail := by
  simp [jbrPatch, jbrBlock', encodeLE_length, List.take_append,
        List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
        List.drop_append_of_le_length, List.take_of_length_le]

theorem jbrPatch_saw0' (bd off esize bp bb bc saw : Nat) (tail : List UInt8) :
    jbrPatch (jbrBlock' bd off esize bp bb bc saw tail) 32 (encodeLE 4 0) =
      jbrBlock' bd off esize bp bb bc 0 tail := by
  simp [jbrPatch, jbrBlock', encodeLE_length, List.take_append,
        List.take_append_of_le_length, List.drop_append, List.drop_of_length_le,
        List.drop_append_of_le_length, List.take_of_length_le]

def niJpegDecodePrologueAux : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: t => .seq s (niJpegDecodePrologueAux t)

def brInitStmts : List Stmt :=
  [ (.store Ty.ptr (.field (.var 8) 0) (.index (.var 0) (.load (.int ⟨64, false⟩) (.field (.var 2) 0)) 1)),
    (.store (.int ⟨64, false⟩) (.field (.var 8) 8)
      (.bin .sub (some ⟨64, false⟩) (.var 1) (.load (.int ⟨64, false⟩) (.field (.var 2) 0)))),
    (.store (.int ⟨64, false⟩) (.field (.var 8) 16) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))),
    (.store (.int ⟨32, false⟩) (.field (.var 8) 24) (.const (.int ⟨32, false⟩ 0))),
    (.store (.int ⟨32, false⟩) (.field (.var 8) 28) (.const (.int ⟨32, false⟩ 0))),
    (.store (.int ⟨32, true⟩) (.field (.var 8) 32) (.const (.int ⟨32, true⟩ 0))) ]

def brInitSeq : Stmt := niJpegDecodePrologueAux brInitStmts



/-- The six bit-reader initialization stores. -/
theorem jpeg_br_init_stores_exs (s : State) (bd sz so : Nat) (ip brp : Nat)
    (infoBlk tail brTail : List UInt8) (bd0 esize0 bp0 bb0 bc0 saw0 : Nat)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.int ⟨64, false⟩ sz))
    (hl2 : s.locals 2 = some (.ptr ip 0))
    (hl8 : s.locals 8 = some (.ptr brp 0))
    (hro : s.ro = false)
    (hinfo : s.mem ip = some infoBlk)
    (hlenInfo : 8 ≤ infoBlk.length)
    (hscanInfo : (infoBlk.drop 0).take 8 = encodeLE 8 so)
    (hso64 : so < 18446744073709551616)
    (hso32 : so < 4294967295)
    (hsoLe : so ≤ sz) (hsz64 : sz < 18446744073709551616)
    (hbytes : s.mem bd = some tail)
    (hsoBytes : so ≤ tail.length)
    (hbr : s.mem brp = some (jbrBlock bd0 esize0 bp0 bb0 bc0 saw0 brTail))
    (hbd32 : bd < 4294967296)
    (hbrne : brp ≠ ip) (hbrneB : brp ≠ bd) :
    ExS Gen.prog s
      brInitSeq
      .normal { s with mem := s.mem.upd brp (jbrBlock' bd so (sz - so) 0 0 0 0 brTail) } := by
  have hFieldInfo0 : EvE Gen.prog s (.field (.var 2) 0) (.ptr ip 0) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hLoadSo : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 2) 0))
      (.int ⟨64, false⟩ so) :=
    EvE.load hFieldInfo0 (load_u64_at s.mem ip 0 so infoBlk hinfo (by omega) hscanInfo hso64)
  have hIdx : EvE Gen.prog s (.index (.var 0) (.load (.int ⟨64, false⟩) (.field (.var 2) 0)) 1)
      (.ptr bd so) := by
    exact EvE.index (EvE.var hl0) hLoadSo (by
      simp [ptrAddN, hbytes, hsoBytes, hso64, IntTy.toInt, Int.ofNat_lt])
  have hFieldBr (off : Nat) (hoff : off ≤ 36 + brTail.length) :
      EvE Gen.prog s (.field (.var 8) off) (.ptr brp off) := by
    exact EvE.field (EvE.var hl8) (by simpa using (ptrAddN_ok (m := s.mem) (b := brp) (o := 0) (k := off) hbr (by simp [jbrBlock]; omega)))
  have hStoreData : ExS Gen.prog s
      (.store Ty.ptr (.field (.var 8) 0) (.index (.var 0) (.load (.int ⟨64, false⟩) (.field (.var 2) 0)) 1))
      .normal { s with mem := s.mem.upd brp (jbrBlock' bd so esize0 bp0 bb0 bc0 saw0 brTail) } := by
    apply ExS.store (hFieldBr 0 (by simp [jbrBlock] <;> omega)) hIdx hro
    rw [jpeg_store_ptr_at s.mem brp 0 bd so (jbrBlock bd0 esize0 bp0 bb0 bc0 saw0 brTail)
        hbr (by simp [jbrBlock] <;> omega) hbd32 hso32]
    rw [jbrPatch_data']
  let s1 : State := { s with mem := s.mem.upd brp (jbrBlock' bd so esize0 bp0 bb0 bc0 saw0 brTail) }
  have hbr1 : s1.mem brp = some (jbrBlock' bd so esize0 bp0 bb0 bc0 saw0 brTail) := by simp [s1, Mem.upd]
  have hinfo1 : s1.mem ip = some infoBlk := by
    change (Mem.upd s.mem brp (jbrBlock' bd so esize0 bp0 bb0 bc0 saw0 brTail)) ip = some infoBlk
    simp [Mem.upd, hbrne, Ne.symm hbrne, hinfo]
  have hl81 : s1.locals 8 = some (.ptr brp 0) := hl8
  have hl01 : s1.locals 0 = some (.ptr bd 0) := hl0
  have hl11 : s1.locals 1 = some (.int ⟨64, false⟩ sz) := hl1
  have hl21 : s1.locals 2 = some (.ptr ip 0) := hl2
  have hro1 : s1.ro = false := hro
  have hFieldInfo1 : EvE Gen.prog s1 (.field (.var 2) 0) (.ptr ip 0) :=
    EvE.field (EvE.var hl21) (ptrAddN_ok hinfo1 (by omega))
  have hLoadSo1 : EvE Gen.prog s1 (.load (.int ⟨64, false⟩) (.field (.var 2) 0))
      (.int ⟨64, false⟩ so) :=
    EvE.load hFieldInfo1 (load_u64_at s1.mem ip 0 so infoBlk hinfo1 (by omega) hscanInfo hso64)
  have hSubSize : EvE Gen.prog s1
      (.bin .sub (some ⟨64, false⟩) (.var 1) (.load (.int ⟨64, false⟩) (.field (.var 2) 0)))
      (.int ⟨64, false⟩ (sz - so)) :=
    EvE.bin (EvE.var hl11) hLoadSo1 (bin_u64_sub sz so hsoLe)
  have hFieldBr1 : EvE Gen.prog s1 (.field (.var 8) 8) (.ptr brp 8) :=
    EvE.field (EvE.var hl81) (ptrAddN_ok hbr1 (by simp [jbrBlock'] <;> omega))
  have hStoreSize : ExS Gen.prog s1
      (.store (.int ⟨64, false⟩) (.field (.var 8) 8)
        (.bin .sub (some ⟨64, false⟩) (.var 1) (.load (.int ⟨64, false⟩) (.field (.var 2) 0))))
      .normal { s1 with mem := s1.mem.upd brp (jbrBlock' bd so (sz - so) bp0 bb0 bc0 saw0 brTail) } := by
    apply ExS.store hFieldBr1 hSubSize hro1
    rw [store_u64_at s1.mem brp 8 (sz - so) (jbrBlock' bd so esize0 bp0 bb0 bc0 saw0 brTail) hbr1 (by simp [jbrBlock'] <;> omega) (Nat.lt_of_le_of_lt (Nat.sub_le sz so) hsz64)]
    rw [jbrPatch_size']
  let s2 : State := { s1 with mem := s1.mem.upd brp (jbrBlock' bd so (sz - so) bp0 bb0 bc0 saw0 brTail) }
  have hbr2 : s2.mem brp = some (jbrBlock' bd so (sz - so) bp0 bb0 bc0 saw0 brTail) := by simp [s2, Mem.upd]
  have hl82 : s2.locals 8 = some (.ptr brp 0) := hl81
  have hro2 : s2.ro = false := hro1
  have hF2 (off : Nat) (hoff : off ≤ 36 + brTail.length) :
      EvE Gen.prog s2 (.field (.var 8) off) (.ptr brp off) := by
    exact EvE.field (EvE.var hl82) (by simpa using (ptrAddN_ok (m := s2.mem) (b := brp) (o := 0) (k := off) hbr2 (by simp [jbrBlock']; omega)))
  have hCast0_64 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 0) = .ok (.int ⟨64, false⟩ 0) := by
    simp [evalCast, IntTy.modulus]
  have hStoreBp : ExS Gen.prog s2
      (.store (.int ⟨64, false⟩) (.field (.var 8) 16)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
      .normal { s2 with mem := s2.mem.upd brp (jbrBlock' bd so (sz - so) 0 bb0 bc0 saw0 brTail) } := by
    apply ExS.store (hF2 16 (by omega)) (EvE.cast (EvE.const _) hCast0_64) hro2
    rw [store_u64_at s2.mem brp 16 0 (jbrBlock' bd so (sz - so) bp0 bb0 bc0 saw0 brTail) hbr2 (by simp [jbrBlock'] <;> omega) (by norm_num)]
    rw [jbrPatch_bp0']
  let s3 : State := { s2 with mem := s2.mem.upd brp (jbrBlock' bd so (sz - so) 0 bb0 bc0 saw0 brTail) }
  have hbr3 : s3.mem brp = some (jbrBlock' bd so (sz - so) 0 bb0 bc0 saw0 brTail) := by simp [s3, Mem.upd]
  have hl83 : s3.locals 8 = some (.ptr brp 0) := hl82
  have hro3 : s3.ro = false := hro2
  have hF3 (off : Nat) (hoff : off ≤ 36 + brTail.length) :
      EvE Gen.prog s3 (.field (.var 8) off) (.ptr brp off) := by
    exact EvE.field (EvE.var hl83) (by simpa using (ptrAddN_ok (m := s3.mem) (b := brp) (o := 0) (k := off) hbr3 (by simp [jbrBlock']; omega)))
  have hStoreBb : ExS Gen.prog s3
      (.store (.int ⟨32, false⟩) (.field (.var 8) 24) (.const (.int ⟨32, false⟩ 0)))
      .normal { s3 with mem := s3.mem.upd brp (jbrBlock' bd so (sz - so) 0 0 bc0 saw0 brTail) } := by
    apply ExS.store (hF3 24 (by omega)) (EvE.const _) hro3
    rw [store_u32_at s3.mem brp 24 0 (jbrBlock' bd so (sz - so) 0 bb0 bc0 saw0 brTail) hbr3 (by simp [jbrBlock'] <;> omega) (by norm_num)]
    rw [jbrPatch_bb0']
  let s4 : State := { s3 with mem := s3.mem.upd brp (jbrBlock' bd so (sz - so) 0 0 bc0 saw0 brTail) }
  have hbr4 : s4.mem brp = some (jbrBlock' bd so (sz - so) 0 0 bc0 saw0 brTail) := by simp [s4, Mem.upd]
  have hl84 : s4.locals 8 = some (.ptr brp 0) := hl83
  have hro4 : s4.ro = false := hro3
  have hF4 (off : Nat) (hoff : off ≤ 36 + brTail.length) :
      EvE Gen.prog s4 (.field (.var 8) off) (.ptr brp off) := by
    exact EvE.field (EvE.var hl84) (by simpa using (ptrAddN_ok (m := s4.mem) (b := brp) (o := 0) (k := off) hbr4 (by simp [jbrBlock']; omega)))
  have hStoreBc : ExS Gen.prog s4
      (.store (.int ⟨32, false⟩) (.field (.var 8) 28) (.const (.int ⟨32, false⟩ 0)))
      .normal { s4 with mem := s4.mem.upd brp (jbrBlock' bd so (sz - so) 0 0 0 saw0 brTail) } := by
    apply ExS.store (hF4 28 (by omega)) (EvE.const _) hro4
    rw [store_u32_at s4.mem brp 28 0 (jbrBlock' bd so (sz - so) 0 0 bc0 saw0 brTail) hbr4 (by simp [jbrBlock'] <;> omega) (by norm_num)]
    rw [jbrPatch_bc0']
  let s5 : State := { s4 with mem := s4.mem.upd brp (jbrBlock' bd so (sz - so) 0 0 0 saw0 brTail) }
  have hbr5 : s5.mem brp = some (jbrBlock' bd so (sz - so) 0 0 0 saw0 brTail) := by simp [s5, Mem.upd]
  have hl85 : s5.locals 8 = some (.ptr brp 0) := hl84
  have hro5 : s5.ro = false := hro4
  have hF5 (off : Nat) (hoff : off ≤ 36 + brTail.length) :
      EvE Gen.prog s5 (.field (.var 8) off) (.ptr brp off) := by
    exact EvE.field (EvE.var hl85) (by simpa using (ptrAddN_ok (m := s5.mem) (b := brp) (o := 0) (k := off) hbr5 (by simp [jbrBlock']; omega)))
  have hStoreSaw : ExS Gen.prog s5
      (.store (.int ⟨32, true⟩) (.field (.var 8) 32) (.const (.int ⟨32, true⟩ 0)))
      .normal { s5 with mem := s5.mem.upd brp (jbrBlock' bd so (sz - so) 0 0 0 0 brTail) } := by
    apply ExS.store (hF5 32 (by omega)) (EvE.const _) hro5
    rw [store_i32_at s5.mem brp 32 0 (jbrBlock' bd so (sz - so) 0 0 0 saw0 brTail) hbr5 (by simp [jbrBlock'] <;> omega) (by norm_num)]
    rw [jbrPatch_saw0']
  have hs5 : { s5 with mem := s5.mem.upd brp (jbrBlock' bd so (sz - so) 0 0 0 0 brTail) } =
      { s with mem := s.mem.upd brp (jbrBlock' bd so (sz - so) 0 0 0 0 brTail) } := by
    simp [s5, s4, s3, s2, s1]
  rw [← hs5]
  simpa [brInitSeq, brInitStmts, niJpegDecodePrologueAux] using
    (ExS.seq hStoreData (ExS.seq hStoreSize (ExS.seq hStoreBp
      (ExS.seq hStoreBb (ExS.seq hStoreBc hStoreSaw)))))

/-! ## The prologue statement -/

def niJpegDecodePrologue : Stmt :=
  niJpegDecodePrologueAux
  [
  (.set 22 (.const (.int ⟨32, true⟩ 0))),
  (.set 23 (.const (.int ⟨32, true⟩ 0))),
  (.set 24 (.const (.int ⟨32, true⟩ 0))),
  (.ite
    (.lor (.lor (.lor (.lor (.lor (.lor
      (.bin .eq none (.var 0) (.const .null))
      (.bin .eq none (.var 2) (.const .null)))
      (.bin .eq none (.var 3) (.const .null)))
      (.bin .eq none (.var 5) (.const .null)))
      (.bin .eq none (.var 6) (.const .null)))
      (.bin .eq none (.var 7) (.const .null)))
      (.bin .eq none (.var 8) (.const .null)))
    (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip),
  (.set 9 (.load (.int ⟨32, false⟩) (.field (.var 2) 8))),
  (.set 10 (.load (.int ⟨32, false⟩) (.field (.var 2) 12))),
  (.set 11 (.load (.int ⟨8, false⟩) (.field (.var 2) 18))),
  (.set 12 (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.cast ⟨64, false⟩ (.var 11)))),
  (.ite (.bin .eq (some ⟨64, false⟩) (.var 12) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
    (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip),
  (.ite (.bin .gt (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10))
      (.bin .div (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 18446744073709551615)) (.var 12)))
    (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip),
  (.ite (.bin .lt (some ⟨64, false⟩) (.var 4)
      (.bin .mul (some ⟨64, false⟩) (.var 12) (.cast ⟨64, false⟩ (.var 10))))
    (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip),
  (.ite (.land
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3322))) (.const (.int ⟨32, false⟩ 0)))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨16, false⟩) (.field (.var 2) 16))) (.const (.int ⟨32, false⟩ 0))))
    (.ret (some (.const (.int ⟨32, true⟩ 10)))) .skip),
  (.set 13 (.cast ⟨64, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 20)))),
  (.set 14 (.cast ⟨64, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 21)))),
  (.set 15 (.bin .mul (some ⟨64, false⟩) (.var 13) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))),
  (.set 16 (.bin .mul (some ⟨64, false⟩) (.var 14) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))),
  (.set 17 (.bin .div (some ⟨64, false⟩)
      (.bin .sub (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.var 15))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.var 15))),
  (.set 18 (.bin .div (some ⟨64, false⟩)
      (.bin .sub (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10)) (.var 16))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.var 16))),
  brInitSeq,
  (.set 20 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
  ]

def prologueStmtsNoBx : List Stmt :=
  [
  (.set 22 (.const (.int ⟨32, true⟩ 0))),
  (.set 23 (.const (.int ⟨32, true⟩ 0))),
  (.set 24 (.const (.int ⟨32, true⟩ 0))),
  (.ite
    (.lor (.lor (.lor (.lor (.lor (.lor
      (.bin .eq none (.var 0) (.const .null))
      (.bin .eq none (.var 2) (.const .null)))
      (.bin .eq none (.var 3) (.const .null)))
      (.bin .eq none (.var 5) (.const .null)))
      (.bin .eq none (.var 6) (.const .null)))
      (.bin .eq none (.var 7) (.const .null)))
      (.bin .eq none (.var 8) (.const .null)))
    (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip),
  (.set 9 (.load (.int ⟨32, false⟩) (.field (.var 2) 8))),
  (.set 10 (.load (.int ⟨32, false⟩) (.field (.var 2) 12))),
  (.set 11 (.load (.int ⟨8, false⟩) (.field (.var 2) 18))),
  (.set 12 (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.cast ⟨64, false⟩ (.var 11)))),
  (.ite (.bin .eq (some ⟨64, false⟩) (.var 12) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
    (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip),
  (.ite (.bin .gt (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10))
      (.bin .div (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 18446744073709551615)) (.var 12)))
    (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip),
  (.ite (.bin .lt (some ⟨64, false⟩) (.var 4)
      (.bin .mul (some ⟨64, false⟩) (.var 12) (.cast ⟨64, false⟩ (.var 10))))
    (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip),
  (.ite (.land
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3322))) (.const (.int ⟨32, false⟩ 0)))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨16, false⟩) (.field (.var 2) 16))) (.const (.int ⟨32, false⟩ 0))))
    (.ret (some (.const (.int ⟨32, true⟩ 10)))) .skip),
  (.set 13 (.cast ⟨64, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 20)))),
  (.set 14 (.cast ⟨64, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 21)))),
  (.set 15 (.bin .mul (some ⟨64, false⟩) (.var 13) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))),
  (.set 16 (.bin .mul (some ⟨64, false⟩) (.var 14) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))),
  (.set 17 (.bin .div (some ⟨64, false⟩)
      (.bin .sub (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.var 15))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.var 15))),
  (.set 18 (.bin .div (some ⟨64, false⟩)
      (.bin .sub (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10)) (.var 16))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.var 16))),
  brInitSeq
  ]


def niJpegDecodePrologueNoBx : Stmt := niJpegDecodePrologueAux prologueStmtsNoBx

def foldLeftStmts : List Stmt → Stmt
  | [] => .skip
  | s :: t => t.foldl (fun acc st => .seq acc st) s

def niJpegDecodePrologueNoBxLeft : Stmt := foldLeftStmts prologueStmtsNoBx

/-! ## Initial / final states -/

def jpegEntryState (bd sz ip op bp dp tp brp outCap : Nat) (m : Mem) (ro : Bool) : State :=
  ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8]
    ([.ptr bd 0, .int ⟨64, false⟩ sz, .ptr ip 0, .ptr op 0, .int ⟨64, false⟩ outCap,
      .ptr bp 0, .ptr dp 0, .ptr tp 0, .ptr brp 0] : List Val), m, ro⟩

def jpegEntryFinalLocals (s : State) (st : JpegSt) (stride mcuW mcuH mcuX mcuY : Nat) : Locals :=
  let l0 := s.locals.upd 22 (.int ⟨32, true⟩ 0)
  let l1 := l0.upd 23 (.int ⟨32, true⟩ 0)
  let l2 := l1.upd 24 (.int ⟨32, true⟩ 0)
  let l3 := l2.upd 9 (.int ⟨32, false⟩ st.width)
  let l4 := l3.upd 10 (.int ⟨32, false⟩ st.height)
  let l5 := l4.upd 11 (.int ⟨8, false⟩ st.channels)
  let l6 := l5.upd 12 (.int ⟨64, false⟩ stride)
  let l7 := l6.upd 13 (.int ⟨64, false⟩ st.maxH)
  let l8 := l7.upd 14 (.int ⟨64, false⟩ st.maxV)
  let l9 := l8.upd 15 (.int ⟨64, false⟩ mcuW)
  let l10 := l9.upd 16 (.int ⟨64, false⟩ mcuH)
  let l11 := l10.upd 17 (.int ⟨64, false⟩ mcuX)
  let l12 := l11.upd 18 (.int ⟨64, false⟩ mcuY)
  l12.upd 20 (.int ⟨64, false⟩ 0)

def jpegEntryFinalLocalsNoBx (s : State) (st : JpegSt) (stride mcuW mcuH mcuX mcuY : Nat) : Locals :=
  let l0 := s.locals.upd 22 (.int ⟨32, true⟩ 0)
  let l1 := l0.upd 23 (.int ⟨32, true⟩ 0)
  let l2 := l1.upd 24 (.int ⟨32, true⟩ 0)
  let l3 := l2.upd 9 (.int ⟨32, false⟩ st.width)
  let l4 := l3.upd 10 (.int ⟨32, false⟩ st.height)
  let l5 := l4.upd 11 (.int ⟨8, false⟩ st.channels)
  let l6 := l5.upd 12 (.int ⟨64, false⟩ stride)
  let l7 := l6.upd 13 (.int ⟨64, false⟩ st.maxH)
  let l8 := l7.upd 14 (.int ⟨64, false⟩ st.maxV)
  let l9 := l8.upd 15 (.int ⟨64, false⟩ mcuW)
  let l10 := l9.upd 16 (.int ⟨64, false⟩ mcuH)
  let l11 := l10.upd 17 (.int ⟨64, false⟩ mcuX)
  l11.upd 18 (.int ⟨64, false⟩ mcuY)

/-- The straight-line prefix of `ni_jpeg_decode_into` succeeds whenever the
    info block is well formed and the caller passes sufficient capacity. -/
theorem ni_jpeg_decode_into_prologue_exs (m : Mem) (ro : Bool) (hro : ro = false)
    (bd sz ip op bp dp tp brp outCap : Nat) (st : JpegSt)
    (infoBlk tail : List UInt8) (bd0 esize0 bp0 bb0 bc0 saw0 : Nat)
    (hbd : bd ≠ 0) (hip : ip ≠ 0) (hop : op ≠ 0) (hbp : bp ≠ 0)
    (hdp : dp ≠ 0) (htp : tp ≠ 0) (hbrp : brp ≠ 0)
    (hinfo : m ip = some infoBlk) (hlenInfo : 3323 ≤ infoBlk.length)
    (hso : (infoBlk.drop 0).take 8 = encodeLE 8 st.scanOffset)
    (hw : (infoBlk.drop 8).take 4 = encodeLE 4 st.width)
    (hh : (infoBlk.drop 12).take 4 = encodeLE 4 st.height)
    (hch : (infoBlk.drop 18).take 1 = encodeLE 1 st.channels)
    (hres : (infoBlk.drop 16).take 2 = encodeLE 2 st.restart)
    (hhr : (infoBlk.drop 3322).take 1 = encodeLE 1 (if st.haveRestart then 1 else 0))
    (hmh : (infoBlk.drop 20).take 1 = encodeLE 1 st.maxH)
    (hmv : (infoBlk.drop 21).take 1 = encodeLE 1 st.maxV)
    (hso64 : st.scanOffset < 18446744073709551616)
    (hso32 : st.scanOffset < 4294967295)
    (hsoLe : st.scanOffset ≤ sz)
    (hw32 : st.width < 4294967296) (hh32 : st.height < 4294967296)
    (hch8 : st.channels < 256) (hres16 : st.restart < 65536)
    (hmh8 : st.maxH < 256) (hmv8 : st.maxV < 256)
    (hmhPos : 0 < st.maxH) (hmvPos : 0 < st.maxV)
    (hstride0 : st.width * st.channels ≠ 0)
    (hheight64 : st.height ≤ 18446744073709551615 / (st.width * st.channels))
    (hcap : st.width * st.channels * st.height ≤ outCap)
    (hrestart : ¬ (st.haveRestart = true ∧ st.restart ≠ 0))
    (hbytes : m bd = some tail) (hsoBytes : st.scanOffset ≤ tail.length)
    (hbr : m brp = some (jbrBlock bd0 esize0 bp0 bb0 bc0 saw0 tail))
    (hbrneIp : brp ≠ ip) (hbrneB : brp ≠ bd) (hbd32 : bd < 4294967296)
    (hsz64 : sz < 18446744073709551616) (hcap64 : outCap < 18446744073709551616) :
    ExS Gen.prog (jpegEntryState bd sz ip op bp dp tp brp outCap m ro)
      niJpegDecodePrologue .normal
      { locals := jpegEntryFinalLocals
          (jpegEntryState bd sz ip op bp dp tp brp outCap m ro) st
          (st.width * st.channels) (st.maxH * 8) (st.maxV * 8)
          ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))
          ((st.height + st.maxV * 8 - 1) / (st.maxV * 8)),
        mem := m.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 tail),
        ro := ro } := by
  let s := jpegEntryState bd sz ip op bp dp tp brp outCap m ro
  have hl0 : s.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s.locals 1 = some (.int ⟨64, false⟩ sz) := rfl
  have hl2 : s.locals 2 = some (.ptr ip 0) := rfl
  have hl3 : s.locals 3 = some (.ptr op 0) := rfl
  have hl4 : s.locals 4 = some (.int ⟨64, false⟩ outCap) := rfl
  have hl5 : s.locals 5 = some (.ptr bp 0) := rfl
  have hl6 : s.locals 6 = some (.ptr dp 0) := rfl
  have hl7 : s.locals 7 = some (.ptr tp 0) := rfl
  have hl8 : s.locals 8 = some (.ptr brp 0) := rfl
  have hnull (s' : State) (i : Nat) (v : Val) (hi : s'.locals i = some v)
      (hvI : isPtr v = true) (hvN : v ≠ .null) :
      ExS Gen.prog s' (.ite (.bin .eq none (.var i) (.const .null))
        (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) .normal s' := by
    have heq : EvE Gen.prog s' (.bin .eq none (.var i) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hi) (EvE.const .null) ?_
      cases v <;> simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq] at hvI hvN ⊢
    exact ExS.ite heq (truthy_boolVal false) ExS.skip
  have nullsAt (s' : State)
      (hl0' : s'.locals 0 = some (.ptr bd 0)) (hl2' : s'.locals 2 = some (.ptr ip 0))
      (hl3' : s'.locals 3 = some (.ptr op 0)) (hl5' : s'.locals 5 = some (.ptr bp 0))
      (hl6' : s'.locals 6 = some (.ptr dp 0)) (hl7' : s'.locals 7 = some (.ptr tp 0))
      (hl8' : s'.locals 8 = some (.ptr brp 0)) : EvE Gen.prog s'
      (.lor (.lor (.lor (.lor (.lor (.lor
        (.bin .eq none (.var 0) (.const .null))
        (.bin .eq none (.var 2) (.const .null)))
        (.bin .eq none (.var 3) (.const .null)))
        (.bin .eq none (.var 5) (.const .null)))
        (.bin .eq none (.var 6) (.const .null)))
        (.bin .eq none (.var 7) (.const .null)))
        (.bin .eq none (.var 8) (.const .null)))
      (boolVal false) := by
    have h0 : EvE Gen.prog s' (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hl0') (EvE.const .null) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, hbd]
    have h2 : EvE Gen.prog s' (.bin .eq none (.var 2) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hl2') (EvE.const .null) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, hip]
    have h3 : EvE Gen.prog s' (.bin .eq none (.var 3) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hl3') (EvE.const .null) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, hop]
    have h5 : EvE Gen.prog s' (.bin .eq none (.var 5) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hl5') (EvE.const .null) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, hbp]
    have h6 : EvE Gen.prog s' (.bin .eq none (.var 6) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hl6') (EvE.const .null) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, hdp]
    have h7 : EvE Gen.prog s' (.bin .eq none (.var 7) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hl7') (EvE.const .null) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, htp]
    have h8 : EvE Gen.prog s' (.bin .eq none (.var 8) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hl8') (EvE.const .null) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, hbrp]
    have e01 := EvE.lor_false h0 (truthy_boolVal false) h2 (truthy_boolVal false)
    have e02 := EvE.lor_false e01 (truthy_boolVal false) h3 (truthy_boolVal false)
    have e03 := EvE.lor_false e02 (truthy_boolVal false) h5 (truthy_boolVal false)
    have e04 := EvE.lor_false e03 (truthy_boolVal false) h6 (truthy_boolVal false)
    have e05 := EvE.lor_false e04 (truthy_boolVal false) h7 (truthy_boolVal false)
    exact EvE.lor_false e05 (truthy_boolVal false) h8 (truthy_boolVal false)
  let s1 := { s with locals := s.locals.upd 22 (.int ⟨32, true⟩ 0) }
  have hSet22 : ExS Gen.prog s (.set 22 (.const (.int ⟨32, true⟩ 0))) .normal s1 :=
    ExS.set (EvE.const _)
  let s2 := { s1 with locals := s1.locals.upd 23 (.int ⟨32, true⟩ 0) }
  have hSet23 : ExS Gen.prog s1 (.set 23 (.const (.int ⟨32, true⟩ 0))) .normal s2 :=
    ExS.set (EvE.const _)
  let s3 := { s2 with locals := s2.locals.upd 24 (.int ⟨32, true⟩ 0) }
  have hNullGate : ExS Gen.prog s3
      (.ite (.lor (.lor (.lor (.lor (.lor (.lor
        (.bin .eq none (.var 0) (.const .null))
        (.bin .eq none (.var 2) (.const .null)))
        (.bin .eq none (.var 3) (.const .null)))
        (.bin .eq none (.var 5) (.const .null)))
        (.bin .eq none (.var 6) (.const .null)))
        (.bin .eq none (.var 7) (.const .null)))
        (.bin .eq none (.var 8) (.const .null)))
      (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) .normal s3 :=
    ExS.ite (nullsAt s3 rfl rfl rfl rfl rfl rfl rfl) (truthy_boolVal false) ExS.skip
  have hSet24 : ExS Gen.prog s2 (.set 24 (.const (.int ⟨32, true⟩ 0))) .normal s3 :=
    ExS.set (EvE.const _)
  have hl2_3 : s3.locals 2 = some (.ptr ip 0) := rfl
  have hField8 : EvE Gen.prog s3 (.field (.var 2) 8) (.ptr ip 8) :=
    EvE.field (EvE.var hl2_3) (ptrAddN_ok hinfo (by omega))
  have hLoadW : EvE Gen.prog s3 (.load (.int ⟨32, false⟩) (.field (.var 2) 8))
      (.int ⟨32, false⟩ st.width) :=
    EvE.load hField8 (load_u32_at s3.mem ip 8 st.width infoBlk hinfo (by omega) hw hw32)
  let s4 := { s3 with locals := s3.locals.upd 9 (.int ⟨32, false⟩ st.width) }
  have hSet9 : ExS Gen.prog s3 (.set 9 (.load (.int ⟨32, false⟩) (.field (.var 2) 8))) .normal s4 :=
    ExS.set hLoadW
  have hl2_4 : s4.locals 2 = some (.ptr ip 0) := rfl
  have hField12 : EvE Gen.prog s4 (.field (.var 2) 12) (.ptr ip 12) :=
    EvE.field (EvE.var hl2_4) (ptrAddN_ok hinfo (by omega))
  have hLoadH : EvE Gen.prog s4 (.load (.int ⟨32, false⟩) (.field (.var 2) 12))
      (.int ⟨32, false⟩ st.height) :=
    EvE.load hField12 (load_u32_at s4.mem ip 12 st.height infoBlk hinfo (by omega) hh hh32)
  let s5 := { s4 with locals := s4.locals.upd 10 (.int ⟨32, false⟩ st.height) }
  have hSet10 : ExS Gen.prog s4 (.set 10 (.load (.int ⟨32, false⟩) (.field (.var 2) 12))) .normal s5 :=
    ExS.set hLoadH
  have hl2_5 : s5.locals 2 = some (.ptr ip 0) := rfl
  have hField18 : EvE Gen.prog s5 (.field (.var 2) 18) (.ptr ip 18) :=
    EvE.field (EvE.var hl2_5) (ptrAddN_ok hinfo (by omega))
  have hLoadC : EvE Gen.prog s5 (.load (.int ⟨8, false⟩) (.field (.var 2) 18))
      (.int ⟨8, false⟩ st.channels) :=
    EvE.load hField18 (jpeg_load_u8_at s5.mem ip 18 st.channels infoBlk hinfo (by omega) hch hch8)
  let s6 := { s5 with locals := s5.locals.upd 11 (.int ⟨8, false⟩ st.channels) }
  have hSet11 : ExS Gen.prog s5 (.set 11 (.load (.int ⟨8, false⟩) (.field (.var 2) 18))) .normal s6 :=
    ExS.set hLoadC
  have hl9 : s6.locals 9 = some (.int ⟨32, false⟩ st.width) := rfl
  have hl11 : s6.locals 11 = some (.int ⟨8, false⟩ st.channels) := rfl
  have hCastW : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ st.width) = .ok (.int ⟨64, false⟩ st.width) :=
    u32_u64_cast st.width hw32
  have hCastC : evalCast ⟨64, false⟩ (.int ⟨8, false⟩ st.channels) = .ok (.int ⟨64, false⟩ st.channels) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, hch8, Nat.lt_trans (Nat.lt_trans hch8 (by norm_num : 256 < 4294967296)) (by norm_num : 4294967296 < 18446744073709551616)]
  have hMulStride : EvE Gen.prog s6
      (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.cast ⟨64, false⟩ (.var 11)))
      (.int ⟨64, false⟩ (st.width * st.channels)) := by
    have hcw := EvE.cast (p := Gen.prog) (EvE.var hl9) hCastW
    have hcc := EvE.cast (p := Gen.prog) (EvE.var hl11) hCastC
    refine EvE.bin hcw hcc ?_
    exact bin_u64_mul st.width st.channels (by nlinarith [hw32, hch8])
  let s7 := { s6 with locals := s6.locals.upd 12 (.int ⟨64, false⟩ (st.width * st.channels)) }
  have hSet12 : ExS Gen.prog s6
      (.set 12 (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.cast ⟨64, false⟩ (.var 11))))
      .normal s7 := ExS.set hMulStride
  have hl12 : s7.locals 12 = some (.int ⟨64, false⟩ (st.width * st.channels)) := rfl
  have hStrideEq : EvE Gen.prog s7
      (.bin .eq (some ⟨64, false⟩) (.var 12) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
      (boolVal false) := by
    have hc : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 0) = .ok (.int ⟨64, false⟩ 0) := by
      simp [evalCast, IntTy.modulus]
    refine EvE.bin (EvE.var hl12) (EvE.cast (EvE.const _) hc) ?_
    rw [bin_u64_eq]
    simp [hstride0]
  have hStrideGate : ExS Gen.prog s7
      (.ite (.bin .eq (some ⟨64, false⟩) (.var 12) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) .normal s7 :=
    ExS.ite hStrideEq (truthy_boolVal false) ExS.skip
  have hl10 : s7.locals 10 = some (.int ⟨32, false⟩ st.height) := rfl
  have hCastH : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ st.height) = .ok (.int ⟨64, false⟩ st.height) :=
    u32_u64_cast st.height hh32
  have hDivMax : EvE Gen.prog s7
      (.bin .div (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 18446744073709551615)) (.var 12))
      (.int ⟨64, false⟩ (18446744073709551615 / (st.width * st.channels))) := by
    refine EvE.bin (EvE.const _) (EvE.var hl12) ?_
    exact bin_u64_div _ _ (by omega)
  have hHeightGe : EvE Gen.prog s7
      (.bin .gt (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10))
        (.bin .div (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 18446744073709551615)) (.var 12)))
      (boolVal false) := by
    refine EvE.bin (EvE.cast (EvE.var hl10) hCastH) hDivMax ?_
    rw [bin_u64_gt]
    simp [show ¬ (st.height > 18446744073709551615 / (st.width * st.channels)) from by omega]
  have hHeightGate : ExS Gen.prog s7
      (.ite (.bin .gt (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10))
        (.bin .div (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 18446744073709551615)) (.var 12)))
        (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) .normal s7 :=
    ExS.ite hHeightGe (truthy_boolVal false) ExS.skip
  have hl4 : s7.locals 4 = some (.int ⟨64, false⟩ outCap) := rfl
  have hNeed : EvE Gen.prog s7
      (.bin .mul (some ⟨64, false⟩) (.var 12) (.cast ⟨64, false⟩ (.var 10)))
      (.int ⟨64, false⟩ (st.width * st.channels * st.height)) := by
    refine EvE.bin (EvE.var hl12) (EvE.cast (EvE.var hl10) hCastH) ?_
    exact bin_u64_mul (st.width * st.channels) st.height (by omega)
  have hCapCmp : EvE Gen.prog s7
      (.bin .lt (some ⟨64, false⟩) (.var 4)
        (.bin .mul (some ⟨64, false⟩) (.var 12) (.cast ⟨64, false⟩ (.var 10))))
      (boolVal false) := by
    refine EvE.bin (EvE.var hl4) hNeed ?_
    rw [bin_u64_lt]
    simp [show ¬ (outCap < st.width * st.channels * st.height) from by omega]
  have hCapGate : ExS Gen.prog s7
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 4)
        (.bin .mul (some ⟨64, false⟩) (.var 12) (.cast ⟨64, false⟩ (.var 10))))
        (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) .normal s7 :=
    ExS.ite hCapCmp (truthy_boolVal false) ExS.skip
  have hl2_7 : s7.locals 2 = some (.ptr ip 0) := rfl
  have hField3322 : EvE Gen.prog s7 (.field (.var 2) 3322) (.ptr ip 3322) :=
    EvE.field (EvE.var hl2_7) (ptrAddN_ok hinfo (by omega))
  have hLoadHR : EvE Gen.prog s7 (.load (.int ⟨8, false⟩) (.field (.var 2) 3322))
      (.int ⟨8, false⟩ (if st.haveRestart then 1 else 0)) :=
    EvE.load hField3322 (jpeg_load_u8_at s7.mem ip 3322 (if st.haveRestart then 1 else 0) infoBlk
      (by change m ip = some infoBlk; exact hinfo) (by omega) hhr (by by_cases h : st.haveRestart <;> simp [h]))
  have hField16 : EvE Gen.prog s7 (.field (.var 2) 16) (.ptr ip 16) :=
    EvE.field (EvE.var hl2_7) (ptrAddN_ok hinfo (by omega))
  have hLoadRes : EvE Gen.prog s7 (.load (.int ⟨16, false⟩) (.field (.var 2) 16))
      (.int ⟨16, false⟩ st.restart) := by
    have hmip : s7.mem ip = some infoBlk := by change m ip = some infoBlk; exact hinfo
    have hoff : 16 + 2 ≤ infoBlk.length := by omega
    have hrv : st.restart < 65536 := hres16
    exact EvE.load hField16 (jpeg_load_u16_at s7.mem ip 16 st.restart infoBlk hmip hoff hres hrv)
  have hCastHR : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ (if st.haveRestart then 1 else 0)) =
      .ok (.int ⟨32, false⟩ (if st.haveRestart then 1 else 0)) := by
    by_cases h : st.haveRestart <;> simp [evalCast, IntTy.modulus, IntTy.wrap, h]
  have hCastRes : evalCast ⟨32, false⟩ (.int ⟨16, false⟩ st.restart) =
      .ok (.int ⟨32, false⟩ st.restart) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, hres16, Nat.lt_trans hres16 (by norm_num : 65536 < 4294967296)]
  have hHRne : EvE Gen.prog s7
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3322))) (.const (.int ⟨32, false⟩ 0)))
      (boolVal (decide ((if st.haveRestart then 1 else 0 : Nat) ≠ 0))) := by
    refine EvE.bin (EvE.cast hLoadHR hCastHR) (EvE.const _) ?_
    rw [bin_u32_ne]
  have hResne : EvE Gen.prog s7
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨16, false⟩) (.field (.var 2) 16))) (.const (.int ⟨32, false⟩ 0)))
      (boolVal (decide (st.restart ≠ 0))) := by
    refine EvE.bin (EvE.cast hLoadRes hCastRes) (EvE.const _) ?_
    rw [bin_u32_ne]
  have hRestartAnd : EvE Gen.prog s7 (.land
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3322))) (.const (.int ⟨32, false⟩ 0)))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨16, false⟩) (.field (.var 2) 16))) (.const (.int ⟨32, false⟩ 0))))
      (boolVal false) := by
    by_cases hHR : st.haveRestart = false
    · have ht : truthy (boolVal (decide ((if st.haveRestart then 1 else 0 : Nat) ≠ 0))) = .ok false := by
        rw [truthy_boolVal]
        simp [hHR]
      exact EvE.land_false hHRne ht
    · have hHRt : st.haveRestart = true := by cases h : st.haveRestart <;> simp [h] at hHR ⊢
      have hrest0 : st.restart = 0 := by
        by_contra hn
        exact hrestart ⟨hHRt, hn⟩
      have ht : truthy (boolVal (decide (st.restart ≠ 0))) = .ok false := by
        rw [truthy_boolVal]
        simp [hrest0]
      have htHR : truthy (boolVal (decide ((if st.haveRestart then 1 else 0 : Nat) ≠ 0))) = .ok true := by
        rw [truthy_boolVal]
        simp [hHRt]
      exact EvE.land_true hHRne htHR hResne ht
  have hRestartGate : ExS Gen.prog s7 (.ite (.land
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3322))) (.const (.int ⟨32, false⟩ 0)))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨16, false⟩) (.field (.var 2) 16))) (.const (.int ⟨32, false⟩ 0))))
    (.ret (some (.const (.int ⟨32, true⟩ 10)))) .skip) .normal s7 :=
    ExS.ite hRestartAnd (truthy_boolVal false) ExS.skip
  have hl2_8 : s7.locals 2 = some (.ptr ip 0) := rfl
  have hField20 : EvE Gen.prog s7 (.field (.var 2) 20) (.ptr ip 20) :=
    EvE.field (EvE.var hl2_8) (ptrAddN_ok hinfo (by omega))
  have hLoadMH : EvE Gen.prog s7 (.load (.int ⟨8, false⟩) (.field (.var 2) 20))
      (.int ⟨8, false⟩ st.maxH) :=
    EvE.load hField20 (jpeg_load_u8_at s7.mem ip 20 st.maxH infoBlk hinfo (by omega) hmh hmh8)
  have hField21 : EvE Gen.prog s7 (.field (.var 2) 21) (.ptr ip 21) :=
    EvE.field (EvE.var hl2_8) (ptrAddN_ok hinfo (by omega))
  have hLoadMV : EvE Gen.prog s7 (.load (.int ⟨8, false⟩) (.field (.var 2) 21))
      (.int ⟨8, false⟩ st.maxV) :=
    EvE.load hField21 (jpeg_load_u8_at s7.mem ip 21 st.maxV infoBlk hinfo (by omega) hmv hmv8)
  have hCastMH : evalCast ⟨64, false⟩ (.int ⟨8, false⟩ st.maxH) = .ok (.int ⟨64, false⟩ st.maxH) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, hmh8, Nat.lt_trans hmh8 (by norm_num : 256 < 18446744073709551616)]
  have hCastMV : evalCast ⟨64, false⟩ (.int ⟨8, false⟩ st.maxV) = .ok (.int ⟨64, false⟩ st.maxV) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, hmv8, Nat.lt_trans hmv8 (by norm_num : 256 < 18446744073709551616)]
  have hLoadMV7 : EvE Gen.prog s7 (.load (.int ⟨8, false⟩) (.field (.var 2) 21))
      (.int ⟨8, false⟩ st.maxV) := hLoadMV
  let s8 := { s7 with locals := s7.locals.upd 13 (.int ⟨64, false⟩ st.maxH) }
  have hLoadMV8 : EvE Gen.prog s8 (.load (.int ⟨8, false⟩) (.field (.var 2) 21))
      (.int ⟨8, false⟩ st.maxV) := by
    have hl2_8 : s8.locals 2 = some (.ptr ip 0) := rfl
    have hf : EvE Gen.prog s8 (.field (.var 2) 21) (.ptr ip 21) :=
      EvE.field (EvE.var hl2_8) (ptrAddN_ok (by change m ip = some infoBlk; exact hinfo) (by omega))
    exact EvE.load hf (jpeg_load_u8_at s8.mem ip 21 st.maxV infoBlk
      (by change m ip = some infoBlk; exact hinfo) (by omega) hmv hmv8)
  have hSet13 : ExS Gen.prog s7 (.set 13 (.cast ⟨64, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 20)))) .normal s8 :=
    ExS.set (EvE.cast hLoadMH hCastMH)
  let s9 := { s8 with locals := s8.locals.upd 14 (.int ⟨64, false⟩ st.maxV) }
  have hSet14 : ExS Gen.prog s8 (.set 14 (.cast ⟨64, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 21)))) .normal s9 :=
    ExS.set (EvE.cast hLoadMV8 hCastMV)
  have hl13 : s9.locals 13 = some (.int ⟨64, false⟩ st.maxH) := rfl
  have hl14 : s9.locals 14 = some (.int ⟨64, false⟩ st.maxV) := rfl
  have hCast8_64 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 8) = .ok (.int ⟨64, false⟩ 8) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap]
  have hMulMW : EvE Gen.prog s9 (.bin .mul (some ⟨64, false⟩) (.var 13) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
      (.int ⟨64, false⟩ (st.maxH * 8)) := by
    refine EvE.bin (EvE.var hl13) (EvE.cast (EvE.const _) hCast8_64) ?_
    exact bin_u64_mul st.maxH 8 (by omega)
  let s10 := { s9 with locals := s9.locals.upd 15 (.int ⟨64, false⟩ (st.maxH * 8)) }
  have hSet15 : ExS Gen.prog s9 (.set 15 (.bin .mul (some ⟨64, false⟩) (.var 13) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) .normal s10 :=
    ExS.set hMulMW
  have hMulMH : EvE Gen.prog s10 (.bin .mul (some ⟨64, false⟩) (.var 14) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
      (.int ⟨64, false⟩ (st.maxV * 8)) := by
    have hl14b : s10.locals 14 = some (.int ⟨64, false⟩ st.maxV) := rfl
    refine EvE.bin (EvE.var hl14b) (EvE.cast (EvE.const _) hCast8_64) ?_
    exact bin_u64_mul st.maxV 8 (by omega)
  let s11 := { s10 with locals := s10.locals.upd 16 (.int ⟨64, false⟩ (st.maxV * 8)) }
  have hSet16 : ExS Gen.prog s10 (.set 16 (.bin .mul (some ⟨64, false⟩) (.var 14) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) .normal s11 :=
    ExS.set hMulMH
  have hl9b : s11.locals 9 = some (.int ⟨32, false⟩ st.width) := rfl
  have hl15 : s11.locals 15 = some (.int ⟨64, false⟩ (st.maxH * 8)) := rfl
  have hl16 : s11.locals 16 = some (.int ⟨64, false⟩ (st.maxV * 8)) := rfl
  have hCast1_64 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 1) = .ok (.int ⟨64, false⟩ 1) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap]
  have hSumX : EvE Gen.prog s11
      (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.var 15))
      (.int ⟨64, false⟩ (st.width + st.maxH * 8)) := by
    refine EvE.bin (EvE.cast (EvE.var hl9b) hCastW) (EvE.var hl15) ?_
    rw [bin_u64_add_wrap, Nat.mod_eq_of_lt (by omega : st.width + st.maxH * 8 < 18446744073709551616)]
  have hSubX : EvE Gen.prog s11
      (.bin .sub (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.var 15))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨64, false⟩ (st.width + st.maxH * 8 - 1)) := by
    refine EvE.bin hSumX (EvE.cast (EvE.const _) hCast1_64) ?_
    rw [bin_u64_sub]
    omega
  have hDivX : EvE Gen.prog s11
      (.bin .div (some ⟨64, false⟩)
        (.bin .sub (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.var 15))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.var 15))
      (.int ⟨64, false⟩ ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))) := by
    refine EvE.bin hSubX (EvE.var hl15) ?_
    exact bin_u64_div _ _ (by omega)
  let s12 := { s11 with locals := s11.locals.upd 17 (.int ⟨64, false⟩ ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))) }
  have hSet17 : ExS Gen.prog s11
      (.set 17 (.bin .div (some ⟨64, false⟩)
        (.bin .sub (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.var 15))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.var 15))) .normal s12 :=
    ExS.set hDivX
  have hl10b : s12.locals 10 = some (.int ⟨32, false⟩ st.height) := rfl
  have hl16b : s12.locals 16 = some (.int ⟨64, false⟩ (st.maxV * 8)) := rfl
  have hSumY : EvE Gen.prog s12
      (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10)) (.var 16))
      (.int ⟨64, false⟩ (st.height + st.maxV * 8)) := by
    refine EvE.bin (EvE.cast (EvE.var hl10b) hCastH) (EvE.var hl16b) ?_
    rw [bin_u64_add_wrap, Nat.mod_eq_of_lt (by omega : st.height + st.maxV * 8 < 18446744073709551616)]
  have hSubY : EvE Gen.prog s12
      (.bin .sub (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10)) (.var 16))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨64, false⟩ (st.height + st.maxV * 8 - 1)) := by
    refine EvE.bin hSumY (EvE.cast (EvE.const _) hCast1_64) ?_
    rw [bin_u64_sub]
    omega
  have hDivY : EvE Gen.prog s12
      (.bin .div (some ⟨64, false⟩)
        (.bin .sub (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10)) (.var 16))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.var 16))
      (.int ⟨64, false⟩ ((st.height + st.maxV * 8 - 1) / (st.maxV * 8))) := by
    refine EvE.bin hSubY (EvE.var hl16b) ?_
    exact bin_u64_div _ _ (by omega)
  let s13 := { s12 with locals := s12.locals.upd 18 (.int ⟨64, false⟩ ((st.height + st.maxV * 8 - 1) / (st.maxV * 8))) }
  have hSet18 : ExS Gen.prog s12
      (.set 18 (.bin .div (some ⟨64, false⟩)
        (.bin .sub (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10)) (.var 16))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.var 16))) .normal s13 :=
    ExS.set hDivY
  -- bit reader initialization
  have hBrInit : ExS Gen.prog s13
      brInitSeq
      .normal { s13 with mem := s13.mem.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 tail) } := by
    apply jpeg_br_init_stores_exs s13 bd sz st.scanOffset ip brp infoBlk tail tail bd0 esize0 bp0 bb0 bc0 saw0
    all_goals try rfl
    · exact hro
    · exact hinfo
    · omega
    · exact hso
    · exact hso64
    · exact hso32
    · exact hsoLe
    · exact hsz64
    · exact hbytes
    · exact hsoBytes
    · change m brp = some (jbrBlock bd0 esize0 bp0 bb0 bc0 saw0 tail)
      exact hbr
    · exact hbd32
    · exact hbrneIp
    · exact hbrneB
  have hCast0_64b : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 0) = .ok (.int ⟨64, false⟩ 0) := by
    simp [evalCast, IntTy.modulus]
  let s14 : State := { s13 with mem := s13.mem.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 tail) }
  have hSet20 : ExS Gen.prog
      { s13 with mem := s13.mem.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 tail) }
      (.set 20 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s14 with locals := s14.locals.upd 20 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (p := Gen.prog) (EvE.const _) hCast0_64b)
  have hFinal : { s14 with locals := s14.locals.upd 20 (.int ⟨64, false⟩ 0) } =
      { locals := jpegEntryFinalLocals s st (st.width * st.channels) (st.maxH * 8) (st.maxV * 8)
          ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))
          ((st.height + st.maxV * 8 - 1) / (st.maxV * 8)),
        mem := m.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 tail), ro := ro } := by
    simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s, jpegEntryFinalLocals, jpegEntryState]
  rw [← hFinal]
  have k19 := ExS.seq hBrInit hSet20
  have k18 := ExS.seq hSet18 k19
  have k17 := ExS.seq hSet17 k18
  have k16 := ExS.seq hSet16 k17
  have k15 := ExS.seq hSet15 k16
  have k14 := ExS.seq hSet14 k15
  have k13 := ExS.seq hSet13 k14
  have k12 := ExS.seq hRestartGate k13
  have k11 := ExS.seq hCapGate k12
  have k10 := ExS.seq hHeightGate k11
  have k9 := ExS.seq hStrideGate k10
  have k8 := ExS.seq hSet12 k9
  have k7 := ExS.seq hSet11 k8
  have k6 := ExS.seq hSet10 k7
  have k5 := ExS.seq hSet9 k6
  have k4 := ExS.seq hNullGate k5
  have k3 := ExS.seq hSet24 k4
  have k2 := ExS.seq hSet23 k3
  have k1 := ExS.seq hSet22 k2
  simpa [niJpegDecodePrologue, niJpegDecodePrologueAux, brInitStmts, brInitSeq, s, jpegEntryState] using k1

theorem ni_jpeg_decode_into_prologue_nobx_left_exs_gen (m : Mem) (ro : Bool) (hro : ro = false)
    (bd sz ip op bp dp tp brp outCap : Nat) (st : JpegSt)
    (infoBlk tail brTail : List UInt8) (bd0 esize0 bp0 bb0 bc0 saw0 : Nat)
    (hbd : bd ≠ 0) (hip : ip ≠ 0) (hop : op ≠ 0) (hbp : bp ≠ 0)
    (hdp : dp ≠ 0) (htp : tp ≠ 0) (hbrp : brp ≠ 0)
    (hinfo : m ip = some infoBlk) (hlenInfo : 3323 ≤ infoBlk.length)
    (hso : (infoBlk.drop 0).take 8 = encodeLE 8 st.scanOffset)
    (hw : (infoBlk.drop 8).take 4 = encodeLE 4 st.width)
    (hh : (infoBlk.drop 12).take 4 = encodeLE 4 st.height)
    (hch : (infoBlk.drop 18).take 1 = encodeLE 1 st.channels)
    (hres : (infoBlk.drop 16).take 2 = encodeLE 2 st.restart)
    (hhr : (infoBlk.drop 3322).take 1 = encodeLE 1 (if st.haveRestart then 1 else 0))
    (hmh : (infoBlk.drop 20).take 1 = encodeLE 1 st.maxH)
    (hmv : (infoBlk.drop 21).take 1 = encodeLE 1 st.maxV)
    (hso64 : st.scanOffset < 18446744073709551616)
    (hso32 : st.scanOffset < 4294967295)
    (hsoLe : st.scanOffset ≤ sz)
    (hw32 : st.width < 4294967296) (hh32 : st.height < 4294967296)
    (hch8 : st.channels < 256) (hres16 : st.restart < 65536)
    (hmh8 : st.maxH < 256) (hmv8 : st.maxV < 256)
    (hmhPos : 0 < st.maxH) (hmvPos : 0 < st.maxV)
    (hstride0 : st.width * st.channels ≠ 0)
    (hheight64 : st.height ≤ 18446744073709551615 / (st.width * st.channels))
    (hcap : st.width * st.channels * st.height ≤ outCap)
    (hrestart : ¬ (st.haveRestart = true ∧ st.restart ≠ 0))
    (hbytes : m bd = some tail) (hsoBytes : st.scanOffset ≤ tail.length)
    (hbr : m brp = some (jbrBlock bd0 esize0 bp0 bb0 bc0 saw0 brTail))
    (hbrneIp : brp ≠ ip) (hbrneB : brp ≠ bd) (hbd32 : bd < 4294967296)
    (hsz64 : sz < 18446744073709551616) (hcap64 : outCap < 18446744073709551616) :
    ExS Gen.prog (jpegEntryState bd sz ip op bp dp tp brp outCap m ro)
      niJpegDecodePrologueNoBxLeft .normal
      { locals := jpegEntryFinalLocalsNoBx
          (jpegEntryState bd sz ip op bp dp tp brp outCap m ro) st
          (st.width * st.channels) (st.maxH * 8) (st.maxV * 8)
          ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))
          ((st.height + st.maxV * 8 - 1) / (st.maxV * 8)),
        mem := m.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 brTail),
        ro := ro } := by
  let s := jpegEntryState bd sz ip op bp dp tp brp outCap m ro
  have hl0 : s.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s.locals 1 = some (.int ⟨64, false⟩ sz) := rfl
  have hl2 : s.locals 2 = some (.ptr ip 0) := rfl
  have hl3 : s.locals 3 = some (.ptr op 0) := rfl
  have hl4 : s.locals 4 = some (.int ⟨64, false⟩ outCap) := rfl
  have hl5 : s.locals 5 = some (.ptr bp 0) := rfl
  have hl6 : s.locals 6 = some (.ptr dp 0) := rfl
  have hl7 : s.locals 7 = some (.ptr tp 0) := rfl
  have hl8 : s.locals 8 = some (.ptr brp 0) := rfl
  have hnull (s' : State) (i : Nat) (v : Val) (hi : s'.locals i = some v)
      (hvI : isPtr v = true) (hvN : v ≠ .null) :
      ExS Gen.prog s' (.ite (.bin .eq none (.var i) (.const .null))
        (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) .normal s' := by
    have heq : EvE Gen.prog s' (.bin .eq none (.var i) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hi) (EvE.const .null) ?_
      cases v <;> simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq] at hvI hvN ⊢
    exact ExS.ite heq (truthy_boolVal false) ExS.skip
  have nullsAt (s' : State)
      (hl0' : s'.locals 0 = some (.ptr bd 0)) (hl2' : s'.locals 2 = some (.ptr ip 0))
      (hl3' : s'.locals 3 = some (.ptr op 0)) (hl5' : s'.locals 5 = some (.ptr bp 0))
      (hl6' : s'.locals 6 = some (.ptr dp 0)) (hl7' : s'.locals 7 = some (.ptr tp 0))
      (hl8' : s'.locals 8 = some (.ptr brp 0)) : EvE Gen.prog s'
      (.lor (.lor (.lor (.lor (.lor (.lor
        (.bin .eq none (.var 0) (.const .null))
        (.bin .eq none (.var 2) (.const .null)))
        (.bin .eq none (.var 3) (.const .null)))
        (.bin .eq none (.var 5) (.const .null)))
        (.bin .eq none (.var 6) (.const .null)))
        (.bin .eq none (.var 7) (.const .null)))
        (.bin .eq none (.var 8) (.const .null)))
      (boolVal false) := by
    have h0 : EvE Gen.prog s' (.bin .eq none (.var 0) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hl0') (EvE.const .null) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, hbd]
    have h2 : EvE Gen.prog s' (.bin .eq none (.var 2) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hl2') (EvE.const .null) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, hip]
    have h3 : EvE Gen.prog s' (.bin .eq none (.var 3) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hl3') (EvE.const .null) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, hop]
    have h5 : EvE Gen.prog s' (.bin .eq none (.var 5) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hl5') (EvE.const .null) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, hbp]
    have h6 : EvE Gen.prog s' (.bin .eq none (.var 6) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hl6') (EvE.const .null) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, hdp]
    have h7 : EvE Gen.prog s' (.bin .eq none (.var 7) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hl7') (EvE.const .null) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, htp]
    have h8 : EvE Gen.prog s' (.bin .eq none (.var 8) (.const .null)) (boolVal false) := by
      refine EvE.bin (EvE.var hl8') (EvE.const .null) ?_
      simp [evalBin, evalBinInt, binInt, intOf, isPtr, ptrEq, hbrp]
    have e01 := EvE.lor_false h0 (truthy_boolVal false) h2 (truthy_boolVal false)
    have e02 := EvE.lor_false e01 (truthy_boolVal false) h3 (truthy_boolVal false)
    have e03 := EvE.lor_false e02 (truthy_boolVal false) h5 (truthy_boolVal false)
    have e04 := EvE.lor_false e03 (truthy_boolVal false) h6 (truthy_boolVal false)
    have e05 := EvE.lor_false e04 (truthy_boolVal false) h7 (truthy_boolVal false)
    exact EvE.lor_false e05 (truthy_boolVal false) h8 (truthy_boolVal false)
  let s1 := { s with locals := s.locals.upd 22 (.int ⟨32, true⟩ 0) }
  have hSet22 : ExS Gen.prog s (.set 22 (.const (.int ⟨32, true⟩ 0))) .normal s1 :=
    ExS.set (EvE.const _)
  let s2 := { s1 with locals := s1.locals.upd 23 (.int ⟨32, true⟩ 0) }
  have hSet23 : ExS Gen.prog s1 (.set 23 (.const (.int ⟨32, true⟩ 0))) .normal s2 :=
    ExS.set (EvE.const _)
  let s3 := { s2 with locals := s2.locals.upd 24 (.int ⟨32, true⟩ 0) }
  have hNullGate : ExS Gen.prog s3
      (.ite (.lor (.lor (.lor (.lor (.lor (.lor
        (.bin .eq none (.var 0) (.const .null))
        (.bin .eq none (.var 2) (.const .null)))
        (.bin .eq none (.var 3) (.const .null)))
        (.bin .eq none (.var 5) (.const .null)))
        (.bin .eq none (.var 6) (.const .null)))
        (.bin .eq none (.var 7) (.const .null)))
        (.bin .eq none (.var 8) (.const .null)))
      (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) .normal s3 :=
    ExS.ite (nullsAt s3 rfl rfl rfl rfl rfl rfl rfl) (truthy_boolVal false) ExS.skip
  have hSet24 : ExS Gen.prog s2 (.set 24 (.const (.int ⟨32, true⟩ 0))) .normal s3 :=
    ExS.set (EvE.const _)
  have hl2_3 : s3.locals 2 = some (.ptr ip 0) := rfl
  have hField8 : EvE Gen.prog s3 (.field (.var 2) 8) (.ptr ip 8) :=
    EvE.field (EvE.var hl2_3) (ptrAddN_ok hinfo (by omega))
  have hLoadW : EvE Gen.prog s3 (.load (.int ⟨32, false⟩) (.field (.var 2) 8))
      (.int ⟨32, false⟩ st.width) :=
    EvE.load hField8 (load_u32_at s3.mem ip 8 st.width infoBlk hinfo (by omega) hw hw32)
  let s4 := { s3 with locals := s3.locals.upd 9 (.int ⟨32, false⟩ st.width) }
  have hSet9 : ExS Gen.prog s3 (.set 9 (.load (.int ⟨32, false⟩) (.field (.var 2) 8))) .normal s4 :=
    ExS.set hLoadW
  have hl2_4 : s4.locals 2 = some (.ptr ip 0) := rfl
  have hField12 : EvE Gen.prog s4 (.field (.var 2) 12) (.ptr ip 12) :=
    EvE.field (EvE.var hl2_4) (ptrAddN_ok hinfo (by omega))
  have hLoadH : EvE Gen.prog s4 (.load (.int ⟨32, false⟩) (.field (.var 2) 12))
      (.int ⟨32, false⟩ st.height) :=
    EvE.load hField12 (load_u32_at s4.mem ip 12 st.height infoBlk hinfo (by omega) hh hh32)
  let s5 := { s4 with locals := s4.locals.upd 10 (.int ⟨32, false⟩ st.height) }
  have hSet10 : ExS Gen.prog s4 (.set 10 (.load (.int ⟨32, false⟩) (.field (.var 2) 12))) .normal s5 :=
    ExS.set hLoadH
  have hl2_5 : s5.locals 2 = some (.ptr ip 0) := rfl
  have hField18 : EvE Gen.prog s5 (.field (.var 2) 18) (.ptr ip 18) :=
    EvE.field (EvE.var hl2_5) (ptrAddN_ok hinfo (by omega))
  have hLoadC : EvE Gen.prog s5 (.load (.int ⟨8, false⟩) (.field (.var 2) 18))
      (.int ⟨8, false⟩ st.channels) :=
    EvE.load hField18 (jpeg_load_u8_at s5.mem ip 18 st.channels infoBlk hinfo (by omega) hch hch8)
  let s6 := { s5 with locals := s5.locals.upd 11 (.int ⟨8, false⟩ st.channels) }
  have hSet11 : ExS Gen.prog s5 (.set 11 (.load (.int ⟨8, false⟩) (.field (.var 2) 18))) .normal s6 :=
    ExS.set hLoadC
  have hl9 : s6.locals 9 = some (.int ⟨32, false⟩ st.width) := rfl
  have hl11 : s6.locals 11 = some (.int ⟨8, false⟩ st.channels) := rfl
  have hCastW : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ st.width) = .ok (.int ⟨64, false⟩ st.width) :=
    u32_u64_cast st.width hw32
  have hCastC : evalCast ⟨64, false⟩ (.int ⟨8, false⟩ st.channels) = .ok (.int ⟨64, false⟩ st.channels) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, hch8, Nat.lt_trans (Nat.lt_trans hch8 (by norm_num : 256 < 4294967296)) (by norm_num : 4294967296 < 18446744073709551616)]
  have hMulStride : EvE Gen.prog s6
      (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.cast ⟨64, false⟩ (.var 11)))
      (.int ⟨64, false⟩ (st.width * st.channels)) := by
    have hcw := EvE.cast (p := Gen.prog) (EvE.var hl9) hCastW
    have hcc := EvE.cast (p := Gen.prog) (EvE.var hl11) hCastC
    refine EvE.bin hcw hcc ?_
    exact bin_u64_mul st.width st.channels (by nlinarith [hw32, hch8])
  let s7 := { s6 with locals := s6.locals.upd 12 (.int ⟨64, false⟩ (st.width * st.channels)) }
  have hSet12 : ExS Gen.prog s6
      (.set 12 (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.cast ⟨64, false⟩ (.var 11))))
      .normal s7 := ExS.set hMulStride
  have hl12 : s7.locals 12 = some (.int ⟨64, false⟩ (st.width * st.channels)) := rfl
  have hStrideEq : EvE Gen.prog s7
      (.bin .eq (some ⟨64, false⟩) (.var 12) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
      (boolVal false) := by
    have hc : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 0) = .ok (.int ⟨64, false⟩ 0) := by
      simp [evalCast, IntTy.modulus]
    refine EvE.bin (EvE.var hl12) (EvE.cast (EvE.const _) hc) ?_
    rw [bin_u64_eq]
    simp [hstride0]
  have hStrideGate : ExS Gen.prog s7
      (.ite (.bin .eq (some ⟨64, false⟩) (.var 12) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) .normal s7 :=
    ExS.ite hStrideEq (truthy_boolVal false) ExS.skip
  have hl10 : s7.locals 10 = some (.int ⟨32, false⟩ st.height) := rfl
  have hCastH : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ st.height) = .ok (.int ⟨64, false⟩ st.height) :=
    u32_u64_cast st.height hh32
  have hDivMax : EvE Gen.prog s7
      (.bin .div (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 18446744073709551615)) (.var 12))
      (.int ⟨64, false⟩ (18446744073709551615 / (st.width * st.channels))) := by
    refine EvE.bin (EvE.const _) (EvE.var hl12) ?_
    exact bin_u64_div _ _ (by omega)
  have hHeightGe : EvE Gen.prog s7
      (.bin .gt (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10))
        (.bin .div (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 18446744073709551615)) (.var 12)))
      (boolVal false) := by
    refine EvE.bin (EvE.cast (EvE.var hl10) hCastH) hDivMax ?_
    rw [bin_u64_gt]
    simp [show ¬ (st.height > 18446744073709551615 / (st.width * st.channels)) from by omega]
  have hHeightGate : ExS Gen.prog s7
      (.ite (.bin .gt (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10))
        (.bin .div (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 18446744073709551615)) (.var 12)))
        (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) .normal s7 :=
    ExS.ite hHeightGe (truthy_boolVal false) ExS.skip
  have hl4 : s7.locals 4 = some (.int ⟨64, false⟩ outCap) := rfl
  have hNeed : EvE Gen.prog s7
      (.bin .mul (some ⟨64, false⟩) (.var 12) (.cast ⟨64, false⟩ (.var 10)))
      (.int ⟨64, false⟩ (st.width * st.channels * st.height)) := by
    refine EvE.bin (EvE.var hl12) (EvE.cast (EvE.var hl10) hCastH) ?_
    exact bin_u64_mul (st.width * st.channels) st.height (by omega)
  have hCapCmp : EvE Gen.prog s7
      (.bin .lt (some ⟨64, false⟩) (.var 4)
        (.bin .mul (some ⟨64, false⟩) (.var 12) (.cast ⟨64, false⟩ (.var 10))))
      (boolVal false) := by
    refine EvE.bin (EvE.var hl4) hNeed ?_
    rw [bin_u64_lt]
    simp [show ¬ (outCap < st.width * st.channels * st.height) from by omega]
  have hCapGate : ExS Gen.prog s7
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 4)
        (.bin .mul (some ⟨64, false⟩) (.var 12) (.cast ⟨64, false⟩ (.var 10))))
        (.ret (some (.const (.int ⟨32, true⟩ 11)))) .skip) .normal s7 :=
    ExS.ite hCapCmp (truthy_boolVal false) ExS.skip
  have hl2_7 : s7.locals 2 = some (.ptr ip 0) := rfl
  have hField3322 : EvE Gen.prog s7 (.field (.var 2) 3322) (.ptr ip 3322) :=
    EvE.field (EvE.var hl2_7) (ptrAddN_ok hinfo (by omega))
  have hLoadHR : EvE Gen.prog s7 (.load (.int ⟨8, false⟩) (.field (.var 2) 3322))
      (.int ⟨8, false⟩ (if st.haveRestart then 1 else 0)) :=
    EvE.load hField3322 (jpeg_load_u8_at s7.mem ip 3322 (if st.haveRestart then 1 else 0) infoBlk
      (by change m ip = some infoBlk; exact hinfo) (by omega) hhr (by by_cases h : st.haveRestart <;> simp [h]))
  have hField16 : EvE Gen.prog s7 (.field (.var 2) 16) (.ptr ip 16) :=
    EvE.field (EvE.var hl2_7) (ptrAddN_ok hinfo (by omega))
  have hLoadRes : EvE Gen.prog s7 (.load (.int ⟨16, false⟩) (.field (.var 2) 16))
      (.int ⟨16, false⟩ st.restart) := by
    have hmip : s7.mem ip = some infoBlk := by change m ip = some infoBlk; exact hinfo
    have hoff : 16 + 2 ≤ infoBlk.length := by omega
    have hrv : st.restart < 65536 := hres16
    exact EvE.load hField16 (jpeg_load_u16_at s7.mem ip 16 st.restart infoBlk hmip hoff hres hrv)
  have hCastHR : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ (if st.haveRestart then 1 else 0)) =
      .ok (.int ⟨32, false⟩ (if st.haveRestart then 1 else 0)) := by
    by_cases h : st.haveRestart <;> simp [evalCast, IntTy.modulus, IntTy.wrap, h]
  have hCastRes : evalCast ⟨32, false⟩ (.int ⟨16, false⟩ st.restart) =
      .ok (.int ⟨32, false⟩ st.restart) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, hres16, Nat.lt_trans hres16 (by norm_num : 65536 < 4294967296)]
  have hHRne : EvE Gen.prog s7
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3322))) (.const (.int ⟨32, false⟩ 0)))
      (boolVal (decide ((if st.haveRestart then 1 else 0 : Nat) ≠ 0))) := by
    refine EvE.bin (EvE.cast hLoadHR hCastHR) (EvE.const _) ?_
    rw [bin_u32_ne]
  have hResne : EvE Gen.prog s7
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨16, false⟩) (.field (.var 2) 16))) (.const (.int ⟨32, false⟩ 0)))
      (boolVal (decide (st.restart ≠ 0))) := by
    refine EvE.bin (EvE.cast hLoadRes hCastRes) (EvE.const _) ?_
    rw [bin_u32_ne]
  have hRestartAnd : EvE Gen.prog s7 (.land
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3322))) (.const (.int ⟨32, false⟩ 0)))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨16, false⟩) (.field (.var 2) 16))) (.const (.int ⟨32, false⟩ 0))))
      (boolVal false) := by
    by_cases hHR : st.haveRestart = false
    · have ht : truthy (boolVal (decide ((if st.haveRestart then 1 else 0 : Nat) ≠ 0))) = .ok false := by
        rw [truthy_boolVal]
        simp [hHR]
      exact EvE.land_false hHRne ht
    · have hHRt : st.haveRestart = true := by cases h : st.haveRestart <;> simp [h] at hHR ⊢
      have hrest0 : st.restart = 0 := by
        by_contra hn
        exact hrestart ⟨hHRt, hn⟩
      have ht : truthy (boolVal (decide (st.restart ≠ 0))) = .ok false := by
        rw [truthy_boolVal]
        simp [hrest0]
      have htHR : truthy (boolVal (decide ((if st.haveRestart then 1 else 0 : Nat) ≠ 0))) = .ok true := by
        rw [truthy_boolVal]
        simp [hHRt]
      exact EvE.land_true hHRne htHR hResne ht
  have hRestartGate : ExS Gen.prog s7 (.ite (.land
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 3322))) (.const (.int ⟨32, false⟩ 0)))
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨16, false⟩) (.field (.var 2) 16))) (.const (.int ⟨32, false⟩ 0))))
    (.ret (some (.const (.int ⟨32, true⟩ 10)))) .skip) .normal s7 :=
    ExS.ite hRestartAnd (truthy_boolVal false) ExS.skip
  have hl2_8 : s7.locals 2 = some (.ptr ip 0) := rfl
  have hField20 : EvE Gen.prog s7 (.field (.var 2) 20) (.ptr ip 20) :=
    EvE.field (EvE.var hl2_8) (ptrAddN_ok hinfo (by omega))
  have hLoadMH : EvE Gen.prog s7 (.load (.int ⟨8, false⟩) (.field (.var 2) 20))
      (.int ⟨8, false⟩ st.maxH) :=
    EvE.load hField20 (jpeg_load_u8_at s7.mem ip 20 st.maxH infoBlk hinfo (by omega) hmh hmh8)
  have hField21 : EvE Gen.prog s7 (.field (.var 2) 21) (.ptr ip 21) :=
    EvE.field (EvE.var hl2_8) (ptrAddN_ok hinfo (by omega))
  have hLoadMV : EvE Gen.prog s7 (.load (.int ⟨8, false⟩) (.field (.var 2) 21))
      (.int ⟨8, false⟩ st.maxV) :=
    EvE.load hField21 (jpeg_load_u8_at s7.mem ip 21 st.maxV infoBlk hinfo (by omega) hmv hmv8)
  have hCastMH : evalCast ⟨64, false⟩ (.int ⟨8, false⟩ st.maxH) = .ok (.int ⟨64, false⟩ st.maxH) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, hmh8, Nat.lt_trans hmh8 (by norm_num : 256 < 18446744073709551616)]
  have hCastMV : evalCast ⟨64, false⟩ (.int ⟨8, false⟩ st.maxV) = .ok (.int ⟨64, false⟩ st.maxV) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, hmv8, Nat.lt_trans hmv8 (by norm_num : 256 < 18446744073709551616)]
  have hLoadMV7 : EvE Gen.prog s7 (.load (.int ⟨8, false⟩) (.field (.var 2) 21))
      (.int ⟨8, false⟩ st.maxV) := hLoadMV
  let s8 := { s7 with locals := s7.locals.upd 13 (.int ⟨64, false⟩ st.maxH) }
  have hLoadMV8 : EvE Gen.prog s8 (.load (.int ⟨8, false⟩) (.field (.var 2) 21))
      (.int ⟨8, false⟩ st.maxV) := by
    have hl2_8 : s8.locals 2 = some (.ptr ip 0) := rfl
    have hf : EvE Gen.prog s8 (.field (.var 2) 21) (.ptr ip 21) :=
      EvE.field (EvE.var hl2_8) (ptrAddN_ok (by change m ip = some infoBlk; exact hinfo) (by omega))
    exact EvE.load hf (jpeg_load_u8_at s8.mem ip 21 st.maxV infoBlk
      (by change m ip = some infoBlk; exact hinfo) (by omega) hmv hmv8)
  have hSet13 : ExS Gen.prog s7 (.set 13 (.cast ⟨64, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 20)))) .normal s8 :=
    ExS.set (EvE.cast hLoadMH hCastMH)
  let s9 := { s8 with locals := s8.locals.upd 14 (.int ⟨64, false⟩ st.maxV) }
  have hSet14 : ExS Gen.prog s8 (.set 14 (.cast ⟨64, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 21)))) .normal s9 :=
    ExS.set (EvE.cast hLoadMV8 hCastMV)
  have hl13 : s9.locals 13 = some (.int ⟨64, false⟩ st.maxH) := rfl
  have hl14 : s9.locals 14 = some (.int ⟨64, false⟩ st.maxV) := rfl
  have hCast8_64 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 8) = .ok (.int ⟨64, false⟩ 8) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap]
  have hMulMW : EvE Gen.prog s9 (.bin .mul (some ⟨64, false⟩) (.var 13) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
      (.int ⟨64, false⟩ (st.maxH * 8)) := by
    refine EvE.bin (EvE.var hl13) (EvE.cast (EvE.const _) hCast8_64) ?_
    exact bin_u64_mul st.maxH 8 (by omega)
  let s10 := { s9 with locals := s9.locals.upd 15 (.int ⟨64, false⟩ (st.maxH * 8)) }
  have hSet15 : ExS Gen.prog s9 (.set 15 (.bin .mul (some ⟨64, false⟩) (.var 13) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) .normal s10 :=
    ExS.set hMulMW
  have hMulMH : EvE Gen.prog s10 (.bin .mul (some ⟨64, false⟩) (.var 14) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
      (.int ⟨64, false⟩ (st.maxV * 8)) := by
    have hl14b : s10.locals 14 = some (.int ⟨64, false⟩ st.maxV) := rfl
    refine EvE.bin (EvE.var hl14b) (EvE.cast (EvE.const _) hCast8_64) ?_
    exact bin_u64_mul st.maxV 8 (by omega)
  let s11 := { s10 with locals := s10.locals.upd 16 (.int ⟨64, false⟩ (st.maxV * 8)) }
  have hSet16 : ExS Gen.prog s10 (.set 16 (.bin .mul (some ⟨64, false⟩) (.var 14) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))) .normal s11 :=
    ExS.set hMulMH
  have hl9b : s11.locals 9 = some (.int ⟨32, false⟩ st.width) := rfl
  have hl15 : s11.locals 15 = some (.int ⟨64, false⟩ (st.maxH * 8)) := rfl
  have hl16 : s11.locals 16 = some (.int ⟨64, false⟩ (st.maxV * 8)) := rfl
  have hCast1_64 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 1) = .ok (.int ⟨64, false⟩ 1) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap]
  have hSumX : EvE Gen.prog s11
      (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.var 15))
      (.int ⟨64, false⟩ (st.width + st.maxH * 8)) := by
    refine EvE.bin (EvE.cast (EvE.var hl9b) hCastW) (EvE.var hl15) ?_
    rw [bin_u64_add_wrap, Nat.mod_eq_of_lt (by omega : st.width + st.maxH * 8 < 18446744073709551616)]
  have hSubX : EvE Gen.prog s11
      (.bin .sub (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.var 15))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨64, false⟩ (st.width + st.maxH * 8 - 1)) := by
    refine EvE.bin hSumX (EvE.cast (EvE.const _) hCast1_64) ?_
    rw [bin_u64_sub]
    omega
  have hDivX : EvE Gen.prog s11
      (.bin .div (some ⟨64, false⟩)
        (.bin .sub (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.var 15))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.var 15))
      (.int ⟨64, false⟩ ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))) := by
    refine EvE.bin hSubX (EvE.var hl15) ?_
    exact bin_u64_div _ _ (by omega)
  let s12 := { s11 with locals := s11.locals.upd 17 (.int ⟨64, false⟩ ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))) }
  have hSet17 : ExS Gen.prog s11
      (.set 17 (.bin .div (some ⟨64, false⟩)
        (.bin .sub (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 9)) (.var 15))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.var 15))) .normal s12 :=
    ExS.set hDivX
  have hl10b : s12.locals 10 = some (.int ⟨32, false⟩ st.height) := rfl
  have hl16b : s12.locals 16 = some (.int ⟨64, false⟩ (st.maxV * 8)) := rfl
  have hSumY : EvE Gen.prog s12
      (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10)) (.var 16))
      (.int ⟨64, false⟩ (st.height + st.maxV * 8)) := by
    refine EvE.bin (EvE.cast (EvE.var hl10b) hCastH) (EvE.var hl16b) ?_
    rw [bin_u64_add_wrap, Nat.mod_eq_of_lt (by omega : st.height + st.maxV * 8 < 18446744073709551616)]
  have hSubY : EvE Gen.prog s12
      (.bin .sub (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10)) (.var 16))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨64, false⟩ (st.height + st.maxV * 8 - 1)) := by
    refine EvE.bin hSumY (EvE.cast (EvE.const _) hCast1_64) ?_
    rw [bin_u64_sub]
    omega
  have hDivY : EvE Gen.prog s12
      (.bin .div (some ⟨64, false⟩)
        (.bin .sub (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10)) (.var 16))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.var 16))
      (.int ⟨64, false⟩ ((st.height + st.maxV * 8 - 1) / (st.maxV * 8))) := by
    refine EvE.bin hSubY (EvE.var hl16b) ?_
    exact bin_u64_div _ _ (by omega)
  let s13 := { s12 with locals := s12.locals.upd 18 (.int ⟨64, false⟩ ((st.height + st.maxV * 8 - 1) / (st.maxV * 8))) }
  have hSet18 : ExS Gen.prog s12
      (.set 18 (.bin .div (some ⟨64, false⟩)
        (.bin .sub (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 10)) (.var 16))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.var 16))) .normal s13 :=
    ExS.set hDivY
  -- bit reader initialization
  have hBrInit : ExS Gen.prog s13
      brInitSeq
      .normal { s13 with mem := s13.mem.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 brTail) } := by
    apply jpeg_br_init_stores_exs s13 bd sz st.scanOffset ip brp infoBlk tail brTail bd0 esize0 bp0 bb0 bc0 saw0
    all_goals try rfl
    · exact hro
    · exact hinfo
    · omega
    · exact hso
    · exact hso64
    · exact hso32
    · exact hsoLe
    · exact hsz64
    · exact hbytes
    · exact hsoBytes
    · change m brp = some (jbrBlock bd0 esize0 bp0 bb0 bc0 saw0 brTail)
      exact hbr
    · exact hbd32
    · exact hbrneIp
    · exact hbrneB
  have hFinal : { s13 with mem := s13.mem.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 brTail) } =
      { locals := jpegEntryFinalLocalsNoBx s st (st.width * st.channels) (st.maxH * 8) (st.maxV * 8)
          ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))
          ((st.height + st.maxV * 8 - 1) / (st.maxV * 8)),
        mem := m.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 brTail), ro := ro } := by
    simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s, jpegEntryFinalLocalsNoBx, jpegEntryState]
  rw [← hFinal]
  have l18 := ExS.seq hSet22 hSet23
  have l19 := ExS.seq l18 hSet24
  have l20 := ExS.seq l19 hNullGate
  have l21 := ExS.seq l20 hSet9
  have l22 := ExS.seq l21 hSet10
  have l23 := ExS.seq l22 hSet11
  have l24 := ExS.seq l23 hSet12
  have l25 := ExS.seq l24 hStrideGate
  have l26 := ExS.seq l25 hHeightGate
  have l27 := ExS.seq l26 hCapGate
  have l28 := ExS.seq l27 hRestartGate
  have l29 := ExS.seq l28 hSet13
  have l30 := ExS.seq l29 hSet14
  have l31 := ExS.seq l30 hSet15
  have l32 := ExS.seq l31 hSet16
  have l33 := ExS.seq l32 hSet17
  have l34 := ExS.seq l33 hSet18
  have l35 := ExS.seq l34 (by simpa [s13] using hBrInit)
  simpa [niJpegDecodePrologueNoBxLeft, foldLeftStmts, prologueStmtsNoBx, niJpegDecodePrologueAux, brInitStmts, brInitSeq, s, jpegEntryState] using l35
/-- Backwards-compatible prologue theorem with the bit-reader tail equal to
    the input-data tail. -/
theorem ni_jpeg_decode_into_prologue_nobx_left_exs (m : Mem) (ro : Bool) (hro : ro = false)
    (bd sz ip op bp dp tp brp outCap : Nat) (st : JpegSt)
    (infoBlk tail : List UInt8) (bd0 esize0 bp0 bb0 bc0 saw0 : Nat)
    (hbd : bd ≠ 0) (hip : ip ≠ 0) (hop : op ≠ 0) (hbp : bp ≠ 0)
    (hdp : dp ≠ 0) (htp : tp ≠ 0) (hbrp : brp ≠ 0)
    (hinfo : m ip = some infoBlk) (hlenInfo : 3323 ≤ infoBlk.length)
    (hso : (infoBlk.drop 0).take 8 = encodeLE 8 st.scanOffset)
    (hw : (infoBlk.drop 8).take 4 = encodeLE 4 st.width)
    (hh : (infoBlk.drop 12).take 4 = encodeLE 4 st.height)
    (hch : (infoBlk.drop 18).take 1 = encodeLE 1 st.channels)
    (hres : (infoBlk.drop 16).take 2 = encodeLE 2 st.restart)
    (hhr : (infoBlk.drop 3322).take 1 = encodeLE 1 (if st.haveRestart then 1 else 0))
    (hmh : (infoBlk.drop 20).take 1 = encodeLE 1 st.maxH)
    (hmv : (infoBlk.drop 21).take 1 = encodeLE 1 st.maxV)
    (hso64 : st.scanOffset < 18446744073709551616)
    (hso32 : st.scanOffset < 4294967295)
    (hsoLe : st.scanOffset ≤ sz)
    (hw32 : st.width < 4294967296) (hh32 : st.height < 4294967296)
    (hch8 : st.channels < 256) (hres16 : st.restart < 65536)
    (hmh8 : st.maxH < 256) (hmv8 : st.maxV < 256)
    (hmhPos : 0 < st.maxH) (hmvPos : 0 < st.maxV)
    (hstride0 : st.width * st.channels ≠ 0)
    (hheight64 : st.height ≤ 18446744073709551615 / (st.width * st.channels))
    (hcap : st.width * st.channels * st.height ≤ outCap)
    (hrestart : ¬ (st.haveRestart = true ∧ st.restart ≠ 0))
    (hbytes : m bd = some tail) (hsoBytes : st.scanOffset ≤ tail.length)
    (hbr : m brp = some (jbrBlock bd0 esize0 bp0 bb0 bc0 saw0 tail))
    (hbrneIp : brp ≠ ip) (hbrneB : brp ≠ bd) (hbd32 : bd < 4294967296)
    (hsz64 : sz < 18446744073709551616) (hcap64 : outCap < 18446744073709551616) :
    ExS Gen.prog (jpegEntryState bd sz ip op bp dp tp brp outCap m ro)
      niJpegDecodePrologueNoBxLeft .normal
      { locals := jpegEntryFinalLocalsNoBx
          (jpegEntryState bd sz ip op bp dp tp brp outCap m ro) st
          (st.width * st.channels) (st.maxH * 8) (st.maxV * 8)
          ((st.width + st.maxH * 8 - 1) / (st.maxH * 8))
          ((st.height + st.maxV * 8 - 1) / (st.maxV * 8)),
        mem := m.upd brp (jbrBlock' bd st.scanOffset (sz - st.scanOffset) 0 0 0 0 tail),
        ro := ro } := by
  simpa using ni_jpeg_decode_into_prologue_nobx_left_exs_gen m ro hro
    bd sz ip op bp dp tp brp outCap st infoBlk tail tail bd0 esize0 bp0 bb0 bc0 saw0
    hbd hip hop hbp hdp htp hbrp hinfo hlenInfo hso hw hh hch hres hhr hmh hmv
    hso64 hso32 hsoLe hw32 hh32 hch8 hres16 hmh8 hmv8 hmhPos hmvPos hstride0
    hheight64 hcap hrestart hbytes hsoBytes hbr hbrneIp hbrneB hbd32 hsz64 hcap64

