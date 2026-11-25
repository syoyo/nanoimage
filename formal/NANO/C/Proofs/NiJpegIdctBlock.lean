import NANO.C.Proofs.NiJpegIdctFinish

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Patching a prefix at offset zero, then appending more bytes, is the same as
    patching the whole prefix at once. -/
theorem jpegPatch_zero_append (buf bs1 bs2 : List UInt8) :
    jpegPatch buf 0 (bs1 ++ bs2) =
      jpegPatch (jpegPatch buf 0 bs1) bs1.length bs2 := by
  simp [jpegPatch, List.drop_append]

/-- A full-length patch at offset zero is just the new bytes. -/
theorem jpegPatch_zero_append_at (buf bs1 bs2 : List UInt8) (off : Nat)
    (h : bs1.length = off) :
    jpegPatch (jpegPatch buf 0 bs1) off bs2 = jpegPatch buf 0 (bs1 ++ bs2) := by
  rw [← h]
  rw [jpegPatch_zero_append]

theorem jpegPatch_zero_full (buf bs : List UInt8) (h : bs.length = buf.length) :
    jpegPatch buf 0 bs = bs := by
  simp [jpegPatch, h]

/-- Encoding a single byte produces that byte. -/
theorem encodeLE_one_u8 (b : UInt8) : encodeLE 1 b.toNat = [b] := by
  simp [encodeLE]

/-- Taking one more byte of a byte list. -/
theorem u8_take_succ_getD (xs : List UInt8) (k : Nat) (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs.getD k 0] := by
  rw [List.take_succ]
  simp [hk]

/-- One output sample of the spec IDCT. -/
theorem jpegIdct_getD (inp : List Int) (i : Nat) (hi : i < 64) :
    (jpegIdct inp).getD i 0 =
      jpegIdctFinish (jpegIdctAccTmp (jpegIdctTmpList inp) (i / 8) (i % 8)) := by
  rw [List.getD_eq_getElem?_getD]
  simp [jpegIdct, hi]

/-- The eight encoded bytes of temporary word `i`. -/
theorem jpegEncodeI64_getD_bytes (xs : List Int) (i : Nat) (hi : i < xs.length) :
    ((jpegEncodeI64 xs).drop (i * 8)).take 8 =
      encodeLE 8 (IntTy.wrap ⟨64, true⟩ (xs.getD i 0)) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [jpegEncodeI64]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hdrop : (jpegEncodeI64 (x :: xs)).drop ((i + 1) * 8) =
          (jpegEncodeI64 xs).drop (i * 8) := by
        change (encodeLE 8 (IntTy.wrap ⟨64, true⟩ x) ++ jpegEncodeI64 xs).drop ((i + 1) * 8) = _
        rw [show (i + 1) * 8 = 8 + i * 8 by omega]
        rw [← List.drop_drop]
        simp
      rw [hdrop]
      simpa using ih i hi'

/-- Decoding an encoded int64 word recovers its value. -/
theorem jpegWords64_encodeI64_getD (xs : List Int) (i : Nat) (hi : i < 64)
    (hlen : xs.length = 64)
    (hxs : ∀ j, j < 64 → -(2 : Int) ^ 63 ≤ xs.getD j 0 ∧
      xs.getD j 0 ≤ (2 : Int) ^ 63 - 1) :
    (jpegWords64 (jpegEncodeI64 xs) 0).getD i 0 = xs.getD i 0 := by
  have hi2 : i < xs.length := by rw [hlen]; exact hi
  have hlenbytes : (jpegEncodeI64 xs).length = xs.length * 8 := jpegEncodeI64_length xs
  rw [jpegWords64_getD (jpegEncodeI64 xs) 0 i hi (by rw [hlenbytes, hlen]; omega)]
  rw [show 0 + i * 8 = i * 8 by omega]
  rw [jpegEncodeI64_getD_bytes xs i hi2]
  rw [decodeLE_encodeLE]
  have hwlt : IntTy.wrap ⟨64, true⟩ (xs.getD i 0) < 18446744073709551616 :=
    wrap_i64_lt _
  have hb := hxs i hi
  rw [show 256 ^ 8 = 18446744073709551616 by norm_num]
  rw [Nat.mod_eq_of_lt hwlt]
  exact toInt_wrap_i64 (by nlinarith [hb.1]) (by nlinarith [hb.2])

/-- Encoding then decoding bounded int64 words is the identity. -/
theorem jpegWords64_encodeI64 (xs : List Int) (hlen : xs.length = 64)
    (hxs : ∀ i, i < 64 → -(2 : Int) ^ 63 ≤ xs.getD i 0 ∧
      xs.getD i 0 ≤ (2 : Int) ^ 63 - 1) :
    jpegWords64 (jpegEncodeI64 xs) 0 = xs := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 64
  · have hi2 : i < xs.length := by rw [hlen]; exact hi
    rw [List.getElem?_eq_getElem (by simp [jpegWords64, hi]),
      List.getElem?_eq_getElem hi2]
    have hget := jpegWords64_encodeI64_getD xs i hi hlen hxs
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [jpegWords64, hi]),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] at hget
    simpa using hget
  · have h1 : (jpegWords64 (jpegEncodeI64 xs) 0).length ≤ i := by simp [jpegWords64]; omega
    have h2 : xs.length ≤ i := by rw [hlen]; omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-! ### Accumulator helpers at an arbitrary block id (offset zero) -/

/-- The load expression used by the generated `int16` accumulator loop. -/
private def idctLoadI16B : Expr :=
  .cast ⟨64, true⟩ (.load (.int ⟨16, true⟩)
    (.index (.var 0)
      (.bin .add (some ⟨32, true⟩)
        (.bin .mul (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
        (.var 1)) 2))

/-- The load expression used by the generated `int64` accumulator loop. -/
private def idctLoadI64B : Expr :=
  .load (.int ⟨64, true⟩)
    (.index (.var 0)
      (.bin .add (some ⟨32, true⟩)
        (.bin .mul (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
        (.var 1)) 8)

private theorem ib_index_expr {s : State} {k col b : Nat} (hk : k < 8) (hcol : col < 8)
    (l0 : s.locals 0 = some (.ptr b 0)) (l1 : s.locals 1 = some (.int ⟨32, true⟩ col))
    (l3 : s.locals 3 = some (.int ⟨32, true⟩ k)) :
    EvE Gen.prog s
      (.bin .add (some ⟨32, true⟩)
        (.bin .mul (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8))) (.var 1))
      (.int ⟨32, true⟩ (k * 8 + col)) := by
  have hv3 : EvE Gen.prog s (.var 3) (.int ⟨32, true⟩ k) := EvE.var l3
  have hv1 : EvE Gen.prog s (.var 1) (.int ⟨32, true⟩ col) := EvE.var l1
  have hmul := ev_mul_i32_small hv3 (EvE.const (v := .int ⟨32, true⟩ 8))
    (by omega) (by omega) (by omega)
  exact ev_add_i32_small hmul hv1 (by omega) (by omega) (by omega)

private theorem ib_load_i16 {s : State} {blk : List UInt8} {b k col : Nat}
    (hk : k < 8) (hcol : col < 8) (hm : s.mem b = some blk)
    (hoff : 0 + (k * 8 + col) * 2 + 2 ≤ blk.length)
    (l0 : s.locals 0 = some (.ptr b 0)) (l1 : s.locals 1 = some (.int ⟨32, true⟩ col))
    (l3 : s.locals 3 = some (.int ⟨32, true⟩ k)) :
    EvE Gen.prog s idctLoadI16B (.int ⟨64, true⟩
      (IntTy.wrap ⟨64, true⟩
        (IntTy.toInt ⟨16, true⟩ (decodeLE ((blk.drop ((k * 8 + col) * 2)).take 2))))) := by
  have hi := ib_index_expr (s := s) hk hcol l0 l1 l3
  have hptr : EvE Gen.prog s (.index (.var 0)
      (.bin .add (some ⟨32, true⟩)
        (.bin .mul (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
        (.var 1)) 2) (.ptr b ((k * 8 + col) * 2)) := by
    simpa only [zero_add] using
      ev_index_ptr2 (EvE.var l0) hi hm (by omega) (by omega)
  have hload := ev_load_i16_at hptr hm (by omega)
  exact EvE.cast hload (cast_i16_i64 _)

private theorem ib_index_ptr8 {s : State} {base idxe : Expr} {b o i : Nat}
    {blk : List UInt8}
    (hb : EvE Gen.prog s base (.ptr b o)) (hi : EvE Gen.prog s idxe (.int ⟨32, true⟩ i))
    (hm : s.mem b = some blk) (hlt : i < 2147483648)
    (hlo : o + i * 8 ≤ blk.length) :
    EvE Gen.prog s (.index base idxe 8) (.ptr b (o + i * 8)) := by
  refine EvE.index hb hi ?_
  have hi' : IntTy.toInt ⟨32, true⟩ i = (i : Int) := toInt_i32_small hlt
  rw [show (⟨32, true⟩ : IntTy).signed = true from rfl, if_pos rfl, hi']
  simp only [ptrAdd, hm]
  rw [if_pos (by omega)]
  have hcast : ((o : Int) + (i : Int) * (8 : Nat)) = ((o + i * 8 : Nat) : Int) := by
    push_cast
    rfl
  rw [hcast, Int.toNat_natCast]

private theorem ib_index_ptr1 {s : State} {base idxe : Expr} {b o i : Nat}
    {blk : List UInt8}
    (hb : EvE Gen.prog s base (.ptr b o)) (hi : EvE Gen.prog s idxe (.int ⟨32, true⟩ i))
    (hm : s.mem b = some blk) (hlt : i < 2147483648)
    (hlo : o + i ≤ blk.length) :
    EvE Gen.prog s (.index base idxe 1) (.ptr b (o + i)) := by
  refine EvE.index hb hi ?_
  have hi' : IntTy.toInt ⟨32, true⟩ i = (i : Int) := toInt_i32_small hlt
  rw [show (⟨32, true⟩ : IntTy).signed = true from rfl, if_pos rfl, hi']
  simp only [ptrAdd, hm]
  rw [if_pos (by omega)]
  have hcast : (o : Int) + (i : Int) * (1 : Nat) = ((o + i : Nat) : Int) := by
    push_cast
    omega
  rw [hcast, Int.toNat_natCast]

private theorem ib_load_i64_at {s : State} {addr : Expr} {b o : Nat} {blk : List UInt8}
    (ha : EvE Gen.prog s addr (.ptr b o)) (hm : s.mem b = some blk)
    (ho : o + 8 ≤ blk.length) :
    EvE Gen.prog s (.load (.int ⟨64, true⟩) addr)
      (.int ⟨64, true⟩ (decodeLE ((blk.drop o).take 8))) := by
  refine EvE.load ha ?_
  simp only [load, readBytes, Ty.size, IntTy.bytes, IntTy.width, hm]
  norm_num
  rw [if_pos ho]
  rfl

private theorem ib_load_i64 {s : State} {blk : List UInt8} {b k row : Nat}
    (hk : k < 8) (hrow : row < 8) (hm : s.mem b = some blk)
    (hoff : 0 + (k * 8 + row) * 8 + 8 ≤ blk.length)
    (l0 : s.locals 0 = some (.ptr b 0)) (l1 : s.locals 1 = some (.int ⟨32, true⟩ row))
    (l3 : s.locals 3 = some (.int ⟨32, true⟩ k)) :
    EvE Gen.prog s idctLoadI64B (.int ⟨64, true⟩
      (decodeLE ((blk.drop ((k * 8 + row) * 8)).take 8))) := by
  have hi := ib_index_expr (s := s) hk hrow l0 l1 l3
  have hptr : EvE Gen.prog s (.index (.var 0)
      (.bin .add (some ⟨32, true⟩)
        (.bin .mul (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
        (.var 1)) 8) (.ptr b ((k * 8 + row) * 8)) := by
    simpa only [zero_add] using
      ib_index_ptr8 (EvE.var l0) hi hm (by omega) (by omega)
  exact ib_load_i64_at hptr hm (by omega)

/-- An in-bounds int64 store is exactly a byte patch. -/
theorem store_i64_patch {m : Mem} {b off n : Nat} {blk : List UInt8}
    (hm : m b = some blk) (h : off + 8 ≤ blk.length) :
    store m (.int ⟨64, true⟩) (.ptr b off) (.int ⟨64, true⟩ n) =
      .ok (m.upd b (jpegPatch blk off (encodeLE 8 n))) := by
  simp [store, writeBytes, hm, jpegPatch, show (⟨64, true⟩ : IntTy).bytes = 8 from rfl, h]

/-- An in-bounds uint8 store is exactly a byte patch. -/
theorem store_u8_patch {m : Mem} {b off n : Nat} {blk : List UInt8}
    (hm : m b = some blk) (h : off + 1 ≤ blk.length) :
    store m (.int ⟨8, false⟩) (.ptr b off) (.int ⟨8, false⟩ n) =
      .ok (m.upd b (jpegPatch blk off (encodeLE 1 n))) := by
  simp [store, writeBytes, hm, jpegPatch, show (⟨8, false⟩ : IntTy).bytes = 1 from rfl, h]

/-- Taking one more element of a list. -/
theorem list_take_succ_getD (xs : List Int) (k : Nat) (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs.getD k 0] := by
  rw [List.take_succ]
  simp [hk]

/-- Encoding one more temporary word appends its eight bytes. -/
theorem jpegEncodeI64_take_succ (xs : List Int) (k : Nat) (hk : k < xs.length) :
    jpegEncodeI64 (xs.take (k + 1)) =
      jpegEncodeI64 (xs.take k) ++ encodeLE 8 (IntTy.wrap ⟨64, true⟩ (xs.getD k 0)) := by
  rw [list_take_succ_getD xs k hk]
  simp [jpegEncodeI64]

theorem ni_jpeg_idct_acc_i16_at_exs (m : Mem) (ro : Bool) (b : Nat) (blk : List UInt8)
    (col row : Nat) (hcol : col < 8) (hrow : row < 8)
    (hm : m b = some blk)
    (hoff : ∀ k, k < 8 → 0 + (k * 8 + col) * 2 + 2 ≤ blk.length) :
    ∃ s' : State,
      ExS Gen.prog
        ⟨frameLocals [0, 1, 2] [.ptr b 0, .int ⟨32, true⟩ col, .int ⟨32, true⟩ row], m, ro⟩
        Gen.ni_jpeg_idct_acc_i16.body
        (.ret (some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
          (jpegIdctAccIn (jpegWords16 blk 0) col row))))) s' ∧
      s'.mem = m ∧ s'.ro = ro := by
  let inp : Nat → Int := fun k => (jpegWords16 blk 0).getD (k * 8 + col) 0
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr b 0, .int ⟨32, true⟩ col, .int ⟨32, true⟩ row], m, ro⟩
  have hs4 : ExS Gen.prog s0 (.set 4 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal { s0 with locals := s0.locals.upd 4 (.int ⟨64, true⟩ 0) } := by
    exact ExS.set (EvE.cast (EvE.const (v := .int ⟨32, true⟩ 0)) (by rfl))
  let s1 : State := { s0 with locals := s0.locals.upd 4 (.int ⟨64, true⟩ 0) }
  have hs3 : ExS Gen.prog s1 (.set 3 (.const (.int ⟨32, true⟩ 0)))
      .normal { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ 0) } := by
    exact ExS.set (EvE.const (v := .int ⟨32, true⟩ 0))
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ 0) }
  have l0s0 : s0.locals 0 = some (.ptr b 0) := rfl
  have l1s0 : s0.locals 1 = some (.int ⟨32, true⟩ col) := rfl
  have l2s0 : s0.locals 2 = some (.int ⟨32, true⟩ row) := rfl
  have l2_0 : s2.locals 0 = some (.ptr b 0) := by simpa [s2, s1] using l0s0
  have l2_1 : s2.locals 1 = some (.int ⟨32, true⟩ col) := by simpa [s2, s1] using l1s0
  have l2_2 : s2.locals 2 = some (.int ⟨32, true⟩ row) := by simpa [s2, s1] using l2s0
  have l2_3 : s2.locals 3 = some (.int ⟨32, true⟩ 0) := by simp [s2]
  have l2_4 : s2.locals 4 = some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
      (idctAccSum inp col row 0))) := by
    simp [s2, s1, idctAccSum, IntTy.wrap]
  have hload : ∀ (k : Nat) (sk : State), k < 8 →
      sk.locals 0 = some (.ptr b 0) →
      sk.locals 1 = some (.int ⟨32, true⟩ col) →
      sk.locals 2 = some (.int ⟨32, true⟩ row) →
      sk.locals 3 = some (.int ⟨32, true⟩ k) →
      sk.mem b = some blk →
      EvE Gen.prog sk idctLoadI16B (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (inp k))) := by
    intro k sk hk l0 l1 l21 l3 hm'
    have hv := ib_load_i16 hk hcol hm' (hoff k hk) l0 l1 l3
    have hw := jpegWords16_getD blk 0 (k * 8 + col) (by omega) (hoff k hk)
    change EvE Gen.prog sk idctLoadI16B (.int ⟨64, true⟩
      (IntTy.wrap ⟨64, true⟩ ((jpegWords16 blk 0).getD (k * 8 + col) 0)))
    rw [hw]
    simpa only [Nat.zero_add] using hv
  have hival : ∀ k, k < 8 → -(32768 : Int) ≤ inp k ∧ inp k ≤ 32768 := by
    intro k hk
    have hw := jpegWords16_getD blk 0 (k * 8 + col) (by omega) (hoff k hk)
    have hD : decodeLE ((blk.drop ((k * 8 + col) * 2)).take 2) < 65536 :=
      decodeLE_le2_lt _ (by rw [List.length_take]; omega)
    have hbnd := i16_toInt_bound _ hD
    change -(32768 : Int) ≤ (jpegWords16 blk 0).getD (k * 8 + col) 0 ∧
      (jpegWords16 blk 0).getD (k * 8 + col) 0 ≤ 32768
    rw [hw]
    simpa only [Nat.zero_add] using (show -(32768 : Int) ≤
      IntTy.toInt ⟨16, true⟩ (decodeLE ((blk.drop ((k * 8 + col) * 2)).take 2)) ∧
      IntTy.toInt ⟨16, true⟩ (decodeLE ((blk.drop ((k * 8 + col) * 2)).take 2)) ≤ 32768 from
      ⟨hbnd.1, by omega⟩)
  have hacc : ∀ k, k ≤ 8 →
      -(2 : Int) ^ 42 ≤ idctAccSum inp col row k ∧
      idctAccSum inp col row k ≤ (2 : Int) ^ 42 := by
    intro k hk
    have h := idctAccSum_bound inp col row k 32768 hk (by norm_num) hival
    have hkI : (k : Int) ≤ 8 := by exact_mod_cast hk
    norm_num at h ⊢
    constructor <;> nlinarith [h.1, h.2]
  obtain ⟨s3, hloop, h3, h4, hother, hmem3, hro3⟩ :=
    idct_acc_loop_generic (eL := idctLoadI16B) (ival := inp) (b := b) (off := 0)
      (col := col) (row := row) (blk := blk) (I := 32768) (S := (2 : Int) ^ 42)
      hcol hrow hload hival hacc (by norm_num) (by norm_num)
      8 0 s2 rfl l2_0 l2_1 l2_2 l2_3 l2_4 (by simpa [s2, s1, s0] using hm)
  have hloop' : ExS Gen.prog s2 Gen.ni_jpeg_idct_acc_i16_loop0 .normal s3 := by
    simpa [Gen.ni_jpeg_idct_acc_i16_loop0, idctAccSet, idctLoadI16B,
      Gen.fid_ni_jpeg_c, Gen.fid_ni_jpeg_cos] using hloop
  have hsum : idctAccSum inp col row 8 = jpegIdctAccIn (jpegWords16 blk 0) col row := by
    rfl
  have hret0 : EvE Gen.prog s3 (.var 4)
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (idctAccSum inp col row 8))) :=
    EvE.var h4
  have hret : EvE Gen.prog s3 (.var 4)
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
        (jpegIdctAccIn (jpegWords16 blk 0) col row))) := by
    simpa [hsum] using hret0
  refine ⟨s3, ?_, hmem3, hro3⟩
  apply ExS.seq hs4
  simpa [s1] using (ExS.seq (ExS.seq hs3 hloop') (ExS.ret hret))

theorem ni_jpeg_idct_acc_i64_at_exs (m : Mem) (ro : Bool) (b : Nat) (blk : List UInt8)
    (row col : Nat) (hrow : row < 8) (hcol : col < 8)
    (hm : m b = some blk)
    (hoff : ∀ k, k < 8 → 0 + (k * 8 + row) * 8 + 8 ≤ blk.length)
    (hin : ∀ k, k < 8 → -((2 : Int) ^ 30) ≤
      (jpegWords64 blk 0).getD (k * 8 + row) 0 ∧
      (jpegWords64 blk 0).getD (k * 8 + row) 0 ≤ (2 : Int) ^ 30) :
    ∃ s' : State,
      ExS Gen.prog
        ⟨frameLocals [0, 1, 2] [.ptr b 0, .int ⟨32, true⟩ row, .int ⟨32, true⟩ col], m, ro⟩
        Gen.ni_jpeg_idct_acc_i64.body
        (.ret (some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
          (jpegIdctAccTmp (jpegWords64 blk 0) row col))))) s' ∧
      s'.mem = m ∧ s'.ro = ro := by
  let inp : Nat → Int := fun k => (jpegWords64 blk 0).getD (k * 8 + row) 0
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr b 0, .int ⟨32, true⟩ row, .int ⟨32, true⟩ col], m, ro⟩
  have hs4 : ExS Gen.prog s0 (.set 4 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal { s0 with locals := s0.locals.upd 4 (.int ⟨64, true⟩ 0) } := by
    exact ExS.set (EvE.cast (EvE.const (v := .int ⟨32, true⟩ 0)) (by rfl))
  let s1 : State := { s0 with locals := s0.locals.upd 4 (.int ⟨64, true⟩ 0) }
  have hs3 : ExS Gen.prog s1 (.set 3 (.const (.int ⟨32, true⟩ 0)))
      .normal { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ 0) } := by
    exact ExS.set (EvE.const (v := .int ⟨32, true⟩ 0))
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ 0) }
  have l0s0 : s0.locals 0 = some (.ptr b 0) := rfl
  have l1s0 : s0.locals 1 = some (.int ⟨32, true⟩ row) := rfl
  have l2s0 : s0.locals 2 = some (.int ⟨32, true⟩ col) := rfl
  have l2_0 : s2.locals 0 = some (.ptr b 0) := by simpa [s2, s1] using l0s0
  have l2_1 : s2.locals 1 = some (.int ⟨32, true⟩ row) := by simpa [s2, s1] using l1s0
  have l2_2 : s2.locals 2 = some (.int ⟨32, true⟩ col) := by simpa [s2, s1] using l2s0
  have l2_3 : s2.locals 3 = some (.int ⟨32, true⟩ 0) := by simp [s2]
  have l2_4 : s2.locals 4 = some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
      (idctAccSum inp row col 0))) := by
    simp [s2, s1, idctAccSum, IntTy.wrap]
  have hload : ∀ (k : Nat) (sk : State), k < 8 →
      sk.locals 0 = some (.ptr b 0) →
      sk.locals 1 = some (.int ⟨32, true⟩ row) →
      sk.locals 2 = some (.int ⟨32, true⟩ col) →
      sk.locals 3 = some (.int ⟨32, true⟩ k) →
      sk.mem b = some blk →
      EvE Gen.prog sk idctLoadI64B (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (inp k))) := by
    intro k sk hk l0 l1 l21 l3 hm'
    have hv := ib_load_i64 hk hrow hm' (hoff k hk) l0 l1 l3
    have hw := jpegWords64_getD blk 0 (k * 8 + row) (by omega) (hoff k hk)
    have hD : decodeLE ((blk.drop ((k * 8 + row) * 8)).take 8) < (2 : Nat) ^ 64 :=
      decodeLE_le8_lt _ (by rw [List.length_take]; omega)
    have hwrap : IntTy.wrap ⟨64, true⟩
        (IntTy.toInt ⟨64, true⟩ (decodeLE ((blk.drop ((k * 8 + row) * 8)).take 8))) =
        decodeLE ((blk.drop ((k * 8 + row) * 8)).take 8) := wrap_i64_toInt _ hD
    change EvE Gen.prog sk idctLoadI64B (.int ⟨64, true⟩
      (IntTy.wrap ⟨64, true⟩ ((jpegWords64 blk 0).getD (k * 8 + row) 0)))
    rw [hw]
    simpa only [Nat.zero_add, hwrap] using hv
  have hival : ∀ k, k < 8 → -((2 : Int) ^ 30) ≤ inp k ∧ inp k ≤ (2 : Int) ^ 30 := by
    intro k hk
    simpa [inp] using hin k hk
  have hacc : ∀ k, k ≤ 8 →
      -(2 : Int) ^ 57 ≤ idctAccSum inp row col k ∧
      idctAccSum inp row col k ≤ (2 : Int) ^ 57 := by
    intro k hk
    have h := idctAccSum_bound inp row col k ((2 : Int) ^ 30) hk (by norm_num) hival
    have hkI : (k : Int) ≤ 8 := by exact_mod_cast hk
    norm_num at h ⊢
    constructor <;> nlinarith [h.1, h.2]
  obtain ⟨s3, hloop, h3, h4, hother, hmem3, hro3⟩ :=
    idct_acc_loop_generic (eL := idctLoadI64B) (ival := inp) (b := b) (off := 0)
      (col := row) (row := col) (blk := blk) (I := (2 : Int) ^ 30) (S := (2 : Int) ^ 57)
      hrow hcol hload hival hacc (by norm_num) (by norm_num)
      8 0 s2 rfl l2_0 l2_1 l2_2 l2_3 l2_4 (by simpa [s2, s1, s0] using hm)
  have hloop' : ExS Gen.prog s2 Gen.ni_jpeg_idct_acc_i64_loop0 .normal s3 := by
    simpa [Gen.ni_jpeg_idct_acc_i64_loop0, idctAccSet, idctLoadI64B,
      Gen.fid_ni_jpeg_c, Gen.fid_ni_jpeg_cos] using hloop
  have hsum : idctAccSum inp row col 8 = jpegIdctAccTmp (jpegWords64 blk 0) row col := by
    rfl
  have hret0 : EvE Gen.prog s3 (.var 4)
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (idctAccSum inp row col 8))) :=
    EvE.var h4
  have hret : EvE Gen.prog s3 (.var 4)
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
        (jpegIdctAccTmp (jpegWords64 blk 0) row col))) := by
    simpa [hsum] using hret0
  refine ⟨s3, ?_, hmem3, hro3⟩
  apply ExS.seq hs4
  simpa [s1] using (ExS.seq (ExS.seq hs3 hloop') (ExS.ret hret))

/-! ### First pass -/

/-- Every int16 input word of a 128-byte block is in `[-32768, 32767]`. -/
theorem jpegWords16_bound_of_length (iblk : List UInt8) (hlen : iblk.length = 128) :
    ∀ j, j < 64 → -(32768 : Int) ≤ (jpegWords16 iblk 0).getD j 0 ∧
      (jpegWords16 iblk 0).getD j 0 ≤ 32767 := by
  intro j hj
  have hoff : 0 + j * 2 + 2 ≤ iblk.length := by omega
  rw [jpegWords16_getD iblk 0 j hj hoff]
  have hD : decodeLE ((iblk.drop (0 + j * 2)).take 2) < 65536 :=
    decodeLE_le2_lt _ (by rw [List.length_take]; omega)
  exact i16_toInt_bound _ hD

/-- The body of one `(u, y)` iteration of pass 1. -/
private def pass1BodyStmt : Stmt :=
  .seq
    (.set 4 (.call Gen.fid_ni_jpeg_idct_acc_i16 [(.var 0), (.var 2), (.var 3)]))
    (.store (.int ⟨64, true⟩)
      (.index (.var 1)
        (.bin .add (some ⟨32, true⟩)
          (.bin .mul (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8))) (.var 3)) 8)
      (.bin .shr (some ⟨64, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 12))))

private theorem pass1_body_step (ib tb : Nat) (iblk : List UInt8)
    (u y : Nat) (hu : u < 8) (hy : y < 8)
    (s : State)
    (l0 : s.locals 0 = some (.ptr ib 0)) (l1 : s.locals 1 = some (.ptr tb 0))
    (l2 : s.locals 2 = some (.int ⟨32, true⟩ u))
    (l3 : s.locals 3 = some (.int ⟨32, true⟩ y))
    (hro : s.ro = false)
    (hmib : s.mem ib = some iblk) (hiblen : iblk.length = 128)
    (cur : List UInt8) (hmtb : s.mem tb = some cur) (hcurlen : cur.length = 512) :
    ∃ s' : State, ExS Gen.prog s pass1BodyStmt .normal s' ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 3 = s.locals 3 ∧
      s'.locals 4 = some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
        (jpegIdctAccIn (jpegWords16 iblk 0) u y))) ∧
      s'.mem = Mem.upd s.mem tb (jpegPatch cur ((u * 8 + y) * 8)
        (encodeLE 8 (IntTy.wrap ⟨64, true⟩
          (jpegAshr (jpegIdctAccIn (jpegWords16 iblk 0) u y) 12)))) ∧
      s'.ro = s.ro := by
  let acc : Int := jpegIdctAccIn (jpegWords16 iblk 0) u y
  let ash : Int := jpegAshr acc 12
  have hin := jpegWords16_bound_of_length iblk hiblen
  have haccb := jpegIdctAccIn_bound (jpegWords16 iblk 0) u y hu hy hin
  have hacc64a : -(9223372036854775808 : Int) ≤ acc := by dsimp [acc]; nlinarith [haccb.1]
  have hacc64b : acc ≤ 9223372036854775807 := by dsimp [acc]; nlinarith [haccb.2]
  obtain ⟨sc, hcall, hmemc, hroc⟩ :=
    ni_jpeg_idct_acc_i16_at_exs s.mem true ib iblk u y hu hy hmib
      (by intro k hk; omega)
  have hvcall : EvE Gen.prog s
      (.call Gen.fid_ni_jpeg_idct_acc_i16 [(.var 0), (.var 2), (.var 3)])
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ acc)) := by
    refine EvE.call (vs := [.ptr ib 0, .int ⟨32, true⟩ u, .int ⟨32, true⟩ y])
      (s' := sc) ?_ rfl rfl ?_
    · exact EvArgs.cons (EvE.var l0)
        (EvArgs.cons (EvE.var l2) (EvArgs.cons (EvE.var l3) EvArgs.nil))
    · simpa [Gen.ni_jpeg_idct_acc_i16, acc] using hcall
  have hcallst : ExS Gen.prog s
      (.set 4 (.call Gen.fid_ni_jpeg_idct_acc_i16 [(.var 0), (.var 2), (.var 3)]))
      .normal { s with locals := s.locals.upd 4 (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ acc)) } :=
    ExS.set hvcall
  let s1 : State := { s with locals := s.locals.upd 4 (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ acc)) }
  have l1_0 : s1.locals 0 = some (.ptr ib 0) := by simpa [s1, Locals.upd_ne] using l0
  have l1_1 : s1.locals 1 = some (.ptr tb 0) := by simpa [s1, Locals.upd_ne] using l1
  have l1_2 : s1.locals 2 = some (.int ⟨32, true⟩ u) := by simpa [s1, Locals.upd_ne] using l2
  have l1_3 : s1.locals 3 = some (.int ⟨32, true⟩ y) := by simpa [s1, Locals.upd_ne] using l3
  have l1_4 : s1.locals 4 = some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ acc)) := by
    simp [s1]
  have hvar4 : EvE Gen.prog s1 (.var 4) (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ acc)) :=
    EvE.var l1_4
  have hshr : EvE Gen.prog s1
      (.bin .shr (some ⟨64, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 12)))
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ ash)) := by
    have h := ev_i64_shr hvar4 (by norm_num : 12 < 64)
    rw [toInt_wrap_i64 hacc64a hacc64b] at h
    simpa [ash] using h
  have hidx : EvE Gen.prog s1
      (.bin .add (some ⟨32, true⟩)
        (.bin .mul (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8))) (.var 3))
      (.int ⟨32, true⟩ (u * 8 + y)) := by
    have hmul := ev_mul_i32_small (EvE.var l1_2) (EvE.const (v := .int ⟨32, true⟩ 8))
      (by omega) (by omega) (by omega)
    exact ev_add_i32_small hmul (EvE.var l1_3) (by omega) (by omega) (by omega)
  have haddr : EvE Gen.prog s1
      (.index (.var 1)
        (.bin .add (some ⟨32, true⟩)
          (.bin .mul (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8))) (.var 3)) 8)
      (.ptr tb ((u * 8 + y) * 8)) := by
    simpa only [zero_add] using
      ib_index_ptr8 (EvE.var l1_1) hidx (by simpa [s1] using hmtb) (by omega) (by omega)
  have hstore : ExS Gen.prog s1
      (.store (.int ⟨64, true⟩)
        (.index (.var 1)
          (.bin .add (some ⟨32, true⟩)
            (.bin .mul (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8))) (.var 3)) 8)
        (.bin .shr (some ⟨64, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 12))))
      .normal { s1 with mem := Mem.upd s1.mem tb (jpegPatch cur ((u * 8 + y) * 8)
        (encodeLE 8 (IntTy.wrap ⟨64, true⟩ ash))) } := by
    apply ExS.store haddr hshr (by simpa [s1] using hro)
    exact store_i64_patch (by simpa [s1] using hmtb) (by omega)
  refine ⟨{ s1 with mem := Mem.upd s1.mem tb (jpegPatch cur ((u * 8 + y) * 8)
      (encodeLE 8 (IntTy.wrap ⟨64, true⟩ ash))) }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq hcallst hstore
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [s1, acc]
  · simp [s1, ash, acc]
  · rfl

/-- The temporary coefficient at position `u*8+y`. -/
theorem jpegIdctTmpList_getD_uy (inp : List Int) (u y : Nat) (hu : u < 8) (hy : y < 8) :
    (jpegIdctTmpList inp).getD (u * 8 + y) 0 =
      jpegAshr (jpegIdctAccIn inp u y) 12 := by
  have hk : u * 8 + y < 64 := by omega
  rw [jpegIdctTmpList_getD inp (u * 8 + y) hk]
  have hdiv : (u * 8 + y) / 8 = u := by omega
  have hmod : (u * 8 + y) % 8 = y := by omega
  rw [hdiv, hmod]

/-- Casting a small int32 value to int32 is the identity. -/
private theorem evalCast_i32_id (n : Nat) (hn : n < 2147483648) :
    evalCast ⟨32, true⟩ (.int ⟨32, true⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  rw [evalCast, toInt_i32_small hn]
  have hm : (⟨32, true⟩ : IntTy).modulus = 4294967296 := rfl
  simp only [IntTy.wrap, hm]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

/-- The int32 counter increment used by both pass loops. -/
private theorem pass_inc3 {s : State} {k : Nat} (hk : k < 8)
    (l3 : s.locals 3 = some (.int ⟨32, true⟩ k)) :
    ExS Gen.prog s
      (.set 3 (.cast ⟨32, true⟩
        (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
          (.const (.int ⟨32, true⟩ 1)))))
      .normal { s with locals := s.locals.upd 3 (.int ⟨32, true⟩ (k + 1)) } := by
  have hc : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 3)) (.int ⟨32, true⟩ k) :=
    EvE.cast (EvE.var l3) (evalCast_i32_id k (by omega))
  have ha := ev_add_i32_small hc (EvE.const (v := .int ⟨32, true⟩ 1))
    (by omega) (by omega) (by omega)
  exact ExS.set (EvE.cast ha (evalCast_i32_id (k + 1) (by omega)))

/-- Execute the inner `y` loop of pass 1. -/
theorem pass1_inner_exs (m : Mem) (ro : Bool) (ib tb : Nat) (iblk tblk : List UInt8)
    (hiblen : iblk.length = 128) (htblen : tblk.length = 512)
    (hibtb : ib ≠ tb) (hib : m ib = some iblk) (htb : m tb = some tblk)
    (u : Nat) (hu : u < 8) :
    ∀ (n y : Nat) (s : State), y + n = 8 →
      s.locals 0 = some (.ptr ib 0) →
      s.locals 1 = some (.ptr tb 0) →
      s.locals 2 = some (.int ⟨32, true⟩ u) →
      s.locals 3 = some (.int ⟨32, true⟩ y) →
      s.ro = false →
      s.mem tb = some (jpegPatch tblk 0
        (jpegEncodeI64 ((jpegIdctTmpList (jpegWords16 iblk 0)).take (u * 8 + y)))) →
      (∀ b, b ≠ tb → s.mem b = m b) →
      ∃ s' : State, ExS Gen.prog s Gen.ni_jpeg_idct_pass1_loop0 .normal s' ∧
        s'.locals 0 = some (.ptr ib 0) ∧
        s'.locals 1 = some (.ptr tb 0) ∧
        s'.locals 2 = some (.int ⟨32, true⟩ u) ∧
        s'.locals 3 = some (.int ⟨32, true⟩ 8) ∧
        s'.mem tb = some (jpegPatch tblk 0
          (jpegEncodeI64 ((jpegIdctTmpList (jpegWords16 iblk 0)).take (u * 8 + 8)))) ∧
        (∀ b, b ≠ tb → s'.mem b = m b) ∧ s'.ro = false := by
  intro n
  induction n with
  | zero =>
    intro y s hyn l0 l1 l2 l3 hro hmem hother
    have hy8 : y = 8 := by omega
    subst y
    have hcond : EvE Gen.prog s
        (.bin .lt (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
        (boolVal false) := by
      have hd : decide (((8 : Nat) : Int) < ((8 : Nat) : Int)) = false := by decide
      exact EvE.bin (EvE.var l3) (EvE.const _) (by
        rw [bin_i32_lt]
        simp only [toInt_i32_small (n := 8) (by omega), hd])
    have hb : ExS Gen.prog s
        (.ite (.bin .lt (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
          pass1BodyStmt .brk) .brk s :=
      ExS.ite hcond (truthy_boolVal false) ExS.brk
    refine ⟨s, ?_, l0, l1, l2, l3, ?_, hother, hro⟩
    · simpa [Gen.ni_jpeg_idct_pass1_loop0, pass1BodyStmt, Gen.fid_ni_jpeg_idct_acc_i16] using
        ExS.loop_brk hb
    · simpa using hmem
  | succ n ih =>
    intro y s hyn l0 l1 l2 l3 hro hmem hother
    have hylt : y < 8 := by omega
    have hmib : s.mem ib = some iblk := by rw [hother ib hibtb]; exact hib
    have hbslen : (jpegEncodeI64
        ((jpegIdctTmpList (jpegWords16 iblk 0)).take (u * 8 + y))).length =
        (u * 8 + y) * 8 := by
      rw [jpegEncodeI64_length, List.length_take, jpegIdctTmpList_length]
      rw [Nat.min_eq_left (by omega : u * 8 + y ≤ 64)]
    have hcurlen : (jpegPatch tblk 0
        (jpegEncodeI64 ((jpegIdctTmpList (jpegWords16 iblk 0)).take (u * 8 + y)))).length =
        512 := by
      rw [jpegPatch_length]
      · rw [htblen]
      · rw [hbslen, htblen]
        omega
    obtain ⟨s1, hbody, hl0, hl1, hl2, hl3, hl4, hmem1, hro1⟩ :=
      pass1_body_step ib tb iblk u y hu hylt s l0 l1 l2 l3 hro hmib hiblen _ hmem hcurlen
    have hcond : EvE Gen.prog s
        (.bin .lt (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
        (boolVal true) := by
      have hd : decide (((y : Nat) : Int) < ((8 : Nat) : Int)) = true :=
        decide_eq_true (by omega)
      exact EvE.bin (EvE.var l3) (EvE.const _) (by
        rw [bin_i32_lt]
        simp only [toInt_i32_small (n := 8) (by omega),
          toInt_i32_small (n := y) (by omega), hd])
    have hb : ExS Gen.prog s
        (.ite (.bin .lt (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
          pass1BodyStmt .brk) .normal s1 :=
      ExS.ite hcond (truthy_boolVal true) hbody
    have hl0' : s1.locals 0 = some (.ptr ib 0) := hl0.trans l0
    have hl1' : s1.locals 1 = some (.ptr tb 0) := hl1.trans l1
    have hl2' : s1.locals 2 = some (.int ⟨32, true⟩ u) := hl2.trans l2
    have hl3' : s1.locals 3 = some (.int ⟨32, true⟩ y) := hl3.trans l3
    have hro1' : s1.ro = false := hro1.trans hro
    let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ (y + 1)) }
    have hsinc : ExS Gen.prog s1
        (.set 3 (.cast ⟨32, true⟩
          (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
            (.const (.int ⟨32, true⟩ 1))))) .normal s2 := by
      simpa [s2] using pass_inc3 hylt hl3'
    have l2_0 : s2.locals 0 = some (.ptr ib 0) := by simpa [s2, Locals.upd_ne] using hl0'
    have l2_1 : s2.locals 1 = some (.ptr tb 0) := by simpa [s2, Locals.upd_ne] using hl1'
    have l2_2 : s2.locals 2 = some (.int ⟨32, true⟩ u) := by simpa [s2, Locals.upd_ne] using hl2'
    have l2_3 : s2.locals 3 = some (.int ⟨32, true⟩ (y + 1)) := by simp [s2]
    have hro2 : s2.ro = false := by simpa [s2] using hro1'
    have hword : encodeLE 8 (IntTy.wrap ⟨64, true⟩
        (jpegAshr (jpegIdctAccIn (jpegWords16 iblk 0) u y) 12)) =
        encodeLE 8 (IntTy.wrap ⟨64, true⟩
          ((jpegIdctTmpList (jpegWords16 iblk 0)).getD (u * 8 + y) 0)) := by
      rw [jpegIdctTmpList_getD_uy (jpegWords16 iblk 0) u y hu hylt]
    have htake : jpegEncodeI64
          ((jpegIdctTmpList (jpegWords16 iblk 0)).take (u * 8 + y)) ++
        encodeLE 8 (IntTy.wrap ⟨64, true⟩
          (jpegAshr (jpegIdctAccIn (jpegWords16 iblk 0) u y) 12)) =
        jpegEncodeI64 ((jpegIdctTmpList (jpegWords16 iblk 0)).take (u * 8 + (y + 1))) := by
      rw [hword]
      rw [show u * 8 + (y + 1) = u * 8 + y + 1 by omega]
      exact (jpegEncodeI64_take_succ (jpegIdctTmpList (jpegWords16 iblk 0)) (u * 8 + y)
        (by rw [jpegIdctTmpList_length]; omega)).symm
    have hmem1tb : s1.mem tb = some (jpegPatch (jpegPatch tblk 0
        (jpegEncodeI64 ((jpegIdctTmpList (jpegWords16 iblk 0)).take (u * 8 + y))))
        ((u * 8 + y) * 8)
        (encodeLE 8 (IntTy.wrap ⟨64, true⟩
          (jpegAshr (jpegIdctAccIn (jpegWords16 iblk 0) u y) 12)))) := by
      rw [hmem1, Mem.upd_same]
    have hpatch : jpegPatch (jpegPatch tblk 0
          (jpegEncodeI64 ((jpegIdctTmpList (jpegWords16 iblk 0)).take (u * 8 + y))))
        ((u * 8 + y) * 8)
        (encodeLE 8 (IntTy.wrap ⟨64, true⟩
          (jpegAshr (jpegIdctAccIn (jpegWords16 iblk 0) u y) 12))) =
        jpegPatch tblk 0 (jpegEncodeI64
          ((jpegIdctTmpList (jpegWords16 iblk 0)).take (u * 8 + y)) ++
          encodeLE 8 (IntTy.wrap ⟨64, true⟩
            (jpegAshr (jpegIdctAccIn (jpegWords16 iblk 0) u y) 12))) := by
      rw [← hbslen]
      rw [jpegPatch_zero_append]
    have hmem2tb : s2.mem tb = some (jpegPatch tblk 0
        (jpegEncodeI64 ((jpegIdctTmpList (jpegWords16 iblk 0)).take (u * 8 + (y + 1))))) := by
      dsimp only [s2]
      rw [hmem1tb, hpatch, htake]
    have hother2 : ∀ b, b ≠ tb → s2.mem b = m b := by
      intro b hb
      dsimp [s2]
      rw [hmem1, Mem.upd_ne _ _ hb]
      exact hother b hb
    have hsum1 : (y + 1) + n = 8 := by omega
    obtain ⟨s', hloop, ha0, ha1, ha2, ha3, hmem', hother', hro'⟩ :=
      ih (y + 1) s2 hsum1 l2_0 l2_1 l2_2 l2_3 hro2 hmem2tb hother2
    refine ⟨s', ?_, ha0, ha1, ha2, ha3, hmem', hother', hro'⟩
    simpa [Gen.ni_jpeg_idct_pass1_loop0, pass1BodyStmt, Gen.fid_ni_jpeg_idct_acc_i16] using
      ExS.loop_next hb (Or.inl rfl) hsinc hloop

/-- Increment the `u` counter (local 2). -/
private theorem pass_inc2 {s : State} {k : Nat} (hk : k < 8)
    (l2 : s.locals 2 = some (.int ⟨32, true⟩ k)) :
    ExS Gen.prog s
      (.set 2 (.cast ⟨32, true⟩
        (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2))
          (.const (.int ⟨32, true⟩ 1)))))
      .normal { s with locals := s.locals.upd 2 (.int ⟨32, true⟩ (k + 1)) } := by
  have hc : EvE Gen.prog s (.cast ⟨32, true⟩ (.var 2)) (.int ⟨32, true⟩ k) :=
    EvE.cast (EvE.var l2) (evalCast_i32_id k (by omega))
  have ha := ev_add_i32_small hc (EvE.const (v := .int ⟨32, true⟩ 1))
    (by omega) (by omega) (by omega)
  exact ExS.set (EvE.cast ha (evalCast_i32_id (k + 1) (by omega)))

/-- Execute the outer `u` loop of pass 1. -/
theorem pass1_outer_exs (m : Mem) (ro : Bool) (ib tb : Nat) (iblk tblk : List UInt8)
    (hiblen : iblk.length = 128) (htblen : tblk.length = 512)
    (hibtb : ib ≠ tb) (hib : m ib = some iblk) (htb : m tb = some tblk) :
    ∀ (n u : Nat) (s : State), u + n = 8 →
      s.locals 0 = some (.ptr ib 0) →
      s.locals 1 = some (.ptr tb 0) →
      s.locals 2 = some (.int ⟨32, true⟩ u) →
      s.ro = false →
      s.mem tb = some (jpegPatch tblk 0
        (jpegEncodeI64 ((jpegIdctTmpList (jpegWords16 iblk 0)).take (u * 8)))) →
      (∀ b, b ≠ tb → s.mem b = m b) →
      ∃ s' : State, ExS Gen.prog s Gen.ni_jpeg_idct_pass1_loop1 .normal s' ∧
        s'.locals 0 = some (.ptr ib 0) ∧
        s'.locals 1 = some (.ptr tb 0) ∧
        s'.locals 2 = some (.int ⟨32, true⟩ 8) ∧
        s'.mem tb = some (jpegPatch tblk 0
          (jpegEncodeI64 ((jpegIdctTmpList (jpegWords16 iblk 0)).take 64))) ∧
        (∀ b, b ≠ tb → s'.mem b = m b) ∧ s'.ro = false := by
  intro n
  induction n with
  | zero =>
    intro u s hun l0 l1 l2 hro hmem hother
    have hu8 : u = 8 := by omega
    subst u
    have hcond : EvE Gen.prog s
        (.bin .lt (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8)))
        (boolVal false) := by
      have hd : decide (((8 : Nat) : Int) < ((8 : Nat) : Int)) = false := by decide
      exact EvE.bin (EvE.var l2) (EvE.const _) (by
        rw [bin_i32_lt]
        simp only [toInt_i32_small (n := 8) (by omega), hd])
    have hb : ExS Gen.prog s
        (.ite (.bin .lt (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8)))
          (.seq (.set 3 (.const (.int ⟨32, true⟩ 0))) Gen.ni_jpeg_idct_pass1_loop0)
          .brk) .brk s :=
      ExS.ite hcond (truthy_boolVal false) ExS.brk
    refine ⟨s, ?_, l0, l1, l2, ?_, hother, hro⟩
    · simpa [Gen.ni_jpeg_idct_pass1_loop1, Gen.fid_ni_jpeg_idct_acc_i16, pass1BodyStmt] using
        ExS.loop_brk hb
    · simpa using hmem
  | succ n ih =>
    intro u s hun l0 l1 l2 hro hmem hother
    have hult : u < 8 := by omega
    have hcond : EvE Gen.prog s
        (.bin .lt (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8)))
        (boolVal true) := by
      have hd : decide (((u : Nat) : Int) < ((8 : Nat) : Int)) = true :=
        decide_eq_true (by omega)
      exact EvE.bin (EvE.var l2) (EvE.const _) (by
        rw [bin_i32_lt]
        simp only [toInt_i32_small (n := 8) (by omega),
          toInt_i32_small (n := u) (by omega), hd])
    have hset3 : ExS Gen.prog s (.set 3 (.const (.int ⟨32, true⟩ 0)))
        .normal { s with locals := s.locals.upd 3 (.int ⟨32, true⟩ 0) } :=
      ExS.set (EvE.const (v := .int ⟨32, true⟩ 0))
    let s1 : State := { s with locals := s.locals.upd 3 (.int ⟨32, true⟩ 0) }
    have h1_0 : s1.locals 0 = some (.ptr ib 0) := by simpa [s1, Locals.upd_ne] using l0
    have h1_1 : s1.locals 1 = some (.ptr tb 0) := by simpa [s1, Locals.upd_ne] using l1
    have h1_2 : s1.locals 2 = some (.int ⟨32, true⟩ u) := by simpa [s1, Locals.upd_ne] using l2
    have h1_3 : s1.locals 3 = some (.int ⟨32, true⟩ 0) := by simp [s1]
    have hro1 : s1.ro = false := by simpa [s1] using hro
    have hmem1 : s1.mem tb = some (jpegPatch tblk 0
        (jpegEncodeI64 ((jpegIdctTmpList (jpegWords16 iblk 0)).take (u * 8 + 0)))) := by
      simpa [s1] using hmem
    have hother1 : ∀ b, b ≠ tb → s1.mem b = m b := by
      intro b hb
      simpa [s1] using hother b hb
    obtain ⟨s2, hinner, hs20, hs21, hs22, hs23, hmem2, hother2, hro2⟩ :=
      pass1_inner_exs m ro ib tb iblk tblk hiblen htblen hibtb hib htb u hult
        8 0 s1 rfl h1_0 h1_1 h1_2 h1_3 hro1 hmem1 hother1
    have hb : ExS Gen.prog s
        (.ite (.bin .lt (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8)))
          (.seq (.set 3 (.const (.int ⟨32, true⟩ 0))) Gen.ni_jpeg_idct_pass1_loop0)
          .brk) .normal s2 := by
      exact ExS.ite hcond (truthy_boolVal true)
        (by simpa [s1] using ExS.seq hset3 hinner)
    have hs2_0 : s2.locals 0 = some (.ptr ib 0) := hs20
    have hs2_1 : s2.locals 1 = some (.ptr tb 0) := hs21
    have hs2_2 : s2.locals 2 = some (.int ⟨32, true⟩ u) := hs22
    have hro2' : s2.ro = false := hro2
    let s3 : State := { s2 with locals := s2.locals.upd 2 (.int ⟨32, true⟩ (u + 1)) }
    have hsinc : ExS Gen.prog s2
        (.set 2 (.cast ⟨32, true⟩
          (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2))
            (.const (.int ⟨32, true⟩ 1))))) .normal s3 := by
      simpa [s3] using pass_inc2 hult hs2_2
    have h3_0 : s3.locals 0 = some (.ptr ib 0) := by simpa [s3, Locals.upd_ne] using hs2_0
    have h3_1 : s3.locals 1 = some (.ptr tb 0) := by simpa [s3, Locals.upd_ne] using hs2_1
    have h3_2 : s3.locals 2 = some (.int ⟨32, true⟩ (u + 1)) := by simp [s3]
    have hro3 : s3.ro = false := by simpa [s3] using hro2'
    have hmem3 : s3.mem tb = some (jpegPatch tblk 0
        (jpegEncodeI64 ((jpegIdctTmpList (jpegWords16 iblk 0)).take ((u + 1) * 8)))) := by
      dsimp only [s3]
      rw [show (u + 1) * 8 = u * 8 + 8 by omega]
      rw [hmem2]
    have hother3 : ∀ b, b ≠ tb → s3.mem b = m b := by
      intro b hb
      simpa [s3] using hother2 b hb
    have hsum1 : (u + 1) + n = 8 := by omega
    obtain ⟨s', hloop, ha0, ha1, ha2, hmem', hother', hro'⟩ :=
      ih (u + 1) s3 hsum1 h3_0 h3_1 h3_2 hro3 hmem3 hother3
    refine ⟨s', ?_, ha0, ha1, ha2, hmem', hother', hro'⟩
    simpa [Gen.ni_jpeg_idct_pass1_loop1, Gen.fid_ni_jpeg_idct_acc_i16,
      pass1BodyStmt, Gen.ni_jpeg_idct_pass1_loop0] using
      ExS.loop_next hb (Or.inl rfl) hsinc hloop

/-- The complete first pass writes the encoded temporary block. -/
theorem ni_jpeg_idct_pass1_exs (m : Mem) (ro : Bool) (ib tb : Nat) (iblk tblk : List UInt8)
    (hiblen : iblk.length = 128) (htblen : tblk.length = 512) (hibtb : ib ≠ tb)
    (hib : m ib = some iblk) (htb : m tb = some tblk) (hro : ro = false) :
    ∃ s' : State,
      ExS Gen.prog
        ⟨frameLocals [0, 1] [.ptr ib 0, .ptr tb 0], m, ro⟩
        Gen.ni_jpeg_idct_pass1.body .normal s' ∧
      s'.mem = Mem.upd m tb (jpegEncodeI64 (jpegIdctTmpList (jpegWords16 iblk 0))) ∧
      (∀ b, b ≠ tb → s'.mem b = m b) ∧ s'.ro = ro := by
  let xs : List Int := jpegIdctTmpList (jpegWords16 iblk 0)
  let s0 : State := ⟨frameLocals [0, 1] [.ptr ib 0, .ptr tb 0], m, ro⟩
  have hset2 : ExS Gen.prog s0 (.set 2 (.const (.int ⟨32, true⟩ 0)))
      .normal { s0 with locals := s0.locals.upd 2 (.int ⟨32, true⟩ 0) } :=
    ExS.set (EvE.const (v := .int ⟨32, true⟩ 0))
  let s1 : State := { s0 with locals := s0.locals.upd 2 (.int ⟨32, true⟩ 0) }
  have h1_0 : s1.locals 0 = some (.ptr ib 0) := by rfl
  have h1_1 : s1.locals 1 = some (.ptr tb 0) := by rfl
  have h1_2 : s1.locals 2 = some (.int ⟨32, true⟩ 0) := by simp [s1]
  have hro1 : s1.ro = false := by simpa [s1, s0] using hro
  have hmem1 : s1.mem tb = some (jpegPatch tblk 0 (jpegEncodeI64 (xs.take (0 * 8)))) := by
    simp [s1, s0, xs, htb, jpegPatch, jpegEncodeI64]
  have hother1 : ∀ b, b ≠ tb → s1.mem b = m b := by
    intro b hb
    simp [s1, s0, Mem.upd_ne, hb]
  obtain ⟨s2, hloop, ha0, ha1, ha2, hmem2, hother2, hro2⟩ :=
    pass1_outer_exs m ro ib tb iblk tblk hiblen htblen hibtb hib htb
      8 0 s1 rfl h1_0 h1_1 h1_2 hro1 hmem1 hother1
  have hxs : xs.length = 64 := by simp [xs, jpegIdctTmpList_length]
  have hfull : xs.take 64 = xs := by
    exact List.take_of_length_le (by rw [hxs])
  have hmem2' : s2.mem tb = some (jpegPatch tblk 0 (jpegEncodeI64 (xs.take 64))) := by
    simpa [xs] using hmem2
  have hpatchlen : (jpegEncodeI64 xs).length = tblk.length := by
    rw [jpegEncodeI64_length, htblen, hxs]
  refine ⟨s2, ?_, ?_, ?_, ?_⟩
  · simpa [Gen.ni_jpeg_idct_pass1, s1] using ExS.seq hset2 hloop
  · funext b
    by_cases hb : b = tb
    · subst b
      rw [hmem2', hfull, jpegPatch_zero_full tblk (jpegEncodeI64 xs) hpatchlen]
      simp [xs]
    · rw [hother2 b hb]
      simp [Mem.upd_ne, hb, xs]
  · intro b hb
    exact hother2 b hb
  · exact hro2.trans hro.symm

/-! ### Second pass -/

/-- The body of one `(y, x)` iteration of pass 2. -/
private def pass2BodyStmt : Stmt :=
  .seq
    (.set 4 (.call Gen.fid_ni_jpeg_idct_acc_i64 [(.var 0), (.var 2), (.var 3)]))
    (.store (.int ⟨8, false⟩)
      (.index (.var 1)
        (.bin .add (some ⟨32, true⟩)
          (.bin .mul (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8))) (.var 3)) 1)
      (.call Gen.fid_ni_jpeg_idct_finish [(.var 4)]))

private theorem pass2_body_step (tt ob : Nat) (tblk : List UInt8) (inp : List Int)
    (y x : Nat) (hy : y < 8) (hx : x < 8)
    (s : State)
    (l0 : s.locals 0 = some (.ptr tt 0)) (l1 : s.locals 1 = some (.ptr ob 0))
    (l2 : s.locals 2 = some (.int ⟨32, true⟩ y))
    (l3 : s.locals 3 = some (.int ⟨32, true⟩ x))
    (hro : s.ro = false)
    (htm : s.mem tt = some tblk) (htblen : tblk.length = 512)
    (htmp : jpegWords64 tblk 0 = jpegIdctTmpList inp)
    (haccball : ∀ j, j < 64 → -((2 : Int) ^ 30) ≤
      (jpegWords64 tblk 0).getD j 0 ∧
      (jpegWords64 tblk 0).getD j 0 ≤ (2 : Int) ^ 30)
    (cur : List UInt8) (hmob : s.mem ob = some cur) (hcurlen : cur.length = 64) :
    ∃ s' : State, ExS Gen.prog s pass2BodyStmt .normal s' ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 3 = s.locals 3 ∧
      s'.locals 4 = some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
        (jpegIdctAccTmp (jpegIdctTmpList inp) y x))) ∧
      s'.mem = Mem.upd s.mem ob (jpegPatch cur (y * 8 + x)
        (encodeLE 1 (jpegIdctFinish (jpegIdctAccTmp (jpegIdctTmpList inp) y x)).toNat)) ∧
      s'.ro = s.ro := by
  let acc : Int := jpegIdctAccTmp (jpegWords64 tblk 0) y x
  have haccb : ∀ k, k < 8 → -((2 : Int) ^ 30) ≤
      (jpegWords64 tblk 0).getD (k * 8 + y) 0 ∧
      (jpegWords64 tblk 0).getD (k * 8 + y) 0 ≤ (2 : Int) ^ 30 := by
    intro k hk
    exact haccball (k * 8 + y) (by omega)
  have hacctmp : acc = jpegIdctAccTmp (jpegIdctTmpList inp) y x := by dsimp [acc]; rw [htmp]
  have haccbnd := jpegIdctAccTmp_bound (jpegWords64 tblk 0) y x hy hx haccball
  have hacc64a : -(9223372036854775808 : Int) ≤ acc := by dsimp [acc]; nlinarith [haccbnd.1]
  have hacc64b : acc ≤ 9223372036854775807 := by dsimp [acc]; nlinarith [haccbnd.2]
  obtain ⟨sc, hcall, hmemc, hroc⟩ :=
    ni_jpeg_idct_acc_i64_at_exs s.mem true tt tblk y x hy hx htm
      (by intro k hk; omega) haccb
  have hvcall : EvE Gen.prog s
      (.call Gen.fid_ni_jpeg_idct_acc_i64 [(.var 0), (.var 2), (.var 3)])
      (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ acc)) := by
    refine EvE.call (vs := [.ptr tt 0, .int ⟨32, true⟩ y, .int ⟨32, true⟩ x])
      (s' := sc) ?_ rfl rfl ?_
    · exact EvArgs.cons (EvE.var l0)
        (EvArgs.cons (EvE.var l2) (EvArgs.cons (EvE.var l3) EvArgs.nil))
    · simpa [Gen.ni_jpeg_idct_acc_i64, acc] using hcall
  have hcallst : ExS Gen.prog s
      (.set 4 (.call Gen.fid_ni_jpeg_idct_acc_i64 [(.var 0), (.var 2), (.var 3)]))
      .normal { s with locals := s.locals.upd 4 (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ acc)) } :=
    ExS.set hvcall
  let s1 : State := { s with locals := s.locals.upd 4 (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ acc)) }
  have l1_0 : s1.locals 0 = some (.ptr tt 0) := by simpa [s1, Locals.upd_ne] using l0
  have l1_1 : s1.locals 1 = some (.ptr ob 0) := by simpa [s1, Locals.upd_ne] using l1
  have l1_2 : s1.locals 2 = some (.int ⟨32, true⟩ y) := by simpa [s1, Locals.upd_ne] using l2
  have l1_3 : s1.locals 3 = some (.int ⟨32, true⟩ x) := by simpa [s1, Locals.upd_ne] using l3
  have l1_4 : s1.locals 4 = some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ acc)) := by simp [s1]
  let srep : Nat := IntTy.wrap ⟨64, true⟩ acc
  have hsrep : srep < (2 : Nat) ^ 64 := by
    dsimp [srep]
    simpa [show (2 : Nat) ^ 64 = 18446744073709551616 by norm_num] using (wrap_i64_lt acc)
  have htoi : IntTy.toInt ⟨64, true⟩ srep = acc := by
    dsimp [srep]
    exact toInt_wrap_i64 hacc64a hacc64b
  obtain ⟨sf, hfin, hmemf, hrof⟩ :=
    ni_jpeg_idct_finish_exs s1.mem true srep hsrep (by
      rw [htoi]
      exact ⟨by nlinarith [haccbnd.1], by nlinarith [haccbnd.2]⟩)
  have hvfin : EvE Gen.prog s1 (.call Gen.fid_ni_jpeg_idct_finish [(.var 4)])
      (.int ⟨8, false⟩ (jpegIdctFinish (jpegIdctAccTmp (jpegIdctTmpList inp) y x)).toNat) := by
    refine EvE.call (vs := [.int ⟨64, true⟩ srep]) (s' := sf) ?_ rfl rfl ?_
    · exact EvArgs.cons (EvE.var l1_4) EvArgs.nil
    · simpa [Gen.ni_jpeg_idct_finish, htoi, hacctmp] using hfin
  have hidx : EvE Gen.prog s1
      (.bin .add (some ⟨32, true⟩)
        (.bin .mul (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8))) (.var 3))
      (.int ⟨32, true⟩ (y * 8 + x)) := by
    have hmul := ev_mul_i32_small (EvE.var l1_2) (EvE.const (v := .int ⟨32, true⟩ 8))
      (by omega) (by omega) (by omega)
    exact ev_add_i32_small hmul (EvE.var l1_3) (by omega) (by omega) (by omega)
  have haddr : EvE Gen.prog s1
      (.index (.var 1)
        (.bin .add (some ⟨32, true⟩)
          (.bin .mul (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8))) (.var 3)) 1)
      (.ptr ob (y * 8 + x)) := by
    have hltidx : y * 8 + x < 2147483648 := by omega
    have hbndidx : 0 + (y * 8 + x) * 1 ≤ cur.length := by rw [hcurlen]; omega
    simpa only [zero_add] using
      ib_index_ptr1 (EvE.var l1_1) hidx (by simpa [s1] using hmob) hltidx (by simpa using hbndidx)
  have hstore : ExS Gen.prog s1
      (.store (.int ⟨8, false⟩)
        (.index (.var 1)
          (.bin .add (some ⟨32, true⟩)
            (.bin .mul (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8))) (.var 3)) 1)
        (.call Gen.fid_ni_jpeg_idct_finish [(.var 4)]))
      .normal { s1 with mem := Mem.upd s1.mem ob (jpegPatch cur (y * 8 + x)
        (encodeLE 1 (jpegIdctFinish (jpegIdctAccTmp (jpegIdctTmpList inp) y x)).toNat)) } := by
    apply ExS.store haddr hvfin (by simpa [s1] using hro)
    exact store_u8_patch (by simpa [s1] using hmob) (by omega)
  refine ⟨{ s1 with mem := Mem.upd s1.mem ob (jpegPatch cur (y * 8 + x)
      (encodeLE 1 (jpegIdctFinish (jpegIdctAccTmp (jpegIdctTmpList inp) y x)).toNat)) }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq hcallst hstore
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [s1, hacctmp, acc]
  · simp [s1]
  · rfl

/-- Execute the inner `x` loop of pass 2. -/
theorem pass2_inner_exs (m : Mem) (ro : Bool) (tt ob : Nat) (tblk oblk : List UInt8)
    (htblen : tblk.length = 512) (oblen : oblk.length = 64) (httob : tt ≠ ob)
    (htm : m tt = some tblk) (hob : m ob = some oblk)
    (inp : List Int) (hin : ∀ j, j < 64 → -(32768 : Int) ≤ inp.getD j 0 ∧
      inp.getD j 0 ≤ 32767)
    (htmp : jpegWords64 tblk 0 = jpegIdctTmpList inp)
    (y : Nat) (hy : y < 8) :
    ∀ (n x : Nat) (s : State), x + n = 8 →
      s.locals 0 = some (.ptr tt 0) →
      s.locals 1 = some (.ptr ob 0) →
      s.locals 2 = some (.int ⟨32, true⟩ y) →
      s.locals 3 = some (.int ⟨32, true⟩ x) →
      s.ro = false →
      s.mem ob = some (jpegPatch oblk 0 ((jpegIdct inp).take (y * 8 + x))) →
      (∀ b, b ≠ ob → s.mem b = m b) →
      ∃ s' : State, ExS Gen.prog s Gen.ni_jpeg_idct_pass2_loop0 .normal s' ∧
        s'.locals 0 = some (.ptr tt 0) ∧
        s'.locals 1 = some (.ptr ob 0) ∧
        s'.locals 2 = some (.int ⟨32, true⟩ y) ∧
        s'.locals 3 = some (.int ⟨32, true⟩ 8) ∧
        s'.mem ob = some (jpegPatch oblk 0 ((jpegIdct inp).take (y * 8 + 8))) ∧
        (∀ b, b ≠ ob → s'.mem b = m b) ∧ s'.ro = false := by
  intro n
  induction n with
  | zero =>
    intro x s hxn l0 l1 l2 l3 hro hmem hother
    have hx8 : x = 8 := by omega
    subst x
    have hcond : EvE Gen.prog s
        (.bin .lt (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
        (boolVal false) := by
      have hd : decide (((8 : Nat) : Int) < ((8 : Nat) : Int)) = false := by decide
      exact EvE.bin (EvE.var l3) (EvE.const _) (by
        rw [bin_i32_lt]
        simp only [toInt_i32_small (n := 8) (by omega), hd])
    have hb : ExS Gen.prog s
        (.ite (.bin .lt (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
          pass2BodyStmt .brk) .brk s :=
      ExS.ite hcond (truthy_boolVal false) ExS.brk
    refine ⟨s, ?_, l0, l1, l2, l3, ?_, hother, hro⟩
    · simpa [Gen.ni_jpeg_idct_pass2_loop0, pass2BodyStmt, Gen.fid_ni_jpeg_idct_acc_i64,
        Gen.fid_ni_jpeg_idct_finish] using ExS.loop_brk hb
    · simpa using hmem
  | succ n ih =>
    intro x s hxn l0 l1 l2 l3 hro hmem hother
    have hxlt : x < 8 := by omega
    have hmtt : s.mem tt = some tblk := by rw [hother tt httob]; exact htm
    have haccball : ∀ j, j < 64 → -((2 : Int) ^ 30) ≤
        (jpegWords64 tblk 0).getD j 0 ∧
        (jpegWords64 tblk 0).getD j 0 ≤ (2 : Int) ^ 30 := by
      intro j hj
      rw [htmp]
      exact jpegIdctTmpList_bound inp hin j hj
    have hblen : ((jpegIdct inp).take (y * 8 + x)).length = y * 8 + x := by
      rw [List.length_take, jpegIdct_length]
      rw [Nat.min_eq_left (by omega : y * 8 + x ≤ 64)]
    have hcurlen : (jpegPatch oblk 0 ((jpegIdct inp).take (y * 8 + x))).length = 64 := by
      rw [jpegPatch_length]
      · rw [oblen]
      · rw [hblen]
        omega
    obtain ⟨s1, hbody, hl0, hl1, hl2, hl3, hl4, hmem1, hro1⟩ :=
      pass2_body_step tt ob tblk inp y x hy hxlt s l0 l1 l2 l3 hro hmtt htblen htmp
        haccball _ hmem hcurlen
    have hcond : EvE Gen.prog s
        (.bin .lt (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
        (boolVal true) := by
      have hd : decide (((x : Nat) : Int) < ((8 : Nat) : Int)) = true :=
        decide_eq_true (by omega)
      exact EvE.bin (EvE.var l3) (EvE.const _) (by
        rw [bin_i32_lt]
        simp only [toInt_i32_small (n := 8) (by omega),
          toInt_i32_small (n := x) (by omega), hd])
    have hb : ExS Gen.prog s
        (.ite (.bin .lt (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
          pass2BodyStmt .brk) .normal s1 :=
      ExS.ite hcond (truthy_boolVal true) hbody
    have hl0' : s1.locals 0 = some (.ptr tt 0) := hl0.trans l0
    have hl1' : s1.locals 1 = some (.ptr ob 0) := hl1.trans l1
    have hl2' : s1.locals 2 = some (.int ⟨32, true⟩ y) := hl2.trans l2
    have hl3' : s1.locals 3 = some (.int ⟨32, true⟩ x) := hl3.trans l3
    have hro1' : s1.ro = false := hro1.trans hro
    let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ (x + 1)) }
    have hsinc : ExS Gen.prog s1
        (.set 3 (.cast ⟨32, true⟩
          (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
            (.const (.int ⟨32, true⟩ 1))))) .normal s2 := by
      simpa [s2] using pass_inc3 hxlt hl3'
    have l2_0 : s2.locals 0 = some (.ptr tt 0) := by simpa [s2, Locals.upd_ne] using hl0'
    have l2_1 : s2.locals 1 = some (.ptr ob 0) := by simpa [s2, Locals.upd_ne] using hl1'
    have l2_2 : s2.locals 2 = some (.int ⟨32, true⟩ y) := by simpa [s2, Locals.upd_ne] using hl2'
    have l2_3 : s2.locals 3 = some (.int ⟨32, true⟩ (x + 1)) := by simp [s2]
    have hro2 : s2.ro = false := by simpa [s2] using hro1'
    have hword : encodeLE 1 (jpegIdctFinish (jpegIdctAccTmp (jpegIdctTmpList inp) y x)).toNat =
        [((jpegIdct inp).getD (y * 8 + x) 0)] := by
      have hk : y * 8 + x < 64 := by omega
      rw [jpegIdct_getD inp (y * 8 + x) hk]
      have hdiv : (y * 8 + x) / 8 = y := by omega
      have hmod : (y * 8 + x) % 8 = x := by omega
      rw [hdiv, hmod]
      rw [encodeLE_one_u8]
    have htake : (jpegIdct inp).take (y * 8 + x) ++
        encodeLE 1 (jpegIdctFinish (jpegIdctAccTmp (jpegIdctTmpList inp) y x)).toNat =
        (jpegIdct inp).take (y * 8 + (x + 1)) := by
      rw [hword]
      rw [show y * 8 + (x + 1) = y * 8 + x + 1 by omega]
      exact (u8_take_succ_getD (jpegIdct inp) (y * 8 + x) (by rw [jpegIdct_length]; omega)).symm
    have hmem1tb : s1.mem ob = some (jpegPatch (jpegPatch oblk 0
        ((jpegIdct inp).take (y * 8 + x))) (y * 8 + x)
        (encodeLE 1 (jpegIdctFinish (jpegIdctAccTmp (jpegIdctTmpList inp) y x)).toNat)) := by
      rw [hmem1, Mem.upd_same]
    have hpatch : jpegPatch (jpegPatch oblk 0 ((jpegIdct inp).take (y * 8 + x)))
        (y * 8 + x)
        (encodeLE 1 (jpegIdctFinish (jpegIdctAccTmp (jpegIdctTmpList inp) y x)).toNat) =
        jpegPatch oblk 0 ((jpegIdct inp).take (y * 8 + x) ++
          encodeLE 1 (jpegIdctFinish (jpegIdctAccTmp (jpegIdctTmpList inp) y x)).toNat) := by
      exact jpegPatch_zero_append_at oblk ((jpegIdct inp).take (y * 8 + x))
        (encodeLE 1 (jpegIdctFinish (jpegIdctAccTmp (jpegIdctTmpList inp) y x)).toNat)
        (y * 8 + x) hblen
    have hmem2tb : s2.mem ob = some (jpegPatch oblk 0
        ((jpegIdct inp).take (y * 8 + (x + 1)))) := by
      dsimp only [s2]
      rw [hmem1tb, hpatch, htake]
    have hother2 : ∀ b, b ≠ ob → s2.mem b = m b := by
      intro b hb
      dsimp [s2]
      rw [hmem1, Mem.upd_ne _ _ hb]
      exact hother b hb
    have hsum1 : (x + 1) + n = 8 := by omega
    obtain ⟨s', hloop, ha0, ha1, ha2, hmem', hother', hro'⟩ :=
      ih (x + 1) s2 hsum1 l2_0 l2_1 l2_2 l2_3 hro2 hmem2tb hother2
    refine ⟨s', ?_, ha0, ha1, ha2, hmem', hother', hro'⟩
    simpa [Gen.ni_jpeg_idct_pass2_loop0, pass2BodyStmt, Gen.fid_ni_jpeg_idct_acc_i64,
      Gen.fid_ni_jpeg_idct_finish] using ExS.loop_next hb (Or.inl rfl) hsinc hloop

/-- Execute the outer `y` loop of pass 2. -/
theorem pass2_outer_exs (m : Mem) (ro : Bool) (tt ob : Nat) (tblk oblk : List UInt8)
    (htblen : tblk.length = 512) (oblen : oblk.length = 64) (httob : tt ≠ ob)
    (htm : m tt = some tblk) (hob : m ob = some oblk)
    (inp : List Int) (hin : ∀ j, j < 64 → -(32768 : Int) ≤ inp.getD j 0 ∧
      inp.getD j 0 ≤ 32767)
    (htmp : jpegWords64 tblk 0 = jpegIdctTmpList inp) :
    ∀ (n y : Nat) (s : State), y + n = 8 →
      s.locals 0 = some (.ptr tt 0) →
      s.locals 1 = some (.ptr ob 0) →
      s.locals 2 = some (.int ⟨32, true⟩ y) →
      s.ro = false →
      s.mem ob = some (jpegPatch oblk 0 ((jpegIdct inp).take (y * 8))) →
      (∀ b, b ≠ ob → s.mem b = m b) →
      ∃ s' : State, ExS Gen.prog s Gen.ni_jpeg_idct_pass2_loop1 .normal s' ∧
        s'.locals 0 = some (.ptr tt 0) ∧
        s'.locals 1 = some (.ptr ob 0) ∧
        s'.locals 2 = some (.int ⟨32, true⟩ 8) ∧
        s'.mem ob = some (jpegPatch oblk 0 ((jpegIdct inp).take 64)) ∧
        (∀ b, b ≠ ob → s'.mem b = m b) ∧ s'.ro = false := by
  intro n
  induction n with
  | zero =>
    intro y s hun l0 l1 l2 hro hmem hother
    have hy8 : y = 8 := by omega
    subst y
    have hcond : EvE Gen.prog s
        (.bin .lt (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8)))
        (boolVal false) := by
      have hd : decide (((8 : Nat) : Int) < ((8 : Nat) : Int)) = false := by decide
      exact EvE.bin (EvE.var l2) (EvE.const _) (by
        rw [bin_i32_lt]
        simp only [toInt_i32_small (n := 8) (by omega), hd])
    have hb : ExS Gen.prog s
        (.ite (.bin .lt (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8)))
          (.seq (.set 3 (.const (.int ⟨32, true⟩ 0))) Gen.ni_jpeg_idct_pass2_loop0)
          .brk) .brk s :=
      ExS.ite hcond (truthy_boolVal false) ExS.brk
    refine ⟨s, ?_, l0, l1, l2, ?_, hother, hro⟩
    · simpa [Gen.ni_jpeg_idct_pass2_loop1, Gen.fid_ni_jpeg_idct_acc_i64,
        Gen.fid_ni_jpeg_idct_finish, pass2BodyStmt, Gen.ni_jpeg_idct_pass2_loop0] using
        ExS.loop_brk hb
    · simpa using hmem
  | succ n ih =>
    intro y s hun l0 l1 l2 hro hmem hother
    have hylt : y < 8 := by omega
    have hcond : EvE Gen.prog s
        (.bin .lt (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8)))
        (boolVal true) := by
      have hd : decide (((y : Nat) : Int) < ((8 : Nat) : Int)) = true :=
        decide_eq_true (by omega)
      exact EvE.bin (EvE.var l2) (EvE.const _) (by
        rw [bin_i32_lt]
        simp only [toInt_i32_small (n := 8) (by omega),
          toInt_i32_small (n := y) (by omega), hd])
    have hset3 : ExS Gen.prog s (.set 3 (.const (.int ⟨32, true⟩ 0)))
        .normal { s with locals := s.locals.upd 3 (.int ⟨32, true⟩ 0) } :=
      ExS.set (EvE.const (v := .int ⟨32, true⟩ 0))
    let s1 : State := { s with locals := s.locals.upd 3 (.int ⟨32, true⟩ 0) }
    have h1_0 : s1.locals 0 = some (.ptr tt 0) := by simpa [s1, Locals.upd_ne] using l0
    have h1_1 : s1.locals 1 = some (.ptr ob 0) := by simpa [s1, Locals.upd_ne] using l1
    have h1_2 : s1.locals 2 = some (.int ⟨32, true⟩ y) := by simpa [s1, Locals.upd_ne] using l2
    have h1_3 : s1.locals 3 = some (.int ⟨32, true⟩ 0) := by simp [s1]
    have hro1 : s1.ro = false := by simpa [s1] using hro
    have hmem1 : s1.mem ob = some (jpegPatch oblk 0 ((jpegIdct inp).take (y * 8 + 0))) := by
      simpa [s1] using hmem
    have hother1 : ∀ b, b ≠ ob → s1.mem b = m b := by
      intro b hb
      simpa [s1] using hother b hb
    obtain ⟨s2, hinner, hs20, hs21, hs22, hs23, hmem2, hother2, hro2⟩ :=
      pass2_inner_exs m ro tt ob tblk oblk htblen oblen httob htm hob inp hin htmp
        y hylt 8 0 s1 rfl h1_0 h1_1 h1_2 h1_3 hro1 hmem1 hother1
    have hb : ExS Gen.prog s
        (.ite (.bin .lt (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 8)))
          (.seq (.set 3 (.const (.int ⟨32, true⟩ 0))) Gen.ni_jpeg_idct_pass2_loop0)
          .brk) .normal s2 := by
      exact ExS.ite hcond (truthy_boolVal true)
        (by simpa [s1] using ExS.seq hset3 hinner)
    have hs2_0 : s2.locals 0 = some (.ptr tt 0) := hs20
    have hs2_1 : s2.locals 1 = some (.ptr ob 0) := hs21
    have hs2_2 : s2.locals 2 = some (.int ⟨32, true⟩ y) := hs22
    let s3 : State := { s2 with locals := s2.locals.upd 2 (.int ⟨32, true⟩ (y + 1)) }
    have hsinc : ExS Gen.prog s2
        (.set 2 (.cast ⟨32, true⟩
          (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2))
            (.const (.int ⟨32, true⟩ 1))))) .normal s3 := by
      simpa [s3] using pass_inc2 hylt hs2_2
    have h3_0 : s3.locals 0 = some (.ptr tt 0) := by simpa [s3, Locals.upd_ne] using hs2_0
    have h3_1 : s3.locals 1 = some (.ptr ob 0) := by simpa [s3, Locals.upd_ne] using hs2_1
    have h3_2 : s3.locals 2 = some (.int ⟨32, true⟩ (y + 1)) := by simp [s3]
    have hro3 : s3.ro = false := by simpa [s3] using hro2
    have hmem3 : s3.mem ob = some (jpegPatch oblk 0
        ((jpegIdct inp).take ((y + 1) * 8))) := by
      dsimp only [s3]
      rw [show (y + 1) * 8 = y * 8 + 8 by omega]
      rw [hmem2]
    have hother3 : ∀ b, b ≠ ob → s3.mem b = m b := by
      intro b hb
      simpa [s3] using hother2 b hb
    have hsum1 : (y + 1) + n = 8 := by omega
    obtain ⟨s', hloop, ha0, ha1, ha2, hmem', hother', hro'⟩ :=
      ih (y + 1) s3 hsum1 h3_0 h3_1 h3_2 hro3 hmem3 hother3
    refine ⟨s', ?_, ha0, ha1, ha2, hmem', hother', hro'⟩
    simpa [Gen.ni_jpeg_idct_pass2_loop1, Gen.fid_ni_jpeg_idct_acc_i64,
      Gen.fid_ni_jpeg_idct_finish, pass2BodyStmt, Gen.ni_jpeg_idct_pass2_loop0] using
      ExS.loop_next hb (Or.inl rfl) hsinc hloop

/-- The complete second pass writes the IDCT output block. -/
theorem ni_jpeg_idct_pass2_exs (m : Mem) (ro : Bool) (tt ob : Nat) (tblk oblk : List UInt8)
    (htblen : tblk.length = 512) (oblen : oblk.length = 64) (httob : tt ≠ ob)
    (htm : m tt = some tblk) (hob : m ob = some oblk)
    (inp : List Int) (hin : ∀ j, j < 64 → -(32768 : Int) ≤ inp.getD j 0 ∧
      inp.getD j 0 ≤ 32767)
    (htmp : jpegWords64 tblk 0 = jpegIdctTmpList inp) (hro : ro = false) :
    ∃ s' : State,
      ExS Gen.prog
        ⟨frameLocals [0, 1] [.ptr tt 0, .ptr ob 0], m, ro⟩
        Gen.ni_jpeg_idct_pass2.body .normal s' ∧
      s'.mem = Mem.upd m ob (jpegIdct inp) ∧
      (∀ b, b ≠ ob → s'.mem b = m b) ∧ s'.ro = ro := by
  let s0 : State := ⟨frameLocals [0, 1] [.ptr tt 0, .ptr ob 0], m, ro⟩
  have hset2 : ExS Gen.prog s0 (.set 2 (.const (.int ⟨32, true⟩ 0)))
      .normal { s0 with locals := s0.locals.upd 2 (.int ⟨32, true⟩ 0) } :=
    ExS.set (EvE.const (v := .int ⟨32, true⟩ 0))
  let s1 : State := { s0 with locals := s0.locals.upd 2 (.int ⟨32, true⟩ 0) }
  have h1_0 : s1.locals 0 = some (.ptr tt 0) := by rfl
  have h1_1 : s1.locals 1 = some (.ptr ob 0) := by rfl
  have h1_2 : s1.locals 2 = some (.int ⟨32, true⟩ 0) := by simp [s1]
  have hro1 : s1.ro = false := by simpa [s1, s0] using hro
  have hmem1 : s1.mem ob = some (jpegPatch oblk 0 ((jpegIdct inp).take (0 * 8))) := by
    simp [s1, s0, hob, jpegPatch, jpegIdct]
  have hother1 : ∀ b, b ≠ ob → s1.mem b = m b := by
    intro b hb
    simp [s1, s0, Mem.upd_ne, hb]
  obtain ⟨s2, hloop, ha0, ha1, ha2, hmem2, hother2, hro2⟩ :=
    pass2_outer_exs m ro tt ob tblk oblk htblen oblen httob htm hob inp hin htmp
      8 0 s1 rfl h1_0 h1_1 h1_2 hro1 hmem1 hother1
  have hfull : (jpegIdct inp).take 64 = jpegIdct inp := by
    exact List.take_of_length_le (by rw [jpegIdct_length])
  have hmem2' : s2.mem ob = some (jpegPatch oblk 0 ((jpegIdct inp).take 64)) := by
    simpa using hmem2
  have hpatchlen : (jpegIdct inp).length = oblk.length := by
    rw [jpegIdct_length, oblen]
  refine ⟨s2, ?_, ?_, ?_, ?_⟩
  · simpa [Gen.ni_jpeg_idct_pass2, s1] using ExS.seq hset2 hloop
  · funext b
    by_cases hb : b = ob
    · subst b
      rw [hmem2', hfull, jpegPatch_zero_full oblk (jpegIdct inp) hpatchlen]
      simp [Mem.upd_same]
    · rw [hother2 b hb]
      simp [Mem.upd_ne, hb]
  · intro b hb
    exact hother2 b hb
  · exact hro2.trans hro.symm

/-- The complete block: pass 1 followed by pass 2. -/
theorem ni_jpeg_idct_block_exs (m : Mem) (ro : Bool) (ib ob tb : Nat)
    (iblk oblk tblk : List UInt8)
    (hiblen : iblk.length = 128) (oblen : oblk.length = 64) (htblen : tblk.length = 512)
    (hibob : ib ≠ ob) (hibtb : ib ≠ tb) (hobtb : ob ≠ tb)
    (hib : m ib = some iblk) (hob : m ob = some oblk) (htb : m tb = some tblk)
    (hro : ro = false) :
    ∃ s' : State,
      ExS Gen.prog
        ⟨frameLocals [0, 1, 2] [.ptr ib 0, .ptr ob 0, .ptr tb 0], m, ro⟩
        Gen.ni_jpeg_idct_block.body .normal s' ∧
      s'.mem = Mem.upd (Mem.upd m tb (jpegEncodeI64 (jpegIdctTmpList (jpegWords16 iblk 0))))
        ob (jpegIdct (jpegWords16 iblk 0)) ∧ s'.ro = ro := by
  let inp : List Int := jpegWords16 iblk 0
  let tmp : List Int := jpegIdctTmpList inp
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr ib 0, .ptr ob 0, .ptr tb 0], m, ro⟩
  have l0 : s0.locals 0 = some (.ptr ib 0) := by rfl
  have l1 : s0.locals 1 = some (.ptr ob 0) := by rfl
  have l2 : s0.locals 2 = some (.ptr tb 0) := by rfl
  have hin : ∀ j, j < 64 → -(32768 : Int) ≤ inp.getD j 0 ∧ inp.getD j 0 ≤ 32767 := by
    simpa [inp] using jpegWords16_bound_of_length iblk hiblen
  have htlen : tmp.length = 64 := by simp [tmp, jpegIdctTmpList_length]
  have htbound : ∀ j, j < 64 → -(2 : Int) ^ 63 ≤ tmp.getD j 0 ∧
      tmp.getD j 0 ≤ (2 : Int) ^ 63 - 1 := by
    intro j hj
    have hb := jpegIdctTmpList_bound inp hin j hj
    constructor <;> nlinarith [hb.1, hb.2]
  have htmpdecode : jpegWords64 (jpegEncodeI64 tmp) 0 = jpegIdctTmpList inp := by
    simpa [tmp] using jpegWords64_encodeI64 tmp htlen htbound
  obtain ⟨sf1, hf1, hmemf1, hotherf1, hrof1⟩ :=
    ni_jpeg_idct_pass1_exs s0.mem ro ib tb iblk tblk hiblen htblen hibtb
      (by simpa [s0] using hib) (by simpa [s0] using htb) (by simpa [s0] using hro)
  have hcall1body : ExS Gen.prog
      ⟨frameLocals Gen.ni_jpeg_idct_pass1.params [.ptr ib 0, .ptr tb 0], s0.mem, s0.ro⟩
      Gen.ni_jpeg_idct_pass1.body .normal sf1 := by
    simpa [Gen.ni_jpeg_idct_pass1, s0] using hf1
  have hcall1 : ExS Gen.prog s0
      (.call none Gen.fid_ni_jpeg_idct_pass1 [(.var 0), (.var 2)]) .normal
      { s0 with mem := Mem.upd m tb (jpegEncodeI64 tmp) } := by
    simpa [hmemf1] using (ExS.call (p := Gen.prog)
      (hargs := EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.var l2) EvArgs.nil))
      (f := Gen.fid_ni_jpeg_idct_pass1) (hf := rfl) (hlen := rfl)
      (s' := sf1)
      (hbody := hcall1body) (Or.inl rfl))
  let s1 : State := { s0 with mem := Mem.upd m tb (jpegEncodeI64 tmp) }
  have h1memtb : s1.mem tb = some (jpegEncodeI64 tmp) := by
    simp [s1, Mem.upd_same]
  have h1memob : s1.mem ob = some oblk := by
    simp [s1, Mem.upd_ne _ _ hobtb, hob]
  have h1ro : s1.ro = false := by simpa [s1, s0] using hro
  have h1l0 : s1.locals 0 = some (.ptr ib 0) := by simpa [s1] using l0
  have h1l1 : s1.locals 1 = some (.ptr ob 0) := by simpa [s1] using l1
  have h1l2 : s1.locals 2 = some (.ptr tb 0) := by simpa [s1] using l2
  have htmplen : (jpegEncodeI64 tmp).length = 512 := by
    rw [jpegEncodeI64_length, htlen]
  obtain ⟨sf2, hf2, hmemf2, hotherf2, hrof2⟩ :=
    ni_jpeg_idct_pass2_exs s1.mem ro tb ob (jpegEncodeI64 tmp) oblk
      htmplen oblen hobtb.symm h1memtb h1memob inp hin htmpdecode h1ro
  have hcall2body : ExS Gen.prog
      ⟨frameLocals Gen.ni_jpeg_idct_pass2.params [.ptr tb 0, .ptr ob 0], s1.mem, s1.ro⟩
      Gen.ni_jpeg_idct_pass2.body .normal sf2 := by
    simpa [Gen.ni_jpeg_idct_pass2, s1] using hf2
  have hcall2 : ExS Gen.prog s1
      (.call none Gen.fid_ni_jpeg_idct_pass2 [(.var 2), (.var 1)]) .normal
      { s1 with mem := Mem.upd s1.mem ob (jpegIdct inp) } := by
    simpa [hmemf2] using (ExS.call (p := Gen.prog)
      (f := Gen.fid_ni_jpeg_idct_pass2)
      (hargs := EvArgs.cons (EvE.var h1l2) (EvArgs.cons (EvE.var h1l1) EvArgs.nil))
      (hf := rfl) (hlen := rfl) (s' := sf2)
      (hbody := hcall2body) (Or.inl rfl))
  have hseq : ExS Gen.prog s0 Gen.ni_jpeg_idct_block.body .normal
      { s1 with mem := Mem.upd s1.mem ob (jpegIdct inp) } := by
    simpa [Gen.ni_jpeg_idct_block, Gen.fid_ni_jpeg_idct_pass1,
      Gen.fid_ni_jpeg_idct_pass2, s1] using ExS.seq hcall1 hcall2
  refine ⟨{ s1 with mem := Mem.upd s1.mem ob (jpegIdct inp) }, hseq, ?_, ?_⟩
  · funext b
    by_cases hb : b = ob
    · subst b
      simp [s1, inp, Mem.upd_same]
    · by_cases htb' : b = tb
      · subst b
        simp [s1, inp, tmp, Mem.upd_ne _ _ hobtb, Mem.upd_same]
      · simp [s1, inp, tmp, Mem.upd_ne _ _ hb, Mem.upd_ne _ _ htb']
  · rfl

end NANO.C.Proofs
