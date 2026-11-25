import NANO.C.Proofs.NiJpegIdctAcc

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- The generated load expression for each accumulator helper. -/
private def idctLoadI16 : Expr :=
  .cast ⟨64, true⟩ (.load (.int ⟨16, true⟩)
    (.index (.var 0)
      (.bin .add (some ⟨32, true⟩)
        (.bin .mul (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
        (.var 1)) 2))

private def idctLoadI64 : Expr :=
  .load (.int ⟨64, true⟩)
    (.index (.var 0)
      (.bin .add (some ⟨32, true⟩)
        (.bin .mul (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
        (.var 1)) 8)

/-- The 64 signed int64 values of a temporary block. -/
def jpegWords64 (blk : List UInt8) (off : Nat) : List Int :=
  (List.range 64).map (fun i =>
    IntTy.toInt ⟨64, true⟩ (decodeLE ((blk.drop (off + i * 8)).take 8)))

theorem jpegWords64_getD (blk : List UInt8) (off i : Nat) (hi : i < 64)
    (hoff : off + i * 8 + 8 ≤ blk.length) :
    (jpegWords64 blk off).getD i 0 =
      IntTy.toInt ⟨64, true⟩ (decodeLE ((blk.drop (off + i * 8)).take 8)) := by
  rw [List.getD_eq_getElem?_getD]
  simp [jpegWords64, hi]

theorem decodeLE_lt_pow (bs : List UInt8) : decodeLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [decodeLE]
  | cons b bs ih =>
    simp only [decodeLE, List.length_cons, Nat.pow_succ]
    have hb := b.toNat_lt
    nlinarith

theorem decodeLE_le8_lt (bs : List UInt8) (h : bs.length ≤ 8) : decodeLE bs < (2 : Nat) ^ 64 := by
  have hp := decodeLE_lt_pow bs
  have hpow : 256 ^ bs.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) h
  norm_num at hpow ⊢
  omega

theorem i64_toInt_bound (n : Nat) (hn : n < (2 : Nat) ^ 64) :
    -(2 : Int) ^ 63 ≤ IntTy.toInt ⟨64, true⟩ n ∧
      IntTy.toInt ⟨64, true⟩ n ≤ (2 : Int) ^ 63 - 1 := by
  unfold IntTy.toInt
  simp only [IntTy.width, IntTy.signed, IntTy.modulus, true_and]
  have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
  rw [h63]
  split <;> omega

/-- A prefix of an IDCT accumulator is bounded by its length times one term. -/
theorem idctAccSum_bound (ival : Nat → Int) (col row k : Nat) (I : Int)
    (hk : k ≤ 8) (hI : 0 ≤ I)
    (hival : ∀ j, j < 8 → -I ≤ ival j ∧ ival j ≤ I) :
    -(k * (4096 * I * 4096)) ≤ idctAccSum ival col row k ∧
      idctAccSum ival col row k ≤ k * (4096 * I * 4096) := by
  have hterm : ∀ j ∈ List.range k,
      -(4096 * I * 4096) ≤ jpegC j * ival j * jpegCos j row ∧
      jpegC j * ival j * jpegCos j row ≤ 4096 * I * 4096 := by
    intro j hj
    have hj8 : j < 8 := by simp at hj; omega
    have hc := jpegC_bound j
    have hco := jpegCos_bound j row
    have hv := hival j hj8
    exact idct_prod_bound_general (jpegC j) (ival j) (jpegCos j row) I
      hc.1 hc.2 hv.1 hv.2 hco.1 hco.2
  have hfold : ∀ l : List Nat,
      (∀ j ∈ l,
        -(4096 * I * 4096) ≤ jpegC j * ival j * jpegCos j row ∧
        jpegC j * ival j * jpegCos j row ≤ 4096 * I * 4096) →
      -(l.length * (4096 * I * 4096)) ≤ l.foldl
        (fun acc j => acc + jpegC j * ival j * jpegCos j row) 0 ∧
      l.foldl (fun acc j => acc + jpegC j * ival j * jpegCos j row) 0
        ≤ l.length * (4096 * I * 4096) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have ha := h a (by simp)
      have hl := ih (fun j hj => h j (by simp [hj]))
      rw [List.foldl_cons, zero_add,
        list_foldl_add_shift l (jpegC a * ival a * jpegCos a row)]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> nlinarith [ha.1, ha.2, hl.1, hl.2]
  have h := hfold (List.range k) hterm
  simpa only [idctAccSum, List.length_range] using h

private theorem ev_index_ptr8 {s : State} {base idxe : Expr} {b o i : Nat}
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

private theorem ev_load_i64_at {s : State} {addr : Expr} {b o : Nat} {blk : List UInt8}
    (ha : EvE Gen.prog s addr (.ptr b o)) (hm : s.mem b = some blk)
    (ho : o + 8 ≤ blk.length) :
    EvE Gen.prog s (.load (.int ⟨64, true⟩) addr)
      (.int ⟨64, true⟩ (decodeLE ((blk.drop o).take 8))) := by
  refine EvE.load ha ?_
  simp only [load, readBytes, Ty.size, IntTy.bytes, IntTy.width, hm]
  norm_num
  rw [if_pos ho]
  rfl

private theorem ev_idct_index {s : State} {k col : Nat} (hk : k < 8) (hcol : col < 8)
    (l0 : s.locals 0 = some (.ptr 0 0)) (l1 : s.locals 1 = some (.int ⟨32, true⟩ col))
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

private theorem ev_idct_load_i16 {s : State} {blk : List UInt8} {k col : Nat}
    (hk : k < 8) (hcol : col < 8) (hm : s.mem 0 = some blk)
    (hoff : 0 + (k * 8 + col) * 2 + 2 ≤ blk.length)
    (l0 : s.locals 0 = some (.ptr 0 0)) (l1 : s.locals 1 = some (.int ⟨32, true⟩ col))
    (l3 : s.locals 3 = some (.int ⟨32, true⟩ k)) :
    EvE Gen.prog s idctLoadI16 (.int ⟨64, true⟩
      (IntTy.wrap ⟨64, true⟩
        (IntTy.toInt ⟨16, true⟩ (decodeLE ((blk.drop ((k * 8 + col) * 2)).take 2))))) := by
  have hi := ev_idct_index hk hcol l0 l1 l3
  have hptr : EvE Gen.prog s (.index (.var 0)
      (.bin .add (some ⟨32, true⟩)
        (.bin .mul (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
        (.var 1)) 2) (.ptr 0 ((k * 8 + col) * 2)) := by
    simpa only [zero_add] using
      ev_index_ptr2 (EvE.var l0) hi hm (by omega) (by omega)
  have hload := ev_load_i16_at hptr hm (by omega)
  exact EvE.cast hload (cast_i16_i64 _)

private theorem ev_idct_load_i64 {s : State} {blk : List UInt8} {k col : Nat}
    (hk : k < 8) (hcol : col < 8) (hm : s.mem 0 = some blk)
    (hoff : 0 + (k * 8 + col) * 8 + 8 ≤ blk.length)
    (l0 : s.locals 0 = some (.ptr 0 0)) (l1 : s.locals 1 = some (.int ⟨32, true⟩ col))
    (l3 : s.locals 3 = some (.int ⟨32, true⟩ k)) :
    EvE Gen.prog s idctLoadI64 (.int ⟨64, true⟩
      (decodeLE ((blk.drop ((k * 8 + col) * 8)).take 8))) := by
  have hi := ev_idct_index hk hcol l0 l1 l3
  have hptr : EvE Gen.prog s (.index (.var 0)
      (.bin .add (some ⟨32, true⟩)
        (.bin .mul (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 8)))
        (.var 1)) 8) (.ptr 0 ((k * 8 + col) * 8)) := by
    simpa only [zero_add] using
      ev_index_ptr8 (EvE.var l0) hi hm (by omega) (by omega)
  exact ev_load_i64_at hptr hm (by omega)

theorem ni_jpeg_idct_acc_i16_exs (m : Mem) (ro : Bool) (blk : List UInt8)
    (col row : Nat) (hcol : col < 8) (hrow : row < 8)
    (hm : m 0 = some blk)
    (hoff : ∀ k, k < 8 → 0 + (k * 8 + col) * 2 + 2 ≤ blk.length) :
    ∃ s' : State,
      ExS Gen.prog
        ⟨frameLocals [0, 1, 2] [.ptr 0 0, .int ⟨32, true⟩ col, .int ⟨32, true⟩ row], m, ro⟩
        Gen.ni_jpeg_idct_acc_i16.body
        (.ret (some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
          (jpegIdctAccIn (jpegWords16 blk 0) col row))))) s' ∧
      s'.mem = m ∧ s'.ro = ro := by
  let inp : Nat → Int := fun k => (jpegWords16 blk 0).getD (k * 8 + col) 0
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr 0 0, .int ⟨32, true⟩ col, .int ⟨32, true⟩ row], m, ro⟩
  have hs4 : ExS Gen.prog s0 (.set 4 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal { s0 with locals := s0.locals.upd 4 (.int ⟨64, true⟩ 0) } := by
    exact ExS.set (EvE.cast (EvE.const (v := .int ⟨32, true⟩ 0)) (by rfl))
  let s1 : State := { s0 with locals := s0.locals.upd 4 (.int ⟨64, true⟩ 0) }
  have hs3 : ExS Gen.prog s1 (.set 3 (.const (.int ⟨32, true⟩ 0)))
      .normal { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ 0) } := by
    exact ExS.set (EvE.const (v := .int ⟨32, true⟩ 0))
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ 0) }
  have l0s0 : s0.locals 0 = some (.ptr 0 0) := rfl
  have l1s0 : s0.locals 1 = some (.int ⟨32, true⟩ col) := rfl
  have l2s0 : s0.locals 2 = some (.int ⟨32, true⟩ row) := rfl
  have l2_0 : s2.locals 0 = some (.ptr 0 0) := by simpa [s2, s1] using l0s0
  have l2_1 : s2.locals 1 = some (.int ⟨32, true⟩ col) := by simpa [s2, s1] using l1s0
  have l2_2 : s2.locals 2 = some (.int ⟨32, true⟩ row) := by simpa [s2, s1] using l2s0
  have l2_3 : s2.locals 3 = some (.int ⟨32, true⟩ 0) := by simp [s2]
  have l2_4 : s2.locals 4 = some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
      (idctAccSum inp col row 0))) := by
    simp [s2, s1, idctAccSum, IntTy.wrap]
  have hload : ∀ (k : Nat) (sk : State), k < 8 →
      sk.locals 0 = some (.ptr 0 0) →
      sk.locals 1 = some (.int ⟨32, true⟩ col) →
      sk.locals 2 = some (.int ⟨32, true⟩ row) →
      sk.locals 3 = some (.int ⟨32, true⟩ k) →
      sk.mem 0 = some blk →
      EvE Gen.prog sk idctLoadI16 (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (inp k))) := by
    intro k sk hk l0 l1 l21 l3 hm'
    have hv := ev_idct_load_i16 hk hcol hm' (hoff k hk) l0 l1 l3
    have hw := jpegWords16_getD blk 0 (k * 8 + col) (by omega) (hoff k hk)
    change EvE Gen.prog sk idctLoadI16 (.int ⟨64, true⟩
      (IntTy.wrap ⟨64, true⟩ ((jpegWords16 blk 0).getD (k * 8 + col) 0)))
    rw [hw]
    simpa only [Nat.zero_add] using hv
  have hival : ∀ k, k < 8 → -(32768 : Int) ≤ inp k ∧ inp k ≤ 32768 := by
    intro k hk
    have hw := jpegWords16_getD blk 0 (k * 8 + col) (by omega) (hoff k hk)
    have hD : decodeLE ((blk.drop ((k * 8 + col) * 2)).take 2) < 65536 :=
      decodeLE_le2_lt _ (by rw [List.length_take]; omega)
    have hb := i16_toInt_bound _ hD
    change -(32768 : Int) ≤ (jpegWords16 blk 0).getD (k * 8 + col) 0 ∧
      (jpegWords16 blk 0).getD (k * 8 + col) 0 ≤ 32768
    rw [hw]
    simpa only [Nat.zero_add] using (show -(32768 : Int) ≤
      IntTy.toInt ⟨16, true⟩ (decodeLE ((blk.drop ((k * 8 + col) * 2)).take 2)) ∧
      IntTy.toInt ⟨16, true⟩ (decodeLE ((blk.drop ((k * 8 + col) * 2)).take 2)) ≤ 32768 from
      ⟨hb.1, by omega⟩)
  have hacc : ∀ k, k ≤ 8 →
      -(2 : Int) ^ 42 ≤ idctAccSum inp col row k ∧
      idctAccSum inp col row k ≤ (2 : Int) ^ 42 := by
    intro k hk
    have h := idctAccSum_bound inp col row k 32768 hk (by norm_num) hival
    have hkI : (k : Int) ≤ 8 := by exact_mod_cast hk
    norm_num at h ⊢
    constructor <;> nlinarith [h.1, h.2]
  obtain ⟨s3, hloop, h3, h4, hother, hmem3, hro3⟩ :=
    idct_acc_loop_generic (eL := idctLoadI16) (ival := inp) (b := 0) (off := 0)
      (col := col) (row := row) (blk := blk) (I := 32768) (S := (2 : Int) ^ 42)
      hcol hrow hload hival hacc (by norm_num) (by norm_num)
      8 0 s2 rfl l2_0 l2_1 l2_2 l2_3 l2_4 (by simpa [s2, s1, s0] using hm)
  have hloop' : ExS Gen.prog s2 Gen.ni_jpeg_idct_acc_i16_loop0 .normal s3 := by
    simpa [Gen.ni_jpeg_idct_acc_i16_loop0, idctAccSet, idctLoadI16,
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

theorem ni_jpeg_idct_acc_i64_exs (m : Mem) (ro : Bool) (blk : List UInt8)
    (row col : Nat) (hrow : row < 8) (hcol : col < 8)
    (hm : m 0 = some blk)
    (hoff : ∀ k, k < 8 → 0 + (k * 8 + row) * 8 + 8 ≤ blk.length)
    (hin : ∀ k, k < 8 → -((2 : Int) ^ 30) ≤
      (jpegWords64 blk 0).getD (k * 8 + row) 0 ∧
      (jpegWords64 blk 0).getD (k * 8 + row) 0 ≤ (2 : Int) ^ 30) :
    ∃ s' : State,
      ExS Gen.prog
        ⟨frameLocals [0, 1, 2] [.ptr 0 0, .int ⟨32, true⟩ row, .int ⟨32, true⟩ col], m, ro⟩
        Gen.ni_jpeg_idct_acc_i64.body
        (.ret (some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
          (jpegIdctAccTmp (jpegWords64 blk 0) row col))))) s' ∧
      s'.mem = m ∧ s'.ro = ro := by
  let inp : Nat → Int := fun k => (jpegWords64 blk 0).getD (k * 8 + row) 0
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr 0 0, .int ⟨32, true⟩ row, .int ⟨32, true⟩ col], m, ro⟩
  have hs4 : ExS Gen.prog s0 (.set 4 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal { s0 with locals := s0.locals.upd 4 (.int ⟨64, true⟩ 0) } := by
    exact ExS.set (EvE.cast (EvE.const (v := .int ⟨32, true⟩ 0)) (by rfl))
  let s1 : State := { s0 with locals := s0.locals.upd 4 (.int ⟨64, true⟩ 0) }
  have hs3 : ExS Gen.prog s1 (.set 3 (.const (.int ⟨32, true⟩ 0)))
      .normal { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ 0) } := by
    exact ExS.set (EvE.const (v := .int ⟨32, true⟩ 0))
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ 0) }
  have l0s0 : s0.locals 0 = some (.ptr 0 0) := rfl
  have l1s0 : s0.locals 1 = some (.int ⟨32, true⟩ row) := rfl
  have l2s0 : s0.locals 2 = some (.int ⟨32, true⟩ col) := rfl
  have l2_0 : s2.locals 0 = some (.ptr 0 0) := by simpa [s2, s1] using l0s0
  have l2_1 : s2.locals 1 = some (.int ⟨32, true⟩ row) := by simpa [s2, s1] using l1s0
  have l2_2 : s2.locals 2 = some (.int ⟨32, true⟩ col) := by simpa [s2, s1] using l2s0
  have l2_3 : s2.locals 3 = some (.int ⟨32, true⟩ 0) := by simp [s2]
  have l2_4 : s2.locals 4 = some (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩
      (idctAccSum inp row col 0))) := by
    simp [s2, s1, idctAccSum, IntTy.wrap]
  have hload : ∀ (k : Nat) (sk : State), k < 8 →
      sk.locals 0 = some (.ptr 0 0) →
      sk.locals 1 = some (.int ⟨32, true⟩ row) →
      sk.locals 2 = some (.int ⟨32, true⟩ col) →
      sk.locals 3 = some (.int ⟨32, true⟩ k) →
      sk.mem 0 = some blk →
      EvE Gen.prog sk idctLoadI64 (.int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ (inp k))) := by
    intro k sk hk l0 l1 l21 l3 hm'
    have hv := ev_idct_load_i64 hk hrow hm' (hoff k hk) l0 l1 l3
    have hw := jpegWords64_getD blk 0 (k * 8 + row) (by omega) (hoff k hk)
    have hD : decodeLE ((blk.drop ((k * 8 + row) * 8)).take 8) < (2 : Nat) ^ 64 :=
      decodeLE_le8_lt _ (by rw [List.length_take]; omega)
    have hwrap : IntTy.wrap ⟨64, true⟩
        (IntTy.toInt ⟨64, true⟩ (decodeLE ((blk.drop ((k * 8 + row) * 8)).take 8))) =
        decodeLE ((blk.drop ((k * 8 + row) * 8)).take 8) := wrap_i64_toInt _ hD
    change EvE Gen.prog sk idctLoadI64 (.int ⟨64, true⟩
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
    idct_acc_loop_generic (eL := idctLoadI64) (ival := inp) (b := 0) (off := 0)
      (col := row) (row := col) (blk := blk) (I := (2 : Int) ^ 30) (S := (2 : Int) ^ 57)
      hrow hcol hload hival hacc (by norm_num) (by norm_num)
      8 0 s2 rfl l2_0 l2_1 l2_2 l2_3 l2_4 (by simpa [s2, s1, s0] using hm)
  have hloop' : ExS Gen.prog s2 Gen.ni_jpeg_idct_acc_i64_loop0 .normal s3 := by
    simpa [Gen.ni_jpeg_idct_acc_i64_loop0, idctAccSet, idctLoadI64,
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

end NANO.C.Proofs
