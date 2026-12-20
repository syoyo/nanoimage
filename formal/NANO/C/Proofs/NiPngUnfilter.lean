/-
  `ni_png_unfilter_row` refines `NANO.pngUnfilterRow`.

  The C function reconstructs one filtered row in place.  The proof models the
  in-place byte writes by a `patch` operation on a `List UInt8`; the loop
  invariant says that after `i` iterations the raw block equals `d` with the
  first `i` row bytes replaced by the prefix produced by the specification.
  The `left` byte of filters 1/3/4 is read back from that already-patched
  prefix, exactly as the specification's accumulator does.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.Core

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Previous-row bytes presented to the spec: empty for the first row. -/
def pngPrevList (d : List UInt8) (prev_off rowbytes hasPrevRep : Nat) : List UInt8 :=
  if hasPrevRep = 1 then (d.drop prev_off).take rowbytes else []

/-! ### Byte-list helpers -/

theorem getD_set (d : List UInt8) (i j : Nat) (v : UInt8) :
    (d.set i v).getD j 0 = if i = j then if i < d.length then v else 0 else d.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hij : i = j <;> by_cases hil : i < d.length <;> by_cases hj : j < d.length <;>
    simp [hij, hil, hj]

theorem getD_set_eq (d : List UInt8) (i : Nat) (v : UInt8) (h : i < d.length) :
    (d.set i v).getD i 0 = v := by rw [getD_set]; simp [h]

theorem getD_set_ne (d : List UInt8) (i j : Nat) (v : UInt8) (h : i ≠ j) :
    (d.set i v).getD j 0 = d.getD j 0 := by rw [getD_set]; simp [h]

/-- Apply a sequence of byte writes at consecutive positions `base, base+1, …`. -/
def patchAux (d : List UInt8) (base i : Nat) : List UInt8 → List UInt8
| [] => d
| v :: vs => patchAux (d.set (base+i) v) base (i+1) vs

def patch (d : List UInt8) (base : Nat) (out : List UInt8) : List UInt8 := patchAux d base 0 out

theorem patchAux_length (d : List UInt8) (base i : Nat) (acc : List UInt8) :
    (patchAux d base i acc).length = d.length := by
  induction acc generalizing d i with
  | nil => rfl
  | cons a as ih =>
      rw [patchAux]
      rw [ih]
      simp

theorem patchAux_append (d : List UInt8) (base i : Nat) (acc : List UInt8) (v : UInt8) :
    patchAux d base i (acc ++ [v]) = (patchAux d base i acc).set (base+i+acc.length) v := by
  induction acc generalizing d i with
  | nil => simp [patchAux]
  | cons a as ih =>
      simp only [List.cons_append, patchAux]
      rw [ih]
      rw [show (a :: as).length = as.length + 1 by rfl]
      congr 1 <;> omega

theorem patch_append (d : List UInt8) (base : Nat) (acc : List UInt8) (v : UInt8) :
    patch d base (acc ++ [v]) = (patch d base acc).set (base + acc.length) v := by
  unfold patch
  simpa using patchAux_append d base 0 acc v

theorem patchAux_getD_old (d : List UInt8) (base i p : Nat) (acc : List UInt8)
    (h : p < base+i ∨ base+i+acc.length ≤ p) :
    (patchAux d base i acc).getD p 0 = d.getD p 0 := by
  induction acc generalizing d i p with
  | nil => rfl
  | cons a as ih =>
      rw [patchAux]
      simp only [List.length_cons] at h
      have hpne : base + i ≠ p := by omega
      have h' : p < base+(i+1) ∨ base+(i+1)+as.length ≤ p := by omega
      have ih' := ih (d.set (base+i) a) (i+1) p h'
      rw [ih']
      rw [getD_set_ne d (base+i) p a hpne]

theorem patchAux_getD_mem (d : List UInt8) (base i j : Nat) (acc : List UInt8)
    (hbd : base + i + acc.length ≤ d.length) (hj : j < acc.length) :
    (patchAux d base i acc).getD (base+i+j) 0 = acc.getD j 0 := by
  induction acc generalizing d i j with
  | nil => simp at hj
  | cons a as ih =>
      rw [patchAux]
      simp only [List.length_cons] at hbd hj
      cases j with
      | zero =>
          have hold := patchAux_getD_old (d.set (base+i) a) base (i+1) (base+i) as (Or.inl (by omega))
          simp only [Nat.add_zero]
          rw [hold]
          simpa using getD_set_eq d (base+i) a (by omega)
      | succ j =>
          have hbd' : base + (i+1) + as.length ≤ (d.set (base+i) a).length := by
            rw [List.length_set]
            omega
          have hidxp : base + i + (j+1) = base + (i+1) + j := by omega
          rw [hidxp]
          have ih' := ih (d.set (base+i) a) (i+1) j hbd' (by omega)
          rw [ih']
          rfl

theorem patch_getD_mem (d : List UInt8) (base j : Nat) (acc : List UInt8)
    (hbd : base + acc.length ≤ d.length) (hj : j < acc.length) :
    (patch d base acc).getD (base+j) 0 = acc.getD j 0 := by
  unfold patch
  simpa using patchAux_getD_mem d base 0 j acc (by simpa using hbd) hj

theorem patch_getD_old (d : List UInt8) (base p : Nat) (acc : List UInt8)
    (h : p < base ∨ base + acc.length ≤ p) :
    (patch d base acc).getD p 0 = d.getD p 0 := by
  unfold patch
  simpa using patchAux_getD_old d base 0 p acc (by simpa using h)

theorem patch_length (d : List UInt8) (base : Nat) (acc : List UInt8) :
    (patch d base acc).length = d.length := by
  unfold patch
  exact patchAux_length d base 0 acc

theorem getD_drop_take (d : List UInt8) (o n i : Nat) (hi : i < n) :
    ((d.drop o).take n).getD i 0 = d.getD (o+i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_take]
  simp [hi]

theorem set_eq_take_cons_drop (d : List UInt8) (o : Nat) (x : UInt8) (h : o < d.length) :
    d.set o x = d.take o ++ x :: d.drop (o+1) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_set, List.getElem?_append, List.getElem?_take, List.getElem?_drop]
  have hmin : min o d.length = o := Nat.min_eq_left (by omega)
  simp [hmin]
  by_cases hjo : o = j
  · subst j
    simp [h]
  · simp [hjo]
    by_cases hjlt : j < o
    · simp [hjlt]
    · have hjo_gt : o < j := by omega
      have hnz : j - o ≠ 0 := by omega
      by_cases hj : j < d.length
      · have h1 : o + 1 + (j - o - 1) = j := by omega
        simp [hjlt, hnz, List.getElem?_cons, List.getElem?_drop, h1]
      · have hlen : (List.drop (o+1) d).length = d.length - (o+1) := by simp
        have hout : d.length - (o+1) ≤ j - o - 1 := by omega
        simp [hj, hjlt, hnz, List.getElem?_cons, List.getElem?_drop, hlen, hout]

theorem store_u8_set (m : Mem) (bd o : Nat) (blk : List UInt8) (hm : m bd = some blk)
    (ho : o < blk.length) (x : Nat) (hx : x < 256) :
    store m (.int u8) (.ptr bd o) (.int u8 x) = .ok (m.upd bd (blk.set o x.toUInt8)) := by
  simp only [store, writeBytes, hm, IntTy.bytes]
  have hsz : (IntTy.bytes ⟨8,false⟩) = 1 := rfl
  simp [hsz, encodeLE, Nat.mod_eq_of_lt hx, List.drop_one, show o + 1 ≤ blk.length by omega,
    set_eq_take_cons_drop blk o x.toUInt8 ho]

theorem load_u8_block (m : Mem) (bd p : Nat) (blk : List UInt8) (hm : m bd = some blk)
    (hp : p < blk.length) :
    load m (.int u8) (.ptr bd p) = .ok (.int u8 (byteAt blk p)) := by
  simp [load, readBytes, Ty.size, hm, show p+1 ≤ blk.length by omega,
    decodeLE_take_one_drop blk p hp, IntTy.bytes]

theorem ptrAddN_ok' {m : Mem} {b o k : Nat} {blk : List UInt8} (hm : m b = some blk)
    (hk : o + k ≤ blk.length) : ptrAddN m (.ptr b o) k = .ok (.ptr b (o + k)) := by
  simp [ptrAddN, hm, ite_eq_left_iff]
  omega

theorem ev_cast_u8_i32' {s : State} {i x : Nat} (hx : x < 256) (hl : s.locals i = some (.int u8 x)) :
    EvE Gen.prog s (.cast i32 (.var i)) (.int i32 x) :=
  EvE.cast (EvE.var hl) (by simp [evalCast, IntTy.u8, IntTy.i32, IntTy.modulus,
    Nat.mod_eq_of_lt (by omega : x < 4294967296), wrap_i32_ofNat (by omega : x < 2147483648)])

theorem ev_cast_u8_u32' {s : State} {i x : Nat} (hx : x < 256) (hl : s.locals i = some (.int u8 x)) :
    EvE Gen.prog s (.cast u32 (.var i)) (.int u32 x) :=
  EvE.cast (EvE.var hl) (by simp [evalCast, IntTy.u8, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt (by omega : x < 4294967296)])

theorem ev_cast_u32_u64 {s : State} {i n : Nat} (hl : s.locals i = some (.int u64 n))
    (hn : n < 4294967296) :
    EvE Gen.prog s (.cast u32 (.var i)) (.int u32 n) :=
  EvE.cast (EvE.var hl) (by simp [evalCast, IntTy.u64, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt hn])

theorem ev_u64_const_zero {s : State} :
    EvE Gen.prog s (.cast u64 (.const (.int i32 0))) (.int u64 0) :=
  EvE.cast (EvE.const _) (by simp [evalCast, IntTy.i32, IntTy.u64, IntTy.modulus,
    IntTy.toInt, IntTy.wrap, IntTy.minVal, IntTy.maxVal])

theorem ev_u64_add {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int u64 x)) (hb : EvE Gen.prog s b (.int u64 y))
    (hxy : x + y < 2 ^ 64) :
    EvE Gen.prog s (.bin .add (some u64) a b) (.int u64 (x+y)) :=
  EvE.bin ha hb (by
    have hxy' : x + y < 18446744073709551616 := by
      change x + y < 2 ^ 64 at hxy
      omega
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, C.ptrEq, IntTy.u64,
      IntTy.modulus, Nat.mod_eq_of_lt hxy'])

theorem ev_u64_sub {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int u64 x)) (hb : EvE Gen.prog s b (.int u64 y))
    (hyx : y ≤ x) (hx : x < 2 ^ 64) :
    EvE Gen.prog s (.bin .sub (some u64) a b) (.int u64 (x-y)) :=
  EvE.bin ha hb (by
    have hx' : x < 18446744073709551616 := by change x < 2 ^ 64 at hx; omega
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, C.ptrEq, IntTy.u64,
      IntTy.modulus, Nat.mod_eq_of_lt (by omega : x - y < 18446744073709551616), hyx])

theorem ev_u64_lt {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int u64 x)) (hb : EvE Gen.prog s b (.int u64 y)) :
    EvE Gen.prog s (.bin .lt (some u64) a b) (boolVal (decide (x < y))) :=
  EvE.bin ha hb (by simp [evalBin, evalBinInt, binInt, intOf, isPtr, C.ptrEq, IntTy.u64])

theorem ev_u64_ge {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int u64 x)) (hb : EvE Gen.prog s b (.int u64 y)) :
    EvE Gen.prog s (.bin .ge (some u64) a b) (boolVal (decide (x ≥ y))) :=
  EvE.bin ha hb (by simp [evalBin, evalBinInt, binInt, intOf, isPtr, C.ptrEq, IntTy.u64])

theorem ev_i32_ne_zero {s : State} {i x : Nat} (hl : s.locals i = some (.int i32 x))
    (hx : x < 4294967296) :
    EvE Gen.prog s (.bin .ne (some i32) (.var i) (.const (.int i32 0))) (boolVal (decide (x ≠ 0))) := by
  have heq : (IntTy.toInt i32 x ≠ IntTy.toInt i32 0) ↔ (x ≠ 0) := by
    by_cases hbig : 2147483648 ≤ x
    · have ht : IntTy.toInt i32 x = (x : Int) - 4294967296 := by
        simp [IntTy.toInt, i32, IntTy.modulus, show (2 : Nat) ^ (32 - 1) = 2147483648 from rfl, hbig]
      simp [ht, show IntTy.toInt i32 0 = 0 from rfl]
      omega
    · have ht : IntTy.toInt i32 x = (x : Int) := by
        simp [IntTy.toInt, i32, IntTy.modulus, show (2 : Nat) ^ (32 - 1) = 2147483648 from rfl, hbig]
      simp [ht, show IntTy.toInt i32 0 = 0 from rfl]
  have hbin : evalBin .ne (some i32) (.int i32 x) (.int i32 0) =
      .ok (boolVal (decide (IntTy.toInt i32 x ≠ IntTy.toInt i32 0))) := by
    simpa [i32] using (bin_i32_ne x 0)
  exact EvE.bin (EvE.var hl) (EvE.const _) (by rw [hbin]; simp [heq])

theorem ev_i32_eq_const {s : State} {i x k : Nat} (hl : s.locals i = some (.int i32 x)) :
    EvE Gen.prog s (.bin .eq (some i32) (.var i) (.const (.int i32 k))) (boolVal (decide (IntTy.toInt i32 x = IntTy.toInt i32 k))) := by
  exact EvE.bin (EvE.var hl) (EvE.const _) (by simp [evalBin, evalBinInt, binInt, intOf, isPtr, C.ptrEq, IntTy.toInt])

theorem int_mod_two_pow_toNat (x k : Nat) : ((x : Int) % (2 ^ k : Int)).toNat = x % 2 ^ k := by
  have h : ((x : Int) % (2 ^ k : Int)) = ((x % 2 ^ k : Nat) : Int) := by
    norm_num [Int.ofNat_mod_ofNat]
  calc
    ((x : Int) % (2 ^ k : Int)).toNat = (((x % 2 ^ k : Nat) : Int)).toNat := by rw [h]
    _ = x % 2 ^ k := Int.toNat_natCast _

theorem int_mod_256_toNat (x : Nat) : ((x : Int) % (256 : Int)).toNat = x % 256 := by
  simpa using int_mod_two_pow_toNat x 8

theorem ev_i32_add_small {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int i32 x)) (hb : EvE Gen.prog s b (.int i32 y))
    (hx : x < 4294967296) (hy : y < 4294967296) (hxy : x + y < 2147483648) :
    EvE Gen.prog s (.bin .add (some i32) a b) (.int i32 (x+y)) :=
  EvE.bin ha hb (by
    rw [bin_i32_add]
    rw [toInt_i32_small (by omega : x < 2147483648), toInt_i32_small (by omega : y < 2147483648)]
    rw [arith_i32_rng (by omega : (-2147483648 : Int) ≤ (x:Int)+y) (by omega : (x:Int)+y ≤ 2147483647)]
    have hsum : (x : Int) + y = ((x+y : Nat) : Int) := by omega
    rw [hsum]
    have hw : IntTy.wrap i32 ((x+y : Nat) : Int) = x+y := by
      rw [IntTy.wrap]
      have hm : (i32.modulus : Int) = (2 ^ 32 : Int) := by norm_num [i32, IntTy.modulus]
      rw [hm, int_mod_two_pow_toNat (x+y) 32]
      exact Nat.mod_eq_of_lt (by omega : x+y < 2 ^ 32)
    rw [show ({ width := 32, signed := true } : IntTy).wrap ((x+y : Nat) : Int) = x+y by
      simpa [i32] using hw])

theorem ev_i32_sub_small {s : State} {a b : Expr} {x y : Nat}
    (ha : EvE Gen.prog s a (.int i32 x)) (hb : EvE Gen.prog s b (.int i32 y))
    (hx : x < 2147483648) (hy : y < 2147483648) :
    EvE Gen.prog s (.bin .sub (some i32) a b) (.int i32 (IntTy.wrap i32 ((x : Int) - y))) :=
  EvE.bin ha hb (by
    rw [bin_i32_sub]
    rw [toInt_i32_small hx, toInt_i32_small hy]
    rw [arith_i32_rng (by omega : (-2147483648 : Int) ≤ (x:Int) - y) (by omega : (x:Int) - y ≤ 2147483647)])

theorem ev_cast_i32_u8 {s : State} {a : Expr} {x : Nat} (hx : x < 2147483648)
    (ha : EvE Gen.prog s a (.int i32 x)) :
    EvE Gen.prog s (.cast u8 a) (.int u8 (x % 256)) :=
  EvE.cast ha (by
    simp [evalCast, toInt_i32_small hx, IntTy.wrap, IntTy.modulus, int_mod_256_toNat])

theorem ev_cast_i32_u32_small {s : State} {a : Expr} {x : Nat} (hx : x < 2147483648)
    (ha : EvE Gen.prog s a (.int i32 x)) :
    EvE Gen.prog s (.cast u32 a) (.int u32 x) :=
  EvE.cast ha (by
    simp [evalCast, toInt_i32_small hx, IntTy.wrap, IntTy.modulus]
    have hm : ((x : Int) % (4294967296 : Int)).toNat = x % 4294967296 := by
      simpa using (int_mod_two_pow_toNat x 32)
    rw [hm]
    exact Nat.mod_eq_of_lt (by omega : x < 4294967296))

theorem ev_cast_u8_u16 {s : State} {i x : Nat} (hx : x < 256) (hl : s.locals i = some (.int u8 x)) :
    EvE Gen.prog s (.cast u16 (.var i)) (.int u16 x) :=
  EvE.cast (EvE.var hl) (by simp [evalCast, IntTy.u8, IntTy.u16, IntTy.modulus,
    Nat.mod_eq_of_lt (by omega : x < 65536)])


theorem ev_cast_i32_u8_expr {s : State} {a : Expr} {x : Nat} (hx : x < 256)
    (ha : EvE Gen.prog s a (.int u8 x)) :
    EvE Gen.prog s (.cast i32 a) (.int i32 x) :=
  EvE.cast ha (by simp [evalCast, IntTy.u8, IntTy.i32, IntTy.modulus,
    Nat.mod_eq_of_lt (by omega : x < 4294967296), wrap_i32_ofNat (by omega : x < 2147483648)])

theorem ev_cast_u64_self {s : State} {i n : Nat} (hn : n < 2 ^ 64)
    (hl : s.locals i = some (.int u64 n)) :
    EvE Gen.prog s (.cast u64 (.var i)) (.int u64 n) :=
  EvE.cast (EvE.var hl) (by
    simp [evalCast, IntTy.u64, IntTy.modulus, IntTy.wrap]
    change n < 2 ^ 64
    exact hn)

theorem ev_i32_shr_one {s : State} {a : Expr} {x : Nat} (hx : x < 2147483648)
    (ha : EvE Gen.prog s a (.int i32 x)) :
    EvE Gen.prog s (.bin .shr (some i32) a (.const (.int u32 1))) (.int i32 (x / 2)) := by
  apply EvE.bin ha (EvE.const (v := .int u32 1))
  have hbin : evalBin .shr (some i32) (.int i32 x) (.int u32 1) =
      evalBin .shr (some i32) (.int i32 x) (.int i32 1) := by
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, C.ptrEq, IntTy.toInt, IntTy.u32]
  rw [hbin, bin_shr_i32 hx (by norm_num : 1 < 32)]

theorem ev_i32_from_u16 {s : State} {a : Expr} {x : Nat} (hx : x < 65536)
    (ha : EvE Gen.prog s a (.int u16 x)) :
    EvE Gen.prog s (.cast i32 a) (.int i32 x) := by
  exact EvE.cast ha (by simp [evalCast, IntTy.u16, IntTy.i32, IntTy.modulus,
    Nat.mod_eq_of_lt (by omega : x < 4294967296), wrap_i32_ofNat (by omega : x < 2147483648)])

theorem ev_u64_const_zero_u32 {s : State} :
    EvE Gen.prog s (.cast u64 (.const (.int u32 0))) (.int u64 0) :=
  EvE.cast (EvE.const (v := .int u32 0)) (by simp [evalCast, IntTy.u32, IntTy.u64, IntTy.modulus,
    IntTy.wrap, IntTy.toInt])

theorem truthy_true (b : Bool) (h : b = true) : truthy (boolVal b) = .ok true := by rw [h]; rfl
theorem truthy_false (b : Bool) (h : b = false) : truthy (boolVal b) = .ok false := by rw [h]; rfl

theorem truthy_decide_true {p : Prop} [Decidable p] (h : p) :
    truthy (boolVal (decide p)) = .ok true := by rw [truthy_boolVal]; simp [h]

theorem truthy_decide_false {p : Prop} [Decidable p] (h : ¬ p) :
    truthy (boolVal (decide p)) = .ok false := by rw [truthy_boolVal]; simp [h]

theorem paeth_lt_256 (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    paeth a b c < 256 := by
  unfold paeth
  dsimp only
  generalize hpa : (if (a:Int)+b-c > a then (a:Int)+b-c-a else (a:Int)-((a:Int)+b-c)) = pa
  generalize hpb : (if (a:Int)+b-c > b then (a:Int)+b-c-b else (b:Int)-((a:Int)+b-c)) = pb
  generalize hpc : (if (a:Int)+b-c > c then (a:Int)+b-c-c else (c:Int)-((a:Int)+b-c)) = pc
  by_cases h1 : pa ≤ pb && pa ≤ pc
  · simp [h1, ha]
  · simp [h1]
    by_cases h2 : pb ≤ pc
    · simp [h2, hb]
    · simp [h2, hc]

/-- Load a byte through `.index (.var 0) e 1` where `e` evaluates to `off`. -/
theorem ev_load_at (s : State) (hl0 : s.locals 0 = some (.ptr bd 0)) (blk : List UInt8)
    (hm : s.mem bd = some blk) {e : Expr} {off : Nat}
    (he : EvE Gen.prog s e (.int u64 off)) (hoff : off < blk.length) :
    EvE Gen.prog s (.load (.int u8) (.index (.var 0) e 1)) (.int u8 (byteAt blk off)) := by
  have hidx : EvE Gen.prog s (.index (.var 0) e 1) (.ptr bd off) := by
    apply EvE.index (EvE.var hl0) he
    simpa using (ptrAddN_ok' hm (by omega : 0 + (off*1) ≤ blk.length))
  exact EvE.load hidx (load_u8_block s.mem bd off blk hm hoff)

theorem patch_take_same (d : List UInt8) (base n : Nat) (h : base + n ≤ d.length) :
    patch d base ((d.drop base).take n) = d := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hn : base + n ≤ d.length := by omega
      have htake : (d.drop base).take (n+1) = (d.drop base).take n ++ [d.getD (base+n) 0] := by
        rw [List.take_succ_drop (show n < d.length - base by omega)]
        have hget : d[base+n] = d.getD (base+n) 0 := by
          rw [List.getD_eq_getElem?_getD]
          simp [show base+n < d.length by omega]
        rw [hget]
      rw [htake, patch_append, ih hn]
      have hidx : base + ((d.drop base).take n).length = base + n := by
        rw [List.length_take, List.length_drop]
        omega
      rw [hidx]
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_set]
      by_cases hj : j = base+n
      · subst j
        simp [show base + n < d.length by omega]
      · by_cases hj2 : base+n = j
        · subst j
          simp [show base + n < d.length by omega]
        · simp [hj, hj2]

/-! ### The specification as an explicit recursion -/

def unfilterByte (row prev : List UInt8) (bpp filter i : Nat) (acc : List UInt8) : UInt8 :=
  let src := (row.getD i 0).toNat
  let left := if bpp ≤ i then (acc.getD (i - bpp) 0).toNat else 0
  let up := (prev.getD i 0).toNat
  let upLeft := if bpp ≤ i then (prev.getD (i - bpp) 0).toNat else 0
  if filter = 1 then (src + left).toUInt8
  else if filter = 2 then (src + up).toUInt8
  else if filter = 3 then (src + (left + up) / 2).toUInt8
  else (src + paeth left up upLeft).toUInt8

def unfilterGo (row prev : List UInt8) (bpp filter : Nat) : Nat → Nat → List UInt8 → List UInt8
| 0, _, acc => acc
| fuel+1, i, acc => unfilterGo row prev bpp filter fuel (i+1) (acc ++ [unfilterByte row prev bpp filter i acc])

theorem go_eq_unfilterGo (row prev : List UInt8) (bpp filter : Nat) : ∀ (fuel i : Nat) (acc : List UInt8),
    NANO.pngUnfilterRow.go row prev bpp filter fuel i acc = unfilterGo row prev bpp filter fuel i acc
| 0, _, _ => rfl
| fuel+1, i, acc => by
    simp [NANO.pngUnfilterRow.go, unfilterGo, unfilterByte, go_eq_unfilterGo row prev bpp filter fuel (i+1)]

theorem pngUnfilterRow_eq_go (row prev : List UInt8) (rowbytes bpp filter : Nat)
    (h4 : ¬ filter > 4) (h0 : filter ≠ 0) :
    pngUnfilterRow row prev rowbytes bpp filter = some (unfilterGo row prev bpp filter rowbytes 0 []) := by
  simp [pngUnfilterRow, h4, h0, go_eq_unfilterGo]

def outPrefix (row prev : List UInt8) (bpp filter : Nat) : Nat → List UInt8
| 0 => []
| n+1 => let acc := outPrefix row prev bpp filter n; acc ++ [unfilterByte row prev bpp filter n acc]

theorem unfilterGo_eq_outPrefix (row prev : List UInt8) (bpp filter : Nat) :
    ∀ (i k : Nat), unfilterGo row prev bpp filter k i (outPrefix row prev bpp filter i) =
      outPrefix row prev bpp filter (i+k)
| i, 0 => by simp [unfilterGo]
| i, k+1 => by
    rw [unfilterGo]
    change unfilterGo row prev bpp filter k (i+1) (outPrefix row prev bpp filter (i+1)) =
      outPrefix row prev bpp filter (i + (k+1))
    rw [show i + (k+1) = (i+1) + k by omega]
    rw [unfilterGo_eq_outPrefix row prev bpp filter (i+1) k]

theorem unfilterGo_full_eq_outPrefix (row prev : List UInt8) (rowbytes bpp filter : Nat) :
    unfilterGo row prev bpp filter rowbytes 0 [] = outPrefix row prev bpp filter rowbytes := by
  simpa [outPrefix] using (unfilterGo_eq_outPrefix row prev bpp filter 0 rowbytes)

theorem pngUnfilterRow_eq_outPrefix (row prev : List UInt8) (rowbytes bpp filter : Nat)
    (h4 : ¬ filter > 4) (h0 : filter ≠ 0) :
    pngUnfilterRow row prev rowbytes bpp filter = some (outPrefix row prev bpp filter rowbytes) := by
  rw [pngUnfilterRow_eq_go row prev rowbytes bpp filter h4 h0]
  rw [unfilterGo_full_eq_outPrefix]

theorem outPrefix_length (row prev : List UInt8) (bpp filter n : Nat) :
    (outPrefix row prev bpp filter n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [outPrefix, ih]

theorem outPrefix_succ (row prev : List UInt8) (bpp filter n : Nat) :
    outPrefix row prev bpp filter (n+1) =
      outPrefix row prev bpp filter n ++ [unfilterByte row prev bpp filter n (outPrefix row prev bpp filter n)] := rfl


def exprUses (e : Expr) (i : Nat) : Prop := match e with
| .var j => j = i
| .load _ a => exprUses a i
| .index a b _ => exprUses a i ∨ exprUses b i
| .field a _ => exprUses a i
| .bin _ _ a b => exprUses a i ∨ exprUses b i
| .un _ _ a => exprUses a i
| .cast _ a => exprUses a i
| .land a b => exprUses a i ∨ exprUses b i
| .lor a b => exprUses a i ∨ exprUses b i
| .cond c a b => exprUses c i ∨ exprUses a i ∨ exprUses b i
| .call _ _ => True
| .memcmp _ _ _ => True
| .strlen _ => True
| _ => False

theorem evalExpr_upd_other {p n s e i v} (h : ¬ exprUses e i) :
    evalExpr p n {s with locals := s.locals.upd i v} e = evalExpr p n s e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
      cases e <;> simp [evalExpr, exprUses] at h ⊢
      · simp [Locals.upd, h]
      all_goals try { simp_all }

theorem EvE.upd_other {p s e v i w} (he : EvE p s e v) (hnot : ¬ exprUses e i) :
    EvE p {s with locals := s.locals.upd i w} e v := by
  rcases he with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro n hn
  simpa using (evalExpr_upd_other (p := p) (n := n) (s := s) (e := e) (i := i) (v := w) hnot ▸ hK n hn)

/-! ### Filter 2 (`Up`) loop -/

theorem ni_png_loop0_iter
    (m : Mem) (bd : Nat) (d : List UInt8) (hm : m bd = some d)
    (row_off prev_off rowbytes bpp : Nat)
    (hlen : d.length < 2 ^ 64) (hrb : row_off + rowbytes ≤ d.length)
    (hpb : prev_off + rowbytes ≤ d.length)
    (hdisj : prev_off + rowbytes ≤ row_off ∨ row_off + rowbytes ≤ prev_off)
    (ro : Bool) :
    ∀ (n i : Nat) (s : State), rowbytes - i = n → i ≤ rowbytes →
      s.locals 0 = some (.ptr bd 0) →
      s.locals 1 = some (.int u64 row_off) →
      s.locals 2 = some (.int u64 prev_off) →
      s.locals 4 = some (.int u64 rowbytes) →
      s.locals 7 = some (.int u64 i) →
      s.mem = m.upd bd (patch d row_off (outPrefix ((d.drop row_off).take rowbytes)
        ((d.drop prev_off).take rowbytes) bpp 2 i)) →
      s.ro = false →
      ∃ s', ExS Gen.prog s Gen.ni_png_unfilter_row_loop0 .normal s' ∧
        s'.mem = m.upd bd (patch d row_off (outPrefix ((d.drop row_off).take rowbytes)
          ((d.drop prev_off).take rowbytes) bpp 2 rowbytes)) ∧
        s'.locals 7 = some (.int u64 rowbytes) ∧ s'.ro = false := by
  let row := (d.drop row_off).take rowbytes
  let prev := (d.drop prev_off).take rowbytes
  intro n
  induction n with
  | zero =>
      intro i s hdiff hi hl0 hl1 hl2 hl4 hl7 hmem hro
      have hieq : i = rowbytes := by omega
      subst i
      have hlt : EvE Gen.prog s (.bin .lt (some u64) (.var 7) (.var 4)) (boolVal false) := by
        simpa using ev_u64_lt (EvE.var hl7) (EvE.var hl4)
      have htf : truthy (boolVal false) = .ok false := rfl
      have hbody : ExS Gen.prog s
          (.ite (.bin .lt (some u64) (.var 7) (.var 4)) (.store (.int u8)
            (.index (.var 0) (.bin .add (some u64) (.var 1) (.var 7)) 1)
            (.cast u8 (.bin .add (some i32)
              (.cast i32 (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 1) (.var 7)) 1)))
              (.cast i32 (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 2) (.var 7)) 1))))))
            .brk) .brk s :=
        ExS.ite hlt htf ExS.brk
      have hloop : ExS Gen.prog s Gen.ni_png_unfilter_row_loop0 .normal s := by
        unfold Gen.ni_png_unfilter_row_loop0
        exact ExS.loop_brk hbody
      exact ⟨s, hloop, hmem, hl7, hro⟩
  | succ n ih =>
      intro i s hdiff hi hl0 hl1 hl2 hl4 hl7 hmem hro
      have hilt : i < rowbytes := by omega
      let acc := outPrefix row prev bpp 2 i
      let v : UInt8 := unfilterByte row prev bpp 2 i acc
      let srcN : Nat := byteAt d (row_off + i)
      let upN : Nat := byteAt d (prev_off + i)
      have haccLen : acc.length = i := by simp [acc, outPrefix_length]
      have hmemBlk : s.mem bd = some (patch d row_off acc) := by
        simp [hmem, hm, acc, row, prev]
      have hpBlk : row_off + i < (patch d row_off acc).length := by
        rw [patch_length]
        omega
      have hvar0 : EvE Gen.prog s (.var 0) (.ptr bd 0) := EvE.var hl0
      have hvar1 : EvE Gen.prog s (.var 1) (.int u64 row_off) := EvE.var hl1
      have hvar2 : EvE Gen.prog s (.var 2) (.int u64 prev_off) := EvE.var hl2
      have hvar7 : EvE Gen.prog s (.var 7) (.int u64 i) := EvE.var hl7
      have haddrR : EvE Gen.prog s (.bin .add (some u64) (.var 1) (.var 7)) (.int u64 (row_off+i)) :=
        ev_u64_add hvar1 hvar7 (by omega)
      have haddrP : EvE Gen.prog s (.bin .add (some u64) (.var 2) (.var 7)) (.int u64 (prev_off+i)) :=
        ev_u64_add hvar2 hvar7 (by omega)
      have hidxR : EvE Gen.prog s (.index (.var 0) (.bin .add (some u64) (.var 1) (.var 7)) 1)
          (.ptr bd (row_off+i)) := by
        apply EvE.index hvar0 haddrR
        simpa using (ptrAddN_ok' hmemBlk (by rw [patch_length]; omega : 0 + ((row_off+i)*1) ≤ (patch d row_off acc).length))
      have hidxP : EvE Gen.prog s (.index (.var 0) (.bin .add (some u64) (.var 2) (.var 7)) 1)
          (.ptr bd (prev_off+i)) := by
        apply EvE.index hvar0 haddrP
        simpa using (ptrAddN_ok' hmemBlk (by rw [patch_length]; omega : 0 + ((prev_off+i)*1) ≤ (patch d row_off acc).length))
      have hloadR0 : EvE Gen.prog s
          (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 1) (.var 7)) 1))
          (.int u8 (byteAt (patch d row_off acc) (row_off+i))) :=
        EvE.load hidxR (load_u8_block s.mem bd (row_off+i) (patch d row_off acc) hmemBlk hpBlk)
      have hpatchR : (patch d row_off acc).getD (row_off+i) 0 = d.getD (row_off+i) 0 :=
        patch_getD_old d row_off (row_off+i) acc (Or.inr (by omega))
      have hbyteR : byteAt (patch d row_off acc) (row_off+i) = srcN := by
        change ((patch d row_off acc).getD (row_off+i) 0).toNat = (d.getD (row_off+i) 0).toNat
        rw [hpatchR]
      have hloadR : EvE Gen.prog s
          (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 1) (.var 7)) 1))
          (.int u8 srcN) := by simpa [hbyteR] using hloadR0
      have hpBlkP : prev_off + i < (patch d row_off acc).length := by
        rw [patch_length]; omega
      have hloadP0 : EvE Gen.prog s
          (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 2) (.var 7)) 1))
          (.int u8 (byteAt (patch d row_off acc) (prev_off+i))) :=
        EvE.load hidxP (load_u8_block s.mem bd (prev_off+i) (patch d row_off acc) hmemBlk hpBlkP)
      have hpatchP : (patch d row_off acc).getD (prev_off+i) 0 = d.getD (prev_off+i) 0 :=
        patch_getD_old d row_off (prev_off+i) acc (by
          rcases hdisj with hdp | hrd
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))
      have hbyteP : byteAt (patch d row_off acc) (prev_off+i) = upN := by
        change ((patch d row_off acc).getD (prev_off+i) 0).toNat = (d.getD (prev_off+i) 0).toNat
        rw [hpatchP]
      have hloadP : EvE Gen.prog s
          (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 2) (.var 7)) 1))
          (.int u8 upN) := by simpa [hbyteP] using hloadP0
      have hcs : EvE Gen.prog s
          (.cast i32 (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 1) (.var 7)) 1)))
          (.int i32 srcN) := ev_cast_i32_u8_expr (byteAt_lt d (row_off+i)) hloadR
      have hcu : EvE Gen.prog s
          (.cast i32 (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 2) (.var 7)) 1)))
          (.int i32 upN) := ev_cast_i32_u8_expr (byteAt_lt d (prev_off+i)) hloadP
      have hadd : EvE Gen.prog s
          (.bin .add (some i32)
            (.cast i32 (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 1) (.var 7)) 1)))
            (.cast i32 (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 2) (.var 7)) 1))))
          (.int i32 (srcN + upN)) :=
        ev_i32_add_small hcs hcu (by have := byteAt_lt d (row_off+i); omega)
          (by have := byteAt_lt d (prev_off+i); omega) (by
            have h1 := byteAt_lt d (row_off+i); have h2 := byteAt_lt d (prev_off+i); omega)
      have hcv : EvE Gen.prog s
          (.cast u8 (.bin .add (some i32)
            (.cast i32 (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 1) (.var 7)) 1)))
            (.cast i32 (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 2) (.var 7)) 1)))))
          (.int u8 ((srcN + upN) % 256)) :=
        ev_cast_i32_u8 (by
          have h1 := byteAt_lt d (row_off+i); have h2 := byteAt_lt d (prev_off+i); omega) hadd
      have hvNat : v.toNat = (srcN + upN) % 256 := by
        have hrowGet := getD_drop_take d row_off rowbytes i hilt
        have hprevGet := getD_drop_take d prev_off rowbytes i hilt
        rw [List.getD_eq_getElem?_getD] at hrowGet hprevGet
        unfold v unfilterByte srcN upN
        simp [row, prev, byteAt, hrowGet, hprevGet]
      have hval : EvE Gen.prog s
          (.cast u8 (.bin .add (some i32)
            (.cast i32 (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 1) (.var 7)) 1)))
            (.cast i32 (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 2) (.var 7)) 1)))))
          (.int u8 v.toNat) := by
        simpa [hvNat.symm] using hcv
      have hstore : store s.mem (.int u8) (.ptr bd (row_off+i)) (.int u8 v.toNat) =
          .ok (m.upd bd (patch d row_off (acc ++ [v]))) := by
        rw [hmem]
        rw [store_u8_set _ bd (row_off+i) (patch d row_off acc)
          (by simpa [acc, row, prev] using hm) hpBlk v.toNat (UInt8.toNat_lt v)]
        have hvUInt : (v.toNat).toUInt8 = v := by apply UInt8.ext; simp
        rw [hvUInt, patch_append, haccLen]
        simp [Mem.upd_upd]
      have hstepStore : ExS Gen.prog s
          (.store (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 1) (.var 7)) 1)
            (.cast u8 (.bin .add (some i32)
              (.cast i32 (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 1) (.var 7)) 1)))
              (.cast i32 (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 2) (.var 7)) 1))))))
          .normal {s with mem := m.upd bd (patch d row_off (acc ++ [v]))} :=
        ExS.store hidxR hval (by simpa [hro]) hstore
      have hcond : EvE Gen.prog s (.bin .lt (some u64) (.var 7) (.var 4)) (boolVal true) := by
        simpa [hilt] using ev_u64_lt hvar7 (EvE.var hl4)
      let s1 : State := {s with mem := m.upd bd (patch d row_off (acc ++ [v]))}
      have hbody : ExS Gen.prog s
          (.ite (.bin .lt (some u64) (.var 7) (.var 4)) (.store (.int u8)
            (.index (.var 0) (.bin .add (some u64) (.var 1) (.var 7)) 1)
            (.cast u8 (.bin .add (some i32)
              (.cast i32 (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 1) (.var 7)) 1)))
              (.cast i32 (.load (.int u8) (.index (.var 0) (.bin .add (some u64) (.var 2) (.var 7)) 1))))))
            .brk) .normal s1 :=
        ExS.ite hcond (by rfl : truthy (boolVal true) = .ok true) (by simpa [s1] using hstepStore)
      have hset7 : EvE Gen.prog s1
          (.cast u64 (.bin .add (some u64) (.cast u64 (.var 7)) (.const (.int u64 1))))
          (.int u64 (i+1)) := by
        have hc : EvE Gen.prog s1 (.cast u64 (.var 7)) (.int u64 i) :=
          ev_cast_u64_self (by omega) (by simp [s1, hl7])
        have ha := ev_u64_add hc (EvE.const (v := .int u64 1)) (by omega)
        exact EvE.cast ha (by
          simp [evalCast, IntTy.u64, IntTy.modulus, IntTy.wrap]
          omega)
      have hstep : ExS Gen.prog s1
          (.set 7 (.cast u64 (.bin .add (some u64) (.cast u64 (.var 7)) (.const (.int u64 1)))))
          .normal {s1 with locals := s1.locals.upd 7 (.int u64 (i+1))} := ExS.set hset7
      let s2 : State := {s1 with locals := s1.locals.upd 7 (.int u64 (i+1))}
      have haccSucc : acc ++ [v] = outPrefix row prev bpp 2 (i+1) := by
        simp [acc, v, outPrefix]
      have hl0' : s2.locals 0 = some (.ptr bd 0) := by simp [s2, s1, hl0]
      have hl1' : s2.locals 1 = some (.int u64 row_off) := by simp [s2, s1, hl1]
      have hl2' : s2.locals 2 = some (.int u64 prev_off) := by simp [s2, s1, hl2]
      have hl4' : s2.locals 4 = some (.int u64 rowbytes) := by simp [s2, s1, hl4]
      have hl7' : s2.locals 7 = some (.int u64 (i+1)) := by simp [s2]
      have hmem' : s2.mem = m.upd bd (patch d row_off (outPrefix row prev bpp 2 (i+1))) := by
        simp [s2, s1, haccSucc]
      have hro' : s2.ro = false := by simp [s2, s1, hro]
      obtain ⟨s', hrec, hmemF, hl7F, hroF⟩ :=
        ih (i+1) s2 (by omega) (by omega) hl0' hl1' hl2' hl4' hl7' hmem' hro'
      refine ⟨s', ?_, hmemF, hl7F, hroF⟩
      unfold Gen.ni_png_unfilter_row_loop0
      exact ExS.loop_next hbody (Or.inl rfl) hstep
        (by simpa [Gen.ni_png_unfilter_row_loop0] using hrec)



theorem ev_cast_u8_u32_small {s : State} {a : Expr} {x : Nat} (hx : x < 256)
    (ha : EvE Gen.prog s a (.int u32 x)) :
    EvE Gen.prog s (.cast u8 a) (.int u8 x) :=
  EvE.cast ha (by simp [evalCast, IntTy.u32, IntTy.u8, IntTy.modulus,
    Nat.mod_eq_of_lt (by omega : x < 256)])

theorem ev_cast_u32_const_zero {s : State} :
    EvE Gen.prog s (.const (.int u32 0)) (.int u32 0) := EvE.const _

theorem ev_cast_u8_const_zero {s : State} :
    EvE Gen.prog s (.const (.int u32 0)) (.int u32 0) := EvE.const _


theorem ev_filter_eq_u32 {s : State} {i filter k : Nat} (hx : filter < 256)
    (hl : s.locals i = some (.int u8 filter)) :
    EvE Gen.prog s (.bin .eq (some u32) (.cast u32 (.var i)) (.const (.int u32 k)))
      (boolVal (decide (filter = k))) := by
  exact EvE.bin (ev_cast_u8_u32' hx hl) (EvE.const _)
    (by simp [evalBin, evalBinInt, binInt, intOf, isPtr, C.ptrEq, IntTy.u32])

theorem ev_filter_gt4 {s : State} {i filter : Nat} (hx : filter < 256)
    (hl : s.locals i = some (.int u8 filter)) :
    EvE Gen.prog s (.bin .gt (some u32) (.cast u32 (.var i)) (.const (.int u32 4)))
      (boolVal (decide (filter > 4))) := by
  exact EvE.bin (ev_cast_u8_u32' hx hl) (EvE.const _)
    (by simp [evalBin, evalBinInt, binInt, intOf, isPtr, C.ptrEq, IntTy.u32])

/-! ### Generic loop for filters 1, 3, 4 -/

theorem ni_png_loop1_iter
    (m : Mem) (bd : Nat) (d : List UInt8) (hm : m bd = some d)
    (row_off prev_off rowbytes bpp filter hasPrevRep : Nat)
    (hlen : d.length < 2 ^ 64) (hrb : row_off + rowbytes ≤ d.length)
    (hpb : hasPrevRep = 1 → prev_off + rowbytes ≤ d.length)
    (hdisj : hasPrevRep = 1 → prev_off + rowbytes ≤ row_off ∨ row_off + rowbytes ≤ prev_off)
    (hbpp1 : 1 ≤ bpp) (hbppRB : bpp ≤ rowbytes) (hfilter : filter < 256)
    (hfcase : filter = 1 ∨ filter = 3 ∨ filter = 4)
    (hhas : hasPrevRep = 0 ∨ hasPrevRep = 1)
    (ro : Bool) :
    ∀ (n i : Nat) (s : State), rowbytes - i = n → i ≤ rowbytes →
      s.locals 0 = some (.ptr bd 0) →
      s.locals 1 = some (.int u64 row_off) →
      s.locals 2 = some (.int u64 prev_off) →
      s.locals 3 = some (.int i32 hasPrevRep) →
      s.locals 4 = some (.int u64 rowbytes) →
      s.locals 5 = some (.int u64 bpp) →
      s.locals 6 = some (.int u8 filter) →
      s.locals 7 = some (.int u64 i) →
      s.mem = m.upd bd (patch d row_off (outPrefix ((d.drop row_off).take rowbytes)
        (pngPrevList d prev_off rowbytes hasPrevRep) bpp filter i)) →
      s.ro = false →
      ∃ s', ExS Gen.prog s Gen.ni_png_unfilter_row_loop1 .normal s' ∧
        s'.mem = m.upd bd (patch d row_off (outPrefix ((d.drop row_off).take rowbytes)
          (pngPrevList d prev_off rowbytes hasPrevRep) bpp filter rowbytes)) ∧
        s'.locals 7 = some (.int u64 rowbytes) ∧ s'.ro = false := by
  let row := (d.drop row_off).take rowbytes
  let prev := pngPrevList d prev_off rowbytes hasPrevRep
  let eRow : Expr := .bin .add (some u64) (.var 1) (.var 7)
  let eLeft : Expr := .bin .sub (some u64) eRow (.var 5)
  let ePrev : Expr := .bin .add (some u64) (.var 2) (.var 7)
  let eUL : Expr := .bin .sub (some u64) ePrev (.var 5)
  let eLoadRow : Expr := .load (.int u8) (.index (.var 0) eRow 1)
  let eLoadLeft : Expr := .cast u8 (.cond (.bin .ge (some u64) (.var 7) (.var 5))
      (.cast u32 (.load (.int u8) (.index (.var 0) eLeft 1))) (.const (.int u32 0)))
  let eLoadUp : Expr := .cast u8 (.cond (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
      (.cast u32 (.load (.int u8) (.index (.var 0) ePrev 1))) (.const (.int u32 0)))
  let eLoadUL : Expr := .cast u8 (.cond
      (.land (.bin .ne (some i32) (.var 3) (.const (.int i32 0))) (.bin .ge (some u64) (.var 7) (.var 5)))
      (.cast u32 (.load (.int u8) (.index (.var 0) eUL 1))) (.const (.int u32 0)))
  have husesL8 : ¬ exprUses eLoadLeft 8 := by simp [exprUses, eLoadLeft, eLeft, eRow]
  have husesU8 : ¬ exprUses eLoadUp 8 := by simp [exprUses, eLoadUp, ePrev]
  have husesU9 : ¬ exprUses eLoadUp 9 := by simp [exprUses, eLoadUp, ePrev]
  have husesU10 : ¬ exprUses eLoadUp 10 := by simp [exprUses, eLoadUp, ePrev]
  have husesUL8 : ¬ exprUses eLoadUL 8 := by simp [exprUses, eLoadUL, eUL, ePrev]
  have husesUL9 : ¬ exprUses eLoadUL 9 := by simp [exprUses, eLoadUL, eUL, ePrev]
  have husesUL10 : ¬ exprUses eLoadUL 10 := by simp [exprUses, eLoadUL, eUL, ePrev]
  intro n
  induction n with
  | zero =>
      intro i s hdiff hi hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hmem hro
      have hieq : i = rowbytes := by omega
      subst i
      have hlt : EvE Gen.prog s (.bin .lt (some u64) (.var 7) (.var 4)) (boolVal false) := by
        simpa using ev_u64_lt (EvE.var hl7) (EvE.var hl4)
      have hloop : ExS Gen.prog s Gen.ni_png_unfilter_row_loop1 .normal s := by
        unfold Gen.ni_png_unfilter_row_loop1
        exact ExS.loop_brk (ExS.ite (bc := false) hlt (by rfl) ExS.brk)
      exact ⟨s, hloop, hmem, hl7, hro⟩
  | succ n ih =>
      intro i s hdiff hi hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hmem hro
      have hilt : i < rowbytes := by omega
      let acc := outPrefix row prev bpp filter i
      let v : UInt8 := unfilterByte row prev bpp filter i acc
      let srcN : Nat := byteAt d (row_off+i)
      let leftN : Nat := if bpp ≤ i then (acc.getD (i-bpp) 0).toNat else 0
      let upN : Nat := if hasPrevRep = 1 then byteAt d (prev_off+i) else 0
      let ulN : Nat := if hasPrevRep = 1 ∧ bpp ≤ i then byteAt d (prev_off+i-bpp) else 0
      have haccLen : acc.length = i := by simp [acc, outPrefix_length]
      have hmemBlk : s.mem bd = some (patch d row_off acc) := by
        simp [hmem, hm, acc, row, prev]
      have hpBlk : row_off + i < (patch d row_off acc).length := by rw [patch_length]; omega
      have hvar0 : EvE Gen.prog s (.var 0) (.ptr bd 0) := EvE.var hl0
      have hvar1 : EvE Gen.prog s (.var 1) (.int u64 row_off) := EvE.var hl1
      have hvar2 : EvE Gen.prog s (.var 2) (.int u64 prev_off) := EvE.var hl2
      have hvar3 : EvE Gen.prog s (.var 3) (.int i32 hasPrevRep) := EvE.var hl3
      have hvar4 : EvE Gen.prog s (.var 4) (.int u64 rowbytes) := EvE.var hl4
      have hvar5 : EvE Gen.prog s (.var 5) (.int u64 bpp) := EvE.var hl5
      have hvar6 : EvE Gen.prog s (.var 6) (.int u8 filter) := EvE.var hl6
      have hvar7 : EvE Gen.prog s (.var 7) (.int u64 i) := EvE.var hl7
      have heRow : EvE Gen.prog s eRow (.int u64 (row_off+i)) := by
        dsimp [eRow]; exact ev_u64_add hvar1 hvar7 (by omega)
      have hloadRow : EvE Gen.prog s eLoadRow (.int u8 srcN) := by
        have h0 := ev_load_at s hl0 (patch d row_off acc) hmemBlk heRow hpBlk
        have hpatch : (patch d row_off acc).getD (row_off+i) 0 = d.getD (row_off+i) 0 :=
          patch_getD_old d row_off (row_off+i) acc (Or.inr (by omega))
        rw [List.getD_eq_getElem?_getD] at hpatch
        simpa [eLoadRow, srcN, byteAt, hpatch] using h0
      have hgeCond : EvE Gen.prog s (.bin .ge (some u64) (.var 7) (.var 5))
          (boolVal (decide (bpp ≤ i))) := ev_u64_ge hvar7 hvar5
      have hneHas : EvE Gen.prog s (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
          (boolVal (decide (hasPrevRep ≠ 0))) :=
        ev_i32_ne_zero hl3 (by rcases hhas with rfl | rfl <;> omega)
      have hpatchPrev (hh : hasPrevRep = 1) (j : Nat) (hj : j < rowbytes) :
          (patch d row_off acc).getD (prev_off+j) 0 = d.getD (prev_off+j) 0 := by
        apply patch_getD_old
        have hpb' := hpb hh
        have hdisj' := hdisj hh
        rcases hdisj' with hdp | hrd
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have hleftE : EvE Gen.prog s eLoadLeft (.int u8 leftN) := by
        by_cases hge : bpp ≤ i
        · have htf : truthy (boolVal (decide (bpp ≤ i))) = .ok true := by exact truthy_decide_true hge
          have heLeft : EvE Gen.prog s eLeft (.int u64 (row_off+i-bpp)) := by
            dsimp [eLeft]
            exact ev_u64_sub heRow hvar5 (by omega) (by omega)
          have hpLeft : row_off+i-bpp < (patch d row_off acc).length := by rw [patch_length]; omega
          have h0 := ev_load_at s hl0 (patch d row_off acc) hmemBlk heLeft hpLeft
          have hpatch : (patch d row_off acc).getD (row_off+i-bpp) 0 = acc.getD (i-bpp) 0 := by
            have htmp := patch_getD_mem d row_off (i-bpp) acc (by omega) (by omega)
            simpa [show row_off + (i-bpp) = row_off+i-bpp by omega] using htmp
          have hload : EvE Gen.prog s (.load (.int u8) (.index (.var 0) eLeft 1))
              (.int u8 (acc.getD (i-bpp) 0).toNat) := by
            rw [List.getD_eq_getElem?_getD] at hpatch
            simpa [byteAt, hpatch] using h0
          have hcast32 : EvE Gen.prog s (.cast u32 (.load (.int u8) (.index (.var 0) eLeft 1)))
              (.int u32 (acc.getD (i-bpp) 0).toNat) :=
            EvE.cast hload (by simp [evalCast, IntTy.u8, IntTy.u32, IntTy.modulus,
              Nat.mod_eq_of_lt (by have := UInt8.toNat_lt (acc.getD (i-bpp) 0); omega)])
          have hcond : EvE Gen.prog s
              (.cond (.bin .ge (some u64) (.var 7) (.var 5))
                (.cast u32 (.load (.int u8) (.index (.var 0) eLeft 1))) (.const (.int u32 0)))
              (.int u32 (acc.getD (i-bpp) 0).toNat) :=
            EvE.cond hgeCond htf (by simpa using hcast32)
          have hres := ev_cast_u8_u32_small (by have := UInt8.toNat_lt (acc.getD (i-bpp) 0); omega) hcond
          simpa [eLoadLeft, leftN, hge] using hres
        · have htf : truthy (boolVal (decide (bpp ≤ i))) = .ok false := by exact truthy_decide_false hge
          have hcond : EvE Gen.prog s
              (.cond (.bin .ge (some u64) (.var 7) (.var 5))
                (.cast u32 (.load (.int u8) (.index (.var 0) eLeft 1))) (.const (.int u32 0)))
              (.int u32 0) :=
            EvE.cond hgeCond htf (EvE.const _)
          have hres := ev_cast_u8_u32_small (x := 0) (by omega) hcond
          simpa [eLoadLeft, leftN, hge] using hres
      have hupE : EvE Gen.prog s eLoadUp (.int u8 upN) := by
        rcases hhas with hp0 | hp1
        · have htf : truthy (boolVal (decide (hasPrevRep ≠ 0))) = .ok false := by exact truthy_decide_false (by omega)
          have hcond : EvE Gen.prog s
              (.cond (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
                (.cast u32 (.load (.int u8) (.index (.var 0) ePrev 1))) (.const (.int u32 0)))
              (.int u32 0) := EvE.cond hneHas htf (EvE.const _)
          have hres := ev_cast_u8_u32_small (x := 0) (by omega) hcond
          simpa [eLoadUp, upN, hp0] using hres
        · have htf : truthy (boolVal (decide (hasPrevRep ≠ 0))) = .ok true := by exact truthy_decide_true (by omega)
          have hePrev : EvE Gen.prog s ePrev (.int u64 (prev_off+i)) := by
            dsimp [ePrev]
            exact ev_u64_add hvar2 hvar7 (by have := hpb hp1; omega)
          have hpPrev : prev_off+i < (patch d row_off acc).length := by rw [patch_length]; omega
          have h0 := ev_load_at s hl0 (patch d row_off acc) hmemBlk hePrev hpPrev
          have hload : EvE Gen.prog s (.load (.int u8) (.index (.var 0) ePrev 1))
              (.int u8 (byteAt d (prev_off+i))) := by
            have hp := hpatchPrev hp1 i hilt
            rw [List.getD_eq_getElem?_getD] at hp
            simpa [byteAt, hp] using h0
          have hcast32 : EvE Gen.prog s (.cast u32 (.load (.int u8) (.index (.var 0) ePrev 1)))
              (.int u32 (byteAt d (prev_off+i))) :=
            EvE.cast hload (by simp [evalCast, IntTy.u8, IntTy.u32, IntTy.modulus,
              Nat.mod_eq_of_lt (by have := byteAt_lt d (prev_off+i); omega)])
          have hcond : EvE Gen.prog s
              (.cond (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
                (.cast u32 (.load (.int u8) (.index (.var 0) ePrev 1))) (.const (.int u32 0)))
              (.int u32 (byteAt d (prev_off+i))) := EvE.cond hneHas htf (by simpa using hcast32)
          have hres := ev_cast_u8_u32_small (by have := byteAt_lt d (prev_off+i); omega) hcond
          simpa [eLoadUp, upN, hp1] using hres
      have hland : EvE Gen.prog s
          (.land (.bin .ne (some i32) (.var 3) (.const (.int i32 0))) (.bin .ge (some u64) (.var 7) (.var 5)))
          (boolVal (decide (hasPrevRep ≠ 0 ∧ bpp ≤ i))) := by
        rcases hhas with hp0 | hp1
        · have htf : truthy (boolVal (decide (hasPrevRep ≠ 0))) = .ok false := by exact truthy_decide_false (by omega)
          simpa [hp0] using (EvE.land_false hneHas htf)
        · have htf : truthy (boolVal (decide (hasPrevRep ≠ 0))) = .ok true := by exact truthy_decide_true (by omega)
          have hbb : truthy (boolVal (decide (bpp ≤ i))) = .ok (decide (bpp ≤ i)) := truthy_boolVal _
          simpa [hp1] using (EvE.land_true hneHas htf hgeCond hbb)
      have hulE : EvE Gen.prog s eLoadUL (.int u8 ulN) := by
        by_cases hall : hasPrevRep = 1 ∧ bpp ≤ i
        · have htf : truthy (boolVal (decide (hasPrevRep ≠ 0 ∧ bpp ≤ i))) = .ok true := by
            exact truthy_decide_true (by omega)
          have hePrev : EvE Gen.prog s ePrev (.int u64 (prev_off+i)) := by
            dsimp [ePrev]
            exact ev_u64_add hvar2 hvar7 (by have := hpb hall.1; omega)
          have heUL : EvE Gen.prog s eUL (.int u64 (prev_off+i-bpp)) := by
            dsimp [eUL]
            exact ev_u64_sub hePrev hvar5 (by omega) (by omega)
          have hpUL : prev_off+i-bpp < (patch d row_off acc).length := by rw [patch_length]; omega
          have h0 := ev_load_at s hl0 (patch d row_off acc) hmemBlk heUL hpUL
          have hload : EvE Gen.prog s (.load (.int u8) (.index (.var 0) eUL 1))
              (.int u8 (byteAt d (prev_off+i-bpp))) := by
            have hp := hpatchPrev hall.1 (i-bpp) (by omega)
            rw [List.getD_eq_getElem?_getD] at hp
            have hpidx : prev_off + (i-bpp) = prev_off+i-bpp := by omega
            rw [hpidx] at hp
            simpa [byteAt, hp] using h0
          have hcast32 : EvE Gen.prog s (.cast u32 (.load (.int u8) (.index (.var 0) eUL 1)))
              (.int u32 (byteAt d (prev_off+i-bpp))) :=
            EvE.cast hload (by simp [evalCast, IntTy.u8, IntTy.u32, IntTy.modulus,
              Nat.mod_eq_of_lt (by have := byteAt_lt d (prev_off+i-bpp); omega)])
          have hcond : EvE Gen.prog s
              (.cond (.land (.bin .ne (some i32) (.var 3) (.const (.int i32 0))) (.bin .ge (some u64) (.var 7) (.var 5)))
                (.cast u32 (.load (.int u8) (.index (.var 0) eUL 1))) (.const (.int u32 0)))
              (.int u32 (byteAt d (prev_off+i-bpp))) := EvE.cond hland htf (by simpa using hcast32)
          have hres := ev_cast_u8_u32_small (by have := byteAt_lt d (prev_off+i-bpp); omega) hcond
          simpa [eLoadUL, ulN, hall] using hres
        · have htf : truthy (boolVal (decide (hasPrevRep ≠ 0 ∧ bpp ≤ i))) = .ok false := by
            exact truthy_decide_false (by omega)
          have hcond : EvE Gen.prog s
              (.cond (.land (.bin .ne (some i32) (.var 3) (.const (.int i32 0))) (.bin .ge (some u64) (.var 7) (.var 5)))
                (.cast u32 (.load (.int u8) (.index (.var 0) eUL 1))) (.const (.int u32 0)))
              (.int u32 0) := EvE.cond hland htf (EvE.const _)
          have hres := ev_cast_u8_u32_small (x := 0) (by omega) hcond
          simpa [eLoadUL, ulN, hall] using hres
      let s8 : State := {s with locals := s.locals.upd 8 (.int u8 srcN)}
      have hset8 : ExS Gen.prog s (.set 8 eLoadRow) .normal s8 :=
        ExS.set hloadRow
      let s9 : State := {s8 with locals := s8.locals.upd 9 (.int u8 leftN)}
      have hset9 : ExS Gen.prog s8 (.set 9 eLoadLeft) .normal s9 :=
        ExS.set (EvE.upd_other hleftE husesL8)
      let s10 : State := {s9 with locals := s9.locals.upd 10 (.int u8 upN)}
      have hup8 : EvE Gen.prog s8 eLoadUp (.int u8 upN) :=
        EvE.upd_other (i := 8) (w := .int u8 srcN) hupE husesU8
      have hup9 : EvE Gen.prog s9 eLoadUp (.int u8 upN) := by
        simpa [s9, s8] using (EvE.upd_other (i := 9) (w := .int u8 leftN) hup8 husesU9)
      have hup10 : EvE Gen.prog s10 eLoadUp (.int u8 upN) := by
        simpa [s10, s9, s8] using (EvE.upd_other (i := 10) (w := .int u8 upN) hup9 husesU10)
      have hset10 : ExS Gen.prog s9 (.set 10 eLoadUp) .normal s10 :=
        ExS.set hup9
      let s11 : State := {s10 with locals := s10.locals.upd 11 (.int u8 ulN)}
      have hul8 : EvE Gen.prog s8 eLoadUL (.int u8 ulN) :=
        EvE.upd_other (i := 8) (w := .int u8 srcN) hulE husesUL8
      have hul9 : EvE Gen.prog s9 eLoadUL (.int u8 ulN) := by
        simpa [s9, s8] using (EvE.upd_other (i := 9) (w := .int u8 leftN) hul8 husesUL9)
      have hul10 : EvE Gen.prog s10 eLoadUL (.int u8 ulN) := by
        simpa [s10, s9, s8] using (EvE.upd_other (i := 10) (w := .int u8 upN) hul9 husesUL10)
      have hset11 : ExS Gen.prog s10 (.set 11 eLoadUL) .normal s11 :=
        ExS.set hul10
      have hl8 : s11.locals 8 = some (.int u8 srcN) := by simp [s11, s10, s9, s8]
      have hl9 : s11.locals 9 = some (.int u8 leftN) := by simp [s11, s10, s9, s8]
      have hl10 : s11.locals 10 = some (.int u8 upN) := by simp [s11, s10, s9]
      have hl11 : s11.locals 11 = some (.int u8 ulN) := by simp [s11, s10]
      have hl6' : s11.locals 6 = some (.int u8 filter) := by simp [s11, s10, s9, s8, hl6]
      have hl7' : s11.locals 7 = some (.int u64 i) := by simp [s11, s10, s9, s8, hl7]
      have hrowAddr : EvE Gen.prog s11 (.index (.var 0) eRow 1) (.ptr bd (row_off+i)) := by
        have hv0 : EvE Gen.prog s11 (.var 0) (.ptr bd 0) :=
          EvE.var (p := Gen.prog) (s := s11) (i := 0) (v := .ptr bd 0) (by simp [s11,s10,s9,s8,hl0])
        have hv1 : EvE Gen.prog s11 (.var 1) (.int u64 row_off) :=
          EvE.var (p := Gen.prog) (s := s11) (i := 1) (v := .int u64 row_off) (by simp [s11,s10,s9,s8,hl1])
        have heRow' : EvE Gen.prog s11 eRow (.int u64 (row_off+i)) := by
          dsimp [eRow]
          exact ev_u64_add hv1 (EvE.var (p := Gen.prog) (s := s11) (i := 7) (v := .int u64 i) hl7') (by omega)
        exact EvE.index hv0 heRow' (by
          simpa using (ptrAddN_ok' (by simp [s11,s10,s9,s8,hmemBlk] : s11.mem bd = some (patch d row_off acc))
            (by rw [patch_length]; omega : 0 + ((row_off+i)*1) ≤ (patch d row_off acc).length)))
      have hsrcI : EvE Gen.prog s11 (.cast i32 (.var 8)) (.int i32 srcN) :=
        ev_cast_i32_u8_expr (by have := byteAt_lt d (row_off+i); omega) (EvE.var hl8)
      have hleftI : EvE Gen.prog s11 (.cast i32 (.var 9)) (.int i32 leftN) :=
        ev_cast_i32_u8_expr (by
          by_cases hge : bpp ≤ i
          · have hb := UInt8.toNat_lt (acc.getD (i-bpp) 0)
            simpa [leftN, hge] using hb
          · simp [leftN, hge]) (EvE.var hl9)
      have hupBound : upN < 256 := by
        by_cases hp : hasPrevRep = 1
        · have hb := byteAt_lt d (prev_off+i)
          simpa [upN, hp] using hb
        · simp [upN, hp]
      have hulBound : ulN < 256 := by
        by_cases hp : hasPrevRep = 1 ∧ bpp ≤ i
        · have hb := byteAt_lt d (prev_off+i-bpp)
          simpa [ulN, hp] using hb
        · simp [ulN, hp]
      have hleftBound : leftN < 256 := by
        by_cases hge : bpp ≤ i
        · have hb := UInt8.toNat_lt (acc.getD (i-bpp) 0)
          simpa [leftN, hge] using hb
        · simp [leftN, hge]
      have hrowGet := getD_drop_take d row_off rowbytes i hilt
      have hprevGet := getD_drop_take d prev_off rowbytes i hilt
      have hprevGet2 := getD_drop_take d prev_off rowbytes (i-bpp) (by omega)
      rw [List.getD_eq_getElem?_getD] at hrowGet hprevGet hprevGet2
      have hleftAlt (hge : bpp ≤ i) : (acc.getD (i-bpp) 0).toNat = leftN := by
        simp [leftN, hge]
      have hleftAltG (hge : bpp ≤ i) : (acc[i-bpp]?.getD 0).toNat = leftN := by
        rw [← List.getD_eq_getElem?_getD]
        exact hleftAlt hge
      have hpf : (prev.getD i 0).toNat = upN := by
        rcases hhas with hp0 | hp1
        · simp [prev, pngPrevList, hp0, upN]
        · simp [prev, pngPrevList, hp1, upN, hprevGet, byteAt]
      have hpfG : ((prev[i]?.getD 0)).toNat = upN := by
        rw [← List.getD_eq_getElem?_getD]
        exact hpf
      have hpulf (hge : bpp ≤ i) : (prev.getD (i-bpp) 0).toNat = ulN := by
        rcases hhas with hp0 | hp1
        · simp [prev, pngPrevList, hp0, ulN, hge]
        · simp [prev, pngPrevList, hp1, ulN, hge, hprevGet2, byteAt,
            show prev_off + (i-bpp) = prev_off+i-bpp by omega]
      have hpulfG (hge : bpp ≤ i) : ((prev[i-bpp]?.getD 0)).toNat = ulN := by
        rw [← List.getD_eq_getElem?_getD]
        exact hpulf hge
      have hspecNat : v.toNat = (unfilterByte row prev bpp filter i acc).toNat := by
        unfold v
        rfl
      have hst : store s11.mem (.int u8) (.ptr bd (row_off+i)) (.int u8 v.toNat) =
          .ok (m.upd bd (patch d row_off (acc ++ [v]))) := by
        rw [show s11.mem = m.upd bd (patch d row_off acc) by
          simp [s11,s10,s9,s8,hmem, acc, row, prev]]
        rw [store_u8_set _ bd (row_off+i) (patch d row_off acc)
          (by simpa [acc,row,prev] using hm) hpBlk v.toNat (UInt8.toNat_lt v)]
        have hvUInt : (v.toNat).toUInt8 = v := by apply UInt8.ext; simp
        rw [hvUInt, patch_append, haccLen]
        simp [Mem.upd_upd]
      have hstEx (val : Expr) (hv : EvE Gen.prog s11 val (.int u8 v.toNat)) :
          ExS Gen.prog s11 (.store (.int u8) (.index (.var 0) eRow 1) val)
            .normal {s11 with mem := m.upd bd (patch d row_off (acc ++ [v]))} :=
        ExS.store hrowAddr hv (by simp [s11,s10,s9,s8,hro]) hst
      have hfinal : ExS Gen.prog s11
          (.ite (.bin .eq (some u32) (.cast u32 (.var 6)) (.const (.int u32 1)))
            (.store (.int u8) (.index (.var 0) eRow 1)
              (.cast u8 (.bin .add (some i32) (.cast i32 (.var 8)) (.cast i32 (.var 9)))))
            (.ite (.bin .eq (some u32) (.cast u32 (.var 6)) (.const (.int u32 3)))
              (.store (.int u8) (.index (.var 0) eRow 1)
                (.cast u8 (.bin .add (some i32) (.cast i32 (.var 8))
                  (.cast i32 (.cast u8 (.bin .shr (some i32)
                    (.bin .add (some i32) (.cast i32 (.cast u16 (.var 9))) (.cast i32 (.cast u16 (.var 10))))
                    (.const (.int u32 1))))))))
              (.store (.int u8) (.index (.var 0) eRow 1)
                (.cast u8 (.bin .add (some i32) (.cast i32 (.var 8))
                  (.cast i32 (.call 10 [(.var 9), (.var 10), (.var 11)])))))))
          .normal {s11 with mem := m.upd bd (patch d row_off (acc ++ [v]))} := by
        have hcond1 := ev_filter_eq_u32 (s := s11) (i := 6) (filter := filter) (k := 1) hfilter hl6'
        by_cases hf1 : filter = 1
        · subst filter
          have htt : truthy (boolVal (decide (1 = 1))) = .ok true := rfl
          have hform : (unfilterByte row prev bpp 1 i acc).toNat = (srcN + leftN) % 256 := by
            by_cases hge : bpp ≤ i
            · simp [unfilterByte, row, srcN, byteAt, hrowGet, hleftAltG hge, hge]
            · simp [unfilterByte, row, srcN, byteAt, hrowGet, hge, leftN]
          have hv : v.toNat = (srcN + leftN) % 256 := by rw [hspecNat, hform]
          have hsum := ev_i32_add_small hsrcI hleftI
            (by have := byteAt_lt d (row_off+i); omega) (by omega : leftN < 4294967296)
            (by have := byteAt_lt d (row_off+i); omega)
          have hcast := ev_cast_i32_u8 (by have := byteAt_lt d (row_off+i); omega) hsum
          exact ExS.ite hcond1 htt (hstEx _ (by simpa [hv] using hcast))
        · have htf : truthy (boolVal (decide (filter = 1))) = .ok false := by
            exact truthy_decide_false hf1
          have hcond3 := ev_filter_eq_u32 (s := s11) (i := 6) (filter := filter) (k := 3) hfilter hl6'
          by_cases hf3 : filter = 3
          · subst filter
            have htt : truthy (boolVal (decide (3 = 3))) = .ok true := rfl
            have havgLt : (leftN + upN) / 2 < 256 := by omega
            have hform : (unfilterByte row prev bpp 3 i acc).toNat =
                (srcN + (leftN + upN) / 2) % 256 := by
              by_cases hge : bpp ≤ i
              · simp [unfilterByte, row, srcN, byteAt, hrowGet, hleftAltG hge, hge, hpfG]
              · simp [unfilterByte, row, srcN, byteAt, hrowGet, hge, leftN, hpfG, ulN]
            have hv : v.toNat = (srcN + (leftN + upN) / 2) % 256 := by rw [hspecNat, hform]
            have h9u16 := ev_cast_u8_u16 hleftBound hl9
            have h9i32 := ev_i32_from_u16 (by omega : leftN < 65536) h9u16
            have h10u16 := ev_cast_u8_u16 hupBound hl10
            have h10i32 := ev_i32_from_u16 (by omega : upN < 65536) h10u16
            have hadd := ev_i32_add_small h9i32 h10i32 (by omega) (by omega) (by omega)
            have hshr := ev_i32_shr_one (by omega : leftN + upN < 2147483648) hadd
            have hcastAvg0 := ev_cast_i32_u8 (by omega : (leftN+upN)/2 < 2147483648) hshr
            have hcastAvg : EvE Gen.prog s11 (.cast u8 (.bin .shr (some i32)
                (.bin .add (some i32) (.cast i32 (.cast u16 (.var 9))) (.cast i32 (.cast u16 (.var 10))))
                (.const (.int u32 1)))) (.int u8 ((leftN+upN)/2)) := by
              simpa [Nat.mod_eq_of_lt havgLt] using hcastAvg0
            have hcastAvgI : EvE Gen.prog s11 (.cast i32 (.cast u8 (.bin .shr (some i32)
                (.bin .add (some i32) (.cast i32 (.cast u16 (.var 9))) (.cast i32 (.cast u16 (.var 10))))
                (.const (.int u32 1))))) (.int i32 ((leftN+upN)/2)) :=
              ev_cast_i32_u8_expr havgLt hcastAvg
            have hadd2 := ev_i32_add_small hsrcI hcastAvgI
              (by have := byteAt_lt d (row_off+i); omega) (by omega)
              (by have := byteAt_lt d (row_off+i); omega)
            have hcast := ev_cast_i32_u8 (by have := byteAt_lt d (row_off+i); omega) hadd2
            exact ExS.ite hcond1 htf (ExS.ite hcond3 htt (hstEx _ (by simpa [hv] using hcast)))
          · have hf4 : filter = 4 := by
              rcases hfcase with h1 | h3 | h4 <;> omega
            subst filter
            have htf3 : truthy (boolVal (decide (4 = 3))) = .ok false := rfl
            have hpl := paeth_lt_256 leftN upN ulN hleftBound hupBound hulBound
            have hform : (unfilterByte row prev bpp 4 i acc).toNat =
                (srcN + paeth leftN upN ulN) % 256 := by
              by_cases hge : bpp ≤ i
              · simp [unfilterByte, row, srcN, byteAt, hrowGet, hleftAltG hge, hge, hpfG, hpulfG hge]
              · simp [unfilterByte, row, srcN, byteAt, hrowGet, hge, leftN, hpfG, ulN]
            have hv : v.toNat = (srcN + paeth leftN upN ulN) % 256 := by rw [hspecNat, hform]
            rcases ni_paeth_exs s11.mem leftN upN ulN hleftBound hupBound hulBound true with ⟨sP, hP⟩
            have hcall : EvE Gen.prog s11 (.call 10 [(.var 9), (.var 10), (.var 11)])
                (.int u8 (paeth leftN upN ulN)) :=
              EvE.call (EvArgs.cons (EvE.var hl9) (EvArgs.cons (EvE.var hl10) (EvArgs.cons (EvE.var hl11) EvArgs.nil)))
                rfl rfl hP
            have hcallI : EvE Gen.prog s11 (.cast i32 (.call 10 [(.var 9), (.var 10), (.var 11)]))
                (.int i32 (paeth leftN upN ulN)) := ev_cast_i32_u8_expr hpl hcall
            have hadd2 := ev_i32_add_small hsrcI hcallI
              (by have := byteAt_lt d (row_off+i); omega) (by omega : paeth leftN upN ulN < 4294967296)
              (by have hb := byteAt_lt d (row_off+i); omega)
            have hcast := ev_cast_i32_u8 (by have hb := byteAt_lt d (row_off+i); omega) hadd2
            have hnested : ExS Gen.prog s11
                (.ite (.bin .eq (some u32) (.cast u32 (.var 6)) (.const (.int u32 3)))
                  (.store (.int u8) (.index (.var 0) eRow 1)
                    (.cast u8 (.bin .add (some i32) (.cast i32 (.var 8))
                      (.cast i32 (.cast u8 (.bin .shr (some i32)
                        (.bin .add (some i32) (.cast i32 (.cast u16 (.var 9))) (.cast i32 (.cast u16 (.var 10))))
                        (.const (.int u32 1))))))))
                  (.store (.int u8) (.index (.var 0) eRow 1)
                    (.cast u8 (.bin .add (some i32) (.cast i32 (.var 8))
                      (.cast i32 (.call 10 [(.var 9), (.var 10), (.var 11)]))))))
                .normal {s11 with mem := m.upd bd (patch d row_off (acc ++ [v]))} := by
              apply ExS.ite hcond3
              · rfl
              · exact hstEx _ (by simpa [hv] using hcast)
            exact ExS.ite hcond1 htf hnested
      let s1 : State := {s11 with mem := m.upd bd (patch d row_off (acc ++ [v]))}
      have hset7 : EvE Gen.prog s1
          (.cast u64 (.bin .add (some u64) (.cast u64 (.var 7)) (.const (.int u64 1))))
          (.int u64 (i+1)) := by
        have hc : EvE Gen.prog s1 (.cast u64 (.var 7)) (.int u64 i) :=
          ev_cast_u64_self (by omega) (by simp [s1, s11, s10, s9, s8, hl7])
        have ha := ev_u64_add hc (EvE.const (v := .int u64 1)) (by omega)
        exact EvE.cast ha (by
          simp [evalCast, IntTy.u64, IntTy.modulus, IntTy.wrap]
          omega)
      have hstep : ExS Gen.prog s1
          (.set 7 (.cast u64 (.bin .add (some u64) (.cast u64 (.var 7)) (.const (.int u64 1)))))
          .normal {s1 with locals := s1.locals.upd 7 (.int u64 (i+1))} := ExS.set hset7
      let s2 : State := {s1 with locals := s1.locals.upd 7 (.int u64 (i+1))}
      have haccSucc : acc ++ [v] = outPrefix row prev bpp filter (i+1) := by
        simp [acc, v, outPrefix]
      have hl0' : s2.locals 0 = some (.ptr bd 0) := by simp [s2,s1,s11,s10,s9,s8,hl0]
      have hl1' : s2.locals 1 = some (.int u64 row_off) := by simp [s2,s1,s11,s10,s9,s8,hl1]
      have hl2' : s2.locals 2 = some (.int u64 prev_off) := by simp [s2,s1,s11,s10,s9,s8,hl2]
      have hl3' : s2.locals 3 = some (.int i32 hasPrevRep) := by simp [s2,s1,s11,s10,s9,s8,hl3]
      have hl4' : s2.locals 4 = some (.int u64 rowbytes) := by simp [s2,s1,s11,s10,s9,s8,hl4]
      have hl5' : s2.locals 5 = some (.int u64 bpp) := by simp [s2,s1,s11,s10,s9,s8,hl5]
      have hl6'' : s2.locals 6 = some (.int u8 filter) := by simp [s2,s1,s11,s10,s9,s8,hl6]
      have hl7'' : s2.locals 7 = some (.int u64 (i+1)) := by simp [s2]
      have hmem' : s2.mem = m.upd bd (patch d row_off (outPrefix row prev bpp filter (i+1))) := by
        simp [s2,s1,haccSucc]
      have hro' : s2.ro = false := by simp [s2,s1,s11,s10,s9,s8,hro]
      obtain ⟨s', hrec, hmemF, hl7F, hroF⟩ :=
        ih (i+1) s2 (by omega) (by omega) hl0' hl1' hl2' hl3' hl4' hl5' hl6'' hl7'' hmem' hro'
      refine ⟨s', ?_, hmemF, hl7F, hroF⟩
      unfold Gen.ni_png_unfilter_row_loop1
      apply ExS.loop_next
      · exact ExS.ite (bc := true) (ev_u64_lt (EvE.var hl7) (EvE.var hl4)) (truthy_decide_true hilt)
          (ExS.seq hset8 (ExS.seq hset9 (ExS.seq hset10 (ExS.seq hset11 hfinal))))
      · exact Or.inl rfl
      · exact hstep
      · simpa [Gen.ni_png_unfilter_row_loop1] using hrec

theorem upd_same_mem (m : Mem) (bd : Nat) (d : List UInt8) (hm : m bd = some d) :
    m.upd bd d = m := by
  funext b
  by_cases h : b = bd
  · subst b
    simp [hm]
  · simp [Mem.upd, h]

theorem outPrefix_filter2_zero (row prev : List UInt8) (bpp : Nat) :
    ∀ n, n ≤ row.length → (∀ i, i < n → (prev.getD i 0).toNat = 0) →
      outPrefix row prev bpp 2 n = row.take n
| 0, _, _ => by simp [outPrefix]
| n+1, hnlen, hz => by
    have hz' : ∀ i, i < n → (prev.getD i 0).toNat = 0 := by intro i hi; exact hz i (by omega)
    have hnlt : n < row.length := by omega
    rw [outPrefix, outPrefix_filter2_zero row prev bpp n (by omega) hz']
    have hzero : (prev[n]?.getD 0).toNat = 0 := by
      rw [← List.getD_eq_getElem?_getD]
      exact hz n (by omega)
    have hv : unfilterByte row prev bpp 2 n (row.take n) = row.getD n 0 := by
      unfold unfilterByte
      simp [hzero]
    rw [hv]
    rw [List.take_succ]
    simp [hnlt]

theorem pngUnfilterRow_filter2_zero (row prev : List UInt8) (rowbytes bpp : Nat)
    (hrowlen : row.length = rowbytes)
    (hz : ∀ i, i < rowbytes → (prev.getD i 0).toNat = 0) :
    (pngUnfilterRow row prev rowbytes bpp 2).getD [] = row.take rowbytes := by
  have h4 : ¬ (2 : Nat) > 4 := by omega
  have h0 : (2 : Nat) ≠ 0 := by omega
  rw [pngUnfilterRow_eq_outPrefix row prev rowbytes bpp 2 h4 h0]
  simp [outPrefix_filter2_zero row prev bpp rowbytes (by omega) hz]

/-! ### Top-level refinement -/

theorem ni_png_unfilter_row_exs
    (m : Mem) (bd : Nat) (d : List UInt8) (hm : m bd = some d)
    (row_off prev_off rowbytes bpp filter hasPrevRep : Nat)
    (hlen : d.length < 2 ^ 64) (hrb : row_off + rowbytes ≤ d.length)
    (hpb : hasPrevRep = 1 → prev_off + rowbytes ≤ d.length)
    (hdisj : hasPrevRep = 1 → prev_off + rowbytes ≤ row_off ∨ row_off + rowbytes ≤ prev_off)
    (hbpp1 : 1 ≤ bpp) (hbppRB : bpp ≤ rowbytes) (hfilter : filter < 256)
    (hhas : hasPrevRep = 0 ∨ hasPrevRep = 1) :
    let row := (d.drop row_off).take rowbytes
    let prev := pngPrevList d prev_off rowbytes hasPrevRep
    let out := (pngUnfilterRow row prev rowbytes bpp filter).getD []
    let finalBlk := if filter > 4 then d else patch d row_off out
    let ret := if filter > 4 then 0 else 1
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0,1,2,3,4,5,6]
        [.ptr bd 0, .int u64 row_off, .int u64 prev_off, .int i32 hasPrevRep,
         .int u64 rowbytes, .int u64 bpp, .int u8 filter], m, false⟩
      Gen.ni_png_unfilter_row.body (.ret (some (.int i32 ret))) s' ∧
      s'.mem = m.upd bd finalBlk ∧ (∀ j, j ≠ bd → s'.mem j = m j) ∧ s'.ro = false := by
  dsimp only
  let row := (d.drop row_off).take rowbytes
  let prev := pngPrevList d prev_off rowbytes hasPrevRep
  let s0 : State := ⟨frameLocals [0,1,2,3,4,5,6]
    [.ptr bd 0, .int u64 row_off, .int u64 prev_off, .int i32 hasPrevRep,
     .int u64 rowbytes, .int u64 bpp, .int u8 filter], m, false⟩
  have hl6 : s0.locals 6 = some (.int u8 filter) := by simp [s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hl3 : s0.locals 3 = some (.int i32 hasPrevRep) := by simp [s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hrowlen : row.length = rowbytes := by
    simp [row, List.length_take, List.length_drop]
    omega
  by_cases hgt : filter > 4
  · have hc := ev_filter_gt4 (s := s0) (i := 6) hfilter hl6
    have htt := truthy_decide_true hgt
    have hit : ExS Gen.prog s0
        (.ite (.bin .gt (some u32) (.cast u32 (.var 6)) (.const (.int u32 4)))
          (.ret (some (.const (.int i32 0)))) .skip)
        (.ret (some (.int i32 0))) s0 :=
      ExS.ite hc htt (ExS.ret (EvE.const _))
    have hbody : ExS Gen.prog s0 Gen.ni_png_unfilter_row.body
        (.ret (some (.int i32 0))) s0 := by
      unfold Gen.ni_png_unfilter_row
      exact ExS.seq_ret hit
    refine ⟨s0, ?_, ?_, ?_, ?_⟩
    · simpa [hgt] using hbody
    · simp [s0, hgt, upd_same_mem m bd d hm]
    · intro j hj
      simp [s0, Mem.upd, hj]
    · rfl
  · have hcg := ev_filter_gt4 (s := s0) (i := 6) hfilter hl6
    have htg := truthy_decide_false hgt
    have hskip1 : ExS Gen.prog s0
        (.ite (.bin .gt (some u32) (.cast u32 (.var 6)) (.const (.int u32 4)))
          (.ret (some (.const (.int i32 0)))) .skip) .normal s0 :=
      ExS.ite hcg htg ExS.skip
    by_cases h0 : filter = 0
    · subst filter
      have hc0 := ev_filter_eq_u32 (s := s0) (i := 6) (filter := 0) (k := 0) (by omega) (by simp [s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
      have ht0 : truthy (boolVal (decide ((0 : Nat) = 0))) = .ok true := rfl
      have hit : ExS Gen.prog s0
          (.ite (.bin .eq (some u32) (.cast u32 (.var 6)) (.const (.int u32 0)))
            (.ret (some (.const (.int i32 1)))) .skip)
          (.ret (some (.int i32 1))) s0 :=
        ExS.ite hc0 ht0 (ExS.ret (EvE.const _))
      have hbody : ExS Gen.prog s0 Gen.ni_png_unfilter_row.body
          (.ret (some (.int i32 1))) s0 := by
        unfold Gen.ni_png_unfilter_row
        exact ExS.seq hskip1 (ExS.seq_ret hit)
      refine ⟨s0, ?_, ?_, ?_, ?_⟩
      · simpa [row, prev, show ¬ ((0:Nat) > 4) by omega] using hbody
      · have hpatch : patch d row_off (((d.drop row_off).take rowbytes)) = d := by
          convert patch_take_same d row_off row.length (by omega) using 1 <;> simp [row, hrowlen]
        change m = m.upd bd (patch d row_off ((pngUnfilterRow row prev rowbytes bpp 0).getD []))
        rw [show (pngUnfilterRow row prev rowbytes bpp 0).getD [] = row by simp [pngUnfilterRow], hpatch]
        exact (upd_same_mem m bd d hm).symm
      · intro j hj
        simp [s0, Mem.upd, hj]
      · rfl
    · have hc0 := ev_filter_eq_u32 (s := s0) (i := 6) (filter := filter) (k := 0) hfilter hl6
      have htf0 : truthy (boolVal (decide (filter = 0))) = .ok false :=
        truthy_decide_false h0
      have hskip0 : ExS Gen.prog s0
          (.ite (.bin .eq (some u32) (.cast u32 (.var 6)) (.const (.int u32 0)))
            (.ret (some (.const (.int i32 1)))) .skip) .normal s0 :=
        ExS.ite hc0 htf0 ExS.skip
      by_cases h2 : filter = 2
      · subst filter
        have hc2 := ev_filter_eq_u32 (s := s0) (i := 6) (filter := 2) (k := 2) (by omega)
          (by simp [s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
        have ht2 : truthy (boolVal (decide ((2:Nat) = 2))) = .ok true := rfl
        have hne := ev_i32_ne_zero hl3 (by rcases hhas with rfl | rfl <;> omega)
        rcases hhas with hp0 | hp1
        · -- filter 2, no previous row: no writes
          have htfne : truthy (boolVal (decide (hasPrevRep ≠ 0))) = .ok false := by
            subst hasPrevRep
            exact truthy_decide_false (by omega)
          have hinner : ExS Gen.prog s0
              (.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
                (.seq (.set 7 (.cast u64 (.const (.int u32 0)))) Gen.ni_png_unfilter_row_loop0)
                .skip) .normal s0 :=
            ExS.ite hne htfne ExS.skip
          have hret : ExS Gen.prog s0
              (.ret (some (.const (.int i32 1)))) (.ret (some (.int i32 1))) s0 :=
            ExS.ret (EvE.const _)
          have hbody : ExS Gen.prog s0 Gen.ni_png_unfilter_row.body
              (.ret (some (.int i32 1))) s0 := by
            unfold Gen.ni_png_unfilter_row
            have hbranch : ExS Gen.prog s0
                (Stmt.seq
                  (Stmt.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
                    (Stmt.seq (.set 7 (.cast u64 (.const (.int u32 0)))) Gen.ni_png_unfilter_row_loop0) Stmt.skip)
                  (Stmt.ret (some (.const (.int i32 1)))))
                (.ret (some (.int i32 1))) s0 := ExS.seq hinner hret
            exact ExS.seq hskip1 (ExS.seq hskip0
              (ExS.seq_ret (ExS.ite (bc := true) hc2 ht2 hbranch)))
          refine ⟨s0, ?_, ?_, ?_, ?_⟩
          · simpa [show ¬ ((2:Nat) > 4) by omega] using hbody
          · have hz' : ∀ i, i < rowbytes → (prev.getD i 0).toNat = 0 := by
              intro i hi
              subst hasPrevRep
              simp [prev, pngPrevList]
            have hout : (pngUnfilterRow row prev rowbytes bpp 2).getD [] = row := by
              rw [pngUnfilterRow_filter2_zero row prev rowbytes bpp hrowlen hz']
              simp [List.take_of_length_le (by omega : row.length ≤ rowbytes), hrowlen]
            have hpatch : patch d row_off row = d := by
              have htake : (d.drop row_off).take row.length = row := by simp [row, hrowlen]
              rw [← htake]
              exact patch_take_same d row_off row.length (by omega)
            change m = m.upd bd (patch d row_off ((pngUnfilterRow row prev rowbytes bpp 2).getD []))
            rw [hout, hpatch]
            exact (upd_same_mem m bd d hm).symm
          · intro j hj
            simp [s0, Mem.upd, hj]
          · rfl
        · -- filter 2 with previous row: run loop0
          have httne : truthy (boolVal (decide (hasPrevRep ≠ 0))) = .ok true := by
            subst hasPrevRep
            exact truthy_decide_true (by omega)
          let s7 : State := {s0 with locals := s0.locals.upd 7 (.int u64 0)}
          have hset7 : ExS Gen.prog s0 (.set 7 (.cast u64 (.const (.int u32 0)))) .normal s7 :=
            ExS.set ev_u64_const_zero_u32
          have hloop := ni_png_loop0_iter m bd d hm row_off prev_off rowbytes bpp
            hlen hrb (hpb hp1) (hdisj hp1) false rowbytes 0 s7 (by omega) (by omega)
            (by simp [s7, s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]) (by simp [s7, s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]) (by simp [s7, s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
            (by simp [s7, s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]) (by simp [s7])
            (by
              rw [show s7.mem = m by rfl]
              simp [patch, patchAux, outPrefix, upd_same_mem m bd d hm]) (by rfl)
          obtain ⟨sL, hloopEx, hmemL, hl7L, hroL⟩ := hloop
          have hret : ExS Gen.prog sL
              (.ret (some (.const (.int i32 1)))) (.ret (some (.int i32 1))) sL :=
            ExS.ret (EvE.const _)
          have hinner : ExS Gen.prog s0
              (.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
                (.seq (.set 7 (.cast u64 (.const (.int u32 0)))) Gen.ni_png_unfilter_row_loop0)
                .skip) .normal sL :=
            ExS.ite (bc := true) hne httne (ExS.seq hset7 hloopEx)
          have hbranch : ExS Gen.prog s0
              (Stmt.seq
                (Stmt.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
                  (Stmt.seq (.set 7 (.cast u64 (.const (.int u32 0)))) Gen.ni_png_unfilter_row_loop0) Stmt.skip)
                (Stmt.ret (some (.const (.int i32 1)))))
              (.ret (some (.int i32 1))) sL := ExS.seq hinner hret
          have hbody : ExS Gen.prog s0 Gen.ni_png_unfilter_row.body
              (.ret (some (.int i32 1))) sL := by
            unfold Gen.ni_png_unfilter_row
            exact ExS.seq hskip1 (ExS.seq hskip0
              (ExS.seq_ret (ExS.ite (bc := true) hc2 ht2 hbranch)))
          refine ⟨sL, ?_, ?_, ?_, hroL⟩
          · simpa [show ¬ ((2:Nat) > 4) by omega] using hbody
          · have hout : (pngUnfilterRow row prev rowbytes bpp 2).getD [] =
                outPrefix row prev bpp 2 rowbytes := by
              have h4 : ¬ ((2:Nat) > 4) := by omega
              rw [pngUnfilterRow_eq_outPrefix row prev rowbytes bpp 2 h4 (by omega)]
              simp
            have hout' : (pngUnfilterRow ((d.drop row_off).take rowbytes)
                ((d.drop prev_off).take rowbytes) rowbytes bpp 2).getD [] =
                outPrefix ((d.drop row_off).take rowbytes) ((d.drop prev_off).take rowbytes)
                  bpp 2 rowbytes := by
              simpa [row, prev, pngPrevList, hp1] using hout
            simpa [show ¬ ((2:Nat) > 4) by omega, row, prev, pngPrevList, hp1, hout'] using hmemL
          · intro j hj
            rw [hmemL]
            simp [Mem.upd, hj]
      · have hc2 := ev_filter_eq_u32 (s := s0) (i := 6) (filter := filter) (k := 2) hfilter hl6
        have htf2 : truthy (boolVal (decide (filter = 2))) = .ok false := truthy_decide_false h2
        have hfcase : filter = 1 ∨ filter = 3 ∨ filter = 4 := by omega
        let s7 : State := {s0 with locals := s0.locals.upd 7 (.int u64 0)}
        have hset7 : ExS Gen.prog s0 (.set 7 (.cast u64 (.const (.int u32 0)))) .normal s7 :=
          ExS.set ev_u64_const_zero_u32
        have hloop := ni_png_loop1_iter m bd d hm row_off prev_off rowbytes bpp filter
          hasPrevRep hlen hrb hpb hdisj hbpp1 hbppRB hfilter hfcase hhas false
          rowbytes 0 s7 (by omega) (by omega)
          (by simp [s7, s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]) (by simp [s7, s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]) (by simp [s7, s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]) (by simp [s7, s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
          (by simp [s7, s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]) (by simp [s7, s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]) (by simp [s7, s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]) (by simp [s7])
          (by
              rw [show s7.mem = m by rfl]
              simp [patch, patchAux, outPrefix, upd_same_mem m bd d hm]) (by rfl)
        obtain ⟨sL, hloopEx, hmemL, hl7L, hroL⟩ := hloop
        have hret : ExS Gen.prog sL
            (.ret (some (.const (.int i32 1)))) (.ret (some (.int i32 1))) sL :=
          ExS.ret (EvE.const _)
        have hgen : ExS Gen.prog s0
            (.seq (.seq (.set 7 (.cast u64 (.const (.int u32 0)))) Gen.ni_png_unfilter_row_loop1)
              (.ret (some (.const (.int i32 1))))) (.ret (some (.int i32 1))) sL :=
          ExS.seq (ExS.seq hset7 hloopEx) hret
        have hbody : ExS Gen.prog s0 Gen.ni_png_unfilter_row.body
            (.ret (some (.int i32 1))) sL := by
          unfold Gen.ni_png_unfilter_row
          exact ExS.seq hskip1 (ExS.seq hskip0 (ExS.seq (ExS.ite (bc := false) hc2 htf2 ExS.skip) hgen))
        refine ⟨sL, ?_, ?_, ?_, hroL⟩
        · simpa [show ¬ filter > 4 by omega] using hbody
        · have hout : (pngUnfilterRow row prev rowbytes bpp filter).getD [] =
              outPrefix row prev bpp filter rowbytes := by
            rw [pngUnfilterRow_eq_outPrefix row prev rowbytes bpp filter hgt (by omega)]
            simp
          simpa [show ¬ filter > 4 by omega, row, prev, hout] using hmemL
        · intro j hj
          rw [hmemL]
          simp [Mem.upd, hj]
