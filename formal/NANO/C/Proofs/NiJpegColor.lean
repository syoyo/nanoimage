import Mathlib
import NANO.C.Gen
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Hoare
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegPure
import NANO.C.Proofs.NiJpegIdctArith
import NANO.C.Proofs.NiJpegIdctFinish

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! # JPEG output-stage arithmetic (loops 4-6 of `ni_jpeg_decode_into`)

These are reusable lemmas for the YCbCr -> RGB conversion in
`src/nanoimage_jpeg_core.c`:

```
int yv = (int)s0;
int cb = (int)s1 - 128;
int cr = (int)s2 - 128;
int rr = yv + ((91881 * cr) >> 16);
int gg = yv - ((22554 * cb + 46802 * cr) >> 16);
int bb = yv + ((116130 * cb) >> 16);
out[py * pixel_stride + px * 3u + j] = ni_clamp_u8(...);
```

The spec (`formal/NANO/Jpeg.lean`) writes the same fixed-point expressions with
`jpegAshr (x) n = x / 2^n`.  All shift results here are the *representable*
`i32` word of that value; the clamp call then turns it into a `u8`.
-/

/-! ## 1. Signed i32 fixed-point shift helpers -/

/-- Arithmetic right shift on a raw i32 word.  C's `>>` on a negative `int`
    is floor division by `2^k`, exactly `jpegAshr`.  The guard requires `k < 32`;
    no range hypothesis on the value is needed (`intOf` does not check). -/
theorem bin_i32_shr_wrap (n k : Nat) (hk : k < 32) :
    evalBin .shr (some i32) (.int i32 n) (.int i32 k)
      = .ok (.int i32 (IntTy.wrap i32 (jpegAshr (IntTy.toInt i32 n) k))) := by
  have hk' : IntTy.toInt i32 k = (k : Int) := toInt_i32_small (by omega)
  have hk2 : (IntTy.toInt i32 k).toNat = k := by rw [hk']; omega
  have hk0 : (0 : Int) ≤ k := by omega
  have hk32 : (k : Int) < 32 := by exact_mod_cast hk
  have hw : ((i32 : IntTy).width : Int) = 32 := rfl
  have hg : (decide ((0 : Int) ≤ k) && decide ((k : Int) < 32)) = true := by
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hk0, decide_eq_true hk32⟩
  simp only [evalBin, evalBinInt, binInt, intOf, isPtr, C.guard, hk', hk2, hw, hg,
    ↓reduceIte, ite_true, ite_false, Int.toNat_natCast, Bool.and_false,
    Bool.false_eq_true, reduceCtorEq, Res.bind_ok, Res.bind_eq, pure, Res.ok, Res.bind]
  rfl

/-- The requested form: shifting the *representable* word of a range-bounded
    integer `n` yields the representable word of `jpegAshr n k`. -/
theorem bin_i32_shr_wrap_of_range (n : Int) (k : Nat)
    (h1 : -2147483648 ≤ n) (h2 : n ≤ 2147483647) (hk : k < 32) :
    evalBin .shr (some i32) (.int i32 (IntTy.wrap i32 n)) (.int i32 k)
      = .ok (.int i32 (IntTy.wrap i32 (jpegAshr n k))) := by
  rw [bin_i32_shr_wrap (IntTy.wrap i32 n) k hk, toInt_wrap_i32 h1 h2]

/-- Expression form of the same shift (the right operand is a `.const`). -/
theorem ev_i32_shr_wrap {s : State} {a : Expr} {n : Int} {k : Nat}
    (ha : EvE Gen.prog s a (.int i32 (IntTy.wrap i32 n)))
    (h1 : -2147483648 ≤ n) (h2 : n ≤ 2147483647) (hk : k < 32) :
    EvE Gen.prog s (.bin .shr (some i32) a (.const (.int i32 k)))
      (.int i32 (IntTy.wrap i32 (jpegAshr n k))) := by
  refine EvE.bin ha (EvE.const _) ?_
  rw [bin_i32_shr_wrap (IntTy.wrap i32 n) k hk, toInt_wrap_i32 h1 h2]

/-- A coarse bound on the fixed-point right shift, enough to discharge the
    i32-range hypotheses of `ev_i32_shr_wrap` and `ev_clamp_i32_u8`. -/
theorem jpegAshr16_bounds_of_i32 (x : Int)
    (h1 : -(2 : Int) ^ 31 ≤ x) (h2 : x ≤ (2 : Int) ^ 31) :
    -(2 : Int) ^ 15 ≤ jpegAshr x 16 ∧ jpegAshr x 16 ≤ (2 : Int) ^ 15 := by
  unfold jpegAshr
  constructor
  · have h := Int.ediv_le_ediv (show (0 : Int) < (2 : Int) ^ 16 by norm_num) h1
    norm_num at h ⊢
    exact h
  · have h := Int.ediv_le_ediv (show (0 : Int) < (2 : Int) ^ 16 by norm_num) h2
    norm_num at h ⊢
    exact h

/-! ## 2. Composable signed i32 add / sub / mul on representable words -/

theorem ev_i32_mul_wrap {s : State} {a b : Expr} {x y : Int}
    (ha : EvE Gen.prog s a (.int i32 (IntTy.wrap i32 x)))
    (hb : EvE Gen.prog s b (.int i32 (IntTy.wrap i32 y)))
    (hx1 : -2147483648 ≤ x) (hx2 : x ≤ 2147483647)
    (hy1 : -2147483648 ≤ y) (hy2 : y ≤ 2147483647)
    (hp1 : -2147483648 ≤ x * y) (hp2 : x * y ≤ 2147483647) :
    EvE Gen.prog s (.bin .mul (some i32) a b)
      (.int i32 (IntTy.wrap i32 (x * y))) := by
  refine EvE.bin ha hb ?_
  rw [bin_i32_mul, toInt_wrap_i32 hx1 hx2, toInt_wrap_i32 hy1 hy2,
    arith_i32_rng hp1 hp2]

theorem ev_i32_add_wrap {s : State} {a b : Expr} {x y : Int}
    (ha : EvE Gen.prog s a (.int i32 (IntTy.wrap i32 x)))
    (hb : EvE Gen.prog s b (.int i32 (IntTy.wrap i32 y)))
    (hx1 : -2147483648 ≤ x) (hx2 : x ≤ 2147483647)
    (hy1 : -2147483648 ≤ y) (hy2 : y ≤ 2147483647)
    (hp1 : -2147483648 ≤ x + y) (hp2 : x + y ≤ 2147483647) :
    EvE Gen.prog s (.bin .add (some i32) a b)
      (.int i32 (IntTy.wrap i32 (x + y))) := by
  refine EvE.bin ha hb ?_
  rw [bin_i32_add, toInt_wrap_i32 hx1 hx2, toInt_wrap_i32 hy1 hy2,
    arith_i32_rng hp1 hp2]

theorem ev_i32_sub_wrap {s : State} {a b : Expr} {x y : Int}
    (ha : EvE Gen.prog s a (.int i32 (IntTy.wrap i32 x)))
    (hb : EvE Gen.prog s b (.int i32 (IntTy.wrap i32 y)))
    (hx1 : -2147483648 ≤ x) (hx2 : x ≤ 2147483647)
    (hy1 : -2147483648 ≤ y) (hy2 : y ≤ 2147483647)
    (hp1 : -2147483648 ≤ x - y) (hp2 : x - y ≤ 2147483647) :
    EvE Gen.prog s (.bin .sub (some i32) a b)
      (.int i32 (IntTy.wrap i32 (x - y))) := by
  refine EvE.bin ha hb ?_
  rw [bin_i32_sub, toInt_wrap_i32 hx1 hx2, toInt_wrap_i32 hy1 hy2,
    arith_i32_rng hp1 hp2]

/-! ## 3. The three exact fixed-point expressions -/

/-- `((c * n) >> 16)` for a small nonnegative i32 literal `c`. -/
theorem ev_i32_const_mul_shr16 {s : State} {a : Expr} {c : Nat} {n : Int}
    (hc : c < 2147483648)
    (ha : EvE Gen.prog s a (.int i32 (IntTy.wrap i32 n)))
    (hn1 : -2147483648 ≤ n) (hn2 : n ≤ 2147483647)
    (hp1 : -2147483648 ≤ (c : Int) * n) (hp2 : (c : Int) * n ≤ 2147483647) :
    EvE Gen.prog s
      (.bin .shr (some i32) (.bin .mul (some i32) (.const (.int i32 c)) a)
        (.const (.int i32 16)))
      (.int i32 (IntTy.wrap i32 (jpegAshr ((c : Int) * n) 16))) := by
  have hwc : IntTy.wrap i32 (c : Int) = c := by
    unfold IntTy.wrap
    rw [show (i32 : IntTy).modulus = 4294967296 from rfl]
    change ((c : Int) % 4294967296).toNat = c
    rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ c) (by omega : (c : Int) < 4294967296)]
    rfl
  have hconst : EvE Gen.prog s (.const (.int i32 c))
      (.int i32 (IntTy.wrap i32 (c : Int))) := by
    simpa [hwc] using (EvE.const (p := Gen.prog) (s := s) (v := .int i32 c))
  have hmul := ev_i32_mul_wrap (a := .const (.int i32 c)) (b := a)
    (x := (c : Int)) (y := n) hconst ha
    (by omega) (by omega)
    hn1 hn2 hp1 hp2
  exact ev_i32_shr_wrap hmul hp1 hp2 (by norm_num : 16 < 32)

/-- `((c * x + d * y) >> 16)` for two small nonnegative i32 literals.  This is
    the green-channel fixed-point term `22554 * cb + 46802 * cr`. -/
theorem ev_i32_const_mul_add_const_mul_shr16 {s : State} {a b : Expr}
    {c d : Nat} {x y : Int}
    (hc : c < 2147483648) (hd : d < 2147483648)
    (ha : EvE Gen.prog s a (.int i32 (IntTy.wrap i32 x)))
    (hb : EvE Gen.prog s b (.int i32 (IntTy.wrap i32 y)))
    (hx1 : -2147483648 ≤ x) (hx2 : x ≤ 2147483647)
    (hy1 : -2147483648 ≤ y) (hy2 : y ≤ 2147483647)
    (hm1 : -2147483648 ≤ (c : Int) * x) (hm2 : (c : Int) * x ≤ 2147483647)
    (hn1 : -2147483648 ≤ (d : Int) * y) (hn2 : (d : Int) * y ≤ 2147483647)
    (hs1 : -2147483648 ≤ (c : Int) * x + (d : Int) * y)
    (hs2 : (c : Int) * x + (d : Int) * y ≤ 2147483647) :
    EvE Gen.prog s
      (.bin .shr (some i32)
        (.bin .add (some i32)
          (.bin .mul (some i32) (.const (.int i32 c)) a)
          (.bin .mul (some i32) (.const (.int i32 d)) b))
        (.const (.int i32 16)))
      (.int i32 (IntTy.wrap i32 (jpegAshr ((c : Int) * x + (d : Int) * y) 16))) := by
  have hwc : IntTy.wrap i32 (c : Int) = c := by
    unfold IntTy.wrap
    rw [show (i32 : IntTy).modulus = 4294967296 from rfl]
    change ((c : Int) % 4294967296).toNat = c
    rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ c) (by omega : (c : Int) < 4294967296)]
    rfl
  have hwd : IntTy.wrap i32 (d : Int) = d := by
    unfold IntTy.wrap
    rw [show (i32 : IntTy).modulus = 4294967296 from rfl]
    change ((d : Int) % 4294967296).toNat = d
    rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ d) (by omega : (d : Int) < 4294967296)]
    rfl
  have hconstc : EvE Gen.prog s (.const (.int i32 c))
      (.int i32 (IntTy.wrap i32 (c : Int))) := by
    simpa [hwc] using (EvE.const (p := Gen.prog) (s := s) (v := .int i32 c))
  have hconstd : EvE Gen.prog s (.const (.int i32 d))
      (.int i32 (IntTy.wrap i32 (d : Int))) := by
    simpa [hwd] using (EvE.const (p := Gen.prog) (s := s) (v := .int i32 d))
  have hmul1 := ev_i32_mul_wrap (a := .const (.int i32 c)) (b := a)
    (x := (c : Int)) (y := x) hconstc ha
    (by omega) (by omega) hx1 hx2 hm1 hm2
  have hmul2 := ev_i32_mul_wrap (a := .const (.int i32 d)) (b := b)
    (x := (d : Int)) (y := y) hconstd hb
    (by omega) (by omega) hy1 hy2 hn1 hn2
  have hadd := ev_i32_add_wrap hmul1 hmul2 hm1 hm2 hn1 hn2 hs1 hs2
  exact ev_i32_shr_wrap hadd hs1 hs2 (by norm_num : 16 < 32)

/-! ## 4. i32 -> u8 clamp -/

/-- `ni_clamp_u8` applied to a representable i32 value.  Mirrors the private
    `ev_clamp_u8_of_i64` of `NiJpegIdctFinish` and is the lemma needed for the
    three stores `ni_clamp_u8(rr/gg/bb)`. -/
theorem ev_clamp_i32_u8 {s : State} {a : Expr} {z : Int}
    (ha : EvE Gen.prog s a (.int i32 (IntTy.wrap i32 z)))
    (h1 : -2147483648 ≤ z) (h2 : z ≤ 2147483647) :
    EvE Gen.prog s (.call Gen.fid_ni_clamp_u8 [a])
      (.int u8 (jpegClamp z).toNat) := by
  let n : Nat := IntTy.wrap i32 z
  let sf : State := ⟨frameLocals Gen.ni_clamp_u8.params [.int i32 n], s.mem, true⟩
  have hn : n < 4294967296 := by
    dsimp [n, IntTy.wrap]
    rw [show (i32 : IntTy).modulus = 4294967296 from rfl]
    have hp := Int.emod_lt_of_pos z (by norm_num : (0 : Int) < 4294967296)
    omega
  have hbody : ExS Gen.prog sf Gen.ni_clamp_u8.body
      (.ret (some (.int u8 (jpegClamp z).toNat))) sf := by
    rw [jpegClamp_toNat]
    change ExS Gen.prog ⟨frameLocals [0] [.int i32 n], s.mem, true⟩
      Gen.ni_clamp_u8.body (.ret (some (.int u8 (clampU8 z))))
      ⟨frameLocals [0] [.int i32 n], s.mem, true⟩
    simpa [n, toInt_wrap_i32 h1 h2] using ni_clamp_u8_exs s.mem true n hn
  refine EvE.call (vs := [.int i32 n]) (s' := sf) ?_ rfl rfl ?_
  · exact EvArgs.cons ha EvArgs.nil
  · exact hbody

/-- The direct cast identity, valid only when the value already lies in
    `[0,255]`: there `evalCast` modulo 256 and `jpegClamp` agree. -/
theorem evalCast_i32_u8_of_range (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 255) :
    evalCast u8 (.int i32 (IntTy.wrap i32 z))
      = .ok (.int u8 (jpegClamp (IntTy.toInt i32 (IntTy.wrap i32 z))).toNat) := by
  have hz1 : -2147483648 ≤ z := by omega
  have hz2 : z ≤ 2147483647 := by omega
  have hwrap : IntTy.wrap u8 z = z.toNat := by
    unfold IntTy.wrap
    rw [show (u8 : IntTy).modulus = 256 from rfl]
    change (z % 256).toNat = z.toNat
    rw [Int.emod_eq_of_lt h0 (by omega : z < 256)]
  have hcast : evalCast u8 (.int i32 (IntTy.wrap i32 z)) = .ok (.int u8 z.toNat) := by
    simp [evalCast, show (i32 : IntTy).signed = true from rfl,
      toInt_wrap_i32 hz1 hz2, hwrap]
  have hclamp : (jpegClamp (IntTy.toInt i32 (IntTy.wrap i32 z))).toNat = z.toNat := by
    rw [toInt_wrap_i32 hz1 hz2, jpegClamp_toNat]
    simp [clampU8, h0, h1]
  rw [hcast, hclamp]

/-- The same cast identity stated on a raw i32 word whose value is in `[0,255]`. -/
theorem evalCast_i32_u8_of_word (v : Nat) (hv1 : v < 2147483648) (hv2 : v < 256) :
    evalCast u8 (.int i32 v) = .ok (.int u8 (jpegClamp (IntTy.toInt i32 v)).toNat) := by
  have hti : IntTy.toInt i32 v = (v : Int) := toInt_i32_small hv1
  have hwrap : IntTy.wrap u8 (v : Int) = v := by
    unfold IntTy.wrap
    rw [show (u8 : IntTy).modulus = 256 from rfl]
    change ((v : Int) % 256).toNat = v
    rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ v) (by omega : (v : Int) < 256)]
    rfl
  have hclamp : (jpegClamp (IntTy.toInt i32 v)).toNat = v := by
    rw [hti, jpegClamp_toNat]
    simp [clampU8, hv2, min_eq_right (by omega : (v : Int) ≤ 255)]
  have hcast : evalCast u8 (.int i32 v) = .ok (.int u8 v) := by
    simp [evalCast, show (i32 : IntTy).signed = true from rfl, hti, hwrap]
  rw [hcast, hclamp]

/-! ## 5. Pure spec-side pixel output lemma -/

/-- The three bytes written for one colour pixel are exactly `jpegClamp` of the
    fixed-point expressions from `jpegMCU` in `jpegDecodeInto`. -/
theorem jpeg_pixel_rgb_bytes (s0 s1 s2 : UInt8) :
    let yv : Int := (s0.toNat : Int)
    let cb : Int := (s1.toNat : Int) - 128
    let cr : Int := (s2.toNat : Int) - 128
    let rr : Int := yv + jpegAshr (91881 * cr) 16
    let gg : Int := yv - jpegAshr (22554 * cb + 46802 * cr) 16
    let bb : Int := yv + jpegAshr (116130 * cb) 16
    (jpegClamp rr, jpegClamp gg, jpegClamp bb) =
      (jpegClamp ((s0.toNat : Int) + jpegAshr (91881 * ((s2.toNat : Int) - 128)) 16),
       jpegClamp ((s0.toNat : Int) - jpegAshr
         (22554 * ((s1.toNat : Int) - 128) + 46802 * ((s2.toNat : Int) - 128)) 16),
       jpegClamp ((s0.toNat : Int) + jpegAshr (116130 * ((s1.toNat : Int) - 128)) 16)) := by
  rfl

/-- The three `List.set`s of `jpegMCU` for one colour pixel put `jpegClamp rr`,
    `jpegClamp gg`, `jpegClamp bb` at `addr`, `addr+1`, `addr+2`. -/
theorem jpeg_pixel_out_sets_get (out : List UInt8) (addr : Nat)
    (h0 : addr < out.length) (h1 : addr + 1 < out.length) (h2 : addr + 2 < out.length)
    (s0 s1 s2 : UInt8) :
    let yv : Int := (s0.toNat : Int)
    let cb : Int := (s1.toNat : Int) - 128
    let cr : Int := (s2.toNat : Int) - 128
    let rr : Int := yv + jpegAshr (91881 * cr) 16
    let gg : Int := yv - jpegAshr (22554 * cb + 46802 * cr) 16
    let bb : Int := yv + jpegAshr (116130 * cb) 16
    let out' := ((out.set addr (jpegClamp rr)).set (addr + 1) (jpegClamp gg)).set
      (addr + 2) (jpegClamp bb)
    out'.get ⟨addr, by simpa [out'] using h0⟩ = jpegClamp rr ∧
    out'.get ⟨addr + 1, by simpa [out'] using h1⟩ = jpegClamp gg ∧
    out'.get ⟨addr + 2, by simpa [out'] using h2⟩ = jpegClamp bb := by
  dsimp
  simp [h0, h1, h2]

/-! ## 6. u64 pixel-address arithmetic -/

/-- The RGB output address `py * stride + px * 3 + j`, with explicit no-wrap
    hypotheses.  Matches the generated expression exactly, including the
    `u32 -> u64` casts of the literals `3` and `j`. -/
theorem ev_jpeg_pixel_addr {s : State} {pyE strideE pxE : Expr}
    {py stride px j : Nat}
    (hpy : EvE Gen.prog s pyE (.int u64 py))
    (hstride : EvE Gen.prog s strideE (.int u64 stride))
    (hpx : EvE Gen.prog s pxE (.int u64 px))
    (hj32 : j < 4294967296)
    (hmul1 : py * stride < 2 ^ 64)
    (hmul2 : px * 3 < 2 ^ 64)
    (hadd1 : py * stride + px * 3 < 2 ^ 64)
    (hadd2 : py * stride + px * 3 + j < 2 ^ 64) :
    EvE Gen.prog s
      (.bin .add (some u64)
        (.bin .add (some u64) (.bin .mul (some u64) pyE strideE)
          (.bin .mul (some u64) pxE (.cast u64 (.const (.int u32 3)))))
        (.cast u64 (.const (.int u32 j))))
      (.int u64 (py * stride + px * 3 + j)) := by
  have hc3 : EvE Gen.prog s (.cast u64 (.const (.int u32 3))) (.int u64 3) :=
    EvE.cast (EvE.const _) (u32_u64_cast 3 (by norm_num))
  have hcj : EvE Gen.prog s (.cast u64 (.const (.int u32 j))) (.int u64 j) :=
    EvE.cast (EvE.const _) (u32_u64_cast j hj32)
  have hm1 : EvE Gen.prog s (.bin .mul (some u64) pyE strideE)
      (.int u64 (py * stride)) := EvE.bin hpy hstride (bin_u64_mul py stride hmul1)
  have hm2 : EvE Gen.prog s
      (.bin .mul (some u64) pxE (.cast u64 (.const (.int u32 3)))) (.int u64 (px * 3)) :=
    EvE.bin hpx hc3 (bin_u64_mul px 3 hmul2)
  have ha1 : EvE Gen.prog s
      (.bin .add (some u64) (.bin .mul (some u64) pyE strideE)
        (.bin .mul (some u64) pxE (.cast u64 (.const (.int u32 3)))))
      (.int u64 (py * stride + px * 3)) :=
    EvE.bin hm1 hm2 (bin_u64_add (py * stride) (px * 3) hadd1)
  exact EvE.bin ha1 hcj (bin_u64_add (py * stride + px * 3) j hadd2)

end NANO.C.Proofs
