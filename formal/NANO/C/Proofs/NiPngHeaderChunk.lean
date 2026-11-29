/-
  Chunk-level refinement lemmas for the `ni_png_header` chunk loop (M4).

  `ni_png_header_loop0` is one `ite` chain per chunk:
    guard (`off + 12 ≤ size`) → read `clen` → `total := 8+clen+4` →
    truncation (→2) → CRC gate (→3) → 6-way kind dispatch → `off := off+total`.

  This file proves the expression-level `EvE` facts for every guard and operand
  in the chunk head: the loop guard, `clen`/`total`, the truncation test, the
  CRC comparison operands, the four kind bytes, and the offset advance.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiBmpDecode
import NANO.C.Proofs.NiPngUnfilter
import NANO.C.Proofs.NiPngCrc
import NANO.C.Proofs.NiPngHeaderInv

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 6000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### The loop guard `off + 12 ≤ size` -/

theorem png_loop_guard_evE {s : State} {off size : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (h : off + 12 < 18446744073709551616) :
    EvE Gen.prog s
      (.bin .le (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12))))
        (.var 1))
      (boolVal (decide (off + 12 ≤ size))) := by
  have hc : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12)))
      (.int ⟨64, false⟩ 12) :=
    EvE.cast (EvE.const _) (u32_u64_cast 12 (by omega))
  have hadd : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 12))))
      (.int ⟨64, false⟩ (off + 12)) :=
    EvE.bin (EvE.var l3) hc (bin_u64_add off 12 h)
  exact EvE.bin hadd (EvE.var l1) (by rw [bin_u64_le])

/-! ### `clen := ni_read_u32be(&bytes[off])` -/

theorem png_clen_evE {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 4 ≤ d.length) (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off)) :
    EvE Gen.prog s
      (.call 4 [(.index (.var 0) (.var 3) 1)])
      (.int ⟨32, false⟩ (rd32be d off)) := by
  have hidx : EvE Gen.prog s (.index (.var 0) (.var 3) 1) (.ptr bd off) := by
    refine EvE.index (EvE.var l0) (EvE.var l3) ?_
    simp [ptrAddN, hm, Nat.le_of_lt (by omega : off < d.length)]
  have hargs : EvArgs Gen.prog s [(.index (.var 0) (.var 3) 1)] [.ptr bd off] :=
    EvArgs.cons hidx EvArgs.nil
  have hbody := ni_read_u32be_exs s.mem bd d hm off ho hlen true
  have hlen' : Gen.ni_read_u32be.params.length = 1 := rfl
  exact EvE.call hargs (show Gen.prog 4 = some Gen.ni_read_u32be from rfl) hlen' hbody

/-- The statement form of the same: `set 28 := ni_read_u32be(&bytes[off])`. -/
theorem png_clen_set_exS {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 4 ≤ d.length) (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off)) :
    ExS Gen.prog s (.set 28 (.call 4 [(.index (.var 0) (.var 3) 1)])) .normal
      { s with locals := s.locals.upd 28 (.int ⟨32, false⟩ (rd32be d off)) } :=
  ExS.set (png_clen_evE hm ho hlen l0 l3)

/-! ### `total := 8 + clen + 4` -/

theorem png_total_evE {s : State} {clen : Nat}
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hclen : clen < 4294967296) (hclen' : clen < 4294967296) :
    EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))
          (.cast ⟨64, false⟩ (.var 28)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
      (.int ⟨64, false⟩ (8 + clen + 4)) := by
  have h8 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))) (.int ⟨64, false⟩ 8) :=
    EvE.cast (EvE.const _) (u32_u64_cast 8 (by omega))
  have hc : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 28)) (.int ⟨64, false⟩ clen) :=
    EvE.cast (EvE.var l28) (u32_u64_cast clen (hclen' : clen < 4294967296))
  have h4 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))) (.int ⟨64, false⟩ 4) :=
    EvE.cast (EvE.const _) (u32_u64_cast 4 (by omega))
  have hinn : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))
        (.cast ⟨64, false⟩ (.var 28)))
      (.int ⟨64, false⟩ (8 + clen)) :=
    EvE.bin h8 hc (bin_u64_add 8 clen (by omega))
  exact EvE.bin hinn h4 (bin_u64_add (8 + clen) 4 (by omega))

theorem png_total_set_exS {s : State} {clen : Nat}
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hclen : clen < 4294967296) (hclen' : clen < 4294967296) :
    ExS Gen.prog s
      (.set 29 (.bin .add (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))
          (.cast ⟨64, false⟩ (.var 28)))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))))
      .normal { s with locals := s.locals.upd 29 (.int ⟨64, false⟩ (8 + clen + 4)) } :=
  ExS.set (png_total_evE l28 hclen hclen')

/-! ### The truncation guard `off + total > size` -/

theorem png_trunc_evE {s : State} {off size total : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l29 : s.locals 29 = some (.int ⟨64, false⟩ total))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (h : off + total < 18446744073709551616) :
    EvE Gen.prog s
      (.bin .gt (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.var 3) (.var 29)) (.var 1))
      (boolVal (decide (size < off + total))) := by
  have hadd : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 3) (.var 29))
      (.int ⟨64, false⟩ (off + total)) :=
    EvE.bin (EvE.var l3) (EvE.var l29) (bin_u64_add off total h)
  exact EvE.bin hadd (EvE.var l1) (by rw [bin_u64_gt])

/-! ### The byte compares of the CRC gate and the kind test -/

/-- The C byte compare `(u32)(u8)bytes[off + k] == lit` as an `EvE`. -/
theorem png_byte_eq_evE {s : State} {bd off k lit : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hk : off + k < d.length) (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hk32 : k < 4294967296) (hlit : lit < 4294967296) (hk32' : k < 4294967296) :
    EvE Gen.prog s
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1)))
        (.const (.int ⟨32, false⟩ lit)))
      (boolVal (byteAt d (off + k) = lit)) := by
  have hkc : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))) (.int ⟨64, false⟩ k) :=
    EvE.cast (EvE.const _) (u32_u64_cast k hk32')
  have hix : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))))
      (.int ⟨64, false⟩ (off + k)) :=
    EvE.bin (EvE.var l3) hkc (bin_u64_add off k (by omega))
  have hidx : EvE Gen.prog s
      (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1)
      (.ptr bd (off + k)) := by
    refine EvE.index (EvE.var l0) hix ?_
    simp [ptrAddN, hm, Nat.le_of_lt hk]
  have hload : EvE Gen.prog s
      (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1))
      (.int ⟨8, false⟩ (byteAt d (off + k))) :=
    EvE.load hidx (load_byte_dyn s.mem bd d hm (off + k) hk)
  have hcast : EvE Gen.prog s
      (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1)))
      (.int ⟨32, false⟩ (byteAt d (off + k))) :=
    EvE.cast hload (by simp [evalCast, IntTy.modulus])
  exact EvE.bin hcast (EvE.const _) (by rw [bin_u32_eq])

theorem png_land3_evE {s : State} {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    {a b c : Expr}
    (ha : EvE Gen.prog s a (boolVal (decide p)))
    (hb : EvE Gen.prog s b (boolVal (decide q)))
    (hc : EvE Gen.prog s c (boolVal (decide r))) :
    EvE Gen.prog s (.land (.land a b) c) (boolVal (decide (p ∧ q ∧ r))) := by
  have ta : truthy (boolVal (decide p)) = .ok (decide p) := truthy_boolVal _
  have tb : truthy (boolVal (decide q)) = .ok (decide q) := truthy_boolVal _
  have tc : truthy (boolVal (decide r)) = .ok (decide r) := truthy_boolVal _
  have h1 : EvE Gen.prog s (.land a b) (boolVal (decide (p ∧ q))) := by
    by_cases hp : p
    · have := EvE.land_true ha (by simpa [hp] using ta) hb tb
      simpa [hp] using this
    · have := EvE.land_false (b := b) ha (by simpa [hp] using ta)
      simpa [hp] using this
  have t1 : truthy (boolVal (decide (p ∧ q))) = .ok (decide (p ∧ q)) := truthy_boolVal _
  by_cases hp : p
  · by_cases hq : q
    · have := EvE.land_true h1 (by simpa [hp, hq] using t1) hc tc
      simpa [hp, hq] using this
    · have hf : truthy (boolVal (decide (p ∧ q))) = .ok false := by
        rw [truthy_boolVal]; simp [hp, hq]
      have := EvE.land_false (b := c) h1 hf
      simpa [hp, hq] using this
  · have hf : truthy (boolVal (decide (p ∧ q))) = .ok false := by
      rw [truthy_boolVal]; simp [hp]
    have := EvE.land_false (b := c) h1 hf
    simpa [hp] using this

theorem png_land4_evE {s : State} {p q r t : Prop}
    [Decidable p] [Decidable q] [Decidable r] [Decidable t]
    {a b c d : Expr}
    (ha : EvE Gen.prog s a (boolVal (decide p)))
    (hb : EvE Gen.prog s b (boolVal (decide q)))
    (hc : EvE Gen.prog s c (boolVal (decide r)))
    (hd : EvE Gen.prog s d (boolVal (decide t))) :
    EvE Gen.prog s (.land (.land (.land a b) c) d) (boolVal (decide (p ∧ q ∧ r ∧ t))) := by
  have h3 : EvE Gen.prog s (.land (.land a b) c) (boolVal (decide (p ∧ q ∧ r))) :=
    png_land3_evE (p := p) (q := q) (r := r) (a := a) (b := b) (c := c) ha hb hc
  have ht : truthy (boolVal (decide t)) = .ok (decide t) := truthy_boolVal _
  have h1 : EvE Gen.prog s (.land (.land (.land a b) c) d) (boolVal (decide ((p ∧ q ∧ r) ∧ t))) := by
    by_cases hp : p ∧ q ∧ r
    · have ht1 : truthy (boolVal (decide (p ∧ q ∧ r))) = .ok true := by
        rw [truthy_boolVal]; simp [hp]
      by_cases hd' : t
      · have := EvE.land_true h3 ht1 hd (by simpa [hd'] using ht)
        simpa [hp, hd'] using this
      · have := EvE.land_true h3 ht1 hd (by simpa [hd'] using ht)
        simpa [hp, hd'] using this
    · have ht1 : truthy (boolVal (decide (p ∧ q ∧ r))) = .ok false := by
        rw [truthy_boolVal]; simp [hp]
      have := EvE.land_false (b := d) h3 ht1
      simpa [hp] using this
  simpa [and_assoc] using h1

/-- One byte compare of the kind test: `(u32)(u8)bytes[off + k] == lit`. -/
def pngKindByte (k lit : Nat) : Expr :=
  .bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
    (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1)))
    (.const (.int ⟨32, false⟩ lit))

/-- The C kind test for a chunk named by four literal bytes, matching the
    generated right-nesting `(.land (.land (.land b0 b1) b2) b3)`. -/
def pngKindTest (b0 b1 b2 b3 : Nat) : Expr :=
  .land (.land (.land (pngKindByte 4 b0) (pngKindByte 5 b1)) (pngKindByte 6 b2)) (pngKindByte 7 b3)

theorem png_kind_evE {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + 8 ≤ d.length) (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    EvE Gen.prog s (pngKindTest b0 b1 b2 b3)
      (boolVal (decide (byteAt d (off + 4) = b0 ∧ byteAt d (off + 5) = b1 ∧
                byteAt d (off + 6) = b2 ∧ byteAt d (off + 7) = b3))) := by
  have e4 := png_byte_eq_evE (k := 4) (lit := b0) hm (by omega) hlen l0 l3 (by omega)
    (by omega : b0 < 4294967296) (by omega)
  have e5 := png_byte_eq_evE (k := 5) (lit := b1) hm (by omega) hlen l0 l3 (by omega)
    (by omega : b1 < 4294967296) (by omega)
  have e6 := png_byte_eq_evE (k := 6) (lit := b2) hm (by omega) hlen l0 l3 (by omega)
    (by omega : b2 < 4294967296) (by omega)
  have e7 := png_byte_eq_evE (k := 7) (lit := b3) hm (by omega) hlen l0 l3 (by omega)
    (by omega : b3 < 4294967296) (by omega)
  exact png_land4_evE (a := pngKindByte 4 b0) (b := pngKindByte 5 b1)
    (c := pngKindByte 6 b2) (d := pngKindByte 7 b3) e4 e5 e6 e7

/-! ### Bool-level combinators (avoid `decide`/`Prop` friction) -/

/-- `lor` of two Bool-valued `EvE`s. -/
theorem png_lor_evE {s : State} {A B : Expr} {ba bb : Bool}
    (hA : EvE Gen.prog s A (boolVal ba)) (hB : EvE Gen.prog s B (boolVal bb)) :
    EvE Gen.prog s (.lor A B) (boolVal (ba || bb)) := by
  cases ba
  · exact EvE.lor_false hA (truthy_boolVal false) hB (truthy_boolVal bb)
  · exact EvE.lor_true hA (truthy_boolVal true)

/-- `land` of two Bool-valued `EvE`s. -/
theorem png_land_evE {s : State} {A B : Expr} {ba bb : Bool}
    (hA : EvE Gen.prog s A (boolVal ba)) (hB : EvE Gen.prog s B (boolVal bb)) :
    EvE Gen.prog s (.land A B) (boolVal (ba && bb)) := by
  cases ba
  · exact EvE.land_false hA (truthy_boolVal false)
  · exact EvE.land_true hA (truthy_boolVal true) hB (truthy_boolVal bb)

/-- The generated `(i32)flag == 0` test, as `boolVal (flag = 0)`. -/
theorem png_flag_eq_zero_evE {s : State} {i saw : Nat} (h : saw = 0 ∨ saw = 1)
    (l : s.locals i = some (.int ⟨32, true⟩ saw)) :
    EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var i) (.const (.int ⟨32, true⟩ 0)))
      (boolVal (saw = 0)) := by
  rcases h with h' | h'
  · subst h'
    exact EvE.bin (EvE.var l) (EvE.const _)
      (by simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt])
  · subst h'
    exact EvE.bin (EvE.var l) (EvE.const _)
      (by simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt])

/-- A 0/1 flag local is `boolVal (saw ≠ 0)`.  The 0/1 fact is exactly what
    `PngLocalsMatch` supplies for every `saw_*` field. -/
theorem png_flag_evE {s : State} {i saw : Nat} (h : saw = 0 ∨ saw = 1)
    (l : s.locals i = some (.int ⟨32, true⟩ saw)) :
    EvE Gen.prog s (.var i) (boolVal (saw ≠ 0)) := by
  have key : (.int ⟨32, true⟩ saw) = boolVal (saw ≠ 0) := by
    rcases h with h' | h'
    · subst h'; rfl
    · subst h'; rfl
  have hv : EvE Gen.prog s (.var i) (.int ⟨32, true⟩ saw) := EvE.var l
  rw [key] at hv
  exact hv

/-- A u32 local compared to a literal, as `boolVal`. -/
theorem png_u32_ne_lit_evE {s : State} {i x k : Nat} (hx : x < 4294967296)
    (l : s.locals i = some (.int ⟨32, false⟩ x)) :
    EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.var i) (.const (.int ⟨32, false⟩ k)))
      (boolVal (x ≠ k)) :=
  EvE.bin (EvE.var l) (EvE.const _) (bin_u32_ne x k)

/-- A u32 local equal to a literal, as `boolVal`. -/
theorem png_u32_eq_lit_evE {s : State} {i x k : Nat} (hx : x < 4294967296)
    (l : s.locals i = some (.int ⟨32, false⟩ x)) :
    EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var i) (.const (.int ⟨32, false⟩ k)))
      (boolVal (x = k)) :=
  EvE.bin (EvE.var l) (EvE.const _) (bin_u32_eq x k)

/-- A u64 local compared with `gt` to another u64 local. -/
theorem png_u64_gt_evE {s : State} {i j x y : Nat}
    (li : s.locals i = some (.int ⟨64, false⟩ x)) (lj : s.locals j = some (.int ⟨64, false⟩ y)) :
    EvE Gen.prog s (.bin .gt (some ⟨64, false⟩) (.var i) (.var j)) (boolVal (y < x)) :=
  EvE.bin (EvE.var li) (EvE.var lj) (bin_u64_gt x y)

/-- The C byte compare `(u32)(u8)bytes[off + k] != 0` as an `EvE`. -/
theorem png_byte_ne_zero_evE {s : State} {bd off k : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hk : off + k < d.length) (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hk32 : k < 4294967296) :
    EvE Gen.prog s
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1)))
        (.const (.int ⟨32, false⟩ 0)))
      (boolVal (byteAt d (off + k) ≠ 0)) := by
  have hkc : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))) (.int ⟨64, false⟩ k) :=
    EvE.cast (EvE.const _) (u32_u64_cast k hk32)
  have hix : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))))
      (.int ⟨64, false⟩ (off + k)) :=
    EvE.bin (EvE.var l3) hkc (bin_u64_add off k (by omega))
  have hidx : EvE Gen.prog s
      (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1)
      (.ptr bd (off + k)) := by
    refine EvE.index (EvE.var l0) hix ?_
    simp [ptrAddN, hm, Nat.le_of_lt hk]
  have hload : EvE Gen.prog s
      (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1))
      (.int ⟨8, false⟩ (byteAt d (off + k))) :=
    EvE.load hidx (load_byte_dyn s.mem bd d hm (off + k) hk)
  have hcast : EvE Gen.prog s
      (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1)))
      (.int ⟨32, false⟩ (byteAt d (off + k))) :=
    EvE.cast hload (by simp [evalCast, IntTy.modulus])
  exact EvE.bin hcast (EvE.const _) (by rw [bin_u32_ne])

/-- The C byte compare `(u32)(u8)bytes[off + k] != lit` as an `EvE`. -/
theorem png_byte_ne_lit_evE {s : State} {bd off k lit : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hk : off + k < d.length) (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hk32 : k < 4294967296) (hlit : lit < 4294967296) :
    EvE Gen.prog s
      (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1)))
        (.const (.int ⟨32, false⟩ lit)))
      (boolVal (byteAt d (off + k) ≠ lit)) := by
  have hkc : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))) (.int ⟨64, false⟩ k) :=
    EvE.cast (EvE.const _) (u32_u64_cast k hk32)
  have hix : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))))
      (.int ⟨64, false⟩ (off + k)) :=
    EvE.bin (EvE.var l3) hkc (bin_u64_add off k (by omega))
  have hidx : EvE Gen.prog s
      (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1)
      (.ptr bd (off + k)) := by
    refine EvE.index (EvE.var l0) hix ?_
    simp [ptrAddN, hm, Nat.le_of_lt hk]
  have hload : EvE Gen.prog s
      (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1))
      (.int ⟨8, false⟩ (byteAt d (off + k))) :=
    EvE.load hidx (load_byte_dyn s.mem bd d hm (off + k) hk)
  have hcast : EvE Gen.prog s
      (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1)))
      (.int ⟨32, false⟩ (byteAt d (off + k))) :=
    EvE.cast hload (by simp [evalCast, IntTy.modulus])
  exact EvE.bin hcast (EvE.const _) (by rw [bin_u32_ne])

/-- A u32 local compared with `gt` to another u32 local. -/
theorem png_u32_gt_evE {s : State} {i j x y : Nat}
    (li : s.locals i = some (.int ⟨32, false⟩ x)) (lj : s.locals j = some (.int ⟨32, false⟩ y)) :
    EvE Gen.prog s (.bin .gt (some ⟨32, false⟩) (.var i) (.var j)) (boolVal (y < x)) :=
  EvE.bin (EvE.var li) (EvE.var lj)
    (by simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus])

/-- The C local-vs-zero flag compare `(u32)local != 0` as an `EvE`. -/
theorem png_u32_ne_zero_evE {s : State} {i x : Nat} (hx : x < 4294967296)
    (l : s.locals i = some (.int ⟨32, false⟩ x)) :
    EvE Gen.prog s (.bin .ne (some ⟨32, false⟩) (.var i) (.const (.int ⟨32, false⟩ 0)))
      (boolVal (x ≠ 0)) :=
  EvE.bin (EvE.var l) (EvE.const _) (bin_u32_ne x 0)

/-- `local[dst] := ni_read_u32be(&bytes[off + k])`. -/
theorem png_load_u32be_set {s : State} {bd off dst k : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (ho : off + k + 4 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off)) (hk32 : k < 4294967296) :
    ExS Gen.prog s
      (.call (some dst) 4 [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1)])
      .normal { s with locals := s.locals.upd dst (.int ⟨32, false⟩ (rd32be d (off + k))) } := by
  have hkc : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))) (.int ⟨64, false⟩ k) :=
    EvE.cast (EvE.const _) (u32_u64_cast k hk32)
  have hix : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))))
      (.int ⟨64, false⟩ (off + k)) :=
    EvE.bin (EvE.var l3) hkc (bin_u64_add off k (by omega))
  have hidx : EvE Gen.prog s (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1) (.ptr bd (off + k)) := by
    refine EvE.index (EvE.var l0) hix ?_
    simp [ptrAddN, hm, Nat.le_of_lt (by omega : off + k < d.length)]
  have hargs : EvArgs Gen.prog s
      [(.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1)]
      [.ptr bd (off + k)] :=
    EvArgs.cons hidx EvArgs.nil
  have hbody := ni_read_u32be_exs s.mem bd d hm (off + k) ho hlen s.ro
  exact ExS.call_dst (d := dst) (s' := ⟨frameLocals [0] [.ptr bd (off + k)], s.mem, s.ro⟩)
    hargs (show Gen.prog 4 = some Gen.ni_read_u32be from rfl)
    (show Gen.ni_read_u32be.params.length = 1 from rfl) hbody

/-- `local[dst] := (u32)(u8)bytes[off + k]`. -/
theorem png_load_byte_set {s : State} {bd off dst k : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hk : off + k < d.length) (hlen : d.length < 18446744073709551616)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off)) (hk32 : k < 4294967296) :
    ExS Gen.prog s
      (.set dst (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1))))
      .normal { s with locals := s.locals.upd dst (.int ⟨32, false⟩ (byteAt d (off + k))) } := by
  have hkc : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))) (.int ⟨64, false⟩ k) :=
    EvE.cast (EvE.const _) (u32_u64_cast k hk32)
  have hix : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))))
      (.int ⟨64, false⟩ (off + k)) :=
    EvE.bin (EvE.var l3) hkc (bin_u64_add off k (by omega))
  have hidx : EvE Gen.prog s (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1) (.ptr bd (off + k)) := by
    refine EvE.index (EvE.var l0) hix ?_
    simp [ptrAddN, hm, Nat.le_of_lt hk]
  have hload : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) 1))
      (.int ⟨8, false⟩ (byteAt d (off + k))) :=
    EvE.load hidx (load_byte_dyn s.mem bd d hm (off + k) hk)
  exact ExS.set
    (EvE.cast hload (by simp [evalCast, IntTy.modulus]))

end NANO.C.Proofs
