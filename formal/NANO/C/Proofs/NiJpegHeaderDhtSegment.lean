/-
  Full DHT segment refinement for `ni_jpeg_header_dht` (fid 51).

  Proves the four outer error gates as exact `ExS` statements, then composes
  the validated count loop, value-copy loop, min/max loop and final stores
  into one DHT segment, and finally the outer loop over the segment list.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegBrGetBits
import NANO.C.Proofs.NiPngUnfilter
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegPure
import NANO.C.Proofs.NiJpegHeaderDht
import NANO.C.Proofs.NiJpegHeaderDhtLoop
import NANO.C.Proofs.NiJpegHeaderDhtValues
import NANO.C.Proofs.NiJpegHeaderDhtMinMax
import NANO.C.Proofs.NiJpegHeaderDhtFull

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Statement aliases for the outer loop -/

def dhtOuterCond : Expr := .bin .lt (some dhtU64) (.var 4) (.var 3)

def dhtCond25 : Expr :=
  .bin .gt (some dhtU64)
    (.bin .add (some dhtU64) (.var 4) (.cast dhtU64 (.const (.int dhtU32 17)))) (.var 3)

def dhtCond26 : Expr :=
  .lor (.bin .gt (some dhtU32) (.cast dhtU32 (.var 7)) (.const (.int dhtU32 3)))
    (.bin .gt (some dhtU32) (.cast dhtU32 (.var 6)) (.const (.int dhtU32 1)))

def dhtCond27 : Expr :=
  .lor (.bin .eq (some dhtU32) (.var 8) (.const (.int dhtU32 0)))
    (.bin .gt (some dhtU32) (.var 8) (.const (.int dhtU32 256)))

def dhtCond28 : Expr :=
  .bin .gt (some dhtU64)
    (.bin .add (some dhtU64) (.var 4) (.cast dhtU64 (.var 8))) (.var 3)

def dhtGate25 : Stmt := .ite dhtCond25 (.ret (some (.const (.int dhtI32 25)))) .skip
def dhtGate26 : Stmt := .ite dhtCond26 (.ret (some (.const (.int dhtI32 26)))) .skip
def dhtGate27 : Stmt := .ite dhtCond27 (.ret (some (.const (.int dhtI32 27)))) .skip
def dhtGate28 : Stmt := .ite dhtCond28 (.ret (some (.const (.int dhtI32 28)))) .skip

private theorem dht_truthy_true {P : Prop} [Decidable P] (h : P) :
    truthy (boolVal (decide P)) = Res.ok true := by
  rw [decide_eq_true h]
  exact truthy_boolVal true

private theorem dht_truthy_false {P : Prop} [Decidable P] (h : ¬ P) :
    truthy (boolVal (decide P)) = Res.ok false := by
  rw [decide_eq_false h]
  exact truthy_boolVal false

private theorem dht_seg_cast_u8_u32 {n : Nat} (hn : n < 256) :
    evalCast dhtU32 (.int dhtU8 n) = .ok (.int dhtU32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

/-! ### The four standalone gate refinements -/

theorem dht_gate25_exs (s : State) (p sdl : Nat)
    (hl3 : s.locals 3 = some (.int dhtU64 sdl))
    (hl4 : s.locals 4 = some (.int dhtU64 p))
    (hp : p < sdl) (hsdl : sdl < 18446744073709551616)
    (hpbound : p + 17 < 18446744073709551616) (hgt : p + 17 > sdl) :
    ExS Gen.prog s dhtGate25 (.ret (some (.int dhtI32 25))) s := by
  have h17 : EvE Gen.prog s (.cast dhtU64 (.const (.int dhtU32 17))) (.int dhtU64 17) :=
    EvE.cast (EvE.const _) (u32_u64_cast 17 (by omega))
  have hadd : EvE Gen.prog s
      (.bin .add (some dhtU64) (.var 4) (.cast dhtU64 (.const (.int dhtU32 17))))
      (.int dhtU64 (p + 17)) :=
    EvE.bin (EvE.var hl4) h17 (by rw [bin_u64_add]; omega)
  have hc : EvE Gen.prog s dhtCond25 (boolVal true) := by
    exact EvE.bin hadd (EvE.var hl3) (by rw [bin_u64_gt]; simp [hgt])
  dsimp [dhtGate25]
  exact ExS.ite hc (truthy_boolVal true) (ExS.ret (EvE.const _))

theorem dht_gate26_exs (s : State) (cls id : Nat)
    (hl6 : s.locals 6 = some (.int dhtU8 cls))
    (hl7 : s.locals 7 = some (.int dhtU8 id))
    (hcls : cls < 256) (hid : id < 256) (hidok : ¬ id > 3) (hgt : id > 3 ∨ cls > 1) :
    ExS Gen.prog s dhtGate26 (.ret (some (.int dhtI32 26))) s := by
  have hclsE : EvE Gen.prog s (.cast dhtU32 (.var 6)) (.int dhtU32 cls) :=
    EvE.cast (EvE.var hl6) (dht_seg_cast_u8_u32 hcls)
  have hidE : EvE Gen.prog s (.cast dhtU32 (.var 7)) (.int dhtU32 id) :=
    EvE.cast (EvE.var hl7) (dht_seg_cast_u8_u32 hid)
  have h1 : EvE Gen.prog s
      (.bin .gt (some dhtU32) (.cast dhtU32 (.var 7)) (.const (.int dhtU32 3)))
      (boolVal (decide (id > 3))) :=
    EvE.bin hidE (EvE.const _) (by rw [bin_u32_gt])
  have h2 : EvE Gen.prog s
      (.bin .gt (some dhtU32) (.cast dhtU32 (.var 6)) (.const (.int dhtU32 1)))
      (boolVal (decide (cls > 1))) :=
    EvE.bin hclsE (EvE.const _) (by rw [bin_u32_gt])
  have hc : EvE Gen.prog s dhtCond26 (boolVal true) := by
    rcases hgt with hidgt | hclsgt
    · exact EvE.lor_true h1 (dht_truthy_true hidgt)
    · exact EvE.lor_false h1 (dht_truthy_false hidok)
        h2 (dht_truthy_true hclsgt)
  dsimp [dhtGate26]
  exact ExS.ite hc (truthy_boolVal true) (ExS.ret (EvE.const _))

theorem dht_gate27_exs (s : State) (count : Nat)
    (hl8 : s.locals 8 = some (.int dhtU32 count))
    (hgt : count = 0 ∨ count > 256) :
    ExS Gen.prog s dhtGate27 (.ret (some (.int dhtI32 27))) s := by
  have h1 : EvE Gen.prog s
      (.bin .eq (some dhtU32) (.var 8) (.const (.int dhtU32 0)))
      (boolVal (decide (count = 0))) :=
    EvE.bin (EvE.var hl8) (EvE.const _) (by rw [bin_u32_eq])
  have h2 : EvE Gen.prog s
      (.bin .gt (some dhtU32) (.var 8) (.const (.int dhtU32 256)))
      (boolVal (decide (count > 256))) :=
    EvE.bin (EvE.var hl8) (EvE.const _) (by rw [bin_u32_gt])
  have hc : EvE Gen.prog s dhtCond27 (boolVal true) := by
    rcases hgt with h0 | hbig
    · exact EvE.lor_true h1 (dht_truthy_true h0)
    · exact EvE.lor_false h1 (dht_truthy_false (by omega))
        h2 (dht_truthy_true hbig)
  dsimp [dhtGate27]
  exact ExS.ite hc (truthy_boolVal true) (ExS.ret (EvE.const _))

theorem dht_gate28_exs (s : State) (p sdl count : Nat)
    (hl3 : s.locals 3 = some (.int dhtU64 sdl))
    (hl4 : s.locals 4 = some (.int dhtU64 p))
    (hl8 : s.locals 8 = some (.int dhtU32 count))
    (hcount32 : count < 4294967296) (hp : p < 18446744073709551616)
    (hpbound : p + count < 18446744073709551616) (hsdl : sdl < 18446744073709551616) (hgt : p + count > sdl) :
    ExS Gen.prog s dhtGate28 (.ret (some (.int dhtI32 28))) s := by
  have hc8 : EvE Gen.prog s (.cast dhtU64 (.var 8)) (.int dhtU64 count) :=
    EvE.cast (EvE.var hl8) (u32_u64_cast count hcount32)
  have hadd : EvE Gen.prog s
      (.bin .add (some dhtU64) (.var 4) (.cast dhtU64 (.var 8)))
      (.int dhtU64 (p + count)) :=
    EvE.bin (EvE.var hl4) hc8 (by rw [bin_u64_add]; omega)
  have hc : EvE Gen.prog s dhtCond28 (boolVal true) := by
    exact EvE.bin hadd (EvE.var hl3) (by rw [bin_u64_gt]; simp [hgt])
  dsimp [dhtGate28]
  exact ExS.ite hc (truthy_boolVal true) (ExS.ret (EvE.const _))


/-! ### Pure spec block for DHT segments -/

structure DhtSegInfo where
  p : Nat
  idx : Nat
  count : Nat
  bits : List Nat

def dhtBitsWrite (blk : List UInt8) (d : List UInt8) (idx base : Nat) : List UInt8 :=
  (List.range 3328).map (fun j =>
    if dhtBitsAddr idx 0 ≤ j ∧ j < dhtBitsAddr idx 16
    then (byteAt d (base + (j - dhtBitsAddr idx 0))).toUInt8
    else blk.getD j 0)

def dhtValsWrite (blk : List UInt8) (d : List UInt8) (idx base count : Nat) : List UInt8 :=
  (List.range 3328).map (fun j =>
    if dhtValsAddr idx 0 ≤ j ∧ j < dhtValsAddr idx count
    then (byteAt d (base + (j - dhtValsAddr idx 0))).toUInt8
    else blk.getD j 0)

def dhtMinWrite (blk : List UInt8) (idx : Nat) (bits : List Nat) : List UInt8 :=
  let mn0 : List Nat := List.replicate 17 0
  let mx0 : List Nat := List.replicate 17 0
  let ptr0 : List Nat := List.replicate 17 0
  let (mnF, mxF, ptrF) := dhtBuildNat bits 17 1 0 0 mn0 mx0 ptr0
  dhtWriteRows blk idx 16 mnF mxF ptrF

def dhtSpecSeg (blk : List UInt8) (d : List UInt8) (seg : DhtSegInfo) : List UInt8 :=
  dhtFinalBlock
    (dhtMinWrite
      (dhtValsWrite (dhtBitsWrite blk d seg.idx (seg.p + 1)) d seg.idx (seg.p + 17) seg.count)
      seg.idx seg.bits) seg.idx

/-- Completed segments, newest first. -/
def dhtSpecApply (blk : List UInt8) (d : List UInt8) (infos : List DhtSegInfo) : List UInt8 :=
  infos.foldr (fun seg b => dhtSpecSeg b d seg) blk

def dhtSpecPartial (blk : List UInt8) (d : List UInt8)
    (infos : List DhtSegInfo) (seg : DhtSegInfo) : Nat → List UInt8
  | 0 => dhtSpecApply blk d infos
  | 1 => dhtBitsWrite (dhtSpecApply blk d infos) d seg.idx (seg.p + 1)
  | 2 => dhtValsWrite (dhtBitsWrite (dhtSpecApply blk d infos) d seg.idx (seg.p + 1))
      d seg.idx (seg.p + 17) seg.count
  | _ => dhtMinWrite
      (dhtValsWrite (dhtBitsWrite (dhtSpecApply blk d infos) d seg.idx (seg.p + 1))
        d seg.idx (seg.p + 17) seg.count) seg.idx seg.bits

def dhtPostP : List DhtSegInfo → DhtSegInfo → Nat → Nat
  | infos, seg, 0 => seg.p
  | infos, seg, 1 => seg.p + 1
  | infos, seg, 2 => seg.p + 17
  | infos, seg, _ => seg.p + 17 + seg.count

def dhtSpecEnd : List DhtSegInfo → Nat
  | [] => 0
  | seg :: _ => seg.p + 17 + seg.count

private theorem dht_block_ext {l1 l2 : List UInt8} (h1 : l1.length = 3328)
    (h2 : l2.length = 3328) (h : ∀ j, j < 3328 → byteAt l1 j = byteAt l2 j) : l1 = l2 := by
  apply List.ext_getElem (hl := by omega)
  intro j hj1 hj2
  apply UInt8.ext
  have hb := h j (by omega)
  unfold byteAt at hb
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2] at hb
  simpa using hb

private theorem dhtBitsWrite_byteAt (blk : List UInt8) (d : List UInt8)
    (idx base j : Nat) (hj : j < 3328) (hlen : blk.length = 3328) :
    byteAt (dhtBitsWrite blk d idx base) j =
      if dhtBitsAddr idx 0 ≤ j ∧ j < dhtBitsAddr idx 16
      then byteAt d (base + (j - dhtBitsAddr idx 0)) else byteAt blk j := by
  unfold byteAt dhtBitsWrite
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_map]
  have hget : (List.range 3328)[j]? = some j := by
    rw [List.getElem?_eq_getElem (by simp [hj])]
    simp
  rw [hget]
  simp only [Option.map_some, Option.getD_some]
  by_cases hcond : dhtBitsAddr idx 0 ≤ j ∧ j < dhtBitsAddr idx 16
  · simp [hcond, byteAt, Nat.mod_eq_of_lt (byteAt_lt d (base + (j - dhtBitsAddr idx 0)))]
  · simp [hcond, byteAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hlen]; exact hj)]


private theorem dhtValsWrite_byteAt (blk : List UInt8) (d : List UInt8)
    (idx base count j : Nat) (hj : j < 3328) (hlen : blk.length = 3328) :
    byteAt (dhtValsWrite blk d idx base count) j =
      if dhtValsAddr idx 0 ≤ j ∧ j < dhtValsAddr idx count
      then byteAt d (base + (j - dhtValsAddr idx 0)) else byteAt blk j := by
  unfold byteAt dhtValsWrite
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_map]
  have hget : (List.range 3328)[j]? = some j := by
    rw [List.getElem?_eq_getElem (by simp [hj])]
    simp
  rw [hget]
  simp only [Option.map_some, Option.getD_some]
  by_cases hcond : dhtValsAddr idx 0 ≤ j ∧ j < dhtValsAddr idx count
  · simp [hcond, byteAt, Nat.mod_eq_of_lt (byteAt_lt d (base + (j - dhtValsAddr idx 0)))]
  · simp [hcond, byteAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hlen]; exact hj)]

/-- Bytes not addressed by any `count` value-copy store. -/
def dhtValUntouched (idx count j : Nat) : Prop :=
  ∀ k, k < count → dhtValsAddr idx k ≠ j

/-- The post-state invariant: a list of completed segments (newest first),
    plus the current segment and its stage (0 = header/gates, 1 = bits,
    2 = values, 3 = min/max rows). -/
def DhtPost (s0 s : State) (d blk0 : List UInt8) (bd ip off sdl : Nat)
    (infos : List DhtSegInfo) (seg : DhtSegInfo) (stage : Nat) : Prop :=
  s.ro = false ∧
  s.locals 0 = some (.ptr bd 0) ∧
  s.locals 1 = some (.ptr ip 0) ∧
  s.locals 2 = some (.int dhtU64 off) ∧
  s.locals 3 = some (.int dhtU64 sdl) ∧
  s.locals 4 = some (.int dhtU64 (dhtPostP infos seg stage)) ∧
  s.mem ip = some (dhtSpecPartial blk0 d infos seg stage) ∧
  (∀ j, j ≠ ip → s.mem j = s0.mem j)

theorem dht_bits_stage_block (blk blkF : List UInt8) (d : List UInt8)
    (idx base : Nat) (hlen : blk.length = 3328) (hlenF : blkF.length = 3328)
    (hwr : ∀ j, j < 16 → byteAt blkF (dhtBitsAddr idx j) = byteAt d (base + j))
    (hout : ∀ j, j < 3328 → dhtOutside idx j → byteAt blkF j = byteAt blk j) :
    blkF = dhtBitsWrite blk d idx base := by
  apply dht_block_ext hlenF (by simp [dhtBitsWrite])
  intro j hj
  rw [dhtBitsWrite_byteAt blk d idx base j hj hlen]
  by_cases hcond : dhtBitsAddr idx 0 ≤ j ∧ j < dhtBitsAddr idx 16
  · rw [if_pos hcond]
    have hklt : j - dhtBitsAddr idx 0 < 16 := by
      simp [dhtBitsAddr] at hcond ⊢
      omega
    have haddr : dhtBitsAddr idx 0 + (j - dhtBitsAddr idx 0) = j := by omega
    have haddr1 : dhtBitsAddr idx (j - dhtBitsAddr idx 0) = j := by
      rw [show dhtBitsAddr idx (j - dhtBitsAddr idx 0) =
          dhtBitsAddr idx 0 + (j - dhtBitsAddr idx 0) by unfold dhtBitsAddr; omega]
      exact haddr
    simpa [haddr1] using hwr (j - dhtBitsAddr idx 0) hklt
  · rw [if_neg hcond]
    exact hout j hj (by simp [dhtOutside, dhtBitsAddr] at hcond ⊢; omega)

theorem dht_vals_stage_block (blk blkF : List UInt8) (d : List UInt8)
    (idx base count : Nat) (hcnt256 : count ≤ 256)
    (hlen : blk.length = 3328) (hlenF : blkF.length = 3328)
    (hwr : ∀ j, j < count → byteAt blkF (dhtValsAddr idx j) = byteAt d (base + j))
    (hout : ∀ j, j < 3328 → dhtValUntouched idx count j → byteAt blkF j = byteAt blk j) :
    blkF = dhtValsWrite blk d idx base count := by
  apply dht_block_ext hlenF (by simp [dhtValsWrite])
  intro j hj
  rw [dhtValsWrite_byteAt blk d idx base count j hj hlen]
  by_cases hcond : dhtValsAddr idx 0 ≤ j ∧ j < dhtValsAddr idx count
  · rw [if_pos hcond]
    have hklt : j - dhtValsAddr idx 0 < count := by
      simp [dhtValsAddr] at hcond ⊢
      omega
    have haddr : dhtValsAddr idx 0 + (j - dhtValsAddr idx 0) = j := by omega
    have haddr1 : dhtValsAddr idx (j - dhtValsAddr idx 0) = j := by
      rw [show dhtValsAddr idx (j - dhtValsAddr idx 0) =
          dhtValsAddr idx 0 + (j - dhtValsAddr idx 0) by unfold dhtValsAddr; omega]
      exact haddr
    simpa [haddr1] using hwr (j - dhtValsAddr idx 0) hklt
  · rw [if_neg hcond]
    exact hout j hj (by intro k hk hkEq; simp [dhtValsAddr] at hcond hkEq; omega)

private theorem dht_seg_val_set_eq (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j = base) :
    byteAt (blk.set base v) j = v.toNat := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_pos (by omega)]
  rfl

private theorem dht_seg_val_set_ne (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j ≠ base) :
    byteAt (blk.set base v) j = byteAt blk j := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_neg (by omega)]
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hj]

private theorem dht_seg_cast_u32_i32 {n : Nat} (hn : n < 2147483648) :
    evalCast dhtI32 (.int dhtU32 n) = .ok (.int dhtI32 n) := by
  simp [evalCast, IntTy.modulus, toInt_i32_small hn, wrap_i32_ofNat hn,
    Nat.mod_eq_of_lt (by omega : n < 4294967296)]

private theorem dht_seg_val_cond_false {s : State} {i count : Nat}
    (hl9 : s.locals 9 = some (.int dhtI32 i))
    (hl8 : s.locals 8 = some (.int dhtU32 count))
    (hcnt31 : count < 2147483648) (hi : i = count) :
    EvE Gen.prog s dhtValCond (boolVal false) := by
  subst i
  refine EvE.bin (EvE.var hl9) (EvE.cast (EvE.var hl8) (dht_seg_cast_u32_i32 hcnt31)) ?_
  rw [bin_i32_lt, toInt_i32_small hcnt31]
  simp

/-- Value-copy loop with a postcondition covering every byte it does not write. -/
theorem dht_value_copy_exs_full (m : Mem) (bd ip off p idx count : Nat)
    (d blkOrig : List UInt8)
    (hmd : m bd = some d)
    (hlen_d : d.length < 18446744073709551616)
    (hsrc : off + p + count ≤ d.length)
    (hoffpi : off + p + count < 18446744073709551616)
    (hcnt31 : count < 2147483648) (hcnt256 : count ≤ 256)
    (hlenOrig : blkOrig.length = 3328) (hidx : idx < 8) (hbdne : bd ≠ ip)
    (s : State) (blk : List UInt8) (hro : s.ro = false)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl2 : s.locals 2 = some (.int dhtU64 off))
    (hl4 : s.locals 4 = some (.int dhtU64 p))
    (hl8 : s.locals 8 = some (.int dhtU32 count))
    (hl10 : s.locals 10 = some (.int dhtU8 idx))
    (hinfo : s.mem ip = some blk) (hlen : blk.length = 3328)
    (hmem : ∀ j, j ≠ ip → s.mem j = m j)
    (i : Nat)
    (hwritten : ∀ j, j < i → byteAt blk (dhtValsAddr idx j) = byteAt d (off + p + j))
    (hout : ∀ j, j < 3328 → dhtValUntouched idx i j → byteAt blk j = byteAt blkOrig j)
    (f : Nat) (hif : i + f = count)
    (hl9 : s.locals 9 = some (.int dhtI32 i)) :
    ∃ s' blkF, ExS Gen.prog s Gen.ni_jpeg_header_dht_loop1 .normal s' ∧
      s'.locals 9 = some (.int dhtI32 count) ∧
      s'.mem ip = some blkF ∧ blkF.length = 3328 ∧
      (∀ j, j < count → byteAt blkF (dhtValsAddr idx j) = byteAt d (off + p + j)) ∧
      (∀ j, j < 3328 → dhtValUntouched idx count j → byteAt blkF j = byteAt blkOrig j) ∧
      (∀ j, j ≠ ip → s'.mem j = m j) := by
  induction f generalizing s blk i with
  | zero =>
      have hiCount : i = count := by omega
      subst i
      refine ⟨s, blk, ?_, hl9, hinfo, hlen, hwritten, hout, hmem⟩
      have hcF : EvE Gen.prog s dhtValCond (boolVal false) :=
        dht_seg_val_cond_false hl9 hl8 hcnt31 rfl
      have hBodyF : ExS Gen.prog s dhtValBody .brk s := by
        dsimp [dhtValBody]
        exact ExS.ite (p := Gen.prog) (s := s) (c := dhtValCond) (a := dhtValStore) (b := .brk)
          (vc := boolVal false) (bc := false) (r := .brk) (s' := s)
          hcF (truthy_boolVal false) ExS.brk
      change ExS Gen.prog s dhtValLoop .normal s
      exact ExS.loop_brk (p := Gen.prog) (s := s) (body := dhtValBody) (step := dhtStep)
        (s1 := s) hBodyF
  | succ f ih =>
      have hilt : i < count := by omega
      let s1 : State :=
        { s with
            mem := (s.mem.upd ip (blk.set (dhtValsAddr idx i)
              (byteAt d (off + p + i)).toUInt8)),
            locals := s.locals.upd 9 (.int dhtI32 (i + 1)) }
      have hl01 : s1.locals 0 = some (.ptr bd 0) := by simpa [s1] using hl0
      have hl11 : s1.locals 1 = some (.ptr ip 0) := by simpa [s1] using hl1
      have hl21 : s1.locals 2 = some (.int dhtU64 off) := by simpa [s1] using hl2
      have hl41 : s1.locals 4 = some (.int dhtU64 p) := by simpa [s1] using hl4
      have hl81 : s1.locals 8 = some (.int dhtU32 count) := by simpa [s1] using hl8
      have hl101 : s1.locals 10 = some (.int dhtU8 idx) := by simpa [s1] using hl10
      have hl91 : s1.locals 9 = some (.int dhtI32 (i + 1)) := by simp [s1]
      have hro1 : s1.ro = false := by simpa [s1] using hro
      let blk1 : List UInt8 := blk.set (dhtValsAddr idx i)
        (byteAt d (off + p + i)).toUInt8
      have hinfo1 : s1.mem ip = some blk1 := by simp [s1, blk1, Mem.upd]
      have hlen1 : blk1.length = 3328 := by simpa [blk1] using hlen
      have hmem1 : ∀ j, j ≠ ip → s1.mem j = m j := by
        intro j hj
        simp [s1, Mem.upd, hj, hmem j hj]
      have hwritten1 : ∀ j, j < i + 1 → byteAt blk1 (dhtValsAddr idx j) =
          byteAt d (off + p + j) := by
        intro j hj
        by_cases hjEq : j = i
        · subst j
          have hlt : dhtValsAddr idx i < blk.length := by simp [dhtValsAddr, hlen]; omega
          rw [show byteAt blk1 (dhtValsAddr idx i) =
              (byteAt d (off + p + i)).toUInt8.toNat by
            dsimp [blk1]
            rw [dht_seg_val_set_eq (blk := blk) (base := dhtValsAddr idx i)
              (j := dhtValsAddr idx i) (v := (byteAt d (off + p + i)).toUInt8) hlt rfl]]
          have hb := byteAt_lt d (off + p + i)
          simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hb]
        · have hjlt : j < i := by omega
          have hne : dhtValsAddr idx j ≠ dhtValsAddr idx i := by simp [dhtValsAddr]; omega
          dsimp [blk1]
          rw [dht_seg_val_set_ne (blk := blk) (base := dhtValsAddr idx i)
            (j := dhtValsAddr idx j) (v := (byteAt d (off + p + i)).toUInt8)
            (by simp [dhtValsAddr, hlen]; omega) hne]
          exact hwritten j hjlt
      have hout1 : ∀ j, j < 3328 → dhtValUntouched idx (i + 1) j → byteAt blk1 j = byteAt blkOrig j := by
        intro j hjBound hjunt
        have hjne : j ≠ dhtValsAddr idx i := by
          intro hEq; exact hjunt i (by omega) hEq.symm
        dsimp [blk1]
        rw [dht_seg_val_set_ne (blk := blk) (base := dhtValsAddr idx i)
          (j := j) (v := (byteAt d (off + p + i)).toUInt8)
          (by simpa [hlen] using hjBound) hjne]
        exact hout j hjBound (by intro k hk hkEq; exact hjunt k (by omega) hkEq)
      have hsbd : s.mem bd = some d := by rw [hmem bd hbdne]; exact hmd
      obtain ⟨sf, blkF, hsf, hlf9, hif, hlenF, hbytesF, houtF, hmemF⟩ :=
        ih (s := s1) (blk := blk1) (i := i + 1)
          hro1 hl01 hl11 hl21 hl41 hl81 hl101 hinfo1 hlen1 hmem1
          hwritten1 hout1 (by omega) hl91
      have hiter := dht_value_copy_iter s bd ip off p i idx count d blk
        hsbd hlen_d (by omega) (by omega) hlen hl0 hl1 hl2 hl4 hl8 hl9 hl10
        hro hinfo hidx hcnt31 hcnt256 hilt sf .normal
        (by change ExS Gen.prog s1 dhtValLoop .normal sf; exact hsf)
      refine ⟨sf, blkF, ?_, hlf9, hif, hlenF, ?_, houtF, hmemF⟩
      · change ExS Gen.prog s dhtValLoop .normal sf
        exact hiter
      · intro j hj
        exact hbytesF j hj

/-! ### Exact statement aliases for one outer-loop iteration -/

def dhtSet8Zero : Stmt := .set 8 (.const (.int dhtU32 0))
def dhtSet11Zero : Stmt := .set 11 (.const (.int dhtI32 0))
def dhtSet12Zero : Stmt := .set 12 (.const (.int dhtU32 0))
def dhtSet9Zero : Stmt := .set 9 (.const (.int dhtI32 0))
def dhtSet9One : Stmt := .set 9 (.const (.int dhtI32 1))
def dhtSet5Load : Stmt :=
  .set 5 (.load (.int dhtU8) (.index (.var 0) (.bin .add (some dhtU64) (.var 2) (.var 4)) 1))
def dhtSet4Inc1 : Stmt :=
  .set 4 (.cast dhtU64 (.bin .add (some dhtU64) (.cast dhtU64 (.var 4))
    (.const (.int dhtU64 1))))
def dhtSet6Cls : Stmt :=
  .set 6 (.cast dhtU8 (.bin .shr (some dhtI32) (.cast dhtI32 (.var 5))
    (.const (.int dhtU32 4))))
def dhtSet7Id : Stmt :=
  .set 7 (.cast dhtU8 (.bin .band (some dhtU32) (.cast dhtU32 (.var 5))
    (.const (.int dhtU32 15))))
def dhtSet10Idx : Stmt :=
  .set 10 (.cast dhtU8 (.bin .add (some dhtU32)
    (.bin .mul (some dhtU32) (.cast dhtU32 (.var 6)) (.const (.int dhtU32 4)))
    (.cast dhtU32 (.var 7))))
def dhtSet4Add16 : Stmt :=
  .set 4 (.cast dhtU64 (.bin .add (some dhtU64) (.cast dhtU64 (.var 4))
    (.cast dhtU64 (.cast dhtU64 (.const (.int dhtU32 16))))))
def dhtSet4AddCount : Stmt :=
  .set 4 (.cast dhtU64 (.bin .add (some dhtU64) (.cast dhtU64 (.var 4))
    (.cast dhtU64 (.cast dhtU64 (.var 8)))))

def dhtSegBody : Stmt :=
  .seq dhtSet8Zero (.seq dhtSet11Zero (.seq dhtSet12Zero (.seq dhtGate25 (.seq dhtSet5Load (.seq dhtSet4Inc1 (.seq dhtSet6Cls (.seq dhtSet7Id (.seq dhtGate26 (.seq dhtSet10Idx (.seq (.seq dhtSet9Zero Gen.ni_jpeg_header_dht_loop0) (.seq dhtSet4Add16 (.seq dhtGate27 (.seq dhtGate28 (.seq (.seq dhtSet9Zero Gen.ni_jpeg_header_dht_loop1) (.seq dhtSet4AddCount (.seq (.seq dhtSet9One Gen.ni_jpeg_header_dht_loop2) (dhtFinalStores)))))))))))))))))

def dhtSegLoop : Stmt := .loop (.ite dhtOuterCond dhtSegBody .brk) .skip

theorem dhtSegLoop_eq : dhtSegLoop = Gen.ni_jpeg_header_dht_loop3 := by
  rfl

theorem dht_gate25_skip_exs (s : State) (p sdl : Nat)
    (hl3 : s.locals 3 = some (.int dhtU64 sdl))
    (hl4 : s.locals 4 = some (.int dhtU64 p))
    (hpbound : p + 17 < 18446744073709551616) (hnot : ¬ p + 17 > sdl) : ExS Gen.prog s dhtGate25 .normal s := by
  have h17 : EvE Gen.prog s (.cast dhtU64 (.const (.int dhtU32 17))) (.int dhtU64 17) :=
    EvE.cast (EvE.const _) (u32_u64_cast 17 (by omega))
  have hadd : EvE Gen.prog s
      (.bin .add (some dhtU64) (.var 4) (.cast dhtU64 (.const (.int dhtU32 17))))
      (.int dhtU64 (p + 17)) :=
    EvE.bin (EvE.var hl4) h17 (by rw [bin_u64_add]; omega)
  have hc : EvE Gen.prog s dhtCond25 (boolVal false) :=
    EvE.bin hadd (EvE.var hl3) (by rw [bin_u64_gt]; simp [hnot])
  dsimp [dhtGate25]
  exact ExS.ite hc (truthy_boolVal false) ExS.skip

theorem dht_gate26_skip_exs (s : State) (cls id : Nat)
    (hl6 : s.locals 6 = some (.int dhtU8 cls))
    (hl7 : s.locals 7 = some (.int dhtU8 id))
    (hcls : cls < 256) (hid : id < 256) (hnot : ¬ (id > 3 ∨ cls > 1)) :
    ExS Gen.prog s dhtGate26 .normal s := by
  have hclsE : EvE Gen.prog s (.cast dhtU32 (.var 6)) (.int dhtU32 cls) :=
    EvE.cast (EvE.var hl6) (dht_seg_cast_u8_u32 hcls)
  have hidE : EvE Gen.prog s (.cast dhtU32 (.var 7)) (.int dhtU32 id) :=
    EvE.cast (EvE.var hl7) (dht_seg_cast_u8_u32 hid)
  have h1 : EvE Gen.prog s
      (.bin .gt (some dhtU32) (.cast dhtU32 (.var 7)) (.const (.int dhtU32 3)))
      (boolVal (decide (id > 3))) :=
    EvE.bin hidE (EvE.const _) (by rw [bin_u32_gt])
  have h2 : EvE Gen.prog s
      (.bin .gt (some dhtU32) (.cast dhtU32 (.var 6)) (.const (.int dhtU32 1)))
      (boolVal (decide (cls > 1))) :=
    EvE.bin hclsE (EvE.const _) (by rw [bin_u32_gt])
  have hc : EvE Gen.prog s dhtCond26 (boolVal false) :=
    EvE.lor_false h1 (dht_truthy_false (by omega)) h2 (dht_truthy_false (by omega))
  dsimp [dhtGate26]
  exact ExS.ite hc (truthy_boolVal false) ExS.skip

theorem dht_gate27_skip_exs (s : State) (count : Nat)
    (hl8 : s.locals 8 = some (.int dhtU32 count))
    (hnot : ¬ (count = 0 ∨ count > 256)) :
    ExS Gen.prog s dhtGate27 .normal s := by
  have h1 : EvE Gen.prog s
      (.bin .eq (some dhtU32) (.var 8) (.const (.int dhtU32 0)))
      (boolVal (decide (count = 0))) :=
    EvE.bin (EvE.var hl8) (EvE.const _) (by rw [bin_u32_eq])
  have h2 : EvE Gen.prog s
      (.bin .gt (some dhtU32) (.var 8) (.const (.int dhtU32 256)))
      (boolVal (decide (count > 256))) :=
    EvE.bin (EvE.var hl8) (EvE.const _) (by rw [bin_u32_gt])
  have hc : EvE Gen.prog s dhtCond27 (boolVal false) :=
    EvE.lor_false h1 (dht_truthy_false (by omega)) h2 (dht_truthy_false (by omega))
  dsimp [dhtGate27]
  exact ExS.ite hc (truthy_boolVal false) ExS.skip

theorem dht_gate28_skip_exs (s : State) (p sdl count : Nat)
    (hl3 : s.locals 3 = some (.int dhtU64 sdl))
    (hl4 : s.locals 4 = some (.int dhtU64 p))
    (hl8 : s.locals 8 = some (.int dhtU32 count))
    (hcount32 : count < 4294967296)
    (hpbound : p + count < 18446744073709551616)
    (hnot : ¬ p + count > sdl) : ExS Gen.prog s dhtGate28 .normal s := by
  have hc8 : EvE Gen.prog s (.cast dhtU64 (.var 8)) (.int dhtU64 count) :=
    EvE.cast (EvE.var hl8) (u32_u64_cast count hcount32)
  have hadd : EvE Gen.prog s
      (.bin .add (some dhtU64) (.var 4) (.cast dhtU64 (.var 8))) (.int dhtU64 (p + count)) :=
    EvE.bin (EvE.var hl4) hc8 (by rw [bin_u64_add]; omega)
  have hc : EvE Gen.prog s dhtCond28 (boolVal false) :=
    EvE.bin hadd (EvE.var hl3) (by rw [bin_u64_gt]; simp [hnot])
  dsimp [dhtGate28]
  exact ExS.ite hc (truthy_boolVal false) ExS.skip


/-- The outer loop's break case: with `sdl ≤ p`, no memory is touched and the
    loop terminates normally. -/
theorem dht_outer_break_exs (s : State) (p sdl : Nat)
    (hl3 : s.locals 3 = some (.int dhtU64 sdl))
    (hl4 : s.locals 4 = some (.int dhtU64 p)) (hge : ¬ p < sdl) :
    ExS Gen.prog s dhtSegLoop .normal s := by
  have hc : EvE Gen.prog s dhtOuterCond (boolVal (decide (p < sdl))) :=
    EvE.bin (EvE.var hl4) (EvE.var hl3) (by rw [bin_u64_lt])
  have hbody : ExS Gen.prog s (.ite dhtOuterCond dhtSegBody .brk) .brk s :=
    ExS.ite hc (dht_truthy_false hge) ExS.brk
  rw [dhtSegLoop_eq]
  exact ExS.loop_brk hbody

end NANO.C.Proofs
