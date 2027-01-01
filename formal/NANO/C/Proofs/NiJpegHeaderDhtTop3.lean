/-
  Top-level refinement of the generated DHT segment helper
  `ni_jpeg_header_dht` (fid 51).

  Additive proof: the gate lemmas, stage loops, final stores and the abstract
  spec-block model are imported from the existing DHT proof modules.  The
  generated segment body is split into named suffix aliases (each equal to its
  part of `dhtSegBody` by `rfl`), and `ExS` is assembled one statement at a
  time with `ExS.seq`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiPngUnfilter
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegPure
import NANO.C.Proofs.NiJpegHeaderDht
import NANO.C.Proofs.NiJpegHeaderDhtLoop
import NANO.C.Proofs.NiJpegHeaderDhtValues
import NANO.C.Proofs.NiJpegHeaderDhtMinMax
import NANO.C.Proofs.NiJpegHeaderDhtFull
import NANO.C.Proofs.NiJpegHeaderDhtSegment
import NANO.C.Proofs.NiJpegHeaderDhtTop
import NANO.C.Mono

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Small evaluation helpers -/

private theorem t2_cast_u64_self {n : Nat} (hn : n < 18446744073709551616) :
    evalCast dhtU64 (.int dhtU64 n) = .ok (.int dhtU64 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hn]

private theorem t2_cast_u8_u32 {n : Nat} (hn : n < 256) :
    evalCast dhtU32 (.int dhtU8 n) = .ok (.int dhtU32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

private theorem t2_cast_u8_i32 {n : Nat} (hn : n < 256) :
    evalCast dhtI32 (.int dhtU8 n) = .ok (.int dhtI32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296),
    wrap_i32_ofNat (by omega : n < 2147483648)]

private theorem t2_cast_u32_u8 {n : Nat} (hn : n < 256) :
    evalCast dhtU8 (.int dhtU32 n) = .ok (.int dhtU8 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296),
    Nat.mod_eq_of_lt hn]

private theorem t2_cast_i32_u8 {n : Nat} (hn : n < 256) :
    evalCast dhtU8 (.int dhtI32 n) = .ok (.int dhtU8 n) := by
  simp [evalCast, IntTy.modulus, toInt_i32_small (by omega : n < 2147483648),
    Nat.mod_eq_of_lt hn]

private theorem t2_and15 (x : Nat) : x &&& 15 = x % 16 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 4
  simpa using this

private theorem t2_bin_u32_mul (a b : Nat) (h : a * b < 4294967296) :
    evalBin .mul (some dhtU32) (.int dhtU32 a) (.int dhtU32 b) = .ok (.int dhtU32 (a * b)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, h]

private theorem t2_bin_u64_add (a b : Nat) (h : a + b < 18446744073709551616) :
    evalBin .add (some dhtU64) (.int dhtU64 a) (.int dhtU64 b) = .ok (.int dhtU64 (a + b)) :=
  bin_u64_add a b h

private theorem t2_bin_shr_i32_u32 (x : Nat) (hx : x < 2147483648) :
    evalBin .shr (some dhtI32) (.int dhtI32 x) (.int dhtU32 4) =
      .ok (.int dhtI32 (x / 16)) := by
  have h := bin_shr_i32 (x := x) (k := 4) hx (by omega)
  simpa [evalBin, evalBinInt, binInt, isPtr, dhtI32, dhtU32, IntTy.toInt] using h

private theorem t2_mem_other (m : Mem) (s : State) (ip j : Nat) (hj : j ≠ ip)
    (h : ∀ k, k ≠ ip → s.mem k = m k) : s.mem j = m j := h j hj

/-! ### Segment descriptors and validity -/

def dhtSegDummy (p : Nat) : DhtSegInfo := ⟨p, 0, 0, []⟩

structure DhtSegOk (d : List UInt8) (off sdl : Nat) (seg : DhtSegInfo) : Prop where
  hlen_d : d.length < 18446744073709551616
  hsdl : sdl < 18446744073709551616
  hinst : off + sdl ≤ d.length
  hoffsdl : off + sdl < 18446744073709551616
  hp : seg.p < sdl
  hgate25 : ¬ seg.p + 17 > sdl
  hgate26 : ¬ (byteAt d (off + seg.p) % 16 > 3 ∨ byteAt d (off + seg.p) / 16 > 1)
  hidxEq : seg.idx = byteAt d (off + seg.p) / 16 * 4 + byteAt d (off + seg.p) % 16
  hcnt : seg.count = dhtCount (d.drop off) (seg.p + 1) 16
  hcnt_ne0 : seg.count ≠ 0
  hcnt256 : seg.count ≤ 256
  hgate28 : ¬ (seg.p + 17 + seg.count > sdl)
  hbitsEq : seg.bits = dhtSegBits (d.drop off) 0 seg.p
  hbuild : dhtBuildValid seg.bits 16 1 0 0

def dhtSegsGood (d : List UInt8) (off sdl : Nat) (p : Nat) : List DhtSegInfo → Prop
  | [] => p = sdl
  | seg :: segs => seg.p = p ∧ DhtSegOk d off sdl seg ∧
      dhtSegsGood d off sdl (seg.p + 17 + seg.count) segs

def dhtSegsEnd (p : Nat) : List DhtSegInfo → Nat
  | [] => p
  | seg :: segs => dhtSegsEnd (seg.p + 17 + seg.count) segs

theorem dhtSegsGood_end {d off sdl p segs} (h : dhtSegsGood d off sdl p segs) :
    dhtSegsEnd p segs = sdl := by
  induction segs generalizing p with
  | nil => exact h
  | cons seg segs ih =>
      rcases h with ⟨hp, hok, hrest⟩
      simpa [dhtSegsEnd] using ih hrest

/-! ### Byte and spec-block bridges -/

private theorem t2_byteAt_drop (d : List UInt8) (off j : Nat) :
    byteAt (d.drop off) j = byteAt d (off + j) := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_drop]

private theorem t2_count_drop (d : List UInt8) (off base : Nat) (n : Nat) :
    dhtCount (d.drop off) base n = dhtCount d (off + base) n := by
  induction n with
  | zero => simp [dhtCount]
  | succ n ih =>
      rw [dhtCount_succ, dhtCount_succ, ih]
      rw [t2_byteAt_drop]
      congr 2
      omega

private theorem t2_dhtSegBits_get (d : List UInt8) (off p j : Nat) (hj : j < 16) :
    (dhtSegBits d off p).getD j 0 = byteAt d (off + p + 1 + j) := by
  unfold dhtSegBits
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_map]
  have hget : (List.range 16)[j]? = some j := by
    rw [List.getElem?_eq_getElem (by simp [hj])]
    simp
  rw [hget]
  simp only [Option.map_some, Option.getD_some]

private theorem t2_bitsWrite_drop (blk : List UInt8) (d : List UInt8) (idx base off : Nat) :
    dhtBitsWrite blk d idx (off + base) = dhtBitsWrite blk (d.drop off) idx base := by
  unfold dhtBitsWrite
  congr 1
  funext j
  rw [t2_byteAt_drop]
  rw [show off + (base + (j - dhtBitsAddr idx 0)) = off + base + (j - dhtBitsAddr idx 0) by omega]

private theorem t2_valsWrite_drop (blk : List UInt8) (d : List UInt8) (idx base count off : Nat) :
    dhtValsWrite blk d idx (off + base) count = dhtValsWrite blk (d.drop off) idx base count := by
  unfold dhtValsWrite
  congr 1
  funext j
  rw [t2_byteAt_drop]
  rw [show off + (base + (j - dhtValsAddr idx 0)) = off + base + (j - dhtValsAddr idx 0) by omega]

private theorem t2_bitsWrite_length (blk : List UInt8) (d : List UInt8) (idx base : Nat) :
    (dhtBitsWrite blk d idx base).length = 3328 := by
  simp [dhtBitsWrite]

private theorem t2_valsWrite_length (blk : List UInt8) (d : List UInt8) (idx base count : Nat) :
    (dhtValsWrite blk d idx base count).length = 3328 := by
  simp [dhtValsWrite]

private theorem t2_writeRow_length (blk : List UInt8) (a b c mn mx pt : Nat) :
    (dhtWriteRow blk a b c mn mx pt).length = blk.length := by
  simp [dhtWriteRow]

private theorem t2_writeRows_length (blk : List UInt8) (idx n : Nat)
    (mn mx ptr : List Nat) : (dhtWriteRows blk idx n mn mx ptr).length = blk.length := by
  induction n with
  | zero => simp [dhtWriteRows]
  | succ n ih =>
      rw [show dhtWriteRows blk idx (n + 1) mn mx ptr =
        dhtWriteRow (dhtWriteRows blk idx n mn mx ptr)
          (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
          (mn.getD (n + 1) 0) (mx.getD (n + 1) 0) (ptr.getD (n + 1) 0) by
        simp [dhtWriteRows, List.range_succ]]
      simp [t2_writeRow_length, ih]

private theorem t2_minWrite_length (blk : List UInt8) (idx : Nat) (bits : List Nat) :
    (dhtMinWrite blk idx bits).length = blk.length := by
  simp [dhtMinWrite, t2_writeRows_length]

private theorem t2_finalBlock_length (blk : List UInt8) (idx : Nat) :
    (dhtFinalBlock blk idx).length = blk.length := by
  simp [dhtFinalBlock]

private theorem t2_specSeg_length (blk : List UInt8) (d : List UInt8) (seg : DhtSegInfo) :
    (dhtSpecSeg blk d seg).length = 3328 := by
  simp [dhtSpecSeg, t2_finalBlock_length, t2_minWrite_length,
    t2_valsWrite_length, t2_bitsWrite_length]

private theorem t2_specApply_length (blk : List UInt8) (d : List UInt8)
    (infos : List DhtSegInfo) (hlen : blk.length = 3328) :
    (dhtSpecApply blk d infos).length = 3328 := by
  induction infos with
  | nil => simpa [dhtSpecApply] using hlen
  | cons seg infos ih => simp [dhtSpecApply, t2_specSeg_length, ih]

private theorem t2_valsWrite_byteAt (blk : List UInt8) (d : List UInt8)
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

private theorem t2_valsWrite_bits_preserve (blk d : List UInt8) (idx base count j : Nat)
    (hlen : blk.length = 3328) (hidx : idx < 8) (hcnt : count ≤ 256) (hj : j < 16)
    (v : Nat) (h : byteAt blk (dhtBitsAddr idx j) = v) :
    byteAt (dhtValsWrite blk d idx base count) (dhtBitsAddr idx j) = v := by
  have hj3328 : dhtBitsAddr idx j < 3328 := by simp [dhtBitsAddr]; omega
  rw [t2_valsWrite_byteAt blk d idx base count (dhtBitsAddr idx j) hj3328 hlen]
  have hcond : ¬ (dhtValsAddr idx 0 ≤ dhtBitsAddr idx j ∧
      dhtBitsAddr idx j < dhtValsAddr idx count) := by
    simp [dhtBitsAddr, dhtValsAddr]
    omega
  rw [if_neg hcond]
  exact h

/-! ### Equality of row arrays built with 16 and 17 steps -/

private theorem t2_writeRows_eq_prefix (blk : List UInt8) (idx n : Nat)
    (mn mx ptr mn' mx' ptr' : List Nat)
    (h : ∀ j, j ≤ n → mn.getD j 0 = mn'.getD j 0 ∧ mx.getD j 0 = mx'.getD j 0 ∧
      ptr.getD j 0 = ptr'.getD j 0) :
    dhtWriteRows blk idx n mn mx ptr = dhtWriteRows blk idx n mn' mx' ptr' := by
  induction n with
  | zero => simp [dhtWriteRows]
  | succ n ih =>
      rw [show dhtWriteRows blk idx (n + 1) mn mx ptr =
        dhtWriteRow (dhtWriteRows blk idx n mn mx ptr)
          (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
          (mn.getD (n + 1) 0) (mx.getD (n + 1) 0) (ptr.getD (n + 1) 0) by
        simp [dhtWriteRows, List.range_succ]]
      rw [show dhtWriteRows blk idx (n + 1) mn' mx' ptr' =
        dhtWriteRow (dhtWriteRows blk idx n mn' mx' ptr')
          (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
          (mn'.getD (n + 1) 0) (mx'.getD (n + 1) 0) (ptr'.getD (n + 1) 0) by
        simp [dhtWriteRows, List.range_succ]]
      rw [ih (fun j hj => h j (by omega))]
      have hv := h (n + 1) (by omega)
      rw [hv.1, hv.2.1, hv.2.2]

private theorem t2_step_prefix (bb code k i : Nat) (mn mx ptr : List Nat)
    (hmn : mn.length = 17) (hmx : mx.length = 17) (hpt : ptr.length = 17)
    (j : Nat) (hj : j < i) :
    (dhtStepArrays bb code k mn mx ptr i).2.2.1.getD j 0 = mn.getD j 0 ∧
    (dhtStepArrays bb code k mn mx ptr i).2.2.2.1.getD j 0 = mx.getD j 0 ∧
    (dhtStepArrays bb code k mn mx ptr i).2.2.2.2.getD j 0 = ptr.getD j 0 := by
  have hji : j ≠ i := by omega
  have hij : i ≠ j := by omega
  by_cases hbb : bb = 0
  · simp [dhtStepArrays, hbb, List.getD_eq_getElem?_getD, List.getElem?_set, hji, hij]
  · simp [dhtStepArrays, hbb, List.getD_eq_getElem?_getD, List.getElem?_set, hji, hij]

private theorem t2_build_succ_prefix (bits : List Nat) :
    ∀ (n i code k : Nat) (mn mx ptr : List Nat),
      mn.length = 17 → mx.length = 17 → ptr.length = 17 → i + n ≤ 17 →
      ∀ j, j < i + n →
        (dhtBuildNat bits n i code k mn mx ptr).1.getD j 0 =
          (dhtBuildNat bits (n + 1) i code k mn mx ptr).1.getD j 0 ∧
        (dhtBuildNat bits n i code k mn mx ptr).2.1.getD j 0 =
          (dhtBuildNat bits (n + 1) i code k mn mx ptr).2.1.getD j 0 ∧
        (dhtBuildNat bits n i code k mn mx ptr).2.2.getD j 0 =
          (dhtBuildNat bits (n + 1) i code k mn mx ptr).2.2.getD j 0 := by
  intro n
  induction n with
  | zero =>
      intro i code k mn mx ptr hmn hmx hpt hib j hj
      let bb := bits.getD (i - 1) 0
      let r := dhtStepArrays bb code k mn mx ptr i
      have hp := t2_step_prefix bb code k i mn mx ptr hmn hmx hpt j (by simpa using hj)
      simpa [dhtBuildNat, bb, r] using ⟨hp.1.symm, hp.2.1.symm, hp.2.2.symm⟩
  | succ n ih =>
      intro i code k mn mx ptr hmn hmx hpt hib j hj
      let bb := bits.getD (i - 1) 0
      let r := dhtStepArrays bb code k mn mx ptr i
      have hih := ih (i + 1) r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
        (by by_cases hbb : bb = 0 <;> simp [r, dhtStepArrays, hbb, hmn])
        (by by_cases hbb : bb = 0 <;> simp [r, dhtStepArrays, hbb, hmx])
        (by by_cases hbb : bb = 0 <;> simp [r, dhtStepArrays, hbb, hpt])
        (by omega) j (by omega)
      simpa [dhtBuildNat, bb, r, Nat.add_assoc] using hih

private theorem t2_writeRows_minWrite (blk : List UInt8) (idx : Nat) (bits : List Nat)
    (mnF mxF ptrF : List Nat)
    (hbuild : dhtBuildNat bits 16 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0) = (mnF, mxF, ptrF)) :
    dhtWriteRows blk idx 16 mnF mxF ptrF = dhtMinWrite blk idx bits := by
  let r17 := dhtBuildNat bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
    (List.replicate 17 0)
  have hpref := t2_build_succ_prefix bits 16 1 0 0
    (List.replicate 17 0) (List.replicate 17 0) (List.replicate 17 0)
    rfl rfl rfl (by omega)
  have hprefR : ∀ j, j ≤ 16 → mnF.getD j 0 = r17.1.getD j 0 ∧
      mxF.getD j 0 = r17.2.1.getD j 0 ∧ ptrF.getD j 0 = r17.2.2.getD j 0 := by
    intro j hj
    have hp := hpref j (by omega : j < 1 + 16)
    rw [hbuild] at hp
    simpa [r17, List.replicate] using hp
  rw [show dhtMinWrite blk idx bits = dhtWriteRows blk idx 16 r17.1 r17.2.1 r17.2.2 by
    simp [dhtMinWrite, r17]]
  exact t2_writeRows_eq_prefix blk idx 16 mnF mxF ptrF r17.1 r17.2.1 r17.2.2 hprefR

/-! ### Statement aliases for the generated segment body -/

def dhtCountStage : Stmt := .seq dhtSet9Zero Gen.ni_jpeg_header_dht_loop0
def dhtValStage : Stmt := .seq dhtSet9Zero Gen.ni_jpeg_header_dht_loop1
def dhtMinStage : Stmt := .seq dhtSet9One Gen.ni_jpeg_header_dht_loop2

def dhtS16 : Stmt := .seq dhtMinStage dhtFinalStores
def dhtS15 : Stmt := .seq dhtSet4AddCount dhtS16
def dhtS14 : Stmt := .seq dhtValStage dhtS15
def dhtS13 : Stmt := .seq dhtGate28 dhtS14
def dhtS12 : Stmt := .seq dhtGate27 dhtS13
def dhtS11 : Stmt := .seq dhtSet4Add16 dhtS12
def dhtS10 : Stmt := .seq dhtCountStage dhtS11
def dhtS9 : Stmt := .seq dhtSet10Idx dhtS10
def dhtS8 : Stmt := .seq dhtGate26 dhtS9
def dhtS7 : Stmt := .seq dhtSet7Id dhtS8
def dhtS6 : Stmt := .seq dhtSet6Cls dhtS7
def dhtS5 : Stmt := .seq dhtSet4Inc1 dhtS6
def dhtS4 : Stmt := .seq dhtSet5Load dhtS5
def dhtS3 : Stmt := .seq dhtGate25 dhtS4
def dhtS2 : Stmt := .seq dhtSet12Zero dhtS3
def dhtS1 : Stmt := .seq dhtSet11Zero dhtS2

example : dhtSegBody = .seq dhtSet8Zero dhtS1 := rfl
example : dhtS1 = .seq dhtSet11Zero dhtS2 := rfl
example : dhtS2 = .seq dhtSet12Zero dhtS3 := rfl
example : dhtS3 = .seq dhtGate25 dhtS4 := rfl
example : dhtS4 = .seq dhtSet5Load dhtS5 := rfl
example : dhtS5 = .seq dhtSet4Inc1 dhtS6 := rfl
example : dhtS6 = .seq dhtSet6Cls dhtS7 := rfl
example : dhtS7 = .seq dhtSet7Id dhtS8 := rfl
example : dhtS8 = .seq dhtGate26 dhtS9 := rfl
example : dhtS9 = .seq dhtSet10Idx dhtS10 := rfl
example : dhtS10 = .seq dhtCountStage dhtS11 := rfl
example : dhtS11 = .seq dhtSet4Add16 dhtS12 := rfl
example : dhtS12 = .seq dhtGate27 dhtS13 := rfl
example : dhtS13 = .seq dhtGate28 dhtS14 := rfl
example : dhtS14 = .seq dhtValStage dhtS15 := rfl
example : dhtS15 = .seq dhtSet4AddCount dhtS16 := rfl
example : dhtS16 = .seq dhtMinStage dhtFinalStores := rfl



/-! ### Caller locals frame property -/

def stmtNoSet (k : Nat) : Stmt → Prop
  | .skip => True
  | .set i _ => i ≠ k
  | .store _ _ _ => True
  | .eval _ => True
  | .call _ _ _ => False
  | .seq a b => stmtNoSet k a ∧ stmtNoSet k b
  | .ite _ a b => stmtNoSet k a ∧ stmtNoSet k b
  | .loop a b => stmtNoSet k a ∧ stmtNoSet k b
  | .brk => True
  | .cont => True
  | .ret _ => True

private theorem stmtNoSet_loop0 (k : Nat) (h8 : k ≠ 8) (h9 : k ≠ 9) :
    stmtNoSet k Gen.ni_jpeg_header_dht_loop0 := by
  rw [← dhtLoop_eq]
  simp [stmtNoSet, dhtLoop, dhtBody, dhtThen, dhtStore, dhtSetCount, dhtStep]
  omega

private theorem stmtNoSet_loop1 (k : Nat) (h9 : k ≠ 9) :
    stmtNoSet k Gen.ni_jpeg_header_dht_loop1 := by
  rw [← dhtValLoop_eq]
  simp [stmtNoSet, dhtValLoop, dhtValBody, dhtValStore, dhtStep]
  omega

private theorem stmtNoSet_loop2 (k : Nat) (h9 : k ≠ 9) (h11 : k ≠ 11) (h12 : k ≠ 12) :
    stmtNoSet k Gen.ni_jpeg_header_dht_loop2 := by
  rw [← dhtMinLoop_eq]
  simp [stmtNoSet, dhtMinLoop, dhtMinBody, dhtMinInner, dhtMinThenZero,
    dhtMinThenNonzero, dhtStoreMinZero, dhtStoreMaxZero, dhtStorePtrZero,
    dhtStorePtrNz, dhtStoreMinNz, dhtSetCodeAdd1, dhtStoreMaxNz, dhtSetCodeInc,
    dhtSetKAdd, dhtShlCode, dhtStep]
  omega

private theorem res_bind_ok {α β : Type} (x : Res α) (f : α → Res β) {r : β}
    (h : x.bind f = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x <;> simp_all

private theorem execStmt_locals_preserve (p : Prog) (k : Nat) :
    ∀ n (s : State) (st : Stmt), stmtNoSet k st →
    ∀ o s', execStmt p n s st = .ok (o, s') → s'.locals k = s.locals k := by
  intro n
  induction n with
  | zero =>
      intro s st h o s' hres
      simp [execStmt] at hres
  | succ n ih =>
      intro s st h o s' hres
      cases st with
      | skip =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | set i e =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o
          subst s'
          have hki : k ≠ i := by intro hk; exact h hk.symm
          simp [Locals.upd, h, hki]
      | store ty a e =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨pa, hpa, hres1⟩
          rcases res_bind_ok _ _ hres1 with ⟨v, hv, hres2⟩
          rcases res_bind_ok _ _ hres2 with ⟨u, hu, hres3⟩
          rcases res_bind_ok _ _ hres3 with ⟨m, hm, hres4⟩
          simp at hres4
          rcases hres4 with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | eval e =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | call d f args =>
          exact False.elim h
      | seq a b =>
          have ha : stmtNoSet k a := h.1
          have hb : stmtNoSet k b := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨r1, h1, hres1⟩
          rcases r1 with ⟨o1, s1⟩
          have hp1 := ih s a ha o1 s1 h1
          cases o1 with
          | normal =>
              have hp2 := ih s1 b hb o s' hres1
              rw [hp2, hp1]
          | brk =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | cont =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | ret v =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
      | ite c a b =>
          have ha : stmtNoSet k a := h.1
          have hb : stmtNoSet k b := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨vc, hvc, hres1⟩
          rcases res_bind_ok _ _ hres1 with ⟨bc, hbc, hres2⟩
          cases bc
          · simp at hres2
            exact ih s b hb o s' hres2
          · simp at hres2
            exact ih s a ha o s' hres2
      | loop body step =>
          have hbody : stmtNoSet k body := h.1
          have hstep : stmtNoSet k step := h.2
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨r1, h1, hres1⟩
          rcases r1 with ⟨o1, s1⟩
          have hp1 := ih s body hbody o1 s1 h1
          cases o1 with
          | brk =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | ret v =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | normal =>
              rcases res_bind_ok _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hp2 := ih s1 step hstep o2 s2 h2
              cases o2 with
              | normal =>
                  have hp3 := ih s2 (.loop body step) h o s' hres2
                  rw [hp3, hp2, hp1]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
          | cont =>
              rcases res_bind_ok _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hp2 := ih s1 step hstep o2 s2 h2
              cases o2 with
              | normal =>
                  have hp3 := ih s2 (.loop body step) h o s' hres2
                  rw [hp3, hp2, hp1]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
      | brk =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | cont =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | ret e =>
          cases e with
          | none =>
              simp [execStmt] at hres
              rcases hres with ⟨ho, hs⟩
              subst o
              subst s'
              rfl
          | some e =>
              change ((evalExpr p n s e).bind fun v => .ok (Outcome.ret (some v), s)) = .ok (o, s') at hres
              rcases res_bind_ok _ _ hres with ⟨v, hv, hres'⟩
              simp at hres'
              rcases hres' with ⟨ho, hs⟩
              subst o
              subst s'
              rfl

private theorem ExS.locals_preserve {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State}
    (h : ExS p s st o s') (k : Nat) (hno : stmtNoSet k st) :
    s'.locals k = s.locals k := by
  rcases h with ⟨K, hK⟩
  exact execStmt_locals_preserve p k (K + 10) s st hno o s' (hK (K + 10) (by omega))


def stmtNoCall : Stmt → Prop
  | .call _ _ _ => False
  | .seq a b => stmtNoCall a ∧ stmtNoCall b
  | .ite _ a b => stmtNoCall a ∧ stmtNoCall b
  | .loop a b => stmtNoCall a ∧ stmtNoCall b
  | _ => True

private theorem execStmt_ro_preserve (p : Prog) :
    ∀ n (s : State) (st : Stmt), stmtNoCall st → ∀ o s',
      execStmt p n s st = .ok (o, s') → s'.ro = s.ro := by
  intro n
  induction n with
  | zero =>
      intro s st hnc o s' hres
      simp [execStmt] at hres
  | succ n ih =>
      intro s st hnc o s' hres
      cases st with
      | skip =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | set i e =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | store ty a e =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨pa, hpa, hres1⟩
          rcases res_bind_ok _ _ hres1 with ⟨v, hv, hres2⟩
          rcases res_bind_ok _ _ hres2 with ⟨u, hu, hres3⟩
          rcases res_bind_ok _ _ hres3 with ⟨m, hm, hres4⟩
          simp at hres4
          rcases hres4 with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | eval e =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨v, hv, hres'⟩
          simp at hres'
          rcases hres' with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | call d f args =>
          exact False.elim hnc
      | seq a b =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨r1, h1, hres1⟩
          rcases r1 with ⟨o1, s1⟩
          have h1a : stmtNoCall a := hnc.1
          have hp1 := ih s a h1a o1 s1 h1
          cases o1 with
          | normal =>
              have hp2 := ih s1 b hnc.2 o s' hres1
              rw [hp2, hp1]
          | brk =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | cont =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | ret v =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
      | ite c a b =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨vc, hvc, hres1⟩
          rcases res_bind_ok _ _ hres1 with ⟨bc, hbc, hres2⟩
          cases bc
          · simp at hres2
            exact ih s b hnc.2 o s' hres2
          · simp at hres2
            exact ih s a hnc.1 o s' hres2
      | loop body step =>
          simp only [execStmt] at hres
          rcases res_bind_ok _ _ hres with ⟨r1, h1, hres1⟩
          rcases r1 with ⟨o1, s1⟩
          have hp1 := ih s body hnc.1 o1 s1 h1
          cases o1 with
          | brk =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | ret v =>
              simp at hres1
              rcases hres1 with ⟨ho, hs⟩
              subst o
              subst s'
              exact hp1
          | normal =>
              rcases res_bind_ok _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hp2 := ih s1 step hnc.2 o2 s2 h2
              cases o2 with
              | normal =>
                  have hp3 := ih s2 (.loop body step) hnc o s' hres2
                  rw [hp3, hp2, hp1]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
          | cont =>
              rcases res_bind_ok _ _ hres1 with ⟨r2, h2, hres2⟩
              rcases r2 with ⟨o2, s2⟩
              have hp2 := ih s1 step hnc.2 o2 s2 h2
              cases o2 with
              | normal =>
                  have hp3 := ih s2 (.loop body step) hnc o s' hres2
                  rw [hp3, hp2, hp1]
              | brk => cases hres2
              | cont => cases hres2
              | ret v => cases hres2
      | brk =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | cont =>
          simp [execStmt] at hres
          rcases hres with ⟨ho, hs⟩
          subst o
          subst s'
          rfl
      | ret e =>
          cases e with
          | none =>
              simp [execStmt] at hres
              rcases hres with ⟨ho, hs⟩
              subst o
              subst s'
              rfl
          | some e =>
              simp only [execStmt] at hres
              rcases res_bind_ok _ _ hres with ⟨v, hv, hres'⟩
              simp at hres'
              rcases hres' with ⟨ho, hs⟩
              subst o
              subst s'
              rfl


private theorem stmtNoCall_loop0 : stmtNoCall Gen.ni_jpeg_header_dht_loop0 := by
  rw [← dhtLoop_eq]
  simp [stmtNoCall, dhtLoop, dhtBody, dhtThen, dhtStore, dhtSetCount, dhtStep]

private theorem stmtNoCall_loop1 : stmtNoCall Gen.ni_jpeg_header_dht_loop1 := by
  rw [← dhtValLoop_eq]
  simp [stmtNoCall, dhtValLoop, dhtValBody, dhtValStore, dhtStep]

private theorem stmtNoCall_loop2 : stmtNoCall Gen.ni_jpeg_header_dht_loop2 := by
  rw [← dhtMinLoop_eq]
  simp [stmtNoCall, dhtMinLoop, dhtMinBody, dhtMinInner, dhtMinThenZero,
    dhtMinThenNonzero, dhtStoreMinZero, dhtStoreMaxZero, dhtStorePtrZero,
    dhtStorePtrNz, dhtStoreMinNz, dhtSetCodeAdd1, dhtStoreMaxNz, dhtSetCodeInc,
    dhtSetKAdd, dhtShlCode, dhtStep]

private theorem ExS.ro_preserve {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State}
    (h : ExS p s st o s') (hnc : stmtNoCall st) : s'.ro = s.ro := by
  rcases h with ⟨K, hK⟩
  exact execStmt_ro_preserve p (K + 10) s st hnc o s' (hK (K + 10) (by omega))

/-! ### One complete DHT segment -/

theorem dht_segment_body_exs (m : Mem) (bd ip off sdl : Nat) (d blk0 : List UInt8)
    (hmd : m bd = some d) (hlenBlk : blk0.length = 3328) (hbdne : bd ≠ ip)
    (s0 : State) (hs0mem : s0.mem = m)
    (infos : List DhtSegInfo) (seg : DhtSegInfo) (hok : DhtSegOk d off sdl seg)
    (s : State) (hpost : DhtPost s0 s (d.drop off) blk0 bd ip off sdl infos seg 0) :
    ∃ sF, ExS Gen.prog s dhtSegBody .normal sF ∧
      DhtPost s0 sF (d.drop off) blk0 bd ip off sdl (seg :: infos) (dhtSegDummy (seg.p + 17 + seg.count)) 0 := by
  rcases hok with ⟨hlen_d, hsdl, hinst, hoffsdl, hp_lt, hgate25, hgate26, hidxEq,
    hcntEq, hcnt_ne0, hcnt256, hgate28, hbitsEq, hbuildValid⟩
  dsimp [DhtPost] at hpost
  rcases hpost with ⟨hro, hl0raw, hl1, hl2, hl3, hl4raw, hinfo0, hmemS⟩
  have hl4 : s.locals 4 = some (.int dhtU64 seg.p) := by simpa [dhtPostP] using hl4raw
  have hmemM : ∀ j, j ≠ ip → s.mem j = m j := by
    intro j hj
    rw [hmemS j hj, hs0mem]
  let ds : List UInt8 := d.drop off
  have hlenCur : (dhtSpecApply blk0 ds infos).length = 3328 :=
    t2_specApply_length blk0 ds infos hlenBlk
  have hinfoCur : s.mem ip = some (dhtSpecApply blk0 ds infos) := by
    change s.mem ip = some (dhtSpecApply blk0 (d.drop off) infos) at hinfo0
    simpa [ds] using hinfo0
  have hmemBD : s.mem bd = some d := by
    rw [hmemM bd hbdne]
    exact hmd
  have hseg17 : seg.p + 17 ≤ sdl := by omega
  have hseg17lt : seg.p + 17 < 18446744073709551616 := by omega
  have hsegEnd : seg.p + 17 + seg.count ≤ sdl := by omega
  have hcls_le : byteAt d (off + seg.p) / 16 ≤ 1 := by
    have hn : ¬ byteAt d (off + seg.p) / 16 > 1 := by
      intro h; exact hgate26 (Or.inr h)
    omega
  have hid_le : byteAt d (off + seg.p) % 16 ≤ 3 := by
    have hn : ¬ byteAt d (off + seg.p) % 16 > 3 := by
      intro h; exact hgate26 (Or.inl h)
    omega
  have hidx : seg.idx < 8 := by
    rw [hidxEq]
    have hb := byteAt_lt d (off + seg.p)
    omega
  have hid_lt256 : byteAt d (off + seg.p) % 16 < 256 := by
    have hb := byteAt_lt d (off + seg.p)
    omega
  have hcls_lt256 : byteAt d (off + seg.p) / 16 < 256 := by
    have hb := byteAt_lt d (off + seg.p)
    omega
  have hcnt31 : seg.count < 2147483648 := by omega
  have hcnt32 : seg.count < 4294967296 := by omega
  have hsegEndlt : seg.p + 17 + seg.count < 18446744073709551616 := by omega
  -- zeroing the three locals
  let s1 : State := { s with locals := s.locals.upd 8 (.int dhtU32 0) }
  have hSet8 : ExS Gen.prog s dhtSet8Zero .normal s1 := by
    dsimp [dhtSet8Zero, s1]
    exact ExS.set (EvE.const (.int dhtU32 0))
  let s2 : State := { s1 with locals := s1.locals.upd 11 (.int dhtI32 0) }
  have hSet11 : ExS Gen.prog s1 dhtSet11Zero .normal s2 := by
    dsimp [dhtSet11Zero, s2]
    exact ExS.set (EvE.const (.int dhtI32 0))
  let s3 : State := { s2 with locals := s2.locals.upd 12 (.int dhtU32 0) }
  have hSet12 : ExS Gen.prog s2 dhtSet12Zero .normal s3 := by
    dsimp [dhtSet12Zero, s3]
    exact ExS.set (EvE.const (.int dhtU32 0))
  have hl0_3 : s3.locals 0 = some (.ptr bd 0) := by simpa [s3, s2, s1] using hl0raw
  have hl1_3 : s3.locals 1 = some (.ptr ip 0) := by simpa [s3, s2, s1] using hl1
  have hl2_3 : s3.locals 2 = some (.int dhtU64 off) := by simpa [s3, s2, s1] using hl2
  have hl3_3 : s3.locals 3 = some (.int dhtU64 sdl) := by simpa [s3, s2, s1] using hl3
  have hl4_3 : s3.locals 4 = some (.int dhtU64 seg.p) := by simpa [s3, s2, s1] using hl4
  have hro3 : s3.ro = false := by simpa [s3, s2, s1] using hro
  have hmemS3 : ∀ j, j ≠ ip → s3.mem j = m j := by
    intro j hj
    simpa [s3, s2, s1] using t2_mem_other m s ip j hj hmemM
  have hmemBD3 : s3.mem bd = some d := by
    rw [hmemS3 bd hbdne]
    exact hmd
  have hGate25 : ExS Gen.prog s3 dhtGate25 .normal s3 :=
    dht_gate25_skip_exs s3 seg.p sdl hl3_3 hl4_3 hseg17lt hgate25
  -- load the table-info byte
  let s4 : State := { s3 with locals := s3.locals.upd 5 (.int dhtU8 (byteAt d (off + seg.p))) }
  have hAdd5 : EvE Gen.prog s3 (.bin .add (some dhtU64) (.var 2) (.var 4))
      (.int dhtU64 (off + seg.p)) :=
    EvE.bin (EvE.var hl2_3) (EvE.var hl4_3) (by rw [t2_bin_u64_add]; omega)
  have hPtr5 : EvE Gen.prog s3 (.index (.var 0)
      (.bin .add (some dhtU64) (.var 2) (.var 4)) 1) (.ptr bd (off + seg.p)) := by
    refine EvE.index (EvE.var hl0_3) hAdd5 ?_
    simp [ptrAddN, hmemBD3]
    have htmp : off + seg.p ≤ d.length := by omega
    exact htmp
  have hLoad5 : EvE Gen.prog s3
      (.load (.int dhtU8) (.index (.var 0)
        (.bin .add (some dhtU64) (.var 2) (.var 4)) 1))
      (.int dhtU8 (byteAt d (off + seg.p))) :=
    EvE.load hPtr5 (load_u8_at s3.mem bd (off + seg.p) d hmemBD (by omega))
  have hSet5 : ExS Gen.prog s3 dhtSet5Load .normal s4 := by
    dsimp [dhtSet5Load, s4]
    exact ExS.set hLoad5
  -- p++
  let s5 : State := { s4 with locals := s4.locals.upd 4 (.int dhtU64 (seg.p + 1)) }
  have hCast4 : EvE Gen.prog s4 (.cast dhtU64 (.var 4)) (.int dhtU64 seg.p) :=
    EvE.cast (EvE.var hl4_3) (t2_cast_u64_self (by omega))
  have hAdd4 : EvE Gen.prog s4
      (.bin .add (some dhtU64) (.cast dhtU64 (.var 4)) (.const (.int dhtU64 1)))
      (.int dhtU64 (seg.p + 1)) :=
    EvE.bin hCast4 (EvE.const _) (by rw [t2_bin_u64_add]; omega)
  have hCast4out : EvE Gen.prog s4
      (.cast dhtU64 (.bin .add (some dhtU64) (.cast dhtU64 (.var 4))
        (.const (.int dhtU64 1)))) (.int dhtU64 (seg.p + 1)) :=
    EvE.cast hAdd4 (t2_cast_u64_self (by omega))
  have hSet4Inc : ExS Gen.prog s4 dhtSet4Inc1 .normal s5 := by
    dsimp [dhtSet4Inc1, s5]
    exact ExS.set hCast4out
  have hl4_5 : s5.locals 4 = some (.int dhtU64 (seg.p + 1)) := by simp [s5]
  have hl5_5 : s5.locals 5 = some (.int dhtU8 (byteAt d (off + seg.p))) := by
    simpa [s5, s4] 
  have hclsLt : byteAt d (off + seg.p) < 2147483648 := by
    have hb := byteAt_lt d (off + seg.p); omega
  -- cls
  let s6 : State := { s5 with locals := s5.locals.upd 6 (.int dhtU8 (byteAt d (off + seg.p) / 16)) }
  have hCast5i32 : EvE Gen.prog s5 (.cast dhtI32 (.var 5))
      (.int dhtI32 (byteAt d (off + seg.p))) :=
    EvE.cast (EvE.var hl5_5) (t2_cast_u8_i32 (byteAt_lt d (off + seg.p)))
  have hShr : EvE Gen.prog s5
      (.bin .shr (some dhtI32) (.cast dhtI32 (.var 5)) (.const (.int dhtU32 4)))
      (.int dhtI32 (byteAt d (off + seg.p) / 16)) :=
    EvE.bin hCast5i32 (EvE.const _) (t2_bin_shr_i32_u32 _ hclsLt)
  have hCastCls : EvE Gen.prog s5
      (.cast dhtU8 (.bin .shr (some dhtI32) (.cast dhtI32 (.var 5))
        (.const (.int dhtU32 4))))
      (.int dhtU8 (byteAt d (off + seg.p) / 16)) :=
    EvE.cast hShr (t2_cast_i32_u8 (by omega))
  have hSet6 : ExS Gen.prog s5 dhtSet6Cls .normal s6 := by
    dsimp [dhtSet6Cls, s6]
    exact ExS.set hCastCls
  -- id
  let s7 : State := { s6 with locals := s6.locals.upd 7 (.int dhtU8 (byteAt d (off + seg.p) % 16)) }
  have hl5_6 : s6.locals 5 = some (.int dhtU8 (byteAt d (off + seg.p))) := by
    simpa [s6, s5, s4] 
  have hCast5u32 : EvE Gen.prog s6 (.cast dhtU32 (.var 5))
      (.int dhtU32 (byteAt d (off + seg.p))) :=
    EvE.cast (EvE.var hl5_6) (t2_cast_u8_u32 (byteAt_lt d (off + seg.p)))
  have hBand : EvE Gen.prog s6
      (.bin .band (some dhtU32) (.cast dhtU32 (.var 5)) (.const (.int dhtU32 15)))
      (.int dhtU32 (byteAt d (off + seg.p) &&& 15)) :=
    EvE.bin hCast5u32 (EvE.const _) (bin_u32_band _ _)
  have hBand' : EvE Gen.prog s6
      (.bin .band (some dhtU32) (.cast dhtU32 (.var 5)) (.const (.int dhtU32 15)))
      (.int dhtU32 (byteAt d (off + seg.p) % 16)) := by
    simpa [t2_and15] using hBand
  have hCastId : EvE Gen.prog s6
      (.cast dhtU8 (.bin .band (some dhtU32) (.cast dhtU32 (.var 5))
        (.const (.int dhtU32 15))))
      (.int dhtU8 (byteAt d (off + seg.p) % 16)) :=
    EvE.cast hBand' (t2_cast_u32_u8 hid_lt256)
  have hSet7 : ExS Gen.prog s6 dhtSet7Id .normal s7 := by
    dsimp [dhtSet7Id, s7]
    exact ExS.set hCastId
  have hl6_7 : s7.locals 6 = some (.int dhtU8 (byteAt d (off + seg.p) / 16)) := by
    simpa [s7, s6] 
  have hl7_7 : s7.locals 7 = some (.int dhtU8 (byteAt d (off + seg.p) % 16)) := by
    simp [s7]
  have hGate26 : ExS Gen.prog s7 dhtGate26 .normal s7 :=
    dht_gate26_skip_exs s7 (byteAt d (off + seg.p) / 16) (byteAt d (off + seg.p) % 16)
      hl6_7 hl7_7 hcls_lt256 hid_lt256 hgate26
  -- idx = cls * 4 + id
  let s9 : State := { s7 with locals := s7.locals.upd 10 (.int dhtU8 seg.idx) }
  have hCast6u32 : EvE Gen.prog s7 (.cast dhtU32 (.var 6))
      (.int dhtU32 (byteAt d (off + seg.p) / 16)) :=
    EvE.cast (EvE.var hl6_7) (t2_cast_u8_u32 hcls_lt256)
  have hMul : EvE Gen.prog s7
      (.bin .mul (some dhtU32) (.cast dhtU32 (.var 6)) (.const (.int dhtU32 4)))
      (.int dhtU32 ((byteAt d (off + seg.p) / 16) * 4)) :=
    EvE.bin hCast6u32 (EvE.const _) (t2_bin_u32_mul _ _ (by omega))
  have hCast7u32 : EvE Gen.prog s7 (.cast dhtU32 (.var 7))
      (.int dhtU32 (byteAt d (off + seg.p) % 16)) :=
    EvE.cast (EvE.var hl7_7) (t2_cast_u8_u32 hid_lt256)
  have hAddIdx : EvE Gen.prog s7
      (.bin .add (some dhtU32)
        (.bin .mul (some dhtU32) (.cast dhtU32 (.var 6)) (.const (.int dhtU32 4)))
        (.cast dhtU32 (.var 7)))
      (.int dhtU32 (byteAt d (off + seg.p) / 16 * 4 + byteAt d (off + seg.p) % 16)) :=
    EvE.bin hMul hCast7u32 (by rw [bin_u32_add]; omega)

  have hCastIdx : EvE Gen.prog s7
      (.cast dhtU8 (.bin .add (some dhtU32)
        (.bin .mul (some dhtU32) (.cast dhtU32 (.var 6)) (.const (.int dhtU32 4)))
        (.cast dhtU32 (.var 7))))
      (.int dhtU8 (byteAt d (off + seg.p) / 16 * 4 + byteAt d (off + seg.p) % 16)) :=
    EvE.cast hAddIdx (t2_cast_u32_u8 (by omega))
  have hCastIdx' : EvE Gen.prog s7
      (.cast dhtU8 (.bin .add (some dhtU32)
        (.bin .mul (some dhtU32) (.cast dhtU32 (.var 6)) (.const (.int dhtU32 4)))
        (.cast dhtU32 (.var 7))))
      (.int dhtU8 seg.idx) := by
    simpa [hidxEq] using hCastIdx
  have hSet10 : ExS Gen.prog s7 dhtSet10Idx .normal s9 := by
    dsimp [dhtSet10Idx, s9]
    exact ExS.set hCastIdx' 
  have hl10_9 : s9.locals 10 = some (.int dhtU8 seg.idx) := by simp [s9]
  have hl0_9 : s9.locals 0 = some (.ptr bd 0) := by simpa [s9, s7, s6, s5, s4, s3, s2, s1] using hl0raw
  have hl1_9 : s9.locals 1 = some (.ptr ip 0) := by simpa [s9, s7, s6, s5, s4, s3, s2, s1] using hl1
  have hl2_9 : s9.locals 2 = some (.int dhtU64 off) := by simpa [s9, s7, s6, s5, s4, s3, s2, s1] using hl2
  have hl3_9 : s9.locals 3 = some (.int dhtU64 sdl) := by simpa [s9, s7, s6, s5, s4, s3, s2, s1] using hl3
  have hl4_9 : s9.locals 4 = some (.int dhtU64 (seg.p + 1)) := by simpa [s9, s7, s6, s5, s4, s3, s2, s1] using hl4_5
  have hro9 : s9.ro = false := by simpa [s9, s7, s6, s5, s4, s3, s2, s1] using hro
  have hmemS9 : ∀ j, j ≠ ip → s9.mem j = m j := by
    intro j hj
    simpa [s9, s7, s6, s5, s4, s3, s2, s1] using t2_mem_other m s ip j hj hmemM
  have hinfo9 : s9.mem ip = some (dhtSpecApply blk0 ds infos) := by
    simpa [s9, s7, s6, s5, s4, s3, s2, s1] using hinfoCur
  -- count loop
  have hsrc16 : off + (seg.p + 1) + 16 ≤ d.length := by omega
  have hoffpi16 : off + (seg.p + 1) + 16 < 18446744073709551616 := by omega
  have hcntLoop : dhtCount d (off + (seg.p + 1)) 16 = seg.count := by
    rw [← t2_count_drop d off (seg.p + 1) 16, hcntEq]
  have hsum : dhtCount d (off + (seg.p + 1)) 16 < 4294967296 := by
    rw [hcntLoop]
    omega
  let s10 : State := { s9 with locals := s9.locals.upd 9 (.int dhtI32 0) }
  have hSet9zero : ExS Gen.prog s9 dhtSet9Zero .normal s10 := by
    dsimp [dhtSet9Zero, s10]
    exact ExS.set (EvE.const (.int dhtI32 0))
  have hl9_10 : s10.locals 9 = some (.int dhtI32 0) := by simp [s10]
  have hl8_10 : s10.locals 8 = some (.int dhtU32 0) := by simpa [s10, s9, s7, s6, s5, s4, s3, s2, s1] 
  obtain ⟨s11, blk1, hloop0, hlf9_11, hlf8_11, hinfo11, hlen11, hwr11, hout11, hmem11⟩ :=
    dht_count_loop_exs_zero m bd ip off (seg.p + 1) seg.idx d (dhtSpecApply blk0 ds infos)
      hmd hlen_d hsrc16 hoffpi16 hsum hlenCur hidx hbdne
      s10 hro9 (by simpa [s10] using hl0_9) (by simpa [s10] using hl1_9)
      (by simpa [s10] using hl2_9) (by simpa [s10] using hl4_9) hl10_9
      (by simpa [s10] using hinfo9) (by simpa [s10] using hmemS9) hl9_10 hl8_10
  have hCountStage : ExS Gen.prog s9 dhtCountStage .normal s11 := by
    dsimp [dhtCountStage]
    exact ExS.seq hSet9zero hloop0
  have hl4_11 : s11.locals 4 = some (.int dhtU64 (seg.p + 1)) := by
    rw [ExS.locals_preserve hloop0 4 (stmtNoSet_loop0 4 (by omega) (by omega))]
    simpa [s10] using hl4_9
  have hl3_11 : s11.locals 3 = some (.int dhtU64 sdl) := by
    rw [ExS.locals_preserve hloop0 3 (stmtNoSet_loop0 3 (by omega) (by omega))]
    simpa [s10] using hl3_9
  have hl10_11 : s11.locals 10 = some (.int dhtU8 seg.idx) := by
    rw [ExS.locals_preserve hloop0 10 (stmtNoSet_loop0 10 (by omega) (by omega))]
    exact hl10_9
  have hl1_11 : s11.locals 1 = some (.ptr ip 0) := by
    rw [ExS.locals_preserve hloop0 1 (stmtNoSet_loop0 1 (by omega) (by omega))]
    simpa [s10] using hl1_9
  have hl2_11 : s11.locals 2 = some (.int dhtU64 off) := by
    rw [ExS.locals_preserve hloop0 2 (stmtNoSet_loop0 2 (by omega) (by omega))]
    simpa [s10] using hl2_9
  have hl0_11 : s11.locals 0 = some (.ptr bd 0) := by
    rw [ExS.locals_preserve hloop0 0 (stmtNoSet_loop0 0 (by omega) (by omega))]
    simpa [s10] using hl0_9
  have hro11 : s11.ro = false := by
    rw [ExS.ro_preserve hloop0 stmtNoCall_loop0]
    exact hro9
  -- p += 16
  let s12 : State := { s11 with locals := s11.locals.upd 4 (.int dhtU64 (seg.p + 17)) }
  have hCast4b : EvE Gen.prog s11 (.cast dhtU64 (.var 4)) (.int dhtU64 (seg.p + 1)) := by
    exact EvE.cast (EvE.var hl4_11) (t2_cast_u64_self (by omega))
  have hAdd16 : EvE Gen.prog s11
      (.bin .add (some dhtU64) (.cast dhtU64 (.var 4))
        (.cast dhtU64 (.cast dhtU64 (.const (.int dhtU32 16)))))
      (.int dhtU64 (seg.p + 17)) := by
    have hc1 : EvE Gen.prog s11 (.cast dhtU64 (.const (.int dhtU32 16))) (.int dhtU64 16) :=
      EvE.cast (EvE.const _) (u32_u64_cast 16 (by omega))
    have hc2 : EvE Gen.prog s11 (.cast dhtU64 (.cast dhtU64 (.const (.int dhtU32 16)))) (.int dhtU64 16) :=
      EvE.cast hc1 (t2_cast_u64_self (by omega))
    exact EvE.bin hCast4b hc2 (by rw [t2_bin_u64_add]; omega)
  have hCast16out : EvE Gen.prog s11
      (.cast dhtU64 (.bin .add (some dhtU64) (.cast dhtU64 (.var 4))
        (.cast dhtU64 (.cast dhtU64 (.const (.int dhtU32 16))))))
      (.int dhtU64 (seg.p + 17)) :=
    EvE.cast hAdd16 (t2_cast_u64_self (by omega))
  have hSet4Add16 : ExS Gen.prog s11 dhtSet4Add16 .normal s12 := by
    dsimp [dhtSet4Add16, s12]
    exact ExS.set hCast16out
  have hl4_12 : s12.locals 4 = some (.int dhtU64 (seg.p + 17)) := by simp [s12]
  have hl3_12 : s12.locals 3 = some (.int dhtU64 sdl) := by simpa [s12] using hl3_11
  have hl8_11 : s11.locals 8 = some (.int dhtU32 seg.count) := by
    rw [← hcntLoop]
    exact hlf8_11
  have hl8_12 : s12.locals 8 = some (.int dhtU32 seg.count) := by
    simpa [s12] using hl8_11
  have hl10_12 : s12.locals 10 = some (.int dhtU8 seg.idx) := by simpa [s12] using hl10_11
  have hl1_12 : s12.locals 1 = some (.ptr ip 0) := by simpa [s12] using hl1_11
  have hl2_12 : s12.locals 2 = some (.int dhtU64 off) := by simpa [s12] using hl2_11
  have hl0_12 : s12.locals 0 = some (.ptr bd 0) := by simpa [s12] using hl0_11
  have hro12 : s12.ro = false := by simpa [s12] using hro11
  have hmemS12 : ∀ j, j ≠ ip → s12.mem j = m j := by
    intro j hj; simpa [s12] using t2_mem_other m s11 ip j hj hmem11
  have hinfo12 : s12.mem ip = some blk1 := by simpa [s12] using hinfo11
  have hGate27 : ExS Gen.prog s12 dhtGate27 .normal s12 :=
    dht_gate27_skip_exs s12 seg.count hl8_12 (by omega)
  have hGate28 : ExS Gen.prog s12 dhtGate28 .normal s12 :=
    dht_gate28_skip_exs s12 (seg.p + 17) sdl seg.count hl3_12 hl4_12 hl8_12
      hcnt32 (by omega) hgate28
  -- value-copy loop
  have hsrcVal : off + (seg.p + 17) + seg.count ≤ d.length := by
    have htmp : off + (seg.p + 17 + seg.count) ≤ d.length := by omega
    omega
  have hoffpiVal : off + (seg.p + 17) + seg.count < 18446744073709551616 := by omega
  let s14 : State := { s12 with locals := s12.locals.upd 9 (.int dhtI32 0) }
  have hSet9zero2 : ExS Gen.prog s12 dhtSet9Zero .normal s14 := by
    dsimp [dhtSet9Zero, s14]
    exact ExS.set (EvE.const (.int dhtI32 0))
  have hl9_14 : s14.locals 9 = some (.int dhtI32 0) := by simp [s14]
  obtain ⟨s15, blk2, hloop1, hlf9_15, hinfo15, hlen15, hbytes15, hout15, hmem15⟩ :=
    dht_value_copy_exs_full m bd ip off (seg.p + 17) seg.idx seg.count d blk1
      hmd hlen_d hsrcVal hoffpiVal hcnt31 hcnt256 hlen11 hidx hbdne
      s14 blk1 hro12 (by simpa [s14] using hl0_12) (by simpa [s14] using hl1_12)
      (by simpa [s14] using hl2_12) (by simpa [s14] using hl4_12)
      (by simpa [s14] using hl8_12) (by simpa [s14] using hl10_12)
      (by simpa [s14] using hinfo12) hlen11 (by simpa [s14] using hmemS12)
      0 (by intro j hj; omega) (by intro j hj ht; rfl) seg.count (by omega) hl9_14
  have hValStage : ExS Gen.prog s12 dhtValStage .normal s15 := by
    dsimp [dhtValStage]
    exact ExS.seq hSet9zero2 hloop1
  have hblk1spec : blk1 = dhtBitsWrite (dhtSpecApply blk0 ds infos) ds seg.idx (seg.p + 1) := by
    have h := dht_bits_stage_block (blk := dhtSpecApply blk0 ds infos) (blkF := blk1) (d := d)
      (idx := seg.idx) (base := off + seg.p + 1) hlenCur hlen11 hwr11 hout11
    rw [show off + seg.p + 1 = off + (seg.p + 1) by omega, t2_bitsWrite_drop] at h
    simpa [ds] using h
  have hblk2spec : blk2 = dhtValsWrite blk1 d seg.idx (off + (seg.p + 17)) seg.count := by
    apply dht_vals_stage_block blk1 blk2 d seg.idx (off + (seg.p + 17)) seg.count
      hcnt256 hlen11 hlen15
    · intro j hj
      simpa [Nat.add_assoc] using hbytes15 j hj
    · intro j hj htu
      exact hout15 j hj htu
  have hblk2spec' : blk2 = dhtValsWrite (dhtBitsWrite (dhtSpecApply blk0 ds infos) ds seg.idx (seg.p + 1))
      ds seg.idx (seg.p + 17) seg.count := by
    rw [hblk2spec, hblk1spec]
    rw [t2_valsWrite_drop]

  -- p += count
  let s16 : State := { s15 with locals := s15.locals.upd 4 (.int dhtU64 (seg.p + 17 + seg.count)) }
  have hl4_15 : s15.locals 4 = some (.int dhtU64 (seg.p + 17)) := by
    rw [ExS.locals_preserve hloop1 4 (stmtNoSet_loop1 4 (by omega))]
    exact hl4_12
  have hl8_15 : s15.locals 8 = some (.int dhtU32 seg.count) := by
    rw [ExS.locals_preserve hloop1 8 (stmtNoSet_loop1 8 (by omega))]
    exact hl8_12
  have hl10_15 : s15.locals 10 = some (.int dhtU8 seg.idx) := by
    rw [ExS.locals_preserve hloop1 10 (stmtNoSet_loop1 10 (by omega))]
    exact hl10_12
  have hl1_15 : s15.locals 1 = some (.ptr ip 0) := by
    rw [ExS.locals_preserve hloop1 1 (stmtNoSet_loop1 1 (by omega))]
    exact hl1_12
  have hl2_15 : s15.locals 2 = some (.int dhtU64 off) := by
    rw [ExS.locals_preserve hloop1 2 (stmtNoSet_loop1 2 (by omega))]
    exact hl2_12
  have hl0_15 : s15.locals 0 = some (.ptr bd 0) := by
    rw [ExS.locals_preserve hloop1 0 (stmtNoSet_loop1 0 (by omega))]
    exact hl0_12
  have hro15 : s15.ro = false := by
    rw [ExS.ro_preserve hloop1 stmtNoCall_loop1]
    exact hro12
  have hmemS14 : ∀ j, j ≠ ip → s14.mem j = m j := by
    intro j hj; simpa [s14] using t2_mem_other m s12 ip j hj hmemS12
  have hmemS15 : ∀ j, j ≠ ip → s15.mem j = m j := by
    intro j hj; exact t2_mem_other m s15 ip j hj hmem15
  have hCast4c : EvE Gen.prog s15 (.cast dhtU64 (.var 4)) (.int dhtU64 (seg.p + 17)) :=
    EvE.cast (EvE.var hl4_15) (t2_cast_u64_self (by omega))
  have hCast8c : EvE Gen.prog s15 (.cast dhtU64 (.var 8)) (.int dhtU64 seg.count) :=
    EvE.cast (EvE.var hl8_15) (u32_u64_cast seg.count hcnt32)
  have hCast8c2 : EvE Gen.prog s15 (.cast dhtU64 (.cast dhtU64 (.var 8))) (.int dhtU64 seg.count) :=
    EvE.cast hCast8c (t2_cast_u64_self (by omega))
  have hAddCount : EvE Gen.prog s15
      (.bin .add (some dhtU64) (.cast dhtU64 (.var 4))
        (.cast dhtU64 (.cast dhtU64 (.var 8))))
      (.int dhtU64 (seg.p + 17 + seg.count)) :=
    EvE.bin hCast4c hCast8c2 (by rw [t2_bin_u64_add]; omega)
  have hCastCountOut : EvE Gen.prog s15
      (.cast dhtU64 (.bin .add (some dhtU64) (.cast dhtU64 (.var 4))
        (.cast dhtU64 (.cast dhtU64 (.var 8)))))
      (.int dhtU64 (seg.p + 17 + seg.count)) :=
    EvE.cast hAddCount (t2_cast_u64_self (by omega))
  have hSet4AddCount : ExS Gen.prog s15 dhtSet4AddCount .normal s16 := by
    dsimp [dhtSet4AddCount, s16]
    exact ExS.set hCastCountOut
  have hl4_16 : s16.locals 4 = some (.int dhtU64 (seg.p + 17 + seg.count)) := by simp [s16]
  have hl0_16 : s16.locals 0 = some (.ptr bd 0) := by simpa [s16] using hl0_15
  have hl1_16 : s16.locals 1 = some (.ptr ip 0) := by simpa [s16] using hl1_15
  have hl2_16 : s16.locals 2 = some (.int dhtU64 off) := by simpa [s16] using hl2_15
  have hl10_16 : s16.locals 10 = some (.int dhtU8 seg.idx) := by simpa [s16] using hl10_15
  have hro16 : s16.ro = false := by simpa [s16] using hro15
  have hmemS16 : ∀ j, j ≠ ip → s16.mem j = m j := by
    intro j hj; simpa [s16] using t2_mem_other m s16 ip j hj hmemS15
  have hinfo16 : s16.mem ip = some blk2 := by simpa [s16] using hinfo15
  -- min/max loop
  let s17pre : State := { s16 with locals := s16.locals.upd 9 (.int dhtI32 1) }
  have hSet9One : ExS Gen.prog s16 dhtSet9One .normal s17pre := by
    dsimp [dhtSet9One, s17pre]
    exact ExS.set (EvE.const (.int dhtI32 1))
  have hl9_pre : s17pre.locals 9 = some (.int dhtI32 1) := by simp [s17pre]
  have hl10_pre : s17pre.locals 10 = some (.int dhtU8 seg.idx) := by simpa [s17pre] using hl10_16
  have hl11_3 : s3.locals 11 = some (.int dhtI32 0) := by simp [s3, s2]
  have hl12_3 : s3.locals 12 = some (.int dhtU32 0) := by simp [s3]
  have hl11_9 : s9.locals 11 = some (.int dhtI32 0) := by
    simpa [s9, s7, s6, s5, s4] using hl11_3
  have hl12_9 : s9.locals 12 = some (.int dhtU32 0) := by
    simpa [s9, s7, s6, s5, s4] using hl12_3
  have hl11_11 : s11.locals 11 = some (.int dhtI32 0) := by
    rw [ExS.locals_preserve hloop0 11 (stmtNoSet_loop0 11 (by omega) (by omega))]
    simpa [s10, s9, s7, s6, s5, s4] using hl11_3
  have hl12_11 : s11.locals 12 = some (.int dhtU32 0) := by
    rw [ExS.locals_preserve hloop0 12 (stmtNoSet_loop0 12 (by omega) (by omega))]
    simpa [s10, s9, s7, s6, s5, s4] using hl12_3
  have hl11_12 : s12.locals 11 = some (.int dhtI32 0) := by simpa [s12] using hl11_11
  have hl12_12 : s12.locals 12 = some (.int dhtU32 0) := by simpa [s12] using hl12_11
  have hl11_14 : s14.locals 11 = some (.int dhtI32 0) := by simpa [s14] using hl11_12
  have hl12_14 : s14.locals 12 = some (.int dhtU32 0) := by simpa [s14] using hl12_12
  have hl11_15 : s15.locals 11 = some (.int dhtI32 0) := by
    rw [ExS.locals_preserve hloop1 11 (stmtNoSet_loop1 11 (by omega))]
    exact hl11_14
  have hl12_15 : s15.locals 12 = some (.int dhtU32 0) := by
    rw [ExS.locals_preserve hloop1 12 (stmtNoSet_loop1 12 (by omega))]
    exact hl12_14
  have hl11_pre : s17pre.locals 11 = some (.int dhtI32 0) := by
    simpa [s17pre, s16] using hl11_15
  have hl12_pre : s17pre.locals 12 = some (.int dhtU32 0) := by
    simpa [s17pre, s16] using hl12_15
  have hro_pre : s17pre.ro = false := by simpa [s17pre] using hro16
  have hmem_pre : ∀ j, j ≠ ip → s17pre.mem j = m j := by
    intro j hj; simpa [s17pre] using t2_mem_other m s17pre ip j hj hmemS16
  have hbitsLt : ∀ j, j < 16 → seg.bits.getD j 0 < 256 := by
    intro j hj
    rw [hbitsEq, t2_dhtSegBits_get (d.drop off) 0 seg.p j hj]
    have hb := byteAt_lt (d.drop off) (0 + seg.p + 1 + j)
    omega
  have hbitsMem : ∀ j, j < 16 → byteAt blk2 (dhtBitsAddr seg.idx j) = seg.bits.getD j 0 := by
    intro j hj
    rw [hblk2spec]
    have hw := hwr11 j hj
    have hp2 := t2_valsWrite_bits_preserve blk1 d seg.idx (off + (seg.p + 17)) seg.count j
      hlen11 hidx hcnt256 hj (byteAt d (off + (seg.p + 1) + j)) hw
    rw [hp2]
    rw [show off + (seg.p + 1) + j = off + (seg.p + 1 + j) by omega]
    rw [← t2_byteAt_drop d off (seg.p + 1 + j)]
    rw [show byteAt (d.drop off) (seg.p + 1 + j) =
        (dhtSegBits (d.drop off) 0 seg.p).getD j 0 by
      rw [t2_dhtSegBits_get (d.drop off) 0 seg.p j hj]
      congr 1
      omega]
    simpa [hbitsEq]
  let mnF : List Nat := (dhtBuildNat seg.bits 16 1 0 0 (List.replicate 17 0)
    (List.replicate 17 0) (List.replicate 17 0)).1
  let mxF : List Nat := (dhtBuildNat seg.bits 16 1 0 0 (List.replicate 17 0)
    (List.replicate 17 0) (List.replicate 17 0)).2.1
  let ptrF : List Nat := (dhtBuildNat seg.bits 16 1 0 0 (List.replicate 17 0)
    (List.replicate 17 0) (List.replicate 17 0)).2.2
  let inv : DhtMinInv m bd ip off (seg.p + 17 + seg.count) seg.idx [] seg.bits blk2
      1 0 0 16 (List.replicate 17 0) (List.replicate 17 0) (List.replicate 17 0)
      mnF mxF ptrF :=
    { s := s17pre, blk := blk2
      hro := hro_pre
      hl0 := (by simpa [s17pre] using hl0_16)
      hl1 := (by simpa [s17pre] using hl1_16)
      hl2 := (by simpa [s17pre] using hl2_16)
      hl4 := (by simpa [s17pre] using hl4_16)
      hl9 := hl9_pre
      hl10 := hl10_pre
      hl11 := hl11_pre
      hl12 := hl12_pre
      hmem := hmem_pre
      hinfo := (by simpa [s17pre] using hinfo16)
      hlen := hlen15
      hbitsMem := hbitsMem
      hblk := (by simp [dhtWriteRows])
      hmnlen := rfl
      hmxlen := rfl
      hptrlen := rfl
      hcode16 := fun _ => by omega
      hk8 := by omega
      hbuild := rfl }
  obtain ⟨s17, codeF, kF, hloop2, hlf9_17, hlf11_17, hlf12_17, hinfoRows, hmem17⟩ :=
    dht_min_loop_exs_valid m bd ip off (seg.p + 17 + seg.count) seg.idx seg.bits blk2
      hidx hbitsLt hlen15 1 0 0 16 (by omega) (by omega) (by omega)
      (List.replicate 17 0) (List.replicate 17 0) (List.replicate 17 0)
      mnF mxF ptrF inv hbuildValid
  have hMinStage : ExS Gen.prog s16 dhtMinStage .normal s17 := by
    dsimp [dhtMinStage]
    exact ExS.seq hSet9One hloop2
  have hblkMin : dhtWriteRows blk2 seg.idx 16 mnF mxF ptrF = dhtMinWrite blk2 seg.idx seg.bits :=
    t2_writeRows_minWrite blk2 seg.idx seg.bits mnF mxF ptrF rfl
  have hlenMin : (dhtMinWrite blk2 seg.idx seg.bits).length = 3328 := by
    rw [t2_minWrite_length]
    exact hlen15
  have hinfoMin : s17.mem ip = some (dhtMinWrite blk2 seg.idx seg.bits) := by
    simpa [hblkMin] using hinfoRows
  have hl1_17 : s17.locals 1 = some (.ptr ip 0) := by
    rw [ExS.locals_preserve hloop2 1 (stmtNoSet_loop2 1 (by omega) (by omega) (by omega))]
    exact hl1_16
  have hl10_17 : s17.locals 10 = some (.int dhtU8 seg.idx) := by
    rw [ExS.locals_preserve hloop2 10 (stmtNoSet_loop2 10 (by omega) (by omega) (by omega))]
    exact hl10_16
  have hro17 : s17.ro = false := by
    rw [ExS.ro_preserve hloop2 stmtNoCall_loop2]
    exact hro_pre
  let s18 : State := { s17 with mem := s17.mem.upd ip (dhtFinalBlock (dhtMinWrite blk2 seg.idx seg.bits) seg.idx) }
  have hFinal : ExS Gen.prog s17 dhtFinalStores .normal s18 := by
    dsimp [s18]
    exact dht_final_stores_exs s17 ip seg.idx (dhtMinWrite blk2 seg.idx seg.bits)
      hlenMin hl1_17 hl10_17 hro17 hinfoMin hidx
  -- assemble the whole body, one suffix at a time
  have hS16 : ExS Gen.prog s16 dhtS16 .normal s18 := by
    dsimp [dhtS16]
    exact ExS.seq hMinStage hFinal
  have hS15 : ExS Gen.prog s15 dhtS15 .normal s18 := by
    dsimp [dhtS15]
    exact ExS.seq hSet4AddCount hS16
  have hS14 : ExS Gen.prog s12 dhtS14 .normal s18 := by
    dsimp [dhtS14]
    exact ExS.seq hValStage hS15
  have hS13 : ExS Gen.prog s12 dhtS13 .normal s18 := by
    dsimp [dhtS13]
    exact ExS.seq hGate28 hS14
  have hS12 : ExS Gen.prog s12 dhtS12 .normal s18 := by
    dsimp [dhtS12]
    exact ExS.seq hGate27 hS13
  have hS11 : ExS Gen.prog s11 dhtS11 .normal s18 := by
    dsimp [dhtS11]
    exact ExS.seq hSet4Add16 hS12
  have hS10 : ExS Gen.prog s9 dhtS10 .normal s18 := by
    dsimp [dhtS10]
    exact ExS.seq hCountStage hS11
  have hS9 : ExS Gen.prog s7 dhtS9 .normal s18 := by
    dsimp [dhtS9]
    exact ExS.seq hSet10 hS10
  have hS8 : ExS Gen.prog s7 dhtS8 .normal s18 := by
    dsimp [dhtS8]
    exact ExS.seq hGate26 hS9
  have hS7 : ExS Gen.prog s6 dhtS7 .normal s18 := by
    dsimp [dhtS7]
    exact ExS.seq hSet7 hS8
  have hS6 : ExS Gen.prog s5 dhtS6 .normal s18 := by
    dsimp [dhtS6]
    exact ExS.seq hSet6 hS7
  have hS5 : ExS Gen.prog s4 dhtS5 .normal s18 := by
    dsimp [dhtS5]
    exact ExS.seq hSet4Inc hS6
  have hS4 : ExS Gen.prog s3 dhtS4 .normal s18 := by
    dsimp [dhtS4]
    exact ExS.seq hSet5 hS5
  have hS3 : ExS Gen.prog s3 dhtS3 .normal s18 := by
    dsimp [dhtS3]
    exact ExS.seq hGate25 hS4
  have hS2 : ExS Gen.prog s2 dhtS2 .normal s18 := by
    dsimp [dhtS2]
    exact ExS.seq hSet12 hS3
  have hS1 : ExS Gen.prog s1 dhtS1 .normal s18 := by
    dsimp [dhtS1]
    exact ExS.seq hSet11 hS2
  have hBody : ExS Gen.prog s dhtSegBody .normal s18 := by
    dsimp [dhtSegBody]
    exact ExS.seq hSet8 hS1
  -- final abstract spec block
  have hspecSeg : dhtFinalBlock (dhtMinWrite blk2 seg.idx seg.bits) seg.idx =
      dhtSpecApply blk0 ds (seg :: infos) := by
    simp [dhtSpecApply, dhtSpecSeg, hblk2spec', hblk1spec]
  have hinfo18 : s18.mem ip = some (dhtSpecApply blk0 ds (seg :: infos)) := by
    simpa [s18, hspecSeg, Mem.upd] using hinfoMin
  have hl4_17 : s17.locals 4 = some (.int dhtU64 (seg.p + 17 + seg.count)) := by
    rw [ExS.locals_preserve hloop2 4 (stmtNoSet_loop2 4 (by omega) (by omega) (by omega))]
    exact hl4_16
  have hl0_17 : s17.locals 0 = some (.ptr bd 0) := by
    rw [ExS.locals_preserve hloop2 0 (stmtNoSet_loop2 0 (by omega) (by omega) (by omega))]
    exact hl0_16
  have hl1_17 : s17.locals 1 = some (.ptr ip 0) := by
    rw [ExS.locals_preserve hloop2 1 (stmtNoSet_loop2 1 (by omega) (by omega) (by omega))]
    exact hl1_16
  have hl2_17 : s17.locals 2 = some (.int dhtU64 off) := by
    rw [ExS.locals_preserve hloop2 2 (stmtNoSet_loop2 2 (by omega) (by omega) (by omega))]
    exact hl2_16
  have hl3_14 : s14.locals 3 = some (.int dhtU64 sdl) := by simpa [s14] using hl3_12
  have hl3_15 : s15.locals 3 = some (.int dhtU64 sdl) := by
    rw [ExS.locals_preserve hloop1 3 (stmtNoSet_loop1 3 (by omega))]
    exact hl3_14
  have hl3_16 : s16.locals 3 = some (.int dhtU64 sdl) := by simpa [s16] using hl3_15
  have hl3_17 : s17.locals 3 = some (.int dhtU64 sdl) := by
    rw [ExS.locals_preserve hloop2 3 (stmtNoSet_loop2 3 (by omega) (by omega) (by omega))]
    change s17pre.locals 3 = some (.int dhtU64 sdl)
    simpa [s17pre] using hl3_16
  have hl4_18 : s18.locals 4 = some (.int dhtU64 (seg.p + 17 + seg.count)) := by simpa [s18] using hl4_17
  have hl0_18 : s18.locals 0 = some (.ptr bd 0) := by simpa [s18] using hl0_17
  have hl1_18 : s18.locals 1 = some (.ptr ip 0) := by simpa [s18] using hl1_17
  have hl2_18 : s18.locals 2 = some (.int dhtU64 off) := by simpa [s18] using hl2_17
  have hl3_18 : s18.locals 3 = some (.int dhtU64 sdl) := by simpa [s18] using hl3_17
  have hro18 : s18.ro = false := by simpa [s18] using hro17
  have hmem18 : ∀ j, j ≠ ip → s18.mem j = s0.mem j := by
    intro j hj
    have h17 : s17.mem j = m j := t2_mem_other m s17 ip j hj hmem17
    rw [show s18.mem j = s17.mem j by simp [s18, Mem.upd, hj], h17, ← hs0mem]
  refine ⟨s18, hBody, ?_⟩
  dsimp [DhtPost, dhtSegDummy, dhtPostP, dhtSpecPartial]
  exact ⟨hro18, hl0_18, hl1_18, hl2_18, hl3_18, hl4_18, hinfo18, hmem18⟩


/-! ### Spec-side correspondence for the DHT branch of `jpegSeg` -/

/-- Explicit form of the fuel-indexed recursion used by `jpegDHT`. -/
def dhtSpecGo (d : List UInt8) (sdl off : Nat) : Nat → Nat → JpegSt → Except Nat JpegSt
  | 0, _, st => .ok st
  | n + 1, p, st =>
      if p < sdl then
        if p + 17 > sdl then .error 25
        else
          let info := byteAt d (off + p)
          let cls := info / 16
          let id := info % 16
          if id > 3 ∨ cls > 1 then .error 26
          else
            let bits := (List.range 16).map (fun i => byteAt d (off + p + 1 + i))
            let count := bits.foldl (fun a b => a + b) 0
            if count = 0 ∨ count > 256 then .error 27
            else if p + 17 + count > sdl then .error 28
            else
              let vals := (List.range count).map (fun i => byteAt d (off + p + 17 + i))
              let idx := cls * 4 + id
              let st := { st with huffBits := st.huffBits.set idx bits }
              let st := { st with huffVals := st.huffVals.set idx vals }
              let st := { st with haveHuff := st.haveHuff.set idx true }
              dhtSpecGo d sdl off n (p + 17 + count) st
      else .ok st

private theorem jpegDHT_go_eq_dhtSpecGo (d : List UInt8) (sdl off n p : Nat) (st : JpegSt) :
    jpegDHT.go d sdl off n p st = dhtSpecGo d sdl off n p st := by
  induction n generalizing p st with
  | zero => simp [jpegDHT.go, dhtSpecGo]
  | succ n ih =>
      simp [jpegDHT.go, dhtSpecGo, ih]

theorem jpegDHT_eq_dhtSpecGo (d : List UInt8) (sdl off : Nat) (st : JpegSt) :
    jpegDHT d sdl off st = dhtSpecGo d sdl off (sdl + 1) 0 st := by
  simp [jpegDHT, jpegDHT_go_eq_dhtSpecGo]

private theorem dht_foldl_aux (d : List UInt8) (base n acc : Nat) :
    ((List.range n).map (fun i => byteAt d (base + i))).foldl (fun a b => a + b) acc =
      acc + dhtCount d base n := by
  induction n generalizing acc with
  | zero => simp [dhtCount]
  | succ n ih =>
      rw [show List.range (n + 1) = List.range n ++ [n] by simp [List.range_succ]]
      simp only [List.map_append, List.foldl_append]
      rw [ih]
      simp [dhtCount]
      omega

private theorem dht_foldl_bits (d : List UInt8) (off p : Nat) :
    ((List.range 16).map (fun i => byteAt d (off + p + 1 + i))).foldl
        (fun a b => a + b) 0 = dhtCount d (off + p + 1) 16 := by
  simpa [Nat.add_assoc] using dht_foldl_aux d (off + p + 1) 16 0

private theorem dhtSegsGood_length {d : List UInt8} {off sdl p : Nat} {segs : List DhtSegInfo}
    (h : dhtSegsGood d off sdl p segs) : p + segs.length ≤ sdl + 1 := by
  induction segs generalizing p with
  | nil =>
      have hp : p = sdl := h
      subst p
      simpa using (Nat.le_succ sdl)
  | cons seg segs ih =>
      rcases h with ⟨hp, hok, hrest⟩
      have hi := ih hrest
      subst p
      simp at hi ⊢
      omega

theorem dhtSpecGo_segs (d : List UInt8) (off sdl p : Nat) (st : JpegSt)
    (segs : List DhtSegInfo) (hsegs : dhtSegsGood d off sdl p segs) (n : Nat)
    (hn : segs.length ≤ n) : ∃ stF, dhtSpecGo d sdl off n p st = .ok stF := by
  induction segs generalizing p st n with
  | nil =>
      have hp : p = sdl := hsegs
      subst p
      refine ⟨st, ?_⟩
      cases n <;> simp [dhtSpecGo]
  | cons seg segs ih =>
      rcases hsegs with ⟨hp, hok, hrest⟩
      subst p
      cases n with
      | zero => simp at hn
      | succ n =>
          have hn' : segs.length ≤ n := by simp at hn; omega
          let bitsF := (List.range 16).map (fun i => byteAt d (off + seg.p + 1 + i))
          let valsF := (List.range seg.count).map (fun i => byteAt d (off + seg.p + 17 + i))
          let st' : JpegSt := { st with huffBits := st.huffBits.set seg.idx bitsF, huffVals := st.huffVals.set seg.idx valsF, haveHuff := st.haveHuff.set seg.idx true }
          rcases ih (seg.p + 17 + seg.count) st' hrest n hn' with ⟨stF, hF⟩
          refine ⟨stF, ?_⟩
          have hcntF : ((List.range 16).map (fun i => byteAt d (off + seg.p + 1 + i))).foldl
              (fun a b => a + b) 0 = seg.count := by
            rw [dht_foldl_bits]
            rw [show off + seg.p + 1 = off + (seg.p + 1) by omega]
            rw [← t2_count_drop d off (seg.p + 1) 16]
            exact hok.hcnt.symm
          simp [dhtSpecGo, hok.hp, hok.hgate25, hok.hgate26, hcntF, hok.hcnt_ne0,
            hok.hcnt256, hok.hgate28, st', bitsF, valsF, hF, ← hok.hidxEq]

theorem jpegDHT_ok_of_dhtSegsGood (d : List UInt8) (off sdl : Nat)
    (segs : List DhtSegInfo) (hsegs : dhtSegsGood d off sdl 0 segs) :
    ∃ stF, jpegDHT d sdl off ({} : JpegSt) = .ok stF := by
  rw [jpegDHT_eq_dhtSpecGo]
  exact dhtSpecGo_segs d off sdl 0 ({} : JpegSt) segs hsegs (sdl + 1)
    (by have := dhtSegsGood_length hsegs; omega)




/-! ### Outer segment loop and the top-level refinement -/

def dhtSegsApply (infos : List DhtSegInfo) : List DhtSegInfo → List DhtSegInfo
  | [] => infos
  | seg :: segs => dhtSegsApply (seg :: infos) segs

theorem dht_seg_loop_exs (m : Mem) (bd ip off sdl : Nat) (d blk0 : List UInt8)
    (hmd : m bd = some d) (hlenBlk : blk0.length = 3328) (hbdne : bd ≠ ip)
    (s0 : State) (hs0mem : s0.mem = m)
    (segs : List DhtSegInfo) (infos : List DhtSegInfo) (p : Nat)
    (hgood : dhtSegsGood d off sdl p segs)
    (s : State) (hpost : DhtPost s0 s (d.drop off) blk0 bd ip off sdl infos (dhtSegDummy p) 0) :
    ∃ sF, ExS Gen.prog s dhtSegLoop .normal sF ∧
      DhtPost s0 sF (d.drop off) blk0 bd ip off sdl (dhtSegsApply infos segs) (dhtSegDummy sdl) 0 := by
  induction segs generalizing p infos s with
  | nil =>
      have hp : p = sdl := hgood
      dsimp [DhtPost] at hpost
      rcases hpost with ⟨hro, hl0, hl1, hl2, hl3, hl4, hinfo, hmemS⟩
      have hl4p : s.locals 4 = some (.int dhtU64 p) := by simpa [dhtSegDummy, dhtPostP] using hl4
      have hbreak : ExS Gen.prog s dhtSegLoop .normal s :=
        dht_outer_break_exs s p sdl hl3 hl4p (by omega)
      refine ⟨s, hbreak, ?_⟩
      dsimp [DhtPost, dhtSegsApply, dhtSegDummy, dhtPostP, dhtSpecPartial]
      subst p
      exact ⟨hro, hl0, hl1, hl2, hl3, hl4, hinfo, hmemS⟩
  | cons seg segs ih =>
      rcases hgood with ⟨hp, hokseg, hrest⟩
      subst p
      dsimp [DhtPost] at hpost
      rcases hpost with ⟨hro, hl0, hl1, hl2, hl3, hl4, hinfo, hmemS⟩
      have hpostSeg : DhtPost s0 s (d.drop off) blk0 bd ip off sdl infos seg 0 := by
        dsimp [DhtPost]
        refine ⟨hro, hl0, hl1, hl2, hl3, ?_, ?_, hmemS⟩
        · simpa [dhtSegDummy, dhtPostP] using hl4
        · change s.mem ip = some (dhtSpecApply blk0 (d.drop off) infos) at hinfo
          exact hinfo
      obtain ⟨s1, hBodySeg, hpost1⟩ :=
        dht_segment_body_exs m bd ip off sdl d blk0 hmd hlenBlk hbdne s0 hs0mem
          infos seg hokseg s hpostSeg
      have hl4s : s.locals 4 = some (.int dhtU64 seg.p) := by simpa [dhtSegDummy, dhtPostP] using hl4
      have hl3s : s.locals 3 = some (.int dhtU64 sdl) := hl3
      have houter : EvE Gen.prog s dhtOuterCond (boolVal true) :=
        EvE.bin (EvE.var hl4s) (EvE.var hl3s) (by rw [bin_u64_lt]; simp [hokseg.hp])
      have hBody : ExS Gen.prog s (.ite dhtOuterCond dhtSegBody .brk) .normal s1 :=
        ExS.ite houter (truthy_boolVal true) hBodySeg
      obtain ⟨sF, hloopF, hpostF⟩ :=
        ih (seg :: infos) (seg.p + 17 + seg.count) hrest s1 hpost1
      refine ⟨sF, ?_, hpostF⟩
      rw [dhtSegLoop_eq]
      exact ExS.loop_next (p := Gen.prog) (s := s) (body := .ite dhtOuterCond dhtSegBody .brk)
        (step := .skip) (s1 := s1) (s2 := s1) (r := .normal) (o := .normal)
        hBody (Or.inl rfl) ExS.skip hloopF
      -- the generated loop step is `.skip`; see `dhtSegLoop_eq`

theorem ni_jpeg_header_dht_exs (m : Mem) (bd ip off sdl : Nat) (d blk0 : List UInt8)
    (hmd : m bd = some d) (hdl : d.length < 18446744073709551616)
    (hinst : off + sdl ≤ d.length) (hsdl : sdl < 18446744073709551616)
    (hoffsdl : off + sdl < 18446744073709551616)
    (hinfo : m ip = some blk0) (hlenBlk : blk0.length = 3328) (hbdne : bd ≠ ip)
    (ro : Bool) (hro : ro = false)
    (segs : List DhtSegInfo) (hsegs : dhtSegsGood d off sdl 0 segs) :
    ∃ s' o blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int dhtU64 off, .int dhtU64 sdl], m, ro⟩
      Gen.ni_jpeg_header_dht.body o s' ∧
      s'.mem ip = some blkF ∧ s'.ro = false ∧
      (∀ j, j ≠ ip → s'.mem j = m j) ∧
      o = .ret (some (.int dhtI32 0)) ∧
      blkF = dhtSpecApply blk0 (d.drop off) (dhtSegsApply [] segs) := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .ptr ip 0, .int dhtU64 off, .int dhtU64 sdl], m, ro⟩
  have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s0.locals 1 = some (.ptr ip 0) := rfl
  have hl2 : s0.locals 2 = some (.int dhtU64 off) := rfl
  have hl3 : s0.locals 3 = some (.int dhtU64 sdl) := rfl
  have hsetE : EvE Gen.prog s0 (.cast dhtU64 (.const (.int dhtU32 0))) (.int dhtU64 0) :=
    EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega))
  let s1 : State := { s0 with locals := s0.locals.upd 4 (.int dhtU64 0) }
  have hSet : ExS Gen.prog s0 (.set 4 (.cast dhtU64 (.const (.int dhtU32 0)))) .normal s1 := by
    dsimp [s1]
    exact ExS.set hsetE
  have hl4_1 : s1.locals 4 = some (.int dhtU64 0) := by simp [s1]
  have hpost : DhtPost s0 s1 (d.drop off) blk0 bd ip off sdl [] (dhtSegDummy 0) 0 := by
    dsimp [DhtPost, dhtSegDummy, dhtPostP, dhtSpecPartial]
    refine ⟨hro, ?_, ?_, ?_, ?_, hl4_1, ?_, ?_⟩
    · simpa [s1] using hl0
    · simpa [s1] using hl1
    · simpa [s1] using hl2
    · simpa [s1] using hl3
    · simpa [s1, hinfo]
    · intro j hj; rfl
  obtain ⟨sF, hloop, hpostF⟩ :=
    dht_seg_loop_exs m bd ip off sdl d blk0 hmd hlenBlk hbdne s0 rfl
      segs [] 0 hsegs s1 hpost
  dsimp [DhtPost] at hpostF
  rcases hpostF with ⟨hroF, hl0F, hl1F, hl2F, hl3F, hl4F, hinfoF, hmemF⟩
  have hRet : ExS Gen.prog sF (.ret (some (.const (.int dhtI32 0))))
      (.ret (some (.int dhtI32 0))) sF := ExS.ret (EvE.const _)
  refine ⟨sF, .ret (some (.int dhtI32 0)), dhtSpecApply blk0 (d.drop off) (dhtSegsApply [] segs), ?_, ?_, hroF, hmemF, rfl, ?_⟩
  · change ExS Gen.prog s0 Gen.ni_jpeg_header_dht.body (.ret (some (.int dhtI32 0))) sF
    exact ExS.seq hSet (ExS.seq hloop hRet)
  · change sF.mem ip = some (dhtSpecApply blk0 (d.drop off) (dhtSegsApply [] segs)) at hinfoF
    exact hinfoF
  · rfl


/-- Spec-side consequence of the same segment description: the DHT branch of
    `jpegSeg` / `jpegHeaderSt` accepts exactly the data processed by the
    generated helper. -/
theorem ni_jpeg_header_dht_exs_spec_ok (d : List UInt8) (off sdl : Nat)
    (segs : List DhtSegInfo) (hsegs : dhtSegsGood d off sdl 0 segs) :
    ∃ stF, jpegDHT d sdl off ({} : JpegSt) = .ok stF :=
  jpegDHT_ok_of_dhtSegsGood d off sdl segs hsegs

#print axioms ni_jpeg_header_dht_exs
#print axioms ni_jpeg_header_dht_exs_spec_ok

end NANO.C.Proofs
