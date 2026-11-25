/-
  Top-level composition for `ni_jpeg_header_dht` (fid 51).

  Composes the four gates with the count loop, value-copy loop, min/max loop and
  final stores, then the outer segment loop, using `ExS.seq`, `ExS.loop_next` and
  `ExS.loop_ret`.  The spec block is kept abstract through `DhtPost` and
  `dhtSpecPartial`; no large `dhtSpecPartial`/`dhtMinWrite` term is ever unfolded.

  The min/max build needs a no-wrap condition on the *actual* (`code`,`k`,`bb`)
  intermediates.  `dht_min_loop_exs` has an artificially global version of that
  condition, which is false for arbitrary bytes, so this file reuses its
  single-step lemma `dht_min_body_step` in a local fuel induction driven by
  `dhtBuildValid`, a satisfiable well-formed-table hypothesis.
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

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Well-formed Huffman build condition -/

/-- `dhtBuildValid bits n i code k` says that the next `n` steps of the
    canonical Huffman build starting at row `i`, code `code`, count `k` all stay
    inside the ranges needed by the casts in `dht_min_body_step`. -/
def dhtBuildValid (bits : List Nat) : Nat → Nat → Nat → Nat → Prop
  | 0, _, _, _ => True
  | n + 1, i, code, k =>
      let bb := bits.getD (i - 1) 0
      code ≤ 65535 ∧ k ≤ 256 ∧ bb < 256 ∧
      code + bb ≤ 65535 ∧ (code + bb) * 2 ≤ 65535 ∧ code * 2 ≤ 65535 ∧ k + bb ≤ 256 ∧
      dhtBuildValid bits n (i + 1)
        (if bb = 0 then code * 2 else (code + bb) * 2)
        (if bb = 0 then k else k + bb)

/-- The bits of one DHT segment, in spec (offset-relative) coordinates. -/
def dhtSegBits (d : List UInt8) (off p : Nat) : List Nat :=
  (List.range 16).map (fun i => byteAt d (off + p + 1 + i))

/-! ### Local copies of the private row-writing facts from `NiJpegHeaderDhtMinMax` -/

private theorem top_set_byteAt_ne (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j ≠ base) :
    byteAt (blk.set base v) j = byteAt blk j := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_neg (by omega)]
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hj]

private theorem top_writeRow_length (blk : List UInt8) (a b c mn mx pt : Nat) :
    (dhtWriteRow blk a b c mn mx pt).length = blk.length := by
  simp [dhtWriteRow]

private theorem top_writeRows_length (blk : List UInt8) (idx n : Nat)
    (mn mx ptr : List Nat) : (dhtWriteRows blk idx n mn mx ptr).length = blk.length := by
  induction n with
  | zero => simp [dhtWriteRows]
  | succ n ih =>
      rw [show dhtWriteRows blk idx (n + 1) mn mx ptr =
        dhtWriteRow (dhtWriteRows blk idx n mn mx ptr)
          (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
          (mn.getD (n + 1) 0) (mx.getD (n + 1) 0) (ptr.getD (n + 1) 0) by
        simp [dhtWriteRows, List.range_succ]]
      simp [top_writeRow_length, ih]

private theorem top_writeRows_succ (blk : List UInt8) (idx n : Nat)
    (mn mx ptr : List Nat) :
    dhtWriteRows blk idx (n + 1) mn mx ptr =
      dhtWriteRow (dhtWriteRows blk idx n mn mx ptr)
        (dhtMinAddr idx (n + 1)) (dhtMaxAddr idx (n + 1)) (dhtPtrAddr idx (n + 1))
        (mn.getD (n + 1) 0) (mx.getD (n + 1) 0) (ptr.getD (n + 1) 0) := by
  simp [dhtWriteRows, List.range_succ]

private theorem top_writeRows_eq_of_prefix (blk : List UInt8) (idx n : Nat)
    (mn mx ptr mn' mx' ptr' : List Nat)
    (h : ∀ j, j ≤ n → mn.getD j 0 = mn'.getD j 0 ∧ mx.getD j 0 = mx'.getD j 0 ∧
      ptr.getD j 0 = ptr'.getD j 0) :
    dhtWriteRows blk idx n mn mx ptr = dhtWriteRows blk idx n mn' mx' ptr' := by
  induction n with
  | zero => simp [dhtWriteRows]
  | succ n ih =>
      rw [top_writeRows_succ, top_writeRows_succ]
      rw [ih (fun j hj => h j (by omega))]
      have hv := h (n + 1) (by omega)
      rw [hv.1, hv.2.1, hv.2.2]

private theorem top_writeRow_bits_ne (blk : List UInt8) (idx i j : Nat)
    (hidx : idx < 8) (hi : i ≤ 16) (hj : j < 16) (hlen : blk.length = 3328)
    (mn mx pt : Nat) :
    byteAt (dhtWriteRow blk (dhtMinAddr idx i) (dhtMaxAddr idx i) (dhtPtrAddr idx i) mn mx pt)
      (dhtBitsAddr idx j) = byteAt blk (dhtBitsAddr idx j) := by
  dsimp [dhtWriteRow]
  repeat' rw [top_set_byteAt_ne (blk := _) (base := _) (j := dhtBitsAddr idx j)
    (v := _) (by simp [dhtBitsAddr, hlen]; omega)
    (by simp [dhtBitsAddr, dhtMinAddr, dhtMaxAddr, dhtPtrAddr]; omega)]

/-! ### Local min/max loop induction -/

theorem dht_min_loop_exs_valid (m : Mem) (bd ip off p idx : Nat)
    (bits : List Nat) (blkOrig : List UInt8)
    (hidx : idx < 8)
    (hbitsLt : ∀ j, j < 16 → bits.getD j 0 < 256)
    (hlenOrig : blkOrig.length = 3328)
    (i code k f : Nat) (hif : i + f = 17) (hi1 : 1 ≤ i) (hi17 : i ≤ 17)
    (mn mx ptr mnF mxF ptrF : List Nat)
    (inv : DhtMinInv m bd ip off p idx [] bits blkOrig i code k f mn mx ptr mnF mxF ptrF)
    (hval : dhtBuildValid bits f i code k) :
    ∃ s' codeF kF, ExS Gen.prog inv.s Gen.ni_jpeg_header_dht_loop2 .normal s' ∧
      s'.locals 9 = some (.int dhtI32 17) ∧
      s'.locals 11 = some (.int dhtI32 codeF) ∧
      s'.locals 12 = some (.int dhtU32 kF) ∧
      s'.mem ip = some (dhtWriteRows blkOrig idx 16 mnF mxF ptrF) ∧
      (∀ j, j ≠ ip → s'.mem j = m j) := by
  induction f generalizing i code k mn mx ptr with
  | zero =>
      have hi17eq : i = 17 := by omega
      subst i
      have hEq : (mn, mx, ptr) = (mnF, mxF, ptrF) := by
        simpa [dhtBuildNat] using inv.hbuild
      rcases hEq with ⟨rfl, rfl, rfl⟩
      have hcF : EvE Gen.prog inv.s dhtMinCond (boolVal false) := by
        refine EvE.bin (EvE.var inv.hl9) (EvE.const _) ?_
        rw [bin_i32_le, toInt_i32_small (by omega : 17 < 2147483648),
          toInt_i32_small (by omega : 16 < 2147483648)]
        simp
      have hBodyF : ExS Gen.prog inv.s dhtMinBody .brk inv.s := by
        dsimp [dhtMinBody]
        exact ExS.ite (p := Gen.prog) (s := inv.s) (c := dhtMinCond)
          (a := .seq dhtMinInner dhtShlCode) (b := .brk)
          (vc := boolVal false) (bc := false) (r := .brk) (s' := inv.s)
          hcF (truthy_boolVal false) ExS.brk
      refine ⟨inv.s, code, k, ?_, inv.hl9, inv.hl11, inv.hl12, ?_, inv.hmem⟩
      · change ExS Gen.prog inv.s dhtMinLoop .normal inv.s
        exact ExS.loop_brk (p := Gen.prog) (s := inv.s) (body := dhtMinBody)
          (step := dhtStep) (s1 := inv.s) hBodyF
      · simpa [DhtMinInv.hblk inv] using inv.hinfo
  | succ f ih =>
      have hi16' : i ≤ 16 := by omega
      let bb : Nat := bits.getD (i - 1) 0
      have hbb_lt : bb < 256 := hbitsLt (i - 1) (by omega)
      have hbbmem : byteAt inv.blk (dhtBitsAddr idx (i - 1)) = bb := by
        simpa [bb] using inv.hbitsMem (i - 1) (by omega)
      have hval' := hval
      dsimp [dhtBuildValid] at hval'
      rcases hval' with ⟨hc16le, hk8le, hbbvalid, hb1, hb2, hb3, hb4, hvalNext⟩
      have hbSum : bb + code < 65536 := by omega
      have hbSum' : code + bb < 65536 := by omega
      have hbMul : (code + bb) * 2 < 2147483648 := by omega
      have hbK : k + bb < 4294967296 := by omega
      have hcode2 : code * 2 < 2147483648 := by omega
      have hstep := dht_min_body_step inv.s ip i idx code k bb inv.blk bits mn mx ptr
        inv.hmnlen inv.hmxlen inv.hptrlen inv.hlen inv.hl1 inv.hl9 inv.hl10
        inv.hl11 inv.hl12 inv.hro inv.hinfo hidx hi1 hi16' (by rfl) hbbmem
        (by omega) (by omega) (by omega) (by omega) hbSum' hcode2 hbMul hbK
      let code' : Nat := (dhtStepArrays bb code k mn mx ptr i).1
      let k' : Nat := (dhtStepArrays bb code k mn mx ptr i).2.1
      let mn' : List Nat := (dhtStepArrays bb code k mn mx ptr i).2.2.1
      let mx' : List Nat := (dhtStepArrays bb code k mn mx ptr i).2.2.2.1
      let ptr' : List Nat := (dhtStepArrays bb code k mn mx ptr i).2.2.2.2
      let blk1 : List UInt8 := dhtWriteRow inv.blk (dhtMinAddr idx i) (dhtMaxAddr idx i)
        (dhtPtrAddr idx i) (mn'.getD i 0) (mx'.getD i 0) (ptr'.getD i 0)
      let s1 : State := State.mk
        ((inv.s.locals.upd 11 (.int dhtI32 code')).upd 12 (.int dhtU32 k'))
        (inv.s.mem.upd ip blk1) inv.s.ro
      have hstep1 : ExS Gen.prog inv.s dhtMinBody .normal s1 := by
        simpa [s1, blk1, code', k', mn', mx', ptr', dhtStepArrays] using hstep
      have hl9_1 : s1.locals 9 = some (.int dhtI32 i) := by simpa [s1] using inv.hl9
      let s2 : State := { s1 with locals := s1.locals.upd 9 (.int dhtI32 (i + 1)) }
      have hNext : ExS Gen.prog s1 dhtStep .normal s2 := by
        dsimp [s2]
        exact dht_count_loop_next s1 i hl9_1 (by omega)
      have hpref : dhtWriteRows blkOrig idx (i - 1) mn mx ptr =
          dhtWriteRows blkOrig idx (i - 1) mn' mx' ptr' := by
        apply top_writeRows_eq_of_prefix
        intro j hj
        have hji : j ≠ i := by omega
        have hij : i ≠ j := by omega
        by_cases h0 : bb = 0
        · simp [mn', mx', ptr', dhtStepArrays, h0, List.getD_eq_getElem?_getD,
            List.getElem?_set, hji, hij, inv.hmnlen, inv.hmxlen, inv.hptrlen]
        · simp [mn', mx', ptr', dhtStepArrays, h0, List.getD_eq_getElem?_getD,
            List.getElem?_set, hji, hij, inv.hmnlen, inv.hmxlen, inv.hptrlen]
      have hrows : dhtWriteRows blkOrig idx i mn' mx' ptr' = blk1 := by
        rw [show i = (i - 1) + 1 by omega, top_writeRows_succ]
        rw [← hpref, ← inv.hblk]
        dsimp [blk1]
        rw [show i - 1 + 1 = i by omega]
      have hbits1 : ∀ j, j < 16 → byteAt blk1 (dhtBitsAddr idx j) = bits.getD j 0 := by
        intro j hj
        rw [show byteAt blk1 (dhtBitsAddr idx j) = byteAt inv.blk (dhtBitsAddr idx j) by
          dsimp [blk1]
          exact top_writeRow_bits_ne inv.blk idx i j hidx (by omega) hj inv.hlen
            (mn'.getD i 0) (mx'.getD i 0) (ptr'.getD i 0)]
        exact inv.hbitsMem j hj
      have hbuild' : dhtBuildNat bits f (i + 1) code' k' mn' mx' ptr' = (mnF, mxF, ptrF) := by
        simpa [dhtBuildNat, dhtStepArrays, code', k', mn', mx', ptr', bb] using inv.hbuild
      have hb2bb : (code + bb) * 2 ≤ 65535 := by simpa [bb] using hb2
      have hb4bb : k + bb ≤ 256 := by simpa [bb] using hb4
      have hvalNextbb : dhtBuildValid bits f (i + 1)
          (if bb = 0 then code * 2 else (code + bb) * 2)
          (if bb = 0 then k else k + bb) := by simpa [bb] using hvalNext
      have hcode16' : code' ≤ 65535 := by
        by_cases h0 : bb = 0
        · simpa [code', dhtStepArrays, h0] using hb3
        · simpa [code', dhtStepArrays, h0] using hb2bb
      have hk8' : k' ≤ 256 := by
        by_cases h0 : bb = 0
        · simpa [k', dhtStepArrays, h0] using hk8le
        · simpa [k', dhtStepArrays, h0] using hb4bb
      have hvalNext' : dhtBuildValid bits f (i + 1) code' k' := by
        by_cases h0 : bb = 0
        · simpa [code', k', dhtStepArrays, h0] using hvalNextbb
        · simpa [code', k', dhtStepArrays, h0] using hvalNextbb
      let inv2 : DhtMinInv m bd ip off p idx [] bits blkOrig (i + 1) code' k' f
          mn' mx' ptr' mnF mxF ptrF :=
        { s := s2, blk := blk1
          hro := by simpa [s2, s1] using inv.hro
          hl0 := by simpa [s2, s1] using inv.hl0
          hl1 := by simpa [s2, s1] using inv.hl1
          hl2 := by simpa [s2, s1] using inv.hl2
          hl4 := by simpa [s2, s1] using inv.hl4
          hl9 := by simp [s2, s1]
          hl10 := by simpa [s2, s1] using inv.hl10
          hl11 := by simpa [s2, s1]
          hl12 := by simpa [s2, s1]
          hmem := by intro j hj; simp [s2, s1, Mem.upd, hj, inv.hmem j hj]
          hinfo := by simp [s2, s1, Mem.upd]
          hlen := by simp [blk1, top_writeRow_length, inv.hlen]
          hbitsMem := hbits1
          hblk := by simpa using hrows.symm
          hmnlen := by by_cases h0 : bb = 0 <;> simp [mn', dhtStepArrays, h0, inv.hmnlen]
          hmxlen := by by_cases h0 : bb = 0 <;> simp [mx', dhtStepArrays, h0, inv.hmxlen]
          hptrlen := by by_cases h0 : bb = 0 <;> simp [ptr', dhtStepArrays, h0, inv.hptrlen]
          hcode16 := hcode16'
          hk8 := hk8'
          hbuild := hbuild' }
      obtain ⟨sf, codeF, kF, hsf, hlf9, hlf11, hlf12, hfin, hmemF⟩ :=
        ih (i := i + 1) (code := code') (k := k') (mn := mn') (mx := mx') (ptr := ptr')
          (inv := inv2) (by omega) (by omega) (by omega) hvalNext'
      refine ⟨sf, codeF, kF, ?_, hlf9, hlf11, hlf12, hfin, hmemF⟩
      change ExS Gen.prog inv.s dhtMinLoop .normal sf
      exact ExS.loop_next (p := Gen.prog) (s := inv.s) (body := dhtMinBody) (step := dhtStep)
        (s1 := s1) (s2 := s2) (r := .normal) (o := .normal)
        hstep1 (Or.inl rfl) hNext
          (by change ExS Gen.prog inv2.s dhtMinLoop .normal sf
              simpa [dhtMinLoop_eq, inv2] using hsf)

/-! ### Byte bridges and small evaluation helpers -/

private theorem top_byteAt_drop (d : List UInt8) (off j : Nat) :
    byteAt (d.drop off) j = byteAt d (off + j) := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_drop]

private theorem top_cast_u64_u64 {n : Nat} (hn : n < 18446744073709551616) :
    evalCast dhtU64 (.int dhtU64 n) = .ok (.int dhtU64 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hn]

private theorem top_cast_u8_i32 {n : Nat} (hn : n < 256) :
    evalCast dhtI32 (.int dhtU8 n) = .ok (.int dhtI32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296),
    wrap_i32_ofNat (by omega : n < 2147483648)]

private theorem top_cast_u8_u32 {n : Nat} (hn : n < 256) :
    evalCast dhtU32 (.int dhtU8 n) = .ok (.int dhtU32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

private theorem top_cast_u32_u8 {n : Nat} (hn : n < 256) :
    evalCast dhtU8 (.int dhtU32 n) = .ok (.int dhtU8 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296),
    Nat.mod_eq_of_lt hn]

private theorem top_cast_i32_u8 {n : Nat} (hn : n < 256) :
    evalCast dhtU8 (.int dhtI32 n) = .ok (.int dhtU8 n) := by
  simp [evalCast, IntTy.modulus, toInt_i32_small (by omega : n < 2147483648),
    Nat.mod_eq_of_lt (by omega : n < 4294967296), Nat.mod_eq_of_lt hn]

private theorem top_and15 (x : Nat) : x &&& 15 = x % 16 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 4
  simpa using this

private theorem top_bin_u32_mul {a b : Nat} (h : a * b < 4294967296) :
    evalBin .mul (some dhtU32) (.int dhtU32 a) (.int dhtU32 b) = .ok (.int dhtU32 (a * b)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, h]

private theorem top_bin_u32_add {a b : Nat} (h : a + b < 4294967296) :
    evalBin .add (some dhtU32) (.int dhtU32 a) (.int dhtU32 b) = .ok (.int dhtU32 (a + b)) :=
  bin_u32_add a b h

private theorem top_dhtCount_le (d : List UInt8) (base n : Nat) :
    dhtCount d base n ≤ n * 255 := by
  induction n with
  | zero => simp [dhtCount]
  | succ n ih =>
      rw [dhtCount_succ]
      have hb := byteAt_lt d (base + n)
      omega

private theorem top_dhtSegBits_get (d : List UInt8) (off p j : Nat) (hj : j < 16) :
    (dhtSegBits d off p).getD j 0 = byteAt d (off + p + 1 + j) := by
  unfold dhtSegBits
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_map]
  have hget : (List.range 16)[j]? = some j := by
    rw [List.getElem?_eq_getElem (by simp [hj])]
    simp
  rw [hget]
  simp only [Option.map_some, Option.getD_some]

/-! ### Length preservation for the abstract spec block -/

private theorem top_dhtBitsWrite_length (blk : List UInt8) (d : List UInt8) (idx base : Nat) :
    (dhtBitsWrite blk d idx base).length = 3328 := by
  simp [dhtBitsWrite]

private theorem top_dhtValsWrite_length (blk : List UInt8) (d : List UInt8) (idx base count : Nat) :
    (dhtValsWrite blk d idx base count).length = 3328 := by
  simp [dhtValsWrite]

private theorem top_dhtMinWrite_length (blk : List UInt8) (idx : Nat) (bits : List Nat) :
    (dhtMinWrite blk idx bits).length = blk.length := by
  simp [dhtMinWrite, top_writeRows_length]

private theorem top_dhtFinalBlock_length (blk : List UInt8) (idx : Nat) :
    (dhtFinalBlock blk idx).length = blk.length := by
  simp [dhtFinalBlock]

private theorem top_dhtSpecSeg_length (blk : List UInt8) (d : List UInt8) (seg : DhtSegInfo) :
    (dhtSpecSeg blk d seg).length = 3328 := by
  simp [dhtSpecSeg, top_dhtFinalBlock_length, top_dhtMinWrite_length,
    top_dhtValsWrite_length, top_dhtBitsWrite_length]

private theorem top_dhtSpecApply_length (blk : List UInt8) (d : List UInt8)
    (infos : List DhtSegInfo) (hlen : blk.length = 3328) :
    (dhtSpecApply blk d infos).length = 3328 := by
  induction infos with
  | nil => simpa [dhtSpecApply] using hlen
  | cons seg infos ih =>
      simp [dhtSpecApply, top_dhtSpecSeg_length, ih]

private def dhtBaseState (bd ip off sdl : Nat) (m : Mem) : State :=
  ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .ptr ip 0, .int dhtU64 off, .int dhtU64 sdl], m, false⟩

end NANO.C.Proofs
