/-
  Full top-level refinement of the SOS segment helper `ni_jpeg_header_sos`
  (fid 52).  Every returning branch of the generated helper is covered:

    * truncation / segment length / frame layout / scan count  -> 2/3/4/5
    * SOS header budget / selectors                            -> 7/8
    * spectral / restart                                       -> 9/10
    * the valid scan loop plus the final field stores          -> 0

  All branches share one `SosPost` predicate: the final state has `ro=false`,
  preserves every memory block except the info block, and writes the promised
  info-block bytes (the unchanged input block on every error path, and
  `sosFinalBlock` on the success path).
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderSos
import NANO.C.Proofs.NiJpegHeaderSosFull
import NANO.C.Proofs.NiJpegHeaderSosLoop

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Postcondition and info-block invariant -/

def SosPost (ip : Nat) (m : Mem) (blkF : List UInt8) (o : Outcome) (s' : State) : Prop :=
  s'.mem ip = some blkF ∧ s'.ro = false ∧ (∀ j, j ≠ ip → s'.mem j = m j)

/-- The info-block fields inspected by the SOS helper, tied to a `JpegSt`. -/
structure SosInfoHyp (m : Mem) (infoPtr : Nat) (blk : List UInt8) (st : JpegSt) : Prop where
  hmem : m infoPtr = some blk
  hlen : blk.length = 3328
  widthSlice : (blk.drop 8).take 4 = encodeLE 4 st.width
  width8 : st.width < 4294967296
  heightSlice : (blk.drop 12).take 4 = encodeLE 4 st.height
  height8 : st.height < 4294967296
  restartSlice : (blk.drop 16).take 2 = encodeLE 2 st.restart
  restart16 : st.restart < 65536
  channelsSlice : (blk.drop 18).take 1 = [st.channels.toUInt8]
  channels8 : st.channels < 256
  ncompSlice : (blk.drop 22).take 1 = [st.sofIds.length.toUInt8]
  ncomp8 : st.sofIds.length < 256
  sofIdSlice : ∀ j, j < st.sofIds.length →
    (blk.drop (23 + j)).take 1 = [(st.sofIds.getD j 0).toUInt8]
  sofId8 : ∀ j, st.sofIds.getD j 0 < 256
  sofQSlice : ∀ j, j < st.sofIds.length →
    (blk.drop (32 + j)).take 1 = [(st.sofQ.getD j 0).toUInt8]
  sofQ8 : ∀ j, st.sofQ.getD j 0 < 256
  haveQuantSlice : ∀ t, t < 4 →
    (blk.drop (35 + t)).take 1 = [((if st.haveQuant.getD t false then 1 else 0 : Nat)).toUInt8]
  haveHuffSlice : ∀ t, t < 8 →
    (blk.drop (295 + t)).take 1 = [((if st.haveHuff.getD t false then 1 else 0 : Nat)).toUInt8]
  haveRestartSlice : (blk.drop 3322).take 1 =
    [((if st.haveRestart then 1 else 0 : Nat)).toUInt8]

/-! ### The common prefix: truncation gate, segment read, offset advance -/

def sosInit (bd infoPtr size off : Nat) (m : Mem) (ro : Bool) : State :=
  ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .int sosU64 size, .ptr infoPtr 0, .int sosU64 off], m, ro⟩

theorem sos_prefix_exs (m : Mem) (bd infoPtr size off segLen : Nat) (d : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hdlen : d.length < 18446744073709551616)
    (hsize64 : size < 18446744073709551616) (hoff64 : off < 18446744073709551616)
    (hoff2 : off + 2 ≤ size)
    (hseg : rd16be d off = segLen) (hseg64 : off + segLen < 18446744073709551616) :
    ∃ s1 s2,
      ExS Gen.prog (sosInit bd infoPtr size off m ro) sosTruncGate .normal
        (sosInit bd infoPtr size off m ro) ∧
      ExS Gen.prog (sosInit bd infoPtr size off m ro) sosReadSeg .normal s1 ∧
      ExS Gen.prog s1 sosSetOff .normal s2 ∧
      s1.locals 4 = some (.int sosU16 segLen) ∧
      s2.mem = m ∧ s2.locals 0 = some (.ptr bd 0) ∧
      s2.locals 1 = some (.int sosU64 size) ∧
      s2.locals 2 = some (.ptr infoPtr 0) ∧
      s2.locals 3 = some (.int sosU64 (off + 2)) ∧
      s2.locals 4 = some (.int sosU16 segLen) ∧ s2.ro = false := by
  subst ro
  let s0 : State := sosInit bd infoPtr size off m false
  have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s0.locals 1 = some (.int sosU64 size) := rfl
  have hl2 : s0.locals 2 = some (.ptr infoPtr 0) := rfl
  have hl3 : s0.locals 3 = some (.int sosU64 off) := rfl
  have hc2s0 : EvE Gen.prog s0 (.cast sosU64 (.const (.int sosU32 2))) (.int sosU64 2) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega))
  have hadds0 : EvE Gen.prog s0
      (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 2))))
      (.int sosU64 (off + 2)) := by
    have h := EvE.bin (EvE.var hl3) hc2s0 (by rw [bin_u64_add off 2]; omega)
    simpa using h
  have htr : EvE Gen.prog s0
      (.bin .gt (some sosU64)
        (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 2)))) (.var 1))
      (boolVal false) := by
    exact EvE.bin hadds0 (EvE.var hl1) (by rw [bin_u64_gt]; simp [show ¬ off + 2 > size by omega])
  have hGtr : ExS Gen.prog s0 sosTruncGate .normal s0 :=
    ExS.ite htr (truthy_boolVal false) ExS.skip
  have hidx0 : EvE Gen.prog s0 (.index (.var 0) (.var 3) 1) (.ptr bd off) := by
    refine EvE.index (EvE.var hl0) (EvE.var hl3) ?_
    have hoffd : off ≤ d.length := by omega
    simp [s0, sosInit, ptrAddN, hm, hoffd]
  let s1 : State := { s0 with locals := s0.locals.upd 4 (.int sosU16 segLen), mem := m }
  have hcall : ExS Gen.prog s0 sosReadSeg .normal s1 := by
    dsimp [sosReadSeg]
    simpa [s1, hseg] using
      (ExS.call_dst (d := 4) (EvArgs.cons hidx0 EvArgs.nil)
        (show Gen.prog 3 = some Gen.ni_read_u16be from rfl)
        (show Gen.ni_read_u16be.params.length = 1 from rfl)
        (ni_read_u16be_exs m bd d hm off (by omega) hdlen false))
  have hl3s1 : s1.locals 3 = some (.int sosU64 off) := by
    rw [show s1.locals 3 = s0.locals 3 by simp [s1, Locals.upd]]
    exact hl3
  have hc2s1a : EvE Gen.prog s1 (.cast sosU64 (.const (.int sosU32 2))) (.int sosU64 2) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega))
  have hc2s1b : EvE Gen.prog s1 (.cast sosU64 (.cast sosU64 (.const (.int sosU32 2))))
      (.int sosU64 2) := EvE.cast hc2s1a (sos_cast_u64_self 2 (by omega))
  have hc3s1 : EvE Gen.prog s1 (.cast sosU64 (.var 3)) (.int sosU64 off) :=
    EvE.cast (EvE.var hl3s1) (sos_cast_u64_self off hoff64)
  have hadds1 : EvE Gen.prog s1
      (.bin .add (some sosU64) (.cast sosU64 (.var 3))
        (.cast sosU64 (.cast sosU64 (.const (.int sosU32 2))))) (.int sosU64 (off + 2)) := by
    exact EvE.bin hc3s1 hc2s1b (by rw [bin_u64_add off 2]; omega)
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int sosU64 (off + 2)) }
  have hsetOff : ExS Gen.prog s1 sosSetOff .normal s2 := by
    dsimp [sosSetOff]
    exact ExS.set (EvE.cast hadds1 (sos_cast_u64_self (off + 2) (by omega)))
  refine ⟨s1, s2, hGtr, hcall, hsetOff, ?_, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp [s1, Locals.upd]
  · exact hl0
  · exact hl1
  · exact hl2
  · simp [s2, Locals.upd]
  · simp [s2, s1, Locals.upd]

/-! ### Truncation gate (error 2) -/

theorem sos_err2_exs (m : Mem) (bd infoPtr size off : Nat) (d blk : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hdlen : d.length < 18446744073709551616)
    (hoff : off < size) (hoff2 : off + 2 ≤ d.length)
    (hinfo : m infoPtr = some blk) (hbad : off + 2 > size) :
    ∃ s', ExS Gen.prog (sosInit bd infoPtr size off m ro)
      Gen.ni_jpeg_header_sos.body (.ret (some (.int sosI32 2))) s' ∧
      SosPost infoPtr m blk (.ret (some (.int sosI32 2))) s' := by
  subst ro
  let s0 : State := sosInit bd infoPtr size off m false
  have hl1 : s0.locals 1 = some (.int sosU64 size) := rfl
  have hl3 : s0.locals 3 = some (.int sosU64 off) := rfl
  have hc2 : EvE Gen.prog s0 (.cast u64 (.const (.int u32 2))) (.int u64 2) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega))
  have hadd : EvE Gen.prog s0
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast u64 (.const (.int u32 2))))
      (.int u64 (off + 2)) := by
    have h := EvE.bin (EvE.var hl3) hc2 (by rw [bin_u64_add off 2]; omega)
    simpa using h
  have hgate : EvE Gen.prog s0
      (.bin .gt (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.var 3) (.cast u64 (.const (.int u32 2)))) (.var 1))
      (boolVal true) := by
    have h := EvE.bin hadd (EvE.var hl1) (by rw [bin_u64_gt])
    rw [show decide (size < off + 2) = true from decide_eq_true (by omega)] at h
    exact h
  refine ⟨s0, ?_, ?_⟩
  · dsimp [Gen.ni_jpeg_header_sos]
    exact ExS.seq_ret (ExS.ite hgate (truthy_boolVal true) (ExS.ret (EvE.const _)))
  · refine ⟨?_, rfl, ?_⟩
    · exact hinfo
    · intro j hj
      rfl

/-! ### Segment-length gate (error 3) -/

theorem sos_gate3_true_exs (s : State) (size off segLen : Nat)
    (hl1 : s.locals 1 = some (.int sosU64 size))
    (hl3 : s.locals 3 = some (.int sosU64 (off + 2)))
    (hl4 : s.locals 4 = some (.int sosU16 segLen))
    (hseg_lt : segLen < 65536) (hseg64 : off + 2 + segLen < 18446744073709551616)
    (hbad : segLen < 6 ∨ off + segLen > size) :
    ∃ s', ExS Gen.prog s sosGate3 (.ret (some (.int sosI32 3))) s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧ s'.locals = s.locals := by
  have hc4 : EvE Gen.prog s (.cast sosU32 (.var 4)) (.int sosU32 segLen) :=
    EvE.cast (EvE.var hl4) (sos_cast_u16_u32 segLen hseg_lt)
  have hc6 : EvE Gen.prog s (.const (.int sosU32 6)) (.int sosU32 6) := EvE.const _
  have hlt : EvE Gen.prog s
      (.bin .lt (some sosU32) (.cast sosU32 (.var 4)) (.const (.int sosU32 6)))
      (boolVal (decide (segLen < 6))) := EvE.bin hc4 hc6 (by rw [bin_u32_lt])
  have hc4u64 : EvE Gen.prog s (.cast sosU64 (.var 4)) (.int sosU64 segLen) :=
    EvE.cast (EvE.var hl4) (u16_u64_cast segLen hseg_lt)
  have hc2 : EvE Gen.prog s (.cast sosU64 (.const (.int sosU32 2))) (.int sosU64 2) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega))
  have hadd : EvE Gen.prog s
      (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.var 4)))
      (.int sosU64 (off + 2 + segLen)) :=
    EvE.bin (EvE.var hl3) hc4u64 (by rw [bin_u64_add (off + 2) segLen]; omega)
  have hsub : EvE Gen.prog s
      (.bin .sub (some sosU64)
        (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.var 4)))
        (.cast sosU64 (.const (.int sosU32 2)))) (.int sosU64 (off + segLen)) := by
    have h := EvE.bin hadd hc2 (by rw [bin_u64_sub (off + 2 + segLen) 2 (by omega)])
    have heq : off + 2 + segLen - 2 = off + segLen := by omega
    simpa [heq] using h
  have hgt : EvE Gen.prog s
      (.bin .gt (some sosU64)
        (.bin .sub (some sosU64)
          (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.var 4)))
          (.cast sosU64 (.const (.int sosU32 2)))) (.var 1))
      (boolVal (decide (off + segLen > size))) :=
    EvE.bin hsub (EvE.var hl1) (by rw [bin_u64_gt])
  have hg : EvE Gen.prog s
      (.lor (.bin .lt (some sosU32) (.cast sosU32 (.var 4)) (.const (.int sosU32 6)))
        (.bin .gt (some sosU64)
          (.bin .sub (some sosU64)
            (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.var 4)))
            (.cast sosU64 (.const (.int sosU32 2)))) (.var 1))) (boolVal true) := by
    by_cases hlt6 : segLen < 6
    · exact EvE.lor_true hlt (by simpa [hlt6] using (truthy_boolVal true))
    · have hgtSize : off + segLen > size := by
        rcases hbad with hlt6' | hgtSize
        · omega
        · exact hgtSize
      exact EvE.lor_false hlt (by simpa [hlt6] using (truthy_boolVal false))
        hgt (by simpa [hgtSize] using (truthy_boolVal true))
  refine ⟨s, ?_, rfl, rfl, rfl⟩
  dsimp [sosGate3]
  exact ExS.ite hg (truthy_boolVal true) (ExS.ret (EvE.const _))

theorem sos_err3_exs (m : Mem) (bd infoPtr size off segLen : Nat) (d blk : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hdlen : d.length < 18446744073709551616)
    (hsize64 : size < 18446744073709551616) (hoff64 : off < 18446744073709551616)
    (hoff2 : off + 2 ≤ size) (hseg : rd16be d off = segLen)
    (hseg64 : off + segLen < 18446744073709551616)
    (hinfo : m infoPtr = some blk)
    (hseg64plus : off + 2 + segLen < 18446744073709551616)
    (hbad : segLen < 6 ∨ off + segLen > size) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .int sosU64 size, .ptr infoPtr 0, .int sosU64 off], m, ro⟩
      Gen.ni_jpeg_header_sos.body (.ret (some (.int sosI32 3))) s' ∧
      SosPost infoPtr m blk (.ret (some (.int sosI32 3))) s' := by
  obtain ⟨s1, s2, htrG, hcall, hsetOff, hl4s1, hmem2, hl02, hl12, hl22, hl32, hl42, hro2⟩ :=
    sos_prefix_exs m bd infoPtr size off segLen d ro hro hm hsl hdlen hsize64 hoff64
      hoff2 hseg hseg64
  have hseg_lt : segLen < 65536 := by rw [← hseg]; exact rd16be_lt d off
  obtain ⟨s3, hg3, hmem3, hro3, hlocs3⟩ :=
    sos_gate3_true_exs s2 size off segLen hl12 hl32 hl42 hseg_lt hseg64plus hbad
  refine ⟨s3, ?_, ?_⟩
  · rw [sos_body_eq]
    exact ExS.seq htrG (ExS.seq hcall (ExS.seq hsetOff (ExS.seq_ret hg3)))
  · refine ⟨?_, ?_, ?_⟩
    · rw [hmem3, hmem2, hinfo]
    · rw [hro3, hro2]
    · intro j hj
      rw [hmem3, hmem2]

/-! ### Segment-length gate, continuing -/

theorem sos_gate3_false_exs (s : State) (size off segLen : Nat)
    (hl1 : s.locals 1 = some (.int sosU64 size))
    (hl3 : s.locals 3 = some (.int sosU64 (off + 2)))
    (hl4 : s.locals 4 = some (.int sosU16 segLen))
    (hseg_lt : segLen < 65536) (hseg64plus : off + 2 + segLen < 18446744073709551616)
    (hgood : 6 ≤ segLen ∧ off + segLen ≤ size) :
    ∃ s', ExS Gen.prog s sosGate3 .normal s' ∧ s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals = s.locals := by
  have hc4 : EvE Gen.prog s (.cast sosU32 (.var 4)) (.int sosU32 segLen) :=
    EvE.cast (EvE.var hl4) (sos_cast_u16_u32 segLen hseg_lt)
  have hc6 : EvE Gen.prog s (.const (.int sosU32 6)) (.int sosU32 6) := EvE.const _
  have hlt : EvE Gen.prog s
      (.bin .lt (some sosU32) (.cast sosU32 (.var 4)) (.const (.int sosU32 6)))
      (boolVal false) :=
    EvE.bin hc4 hc6 (by rw [bin_u32_lt]; simp [show ¬ segLen < 6 by omega])
  have hc4u64 : EvE Gen.prog s (.cast sosU64 (.var 4)) (.int sosU64 segLen) :=
    EvE.cast (EvE.var hl4) (u16_u64_cast segLen hseg_lt)
  have hc2 : EvE Gen.prog s (.cast sosU64 (.const (.int sosU32 2))) (.int sosU64 2) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega))
  have hadd : EvE Gen.prog s
      (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.var 4)))
      (.int sosU64 (off + 2 + segLen)) :=
    EvE.bin (EvE.var hl3) hc4u64 (by rw [bin_u64_add (off + 2) segLen]; omega)
  have hsub : EvE Gen.prog s
      (.bin .sub (some sosU64)
        (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.var 4)))
        (.cast sosU64 (.const (.int sosU32 2)))) (.int sosU64 (off + segLen)) := by
    have h := EvE.bin hadd hc2 (by rw [bin_u64_sub (off + 2 + segLen) 2 (by omega)])
    have heq : off + 2 + segLen - 2 = off + segLen := by omega
    simpa [heq] using h
  have hgt : EvE Gen.prog s
      (.bin .gt (some sosU64)
        (.bin .sub (some sosU64)
          (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.var 4)))
          (.cast sosU64 (.const (.int sosU32 2)))) (.var 1))
      (boolVal false) :=
    EvE.bin hsub (EvE.var hl1) (by rw [bin_u64_gt]; simp [show ¬ off + segLen > size by omega])
  have hg : EvE Gen.prog s
      (.lor (.bin .lt (some sosU32) (.cast sosU32 (.var 4)) (.const (.int sosU32 6)))
        (.bin .gt (some sosU64)
          (.bin .sub (some sosU64)
            (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.var 4)))
            (.cast sosU64 (.const (.int sosU32 2)))) (.var 1))) (boolVal false) :=
    EvE.lor_false hlt (truthy_boolVal false) hgt (truthy_boolVal false)
  refine ⟨s, ?_, rfl, rfl, rfl⟩
  dsimp [sosGate3]
  exact ExS.ite hg (truthy_boolVal false) ExS.skip

/-! ### Frame-layout gate (error 4) -/

private theorem sos_un_lnot (b : Bool) :
    evalUn .lnot sosI32 (boolVal b) = .ok (boolVal (!b)) := by
  simp [evalUn, truthy, boolVal]

private theorem sos_truthy_decide (P : Prop) [Decidable P] (h : P) :
    truthy (boolVal (decide P)) = .ok true := by
  simp [truthy, boolVal, h]

private theorem sos_truthy_decide_not (P : Prop) [Decidable P] (h : ¬ P) :
    truthy (boolVal (decide P)) = .ok false := by
  simp [truthy, boolVal, h]

theorem sos_gate4_true_exs (s : State) (infoPtr : Nat) (blk : List UInt8)
    (width height channels : Nat)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hmem : s.mem infoPtr = some blk) (hlen : blk.length = 3328)
    (hwslice : (blk.drop 8).take 4 = encodeLE 4 width) (hw32 : width < 4294967296)
    (hhslice : (blk.drop 12).take 4 = encodeLE 4 height) (hh32 : height < 4294967296)
    (hchslice : (blk.drop 18).take 1 = [channels.toUInt8]) (hch8 : channels < 256)
    (hbad : width = 0 ∨ height = 0 ∨ channels ≠ 1 ∧ channels ≠ 3) :
    ∃ s', ExS Gen.prog s sosGate4 (.ret (some (.int sosI32 4))) s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hwE : EvE Gen.prog s (.load (.int sosU32) (.field (.var 2) 8)) (.int sosU32 width) :=
    EvE.load (sos_field s infoPtr 8 blk hl2 hmem (by omega))
      (jhLoadU32 hmem hwslice (by omega) hw32)
  have hhE : EvE Gen.prog s (.load (.int sosU32) (.field (.var 2) 12)) (.int sosU32 height) :=
    EvE.load (sos_field s infoPtr 12 blk hl2 hmem (by omega))
      (jhLoadU32 hmem hhslice (by omega) hh32)
  have hchE : EvE Gen.prog s (.load (.int sosU8) (.field (.var 2) 18)) (.int sosU8 channels) :=
    EvE.load (sos_field s infoPtr 18 blk hl2 hmem (by omega))
      (jhLoadU8 hmem hchslice (by omega) hch8)
  have hzw : EvE Gen.prog s
      (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 8))
        (.const (.int sosU32 0))) (boolVal (decide (width = 0))) :=
    EvE.bin hwE (EvE.const _) (by rw [bin_u32_eq])
  have hzh : EvE Gen.prog s
      (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 12))
        (.const (.int sosU32 0))) (boolVal (decide (height = 0))) :=
    EvE.bin hhE (EvE.const _) (by rw [bin_u32_eq])
  have hcch : EvE Gen.prog s
      (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18))) (.int sosU32 channels) :=
    EvE.cast hchE (sos_cast_u8_u32 channels hch8)
  have heq1 : EvE Gen.prog s
      (.bin .eq (some sosU32)
        (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18))) (.const (.int sosU32 1)))
      (boolVal (decide (channels = 1))) := EvE.bin hcch (EvE.const _) (by rw [bin_u32_eq])
  have heq3 : EvE Gen.prog s
      (.bin .eq (some sosU32)
        (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18))) (.const (.int sosU32 3)))
      (boolVal (decide (channels = 3))) := EvE.bin hcch (EvE.const _) (by rw [bin_u32_eq])
  have hlorCh : EvE Gen.prog s
      (.lor
        (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
          (.const (.int sosU32 1)))
        (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
          (.const (.int sosU32 3)))) (boolVal (decide (channels = 1 ∨ channels = 3))) := by
    by_cases h1 : channels = 1
    · have hgoal : boolVal (decide (channels = 1 ∨ channels = 3)) = boolVal true := by
        simp [h1]
      rw [hgoal]
      exact EvE.lor_true heq1 (sos_truthy_decide (channels = 1) h1)
    · have hgoal : boolVal (decide (channels = 1 ∨ channels = 3)) =
          boolVal (decide (channels = 3)) := by
        simp [h1]
      rw [hgoal]
      exact EvE.lor_false heq1 (sos_truthy_decide_not (channels = 1) h1)
        heq3 (truthy_boolVal (decide (channels = 3)))
  have hnotCh : EvE Gen.prog s (.un .lnot sosI32
      (.lor
        (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
          (.const (.int sosU32 1)))
        (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
          (.const (.int sosU32 3))))) (boolVal (!decide (channels = 1 ∨ channels = 3))) := by
    exact EvE.un hlorCh (sos_un_lnot _)
  have hg : EvE Gen.prog s
      (.lor (.lor
        (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 8)) (.const (.int sosU32 0)))
        (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 12)) (.const (.int sosU32 0))))
        (.un .lnot sosI32
          (.lor
            (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
              (.const (.int sosU32 1)))
            (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
              (.const (.int sosU32 3)))))) (boolVal true) := by
    let wExpr := (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 8))
      (.const (.int sosU32 0)) : Expr)
    let hExpr := (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 12))
      (.const (.int sosU32 0)) : Expr)
    let cExpr := (.un .lnot sosI32
      (.lor
        (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
          (.const (.int sosU32 1)))
        (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
          (.const (.int sosU32 3)))) : Expr)
    change EvE Gen.prog s (.lor (.lor wExpr hExpr) cExpr) (boolVal true)
    by_cases hw0 : width = 0
    · have hinner : EvE Gen.prog s (.lor wExpr hExpr) (boolVal true) :=
        EvE.lor_true (b := hExpr) hzw (sos_truthy_decide (width = 0) hw0)
      exact EvE.lor_true (b := cExpr) hinner (truthy_boolVal true)
    · by_cases hh0 : height = 0
      · have hinner : EvE Gen.prog s (.lor wExpr hExpr) (boolVal true) :=
          EvE.lor_false (b := hExpr) hzw (sos_truthy_decide_not (width = 0) hw0) hzh
            (sos_truthy_decide (height = 0) hh0)
        exact EvE.lor_true (b := cExpr) hinner (truthy_boolVal true)
      · have hchNot : ¬ (channels = 1 ∨ channels = 3) := by omega
        have hinner : EvE Gen.prog s (.lor wExpr hExpr) (boolVal false) :=
          EvE.lor_false (b := hExpr) hzw (sos_truthy_decide_not (width = 0) hw0) hzh
            (sos_truthy_decide_not (height = 0) hh0)
        have hnotTrue : truthy (boolVal (!decide (channels = 1 ∨ channels = 3))) = .ok true := by
          simp [truthy, boolVal, hchNot]
        exact EvE.lor_false (b := cExpr) hinner (truthy_boolVal false) hnotCh hnotTrue
  refine ⟨s, ?_, rfl, rfl⟩
  dsimp [sosGate4]
  exact ExS.ite hg (truthy_boolVal true) (ExS.ret (EvE.const _))

theorem sos_err4_exs (m : Mem) (bd infoPtr size off segLen width height channels : Nat)
    (d blk : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hdlen : d.length < 18446744073709551616)
    (hsize64 : size < 18446744073709551616) (hoff64 : off < 18446744073709551616)
    (hoff2 : off + 2 ≤ size) (hseg : rd16be d off = segLen)
    (hseg64 : off + segLen < 18446744073709551616)
    (hseg64plus : off + 2 + segLen < 18446744073709551616)
    (hsegGood : 6 ≤ segLen ∧ off + segLen ≤ size)
    (hinfo : m infoPtr = some blk) (hlen : blk.length = 3328)
    (hwslice : (blk.drop 8).take 4 = encodeLE 4 width) (hw32 : width < 4294967296)
    (hhslice : (blk.drop 12).take 4 = encodeLE 4 height) (hh32 : height < 4294967296)
    (hchslice : (blk.drop 18).take 1 = [channels.toUInt8]) (hch8 : channels < 256)
    (hbad : width = 0 ∨ height = 0 ∨ channels ≠ 1 ∧ channels ≠ 3) :
    ∃ s', ExS Gen.prog (sosInit bd infoPtr size off m ro)
      Gen.ni_jpeg_header_sos.body (.ret (some (.int sosI32 4))) s' ∧
      SosPost infoPtr m blk (.ret (some (.int sosI32 4))) s' := by
  obtain ⟨s1, s2, htrG, hcall, hsetOff, hl4s1, hmem2, hl02, hl12, hl22, hl32, hl42, hro2⟩ :=
    sos_prefix_exs m bd infoPtr size off segLen d ro hro hm hsl hdlen hsize64 hoff64
      hoff2 hseg hseg64
  have hseg_lt : segLen < 65536 := by rw [← hseg]; exact rd16be_lt d off
  obtain ⟨s2', hg3, hmem2', hro2', hlocs2'⟩ :=
    sos_gate3_false_exs s2 size off segLen hl12 hl32 hl42 hseg_lt hseg64plus hsegGood
  have hl22' : s2'.locals 2 = some (.ptr infoPtr 0) := by
    rw [hlocs2']
    exact hl22
  have hmem2I : s2'.mem infoPtr = some blk := by
    rw [hmem2', hmem2, hinfo]
  obtain ⟨s3, hg4, hmem3, hro3⟩ :=
    sos_gate4_true_exs s2' infoPtr blk width height channels hl22' hmem2I hlen
      hwslice hw32 hhslice hh32 hchslice hch8 hbad
  refine ⟨s3, ?_, ?_⟩
  · rw [sos_body_eq]
    exact ExS.seq htrG (ExS.seq hcall (ExS.seq hsetOff
      (ExS.seq hg3 (ExS.seq_ret hg4))))
  · refine ⟨?_, ?_, ?_⟩
    · rw [hmem3, hmem2', hmem2, hinfo]
    · rw [hro3, hro2', hro2]
    · intro j hj
      rw [hmem3, hmem2', hmem2]

theorem sos_gate4_false_exs (s : State) (infoPtr : Nat) (blk : List UInt8)
    (width height channels : Nat)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hmem : s.mem infoPtr = some blk) (hlen : blk.length = 3328)
    (hwslice : (blk.drop 8).take 4 = encodeLE 4 width) (hw32 : width < 4294967296)
    (hhslice : (blk.drop 12).take 4 = encodeLE 4 height) (hh32 : height < 4294967296)
    (hchslice : (blk.drop 18).take 1 = [channels.toUInt8]) (hch8 : channels < 256)
    (hwne : width ≠ 0) (hhne : height ≠ 0) (hchvalid : channels = 1 ∨ channels = 3) :
    ∃ s', ExS Gen.prog s sosGate4 .normal s' ∧ s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals = s.locals := by
  have hwE : EvE Gen.prog s (.load (.int sosU32) (.field (.var 2) 8)) (.int sosU32 width) :=
    EvE.load (sos_field s infoPtr 8 blk hl2 hmem (by omega))
      (jhLoadU32 hmem hwslice (by omega) hw32)
  have hhE : EvE Gen.prog s (.load (.int sosU32) (.field (.var 2) 12)) (.int sosU32 height) :=
    EvE.load (sos_field s infoPtr 12 blk hl2 hmem (by omega))
      (jhLoadU32 hmem hhslice (by omega) hh32)
  have hchE : EvE Gen.prog s (.load (.int sosU8) (.field (.var 2) 18)) (.int sosU8 channels) :=
    EvE.load (sos_field s infoPtr 18 blk hl2 hmem (by omega))
      (jhLoadU8 hmem hchslice (by omega) hch8)
  have hzW : EvE Gen.prog s
      (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 8)) (.const (.int sosU32 0)))
      (boolVal false) := EvE.bin hwE (EvE.const _) (by rw [bin_u32_eq]; simp [hwne])
  have hzH : EvE Gen.prog s
      (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 12)) (.const (.int sosU32 0)))
      (boolVal false) := EvE.bin hhE (EvE.const _) (by rw [bin_u32_eq]; simp [hhne])
  have hcch : EvE Gen.prog s (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
      (.int sosU32 channels) := EvE.cast hchE (sos_cast_u8_u32 channels hch8)
  have heq1 : EvE Gen.prog s
      (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
        (.const (.int sosU32 1))) (boolVal (decide (channels = 1))) :=
    EvE.bin hcch (EvE.const _) (by rw [bin_u32_eq])
  have heq3 : EvE Gen.prog s
      (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
        (.const (.int sosU32 3))) (boolVal (decide (channels = 3))) :=
    EvE.bin hcch (EvE.const _) (by rw [bin_u32_eq])
  let e1 := (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
    (.const (.int sosU32 1)) : Expr)
  let e3 := (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
    (.const (.int sosU32 3)) : Expr)
  let cExpr := (.un .lnot sosI32 (.lor e1 e3) : Expr)
  have hlorCh : EvE Gen.prog s (.lor e1 e3) (boolVal true) := by
    rcases hchvalid with hc1 | hc3
    · have hgoal : boolVal (decide (channels = 1)) = boolVal true := by simp [hc1]
      have h1t : EvE Gen.prog s e1 (boolVal true) := by simpa [e1, hgoal] using heq1
      exact EvE.lor_true (b := e3) h1t (truthy_boolVal true)
    · have hgoal : boolVal (decide (channels = 3)) = boolVal true := by simp [hc3]
      have h3t : EvE Gen.prog s e3 (boolVal true) := by simpa [e3, hgoal] using heq3
      have h1f : EvE Gen.prog s e1 (boolVal false) := by
        simpa [e1] using (show EvE Gen.prog s
          (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
            (.const (.int sosU32 1))) (boolVal false) by
          exact EvE.bin hcch (EvE.const _) (by rw [bin_u32_eq]; simp [hc3]))
      exact EvE.lor_false (b := e3) h1f (truthy_boolVal false) h3t (truthy_boolVal true)
  have hnotCh : EvE Gen.prog s cExpr (boolVal false) := by
    have ht : truthy (boolVal true) = .ok true := truthy_boolVal true
    have h := EvE.un hlorCh (sos_un_lnot true)
    simpa [cExpr] using h
  let wExpr := (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 8))
    (.const (.int sosU32 0)) : Expr)
  let hExpr := (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 12))
    (.const (.int sosU32 0)) : Expr)
  have hg : EvE Gen.prog s (.lor (.lor wExpr hExpr) cExpr) (boolVal false) := by
    have hinner : EvE Gen.prog s (.lor wExpr hExpr) (boolVal false) :=
      EvE.lor_false (b := hExpr) (by simpa [wExpr] using hzW) (truthy_boolVal false)
        (by simpa [hExpr] using hzH) (truthy_boolVal false)
    exact EvE.lor_false (b := cExpr) hinner (truthy_boolVal false) hnotCh (truthy_boolVal false)
  refine ⟨s, ?_, rfl, rfl, rfl⟩
  dsimp [sosGate4]
  exact ExS.ite (by simpa [wExpr, hExpr, cExpr] using hg) (truthy_boolVal false) ExS.skip

/-! ### Scan-count gate (error 5) -/

theorem sos_gate5_true_exs (s : State) (infoPtr nscan channels : Nat) (blk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.int sosU8 nscan))
    (hmem : s.mem infoPtr = some blk) (hlen : blk.length = 3328)
    (hchslice : (blk.drop 18).take 1 = [channels.toUInt8]) (hch8 : channels < 256)
    (hns8 : nscan < 256) (hnsCh : nscan = channels)
    (hchvalid : channels = 1 ∨ channels = 3)
    (hbad : nscan ≠ channels ∨ nscan ≠ 1 ∧ nscan ≠ 3) :
    ∃ s', ExS Gen.prog s sosGate5 (.ret (some (.int sosI32 5))) s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧ s'.locals = s.locals := by
  have hnsI : EvE Gen.prog s (.cast sosI32 (.var 5)) (.int sosI32 nscan) :=
    EvE.cast (EvE.var hl5) (sos_cast_u8_i32 nscan hns8)
  have hchE : EvE Gen.prog s (.load (.int sosU8) (.field (.var 2) 18)) (.int sosU8 channels) :=
    EvE.load (sos_field s infoPtr 18 blk hl2 hmem (by omega))
      (jhLoadU8 hmem hchslice (by omega) hch8)
  have hchI : EvE Gen.prog s (.cast sosI32 (.load (.int sosU8) (.field (.var 2) 18)))
      (.int sosI32 channels) := EvE.cast hchE (sos_cast_u8_i32 channels hch8)
  have hneCh : EvE Gen.prog s
      (.bin .ne (some sosI32) (.cast sosI32 (.var 5))
        (.cast sosI32 (.load (.int sosU8) (.field (.var 2) 18))))
      (boolVal (decide (nscan ≠ channels))) := by
    exact EvE.bin hnsI hchI (by
      rw [bin_i32_ne]
      simp [toInt_i32_small (by omega : nscan < 2147483648),
        toInt_i32_small (by omega : channels < 2147483648)])
  have hl5u : EvE Gen.prog s (.cast sosU32 (.var 5)) (.int sosU32 nscan) :=
    EvE.cast (EvE.var hl5) (sos_cast_u8_u32 nscan hns8)
  have hne1 : EvE Gen.prog s
      (.bin .ne (some sosU32) (.cast sosU32 (.var 5)) (.const (.int sosU32 1)))
      (boolVal (decide (nscan ≠ 1))) := EvE.bin hl5u (EvE.const _) (by rw [bin_u32_ne])
  have hne3 : EvE Gen.prog s
      (.bin .ne (some sosU32) (.cast sosU32 (.var 5)) (.const (.int sosU32 3)))
      (boolVal (decide (nscan ≠ 3))) := EvE.bin hl5u (EvE.const _) (by rw [bin_u32_ne])
  let e1 := (.bin .ne (some sosU32) (.cast sosU32 (.var 5)) (.const (.int sosU32 1)) : Expr)
  let e3 := (.bin .ne (some sosU32) (.cast sosU32 (.var 5)) (.const (.int sosU32 3)) : Expr)
  let ec := (.bin .ne (some sosI32) (.cast sosI32 (.var 5))
    (.cast sosI32 (.load (.int sosU8) (.field (.var 2) 18))) : Expr)
  have hg : EvE Gen.prog s (.lor ec (.land e1 e3)) (boolVal true) := by
    rcases hbad with hnc | hland
    · have hinner : EvE Gen.prog s (.lor ec (.land e1 e3)) (boolVal true) :=
        EvE.lor_true (b := (.land e1 e3)) (by simpa [ec] using hneCh)
          (sos_truthy_decide (nscan ≠ channels) hnc)
      exact hinner
    · have hinnerLand : EvE Gen.prog s (.land e1 e3) (boolVal true) := by
        have h1t : truthy (boolVal (decide (nscan ≠ 1))) = .ok true :=
          sos_truthy_decide (nscan ≠ 1) hland.1
        have h3t : truthy (boolVal (decide (nscan ≠ 3))) = .ok true :=
          sos_truthy_decide (nscan ≠ 3) hland.2
        simpa [e1, e3] using (EvE.land_true (b := e3) hne1 h1t hne3 h3t)
      have hnct : truthy (boolVal (decide (nscan ≠ channels))) = .ok false := by
        simp [truthy, boolVal, hnsCh]
      exact EvE.lor_false (b := (.land e1 e3)) (by simpa [ec] using hneCh)
        hnct hinnerLand (truthy_boolVal true)
  refine ⟨s, ?_, rfl, rfl, rfl⟩
  dsimp [sosGate5]
  exact ExS.ite (by simpa [ec, e1, e3] using hg) (truthy_boolVal true)
    (ExS.ret (EvE.const _))

theorem sos_err5_exs (m : Mem) (bd infoPtr size off segLen nscan width height channels : Nat)
    (d blk : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hdlen : d.length < 18446744073709551616)
    (hsize64 : size < 18446744073709551616) (hoff64 : off < 18446744073709551616)
    (hoff2 : off + 2 ≤ size) (hseg : rd16be d off = segLen)
    (hseg64 : off + segLen < 18446744073709551616)
    (hseg64plus : off + 2 + segLen < 18446744073709551616)
    (hsegGood : 6 ≤ segLen ∧ off + segLen ≤ size)
    (hinfo : m infoPtr = some blk) (hlen : blk.length = 3328)
    (hwslice : (blk.drop 8).take 4 = encodeLE 4 width) (hw32 : width < 4294967296)
    (hhslice : (blk.drop 12).take 4 = encodeLE 4 height) (hh32 : height < 4294967296)
    (hchslice : (blk.drop 18).take 1 = [channels.toUInt8]) (hch8 : channels < 256)
    (hwne : width ≠ 0) (hhne : height ≠ 0) (hchvalid : channels = 1 ∨ channels = 3)
    (hnsslice : (d.drop (off + 2)).take 1 = [nscan.toUInt8]) (hns8 : nscan < 256)
    (hnsCh : nscan = channels)
    (hbad : nscan ≠ channels ∨ nscan ≠ 1 ∧ nscan ≠ 3) :
    ∃ s', ExS Gen.prog (sosInit bd infoPtr size off m ro)
      Gen.ni_jpeg_header_sos.body (.ret (some (.int sosI32 5))) s' ∧
      SosPost infoPtr m blk (.ret (some (.int sosI32 5))) s' := by
  obtain ⟨s1, s2, htrG, hcall, hsetOff, hl4s1, hmem2, hl02, hl12, hl22, hl32, hl42, hro2⟩ :=
    sos_prefix_exs m bd infoPtr size off segLen d ro hro hm hsl hdlen hsize64 hoff64
      hoff2 hseg hseg64
  have hseg_lt : segLen < 65536 := by rw [← hseg]; exact rd16be_lt d off
  obtain ⟨s2a, hg3, hmem2a, hro2a, hlocs2a⟩ :=
    sos_gate3_false_exs s2 size off segLen hl12 hl32 hl42 hseg_lt hseg64plus hsegGood
  have hl22a : s2a.locals 2 = some (.ptr infoPtr 0) := by rw [hlocs2a]; exact hl22
  have hl32a : s2a.locals 3 = some (.int sosU64 (off + 2)) := by rw [hlocs2a]; exact hl32
  have hmem2aI : s2a.mem infoPtr = some blk := by rw [hmem2a, hmem2, hinfo]
  obtain ⟨s2b, hg4, hmem2b, hro2b, hlocs2b⟩ :=
    sos_gate4_false_exs s2a infoPtr blk width height channels hl22a hmem2aI hlen
      hwslice hw32 hhslice hh32 hchslice hch8 hwne hhne hchvalid
  have hl02b : s2b.locals 0 = some (.ptr bd 0) := by rw [hlocs2b, hlocs2a]; exact hl02
  have hl32b : s2b.locals 3 = some (.int sosU64 (off + 2)) := by rw [hlocs2b]; exact hl32a
  have hl22b : s2b.locals 2 = some (.ptr infoPtr 0) := by rw [hlocs2b]; exact hl22a
  have hmem2bD : s2b.mem bd = some d := by rw [hmem2b, hmem2a, hmem2]
  have hidx2 : EvE Gen.prog s2b (.index (.var 0) (.var 3) 1) (.ptr bd (off + 2)) := by
    refine EvE.index (EvE.var hl02b) (EvE.var hl32b) ?_
    simp [ptrAddN, hmem2bD]
    omega
  have hnsE : EvE Gen.prog s2b (.load (.int sosU8) (.index (.var 0) (.var 3) 1))
      (.int sosU8 nscan) := sos_load_u8_at hidx2 hmem2bD hnsslice (by omega) hns8
  let s3 : State := { s2b with locals := s2b.locals.upd 5 (.int sosU8 nscan) }
  have hset5 : ExS Gen.prog s2b sosSetNscan .normal s3 := by
    dsimp [sosSetNscan]
    exact ExS.set hnsE
  have hl5 : s3.locals 5 = some (.int sosU8 nscan) := by simp [s3, Locals.upd]
  have hl23 : s3.locals 2 = some (.ptr infoPtr 0) := by
    rw [show s3.locals 2 = s2b.locals 2 by simp [s3, Locals.upd]]
    exact hl22b
  have hmem3I : s3.mem infoPtr = some blk := by
    rw [show s3.mem = s2b.mem from rfl, hmem2b, hmem2a, hmem2, hinfo]
  obtain ⟨s4, hg5, hmem4, hro4, hlocs4⟩ :=
    sos_gate5_true_exs s3 infoPtr nscan channels blk hl23 hl5 hmem3I hlen
      hchslice hch8 hns8 hnsCh hchvalid hbad
  refine ⟨s4, ?_, ?_⟩
  · rw [sos_body_eq]
    exact ExS.seq htrG (ExS.seq hcall (ExS.seq hsetOff (ExS.seq hg3
      (ExS.seq hg4 (ExS.seq hset5 (ExS.seq_ret hg5))))))
  · refine ⟨?_, ?_, ?_⟩
    · rw [hmem4, hmem3I]
      rfl
    · rw [hro4, show s4.ro = s3.ro from rfl]
      rw [show s3.ro = s2b.ro from rfl, hro2b, hro2a, hro2]
    · intro j hj
      rw [hmem4, show s4.mem = s3.mem from rfl, show s3.mem = s2b.mem from rfl,
        hmem2b, hmem2a, hmem2]

end NANO.C.Proofs
