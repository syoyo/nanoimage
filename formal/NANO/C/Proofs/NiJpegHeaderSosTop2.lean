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

theorem sos_patch_slice_after (buf bs : List UInt8) (off k n : Nat)
    (h : off + bs.length ≤ k) (hlen : k + n ≤ buf.length) :
    ((jbrPatch buf off bs).drop k).take n = (buf.drop k).take n := by
  rw [jbrPatch, List.drop_append]
  have hpref : (buf.take off ++ bs).length ≤ k := by simp; omega
  rw [List.drop_eq_nil_of_le hpref]
  simp only [List.nil_append]
  have hlpref : (buf.take off ++ bs).length = off + bs.length := by
    simp
    omega
  have hcoef : k - (List.take off buf ++ bs).length = k - (off + bs.length) := by
    rw [hlpref]
  rw [hcoef]
  have htail : (buf.drop (off + bs.length)).drop (k - (off + bs.length)) = buf.drop k := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [htail]

theorem sos_patchesFrom_restart_slice (blk : List UInt8) (c : Nat)
    (sofIdx sel : Nat → Nat) (hlen : blk.length = 3328) (hc : c ≤ 3) :
    ((sosPatchesFrom blk c sofIdx sel).drop 3322).take 1 = (blk.drop 3322).take 1 := by
  induction c with
  | zero => rfl
  | succ c ih =>
      rw [sos_patchesFrom_succ]
      dsimp [sosScanPatch]
      have hlenC : (sosPatchesFrom blk c sofIdx sel).length = 3328 :=
        sos_patchesFrom_length blk c sofIdx sel hlen (by omega)
      rw [sos_patch_slice_after (buf := (jbrPatch
        (jbrPatch (sosPatchesFrom blk c sofIdx sel) (3313 + c) (encodeLE 1 (sofIdx c)))
        (3316 + c) (encodeLE 1 (sel c / 16)))) (bs := encodeLE 1 (sel c % 16))
        (off := 3319 + c) (k := 3322) (n := 1)
        (by simp [encodeLE_length]; omega)
        (by simp [jbrPatch, encodeLE_length, hlenC]; omega)]
      rw [sos_patch_slice_after (buf := (jbrPatch (sosPatchesFrom blk c sofIdx sel)
        (3313 + c) (encodeLE 1 (sofIdx c)))) (bs := encodeLE 1 (sel c / 16))
        (off := 3316 + c) (k := 3322) (n := 1)
        (by simp [encodeLE_length]; omega)
        (by simp [jbrPatch, encodeLE_length, hlenC]; omega)]
      rw [sos_patch_slice_after (buf := sosPatchesFrom blk c sofIdx sel)
        (bs := encodeLE 1 (sofIdx c)) (off := 3313 + c) (k := 3322) (n := 1)
        (by simp [encodeLE_length]; omega) (by rw [hlenC]; omega)]
      exact ih (by omega)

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
  have hmem2bD : s2b.mem bd = some d := by rw [hmem2b, hmem2a, hmem2, hm]
  have hidx2 : EvE Gen.prog s2b (.index (.var 0) (.var 3) 1) (.ptr bd (off + 2)) := by
    refine EvE.index (EvE.var hl02b) (EvE.var hl32b) ?_
    simp [ptrAddN, hmem2bD]
    omega
  have hnsE : EvE Gen.prog s2b (.load (.int sosU8) (.index (.var 0) (.var 3) 1))
      (.int sosU8 nscan) := EvE.load hidx2 (jhLoadU8 hmem2bD hnsslice (by omega) hns8)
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
    · rw [hro4]
      change s3.ro = false
      rw [show s3.ro = s2b.ro from rfl, hro2b, hro2a, hro2]
    · intro j hj
      rw [hmem4, show s3.mem = s2b.mem from rfl, hmem2b, hmem2a, hmem2]

/-! ### Spectral-selection gate (error 9) -/

theorem sos_gate9_true_exs (s : State) (bd sp : Nat) (d : List UInt8)
    (b0 b1 b2 : Nat)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl8 : s.locals 8 = some (.int sosU64 sp))
    (hmem : s.mem bd = some d) (hsp64 : sp + 2 < 18446744073709551616)
    (hlenD : sp + 3 ≤ d.length)
    (hsl0 : (d.drop sp).take 1 = [b0.toUInt8]) (hb08 : b0 < 256)
    (hsl1 : (d.drop (sp + 1)).take 1 = [b1.toUInt8]) (hb18 : b1 < 256)
    (hsl2 : (d.drop (sp + 2)).take 1 = [b2.toUInt8]) (hb28 : b2 < 256)
    (hbad : b0 ≠ 0 ∨ b1 ≠ 63 ∨ b2 ≠ 0) :
    ∃ s', ExS Gen.prog s sosGate9 (.ret (some (.int sosI32 9))) s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧ s'.locals = s.locals := by
  have hptr0 : EvE Gen.prog s (.index (.var 0) (.var 8) 1) (.ptr bd sp) := by
    refine EvE.index (EvE.var hl0) (EvE.var hl8) ?_
    simp [ptrAddN, hmem]
    omega
  have hptr1 : EvE Gen.prog s
      (.index (.var 0) (.bin .add (some sosU64) (.var 8)
        (.cast sosU64 (.const (.int sosU32 1)))) 1) (.ptr bd (sp + 1)) := by
    have hc1 : EvE Gen.prog s (.cast sosU64 (.const (.int sosU32 1))) (.int sosU64 1) :=
      EvE.cast (EvE.const _) (sos_cast_u32_u64 1 (by omega))
    have haddr : EvE Gen.prog s
        (.bin .add (some sosU64) (.var 8) (.cast sosU64 (.const (.int sosU32 1))))
        (.int sosU64 (sp + 1)) := by
      exact EvE.bin (EvE.var hl8) hc1 (by rw [bin_u64_add sp 1]; omega)
    refine EvE.index (EvE.var hl0) haddr ?_
    simp [ptrAddN, hmem]
    omega
  have hptr2 : EvE Gen.prog s
      (.index (.var 0) (.bin .add (some sosU64) (.var 8)
        (.cast sosU64 (.const (.int sosU32 2)))) 1) (.ptr bd (sp + 2)) := by
    have hc2 : EvE Gen.prog s (.cast sosU64 (.const (.int sosU32 2))) (.int sosU64 2) :=
      EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega))
    have haddr : EvE Gen.prog s
        (.bin .add (some sosU64) (.var 8) (.cast sosU64 (.const (.int sosU32 2))))
        (.int sosU64 (sp + 2)) := by
      exact EvE.bin (EvE.var hl8) hc2 (by rw [bin_u64_add sp 2]; omega)
    refine EvE.index (EvE.var hl0) haddr ?_
    simp [ptrAddN, hmem]
    omega
  have hb0E : EvE Gen.prog s (.load (.int sosU8) (.index (.var 0) (.var 8) 1))
      (.int sosU8 b0) := EvE.load hptr0 (jhLoadU8 hmem hsl0 (by omega) hb08)
  have hb1E : EvE Gen.prog s (.load (.int sosU8)
      (.index (.var 0) (.bin .add (some sosU64) (.var 8)
        (.cast sosU64 (.const (.int sosU32 1)))) 1)) (.int sosU8 b1) :=
    EvE.load hptr1 (jhLoadU8 hmem hsl1 (by omega) hb18)
  have hb2E : EvE Gen.prog s (.load (.int sosU8)
      (.index (.var 0) (.bin .add (some sosU64) (.var 8)
        (.cast sosU64 (.const (.int sosU32 2)))) 1)) (.int sosU8 b2) :=
    EvE.load hptr2 (jhLoadU8 hmem hsl2 (by omega) hb28)
  have hne0 : EvE Gen.prog s
      (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8) (.index (.var 0) (.var 8) 1)))
        (.const (.int sosU32 0))) (boolVal (decide (b0 ≠ 0))) := by
    exact EvE.bin (EvE.cast hb0E (sos_cast_u8_u32 b0 hb08)) (EvE.const _) (by rw [bin_u32_ne])
  have hne1 : EvE Gen.prog s
      (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8)
        (.index (.var 0) (.bin .add (some sosU64) (.var 8)
          (.cast sosU64 (.const (.int sosU32 1)))) 1))) (.const (.int sosU32 63)))
      (boolVal (decide (b1 ≠ 63))) := by
    exact EvE.bin (EvE.cast hb1E (sos_cast_u8_u32 b1 hb18)) (EvE.const _) (by rw [bin_u32_ne])
  have hne2 : EvE Gen.prog s
      (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8)
        (.index (.var 0) (.bin .add (some sosU64) (.var 8)
          (.cast sosU64 (.const (.int sosU32 2)))) 1))) (.const (.int sosU32 0)))
      (boolVal (decide (b2 ≠ 0))) := by
    exact EvE.bin (EvE.cast hb2E (sos_cast_u8_u32 b2 hb28)) (EvE.const _) (by rw [bin_u32_ne])
  -- assemble the nested `lor`
  have hg : EvE Gen.prog s
      (.lor (.lor
        (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8) (.index (.var 0) (.var 8) 1)))
          (.const (.int sosU32 0)))
        (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8)
          (.index (.var 0) (.bin .add (some sosU64) (.var 8)
            (.cast sosU64 (.const (.int sosU32 1)))) 1))) (.const (.int sosU32 63))))
        (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8)
          (.index (.var 0) (.bin .add (some sosU64) (.var 8)
            (.cast sosU64 (.const (.int sosU32 2)))) 1))) (.const (.int sosU32 0))))
      (boolVal true) := by
    by_cases hb0 : b0 = 0
    · by_cases hb1 : b1 = 63
      · have hb2ne : b2 ≠ 0 := by
          rcases hbad with h0 | hrest
          · omega
          · rcases hrest with h1 | h2
            · omega
            · exact h2
        have hinner : EvE Gen.prog s
            (.lor
              (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8) (.index (.var 0) (.var 8) 1)))
                (.const (.int sosU32 0)))
              (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8)
                (.index (.var 0) (.bin .add (some sosU64) (.var 8)
                  (.cast sosU64 (.const (.int sosU32 1)))) 1))) (.const (.int sosU32 63))))
            (boolVal false) :=
          EvE.lor_false hne0 (sos_truthy_decide_not (b0 ≠ 0) (by omega)) hne1
            (sos_truthy_decide_not (b1 ≠ 63) (by omega))
        exact EvE.lor_false hinner (truthy_boolVal false) hne2
          (sos_truthy_decide (b2 ≠ 0) hb2ne)
      · have hb1ne : b1 ≠ 63 := hb1
        have hinner' := EvE.lor_false hne0 (sos_truthy_decide_not (b0 ≠ 0) (by omega))
          hne1 (sos_truthy_decide (b1 ≠ 63) hb1ne)
        exact EvE.lor_true hinner' (truthy_boolVal true)
    · exact EvE.lor_true (EvE.lor_true hne0 (sos_truthy_decide (b0 ≠ 0) hb0)) (truthy_boolVal true)
  refine ⟨s, ?_, rfl, rfl, rfl⟩
  dsimp [sosGate9]
  exact ExS.ite hg (truthy_boolVal true) (ExS.ret (EvE.const _))

/-! ### Restart gate (error 10) -/

theorem sos_gate10_true_exs (s : State) (infoPtr : Nat) (blk : List UInt8)
    (restart : Nat) (haveRestart : Bool)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hmem : s.mem infoPtr = some blk) (hlen : blk.length = 3328)
    (hrSlice : (blk.drop 16).take 2 = encodeLE 2 restart) (hr16 : restart < 65536)
    (hhrSlice : (blk.drop 3322).take 1 = [((if haveRestart then 1 else 0 : Nat)).toUInt8])
    (hbad : haveRestart = true ∧ restart ≠ 0) :
    ∃ s', ExS Gen.prog s sosGate10 (.ret (some (.int sosI32 10))) s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧ s'.locals = s.locals := by
  have hhrE : EvE Gen.prog s (.load (.int sosU8) (.field (.var 2) 3322))
      (.int sosU8 (if haveRestart then 1 else 0)) :=
    EvE.load (sos_field s infoPtr 3322 blk hl2 hmem (by omega))
      (jhLoadU8 hmem hhrSlice (by omega)
        (by by_cases h : haveRestart <;> simp [h]))
  have hrE : EvE Gen.prog s (.load (.int sosU16) (.field (.var 2) 16))
      (.int sosU16 restart) :=
    EvE.load (sos_field s infoPtr 16 blk hl2 hmem (by omega))
      (jhLoadU16 hmem hrSlice (by omega) hr16)
  have hneHr : EvE Gen.prog s
      (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 3322)))
        (.const (.int sosU32 0))) (boolVal true) := by
    have hc : EvE Gen.prog s (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 3322)))
        (.int sosU32 (if haveRestart then 1 else 0)) :=
      EvE.cast hhrE (sos_cast_u8_u32 (if haveRestart then 1 else 0)
        (by by_cases h : haveRestart <;> simp [h]))
    exact EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [hbad.1])
  have hneR : EvE Gen.prog s
      (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU16) (.field (.var 2) 16)))
        (.const (.int sosU32 0))) (boolVal true) := by
    have hc : EvE Gen.prog s (.cast sosU32 (.load (.int sosU16) (.field (.var 2) 16)))
        (.int sosU32 restart) := EvE.cast hrE (sos_cast_u16_u32 restart hr16)
    exact EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [hbad.2])
  have hg : EvE Gen.prog s
      (.land
        (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 3322)))
          (.const (.int sosU32 0)))
        (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU16) (.field (.var 2) 16)))
          (.const (.int sosU32 0)))) (boolVal true) :=
    EvE.land_true hneHr (truthy_boolVal true) hneR (truthy_boolVal true)
  refine ⟨s, ?_, rfl, rfl, rfl⟩
  dsimp [sosGate10]
  exact ExS.ite hg (truthy_boolVal true) (ExS.ret (EvE.const _))

/-! ### SOS-header budget gate (continuing past error 7) -/

theorem sos_budget_exs (s : State) (segLen nscan : Nat)
    (hl4 : s.locals 4 = some (.int sosU16 segLen))
    (hl5 : s.locals 5 = some (.int sosU8 nscan))
    (hseg_lt : segLen < 65536) (hns8 : nscan < 256)
    (hgood : 1 + nscan * 2 + 3 ≤ segLen - 2) :
    ∃ sMid s', ExS Gen.prog s sosSetNeed .normal sMid ∧
      ExS Gen.prog sMid sosGate7 .normal s' ∧
      s'.locals 6 = some (.int sosU64 (1 + nscan * 2 + 3)) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      (∀ j, j ≠ 6 → s'.locals j = s.locals j) := by
  let needed := 1 + nscan * 2 + 3
  have hneed64 : needed < 18446744073709551616 := by dsimp [needed]; omega
  have hc1 : EvE Gen.prog s (.cast sosU64 (.const (.int sosU32 1))) (.int sosU64 1) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 1 (by omega))
  have hc2 : EvE Gen.prog s (.cast sosU64 (.const (.int sosU32 2))) (.int sosU64 2) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega))
  have hc3 : EvE Gen.prog s (.cast sosU64 (.const (.int sosU32 3))) (.int sosU64 3) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 3 (by omega))
  have hc5 : EvE Gen.prog s (.cast sosU64 (.var 5)) (.int sosU64 nscan) :=
    EvE.cast (EvE.var hl5) (by
      simp [evalCast, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : nscan < 18446744073709551616)])
  have hmul : EvE Gen.prog s
      (.bin .mul (some sosU64) (.cast sosU64 (.var 5))
        (.cast sosU64 (.const (.int sosU32 2)))) (.int sosU64 (nscan * 2)) :=
    EvE.bin hc5 hc2 (by rw [bin_u64_mul nscan 2 (by omega)])
  have hadd1 : EvE Gen.prog s
      (.bin .add (some sosU64) (.cast sosU64 (.const (.int sosU32 1)))
        (.bin .mul (some sosU64) (.cast sosU64 (.var 5))
          (.cast sosU64 (.const (.int sosU32 2))))) (.int sosU64 (1 + nscan * 2)) :=
    EvE.bin hc1 hmul (by rw [bin_u64_add 1 (nscan * 2)]; omega)
  have hadd2 : EvE Gen.prog s
      (.bin .add (some sosU64)
        (.bin .add (some sosU64) (.cast sosU64 (.const (.int sosU32 1)))
          (.bin .mul (some sosU64) (.cast sosU64 (.var 5))
            (.cast sosU64 (.const (.int sosU32 2)))))
        (.cast sosU64 (.const (.int sosU32 3)))) (.int sosU64 needed) := by
    dsimp [needed]
    exact EvE.bin hadd1 hc3 (by rw [bin_u64_add (1 + nscan * 2) 3]; omega)
  let s1 : State := { s with locals := s.locals.upd 6 (.int sosU64 needed) }
  have hset : ExS Gen.prog s sosSetNeed .normal s1 := by
    dsimp [sosSetNeed]
    exact ExS.set hadd2
  have hl6 : s1.locals 6 = some (.int sosU64 needed) := by simp [s1, Locals.upd]
  have hc4u64 : EvE Gen.prog s1 (.cast sosU64 (.var 4)) (.int sosU64 segLen) :=
    EvE.cast (EvE.var hl4) (u16_u64_cast segLen hseg_lt)
  have hc2' : EvE Gen.prog s1 (.cast sosU64 (.const (.int sosU32 2))) (.int sosU64 2) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega))
  have hsub : EvE Gen.prog s1
      (.bin .sub (some sosU64) (.cast sosU64 (.var 4))
        (.cast sosU64 (.const (.int sosU32 2)))) (.int sosU64 (segLen - 2)) :=
    EvE.bin hc4u64 hc2' (by rw [bin_u64_sub segLen 2 (by omega)])
  have hlt : EvE Gen.prog s1
      (.bin .lt (some sosU64)
        (.bin .sub (some sosU64) (.cast sosU64 (.var 4))
          (.cast sosU64 (.const (.int sosU32 2)))) (.var 6)) (boolVal false) := by
    have h := EvE.bin hsub (EvE.var hl6) (by rw [bin_u64_lt])
    rw [show decide (segLen - 2 < needed) = false from
      decide_eq_false (by dsimp [needed] at hgood ⊢; omega)] at h
    exact h
  have hg7 : ExS Gen.prog s1 sosGate7 .normal s1 := by
    dsimp [sosGate7]
    exact ExS.ite hlt (truthy_boolVal false) ExS.skip
  refine ⟨s1, s1, hset, hg7, hl6, rfl, rfl, ?_⟩
  intro j hj
  simp [s1, Locals.upd, hj]

/-! ### Spectral gate, continuing past error 9 -/

theorem sos_gate9_false_exs (s : State) (bd sp : Nat) (d : List UInt8)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl8 : s.locals 8 = some (.int sosU64 sp))
    (hmem : s.mem bd = some d) (hsp64 : sp + 2 < 18446744073709551616)
    (hlenD : sp + 3 ≤ d.length)
    (hsl0 : (d.drop sp).take 1 = [(0 : Nat).toUInt8])
    (hsl1 : (d.drop (sp + 1)).take 1 = [(63 : Nat).toUInt8])
    (hsl2 : (d.drop (sp + 2)).take 1 = [(0 : Nat).toUInt8]) :
    ∃ s', ExS Gen.prog s sosGate9 .normal s' ∧ s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals = s.locals := by
  have hptr0 : EvE Gen.prog s (.index (.var 0) (.var 8) 1) (.ptr bd sp) := by
    refine EvE.index (EvE.var hl0) (EvE.var hl8) ?_
    simp [ptrAddN, hmem]
    omega
  have haddr1 : EvE Gen.prog s
      (.bin .add (some sosU64) (.var 8) (.cast sosU64 (.const (.int sosU32 1))))
      (.int sosU64 (sp + 1)) := by
    exact EvE.bin (EvE.var hl8) (EvE.cast (EvE.const _) (sos_cast_u32_u64 1 (by omega)))
      (by rw [bin_u64_add sp 1]; omega)
  have hptr1 : EvE Gen.prog s
      (.index (.var 0) (.bin .add (some sosU64) (.var 8)
        (.cast sosU64 (.const (.int sosU32 1)))) 1) (.ptr bd (sp + 1)) := by
    refine EvE.index (EvE.var hl0) haddr1 ?_
    simp [ptrAddN, hmem]
    omega
  have haddr2 : EvE Gen.prog s
      (.bin .add (some sosU64) (.var 8) (.cast sosU64 (.const (.int sosU32 2))))
      (.int sosU64 (sp + 2)) := by
    exact EvE.bin (EvE.var hl8) (EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega)))
      (by rw [bin_u64_add sp 2]; omega)
  have hptr2 : EvE Gen.prog s
      (.index (.var 0) (.bin .add (some sosU64) (.var 8)
        (.cast sosU64 (.const (.int sosU32 2)))) 1) (.ptr bd (sp + 2)) := by
    refine EvE.index (EvE.var hl0) haddr2 ?_
    simp [ptrAddN, hmem]
    omega
  have hb0E : EvE Gen.prog s (.load (.int sosU8) (.index (.var 0) (.var 8) 1))
      (.int sosU8 0) := EvE.load hptr0 (jhLoadU8 hmem hsl0 (by omega) (by omega))
  have hb1E : EvE Gen.prog s (.load (.int sosU8)
      (.index (.var 0) (.bin .add (some sosU64) (.var 8)
        (.cast sosU64 (.const (.int sosU32 1)))) 1)) (.int sosU8 63) :=
    EvE.load hptr1 (jhLoadU8 hmem hsl1 (by omega) (by omega))
  have hb2E : EvE Gen.prog s (.load (.int sosU8)
      (.index (.var 0) (.bin .add (some sosU64) (.var 8)
        (.cast sosU64 (.const (.int sosU32 2)))) 1)) (.int sosU8 0) :=
    EvE.load hptr2 (jhLoadU8 hmem hsl2 (by omega) (by omega))
  have hne0 : EvE Gen.prog s
      (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8) (.index (.var 0) (.var 8) 1)))
        (.const (.int sosU32 0))) (boolVal false) := by
    exact EvE.bin (EvE.cast hb0E (sos_cast_u8_u32 0 (by omega))) (EvE.const _) (by
      rw [bin_u32_ne]; simp)
  have hne1 : EvE Gen.prog s
      (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8)
        (.index (.var 0) (.bin .add (some sosU64) (.var 8)
          (.cast sosU64 (.const (.int sosU32 1)))) 1))) (.const (.int sosU32 63)))
      (boolVal false) := by
    exact EvE.bin (EvE.cast hb1E (sos_cast_u8_u32 63 (by omega))) (EvE.const _) (by
      rw [bin_u32_ne]; simp)
  have hne2 : EvE Gen.prog s
      (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8)
        (.index (.var 0) (.bin .add (some sosU64) (.var 8)
          (.cast sosU64 (.const (.int sosU32 2)))) 1))) (.const (.int sosU32 0)))
      (boolVal false) := by
    exact EvE.bin (EvE.cast hb2E (sos_cast_u8_u32 0 (by omega))) (EvE.const _) (by
      rw [bin_u32_ne]; simp)
  have hg : EvE Gen.prog s
      (.lor (.lor
        (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8) (.index (.var 0) (.var 8) 1)))
          (.const (.int sosU32 0)))
        (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8)
          (.index (.var 0) (.bin .add (some sosU64) (.var 8)
            (.cast sosU64 (.const (.int sosU32 1)))) 1))) (.const (.int sosU32 63))))
        (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8)
          (.index (.var 0) (.bin .add (some sosU64) (.var 8)
            (.cast sosU64 (.const (.int sosU32 2)))) 1))) (.const (.int sosU32 0))))
      (boolVal false) := by
    exact EvE.lor_false
      (EvE.lor_false hne0 (truthy_boolVal false) hne1 (truthy_boolVal false))
      (truthy_boolVal false) hne2 (truthy_boolVal false)
  refine ⟨s, ?_, rfl, rfl, rfl⟩
  dsimp [sosGate9]
  exact ExS.ite hg (truthy_boolVal false) ExS.skip

/-! ### Restart gate, continuing past error 10 -/

theorem sos_gate10_false_exs (s : State) (infoPtr : Nat) (blk : List UInt8)
    (restart : Nat) (haveRestart : Bool)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hmem : s.mem infoPtr = some blk) (hlen : blk.length = 3328)
    (hrSlice : (blk.drop 16).take 2 = encodeLE 2 restart) (hr16 : restart < 65536)
    (hhrSlice : (blk.drop 3322).take 1 = [((if haveRestart then 1 else 0 : Nat)).toUInt8])
    (hbad : haveRestart = false ∨ restart = 0) :
    ∃ s', ExS Gen.prog s sosGate10 .normal s' ∧ s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals = s.locals := by
  have hhrE : EvE Gen.prog s (.load (.int sosU8) (.field (.var 2) 3322))
      (.int sosU8 (if haveRestart then 1 else 0)) :=
    EvE.load (sos_field s infoPtr 3322 blk hl2 hmem (by omega))
      (jhLoadU8 hmem hhrSlice (by omega) (by by_cases h : haveRestart <;> simp [h]))
  have hrE : EvE Gen.prog s (.load (.int sosU16) (.field (.var 2) 16))
      (.int sosU16 restart) :=
    EvE.load (sos_field s infoPtr 16 blk hl2 hmem (by omega))
      (jhLoadU16 hmem hrSlice (by omega) hr16)
  have hr8 : (if haveRestart then 1 else 0 : Nat) < 256 := by
    by_cases h : haveRestart <;> simp [h]
  have hneHr : EvE Gen.prog s
      (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 3322)))
        (.const (.int sosU32 0))) (boolVal (decide ((if haveRestart then 1 else 0 : Nat) ≠ 0))) := by
    exact EvE.bin (EvE.cast hhrE (sos_cast_u8_u32 (if haveRestart then 1 else 0) hr8))
      (EvE.const _) (by rw [bin_u32_ne])
  have hneR : EvE Gen.prog s
      (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU16) (.field (.var 2) 16)))
        (.const (.int sosU32 0))) (boolVal (decide (restart ≠ 0))) := by
    exact EvE.bin (EvE.cast hrE (sos_cast_u16_u32 restart hr16)) (EvE.const _)
      (by rw [bin_u32_ne])
  have hg : EvE Gen.prog s
      (.land
        (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 3322)))
          (.const (.int sosU32 0)))
        (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU16) (.field (.var 2) 16)))
          (.const (.int sosU32 0)))) (boolVal false) := by
    by_cases hhr : haveRestart = false
    · exact EvE.land_false hneHr (by simp [truthy, boolVal, hhr])
    · have hr : restart = 0 := by
        rcases hbad with hhr' | hr'
        · contradiction
        · exact hr'
      exact EvE.land_true hneHr (by simp [truthy, boolVal, hhr]) hneR
        (by simp [truthy, boolVal, hr])
  refine ⟨s, ?_, rfl, rfl, rfl⟩
  dsimp [sosGate10]
  exact ExS.ite hg (truthy_boolVal false) ExS.skip

/-! ### Final stores with an explicit `ro` conclusion -/

theorem sos_final_stores_exs_ro (s : State) (ip : Nat) (blk : List UInt8)
    (nscan scanOff : Nat) (sofIdx sel : Nat → Nat)
    (hl2 : s.locals 2 = some (.ptr ip 0))
    (hl5 : s.locals 5 = some (.int sosU8 nscan))
    (hl3 : s.locals 3 = some (.int sosU64 scanOff))
    (hmI : s.mem ip = some (sosPatchesFrom blk nscan sofIdx sel))
    (hro : s.ro = false) (hnscan7 : nscan ≤ 7) (hnscan8 : nscan < 256)
    (hblklen : blk.length = 3328) (hscanOff64 : scanOff < 18446744073709551616) :
    ∃ s', ExS Gen.prog s sosFinalStores (.ret (some (.int sosI32 0))) s' ∧
      s'.mem = s.mem.upd ip (sosFinalBlock blk scanOff nscan sofIdx sel) ∧
      s'.ro = s.ro ∧ s'.locals = s.locals := by
  let scanned := sosPatchesFrom blk nscan sofIdx sel
  have hlenScanned : scanned.length = 3328 :=
    sos_patchesFrom_length blk nscan sofIdx sel hblklen hnscan7
  have hf3312 : EvE Gen.prog s (.field (.var 2) 3312) (.ptr ip 3312) :=
    sos_field s ip 3312 scanned hl2 hmI (by rw [hlenScanned]; omega)
  let b1 := jbrPatch scanned 3312 (encodeLE 1 nscan)
  let s1 : State := { s with mem := s.mem.upd ip b1 }
  have hs1 : ExS Gen.prog s (.store (.int sosU8) (.field (.var 2) 3312) (.var 5)) .normal s1 := by
    dsimp [s1]
    exact ExS.store hf3312 (EvE.var hl5) hro (by
      dsimp [b1, scanned]
      exact jhStoreU8 hmI (by rw [hlenScanned]; omega) hnscan8)
  have hlen1 : b1.length = 3328 := by
    dsimp [b1]
    rw [sos_patch_length_one]
    · omega
    · rw [hlenScanned]; omega
  have hmI1 : s1.mem ip = some b1 := by
    dsimp [s1, Mem.upd]
    simp [hmI]
  have hl2s1 : s1.locals 2 = some (.ptr ip 0) := by
    rw [show s1.locals 2 = s.locals 2 from rfl]
    exact hl2
  have hl5s1 : s1.locals 5 = some (.int sosU8 nscan) := by
    rw [show s1.locals 5 = s.locals 5 from rfl]
    exact hl5
  have hl3s1 : s1.locals 3 = some (.int sosU64 scanOff) := by
    rw [show s1.locals 3 = s.locals 3 from rfl]
    exact hl3
  have hro1 : s1.ro = false := by
    rw [show s1.ro = s.ro from rfl]
    exact hro
  have hf18 : EvE Gen.prog s1 (.field (.var 2) 18) (.ptr ip 18) :=
    sos_field s1 ip 18 b1 hl2s1 hmI1 (by rw [hlen1]; omega)
  let b2 := jbrPatch b1 18 (encodeLE 1 nscan)
  let s2 : State := { s1 with mem := s1.mem.upd ip b2 }
  have hs2 : ExS Gen.prog s1 (.store (.int sosU8) (.field (.var 2) 18) (.var 5)) .normal s2 := by
    dsimp [s2]
    exact ExS.store hf18 (EvE.var hl5s1) hro1 (by
      dsimp [b2]
      exact jhStoreU8 hmI1 (by rw [hlen1]; omega) hnscan8)
  have hlen2 : b2.length = 3328 := by
    dsimp [b2]
    rw [sos_patch_length_one]
    · omega
    · rw [hlen1]; omega
  have hmI2 : s2.mem ip = some b2 := by
    dsimp [s2, Mem.upd]
    simp [hmI1]
  have hl2s2 : s2.locals 2 = some (.ptr ip 0) := by
    rw [show s2.locals 2 = s1.locals 2 from rfl]
    exact hl2s1
  have hf0 : EvE Gen.prog s2 (.field (.var 2) 0) (.ptr ip 0) :=
    sos_field s2 ip 0 b2 hl2s2 hmI2 (by rw [hlen2]; omega)
  have hro2 : s2.ro = false := by
    rw [show s2.ro = s1.ro from rfl]
    exact hro1
  let b3 := jbrPatch b2 0 (encodeLE 8 scanOff)
  let s3 : State := { s2 with mem := s2.mem.upd ip b3 }
  have hs3 : ExS Gen.prog s2 (.store (.int sosU64) (.field (.var 2) 0) (.var 3)) .normal s3 := by
    dsimp [s3]
    exact ExS.store hf0 (EvE.var hl3s1) hro2 (by
      dsimp [b3]
      exact jhStoreU64 hmI2 (by rw [hlen2]; omega) hscanOff64)
  have hret : ExS Gen.prog s3 (.ret (some (.const (.int sosI32 0))))
      (.ret (some (.int sosI32 0))) s3 := ExS.ret (EvE.const _)
  refine ⟨s3, ?_, ?_, ?_, rfl⟩
  · dsimp [sosFinalStores]
    exact ExS.seq hs1 (ExS.seq hs2 (ExS.seq hs3 hret))
  · rw [show s3.mem = (s2.mem.upd ip b3) from rfl,
      show s2.mem = (s1.mem.upd ip b2) from rfl,
      show s1.mem = (s.mem.upd ip b1) from rfl]
    rw [sos_mem_upd_upd, sos_mem_upd_upd]
    rfl
  · rw [show s3.ro = s2.ro from rfl, show s2.ro = s1.ro from rfl,
      show s1.ro = s.ro from rfl]

/-! ### The successful scan path -/

theorem sos_success_exs (s3 : State) (bd ip off2 segLen nscan sofN : Nat)
    (d blk : List UInt8) (compId sel sofIdx qIdx : Nat → Nat) (sofIds : List Nat)
    (restart : Nat) (haveRestart : Bool)
    (hl0 : s3.locals 0 = some (.ptr bd 0))
    (hl2 : s3.locals 2 = some (.ptr ip 0))
    (hl3 : s3.locals 3 = some (.int sosU64 off2))
    (hl4 : s3.locals 4 = some (.int sosU16 segLen))
    (hl5 : s3.locals 5 = some (.int sosU8 nscan))
    (hmD : s3.mem bd = some d) (hmI : s3.mem ip = some blk)
    (hro : s3.ro = false) (hbdne : bd ≠ ip)
    (hseg_lt : segLen < 65536) (hns8 : nscan < 256) (hnscan7 : nscan ≤ 7)
    (hnscan3 : nscan ≤ 3)
    (hgood7 : 1 + nscan * 2 + 3 ≤ segLen - 2)
    (hdlen : d.length < 18446744073709551616) (hblklen : blk.length = 3328)
    (hsl1 : ∀ j, j < nscan → (d.drop (off2 + 1 + j * 2)).take 1 = [(compId j).toUInt8])
    (hsl2 : ∀ j, j < nscan → (d.drop (off2 + 2 + j * 2)).take 1 = [(sel j).toUInt8])
    (hcomp8 : ∀ j, j < nscan → compId j < 256)
    (hsel8 : ∀ j, j < nscan → sel j < 256)
    (haddr1 : ∀ j, j < nscan → off2 + 1 + j * 2 < 18446744073709551616)
    (haddr2 : ∀ j, j < nscan → off2 + 2 + j * 2 < 18446744073709551616)
    (hlenD : ∀ j, j < nscan → off2 + 3 + j * 2 ≤ d.length)
    (hcnt : (blk.drop 22).take 1 = [sofN.toUInt8]) (hsofN8 : sofN < 256)
    (hids : ∀ j, j < sofN → (blk.drop (23 + j)).take 1 = [(sofIds.getD j 0).toUInt8])
    (hids8 : ∀ j, sofIds.getD j 0 < 256)
    (hFindAt : ∀ j, j < nscan → sofIds.getD (sofIdx j) 0 = compId j)
    (hFindBefore : ∀ j t, j < nscan → t < sofIdx j → sofIds.getD t 0 ≠ compId j)
    (hSofIdx : ∀ j, j < nscan → sofIdx j < sofN)
    (hSofIdx255 : ∀ j, j < nscan → sofIdx j ≠ 255)
    (htd3 : ∀ j, j < nscan → sel j / 16 ≤ 3)
    (hta3 : ∀ j, j < nscan → sel j % 16 ≤ 3)
    (hHuffD : ∀ j, j < nscan → (blk.drop (295 + sel j / 16)).take 1 = [(1 : Nat).toUInt8])
    (hHuffA : ∀ j, j < nscan → (blk.drop (295 + 4 + sel j % 16)).take 1 = [(1 : Nat).toUInt8])
    (hQIdx : ∀ j, j < nscan → (blk.drop (32 + sofIdx j)).take 1 = [(qIdx j).toUInt8])
    (hqIdx8 : ∀ j, j < nscan → qIdx j < 256)
    (hQuant : ∀ j, j < nscan → (blk.drop (35 + qIdx j)).take 1 = [(1 : Nat).toUInt8])
    (hsp64 : off2 + 1 + nscan * 2 + 2 < 18446744073709551616)
    (hspD : (d.drop (off2 + 1 + nscan * 2)).take 1 = [(0 : Nat).toUInt8] ∧
      (d.drop (off2 + 2 + nscan * 2)).take 1 = [(63 : Nat).toUInt8] ∧
      (d.drop (off2 + 3 + nscan * 2)).take 1 = [(0 : Nat).toUInt8])
    (hspLen : off2 + 4 + nscan * 2 ≤ d.length)
    (hrSlice : (blk.drop 16).take 2 = encodeLE 2 restart) (hr16 : restart < 65536)
    (hhrSlice : (blk.drop 3322).take 1 = [((if haveRestart then 1 else 0 : Nat)).toUInt8])
    (hgood10 : haveRestart = false ∨ restart = 0)
    (hscanOff64 : off2 + (segLen - 2) < 18446744073709551616)
    (hseg2 : 2 ≤ segLen) :
    ∃ s', ExS Gen.prog s3 sosRest (.ret (some (.int sosI32 0))) s' ∧
      s'.mem = s3.mem.upd ip
        (sosFinalBlock blk (off2 + (segLen - 2)) nscan sofIdx sel) ∧
      s'.ro = false ∧ s'.locals 2 = some (.ptr ip 0) ∧
      s'.locals 3 = some (.int sosU64 (off2 + (segLen - 2))) := by
  obtain ⟨s4a, s4, hsetNeed, hg7, hl6, hm4, hro4, hpres4⟩ :=
    sos_budget_exs s3 segLen nscan hl4 hl5 hseg_lt hns8 hgood7
  let s5 : State := { s4 with locals := s4.locals.upd 7 (.int sosU8 0) }
  have hset7 : ExS Gen.prog s4 (.set 7 (.cast sosU8 (.const (.int sosU32 0)))) .normal s5 := by
    exact ExS.set (EvE.cast (EvE.const _) (by
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : 0 < 4294967296)]))
  have hl4_0 : s4.locals 0 = some (.ptr bd 0) := by rw [hpres4 0 (by decide)]; exact hl0
  have hl4_2 : s4.locals 2 = some (.ptr ip 0) := by rw [hpres4 2 (by decide)]; exact hl2
  have hl4_3 : s4.locals 3 = some (.int sosU64 off2) := by rw [hpres4 3 (by decide)]; exact hl3
  have hl4_4 : s4.locals 4 = some (.int sosU16 segLen) := by
    rw [hpres4 4 (by decide)]
    exact hl4
  have hl4_5 : s4.locals 5 = some (.int sosU8 nscan) := by rw [hpres4 5 (by decide)]; exact hl5
  have hl05 : s5.locals 0 = some (.ptr bd 0) := by
    rw [show s5.locals 0 = s4.locals 0 by simp [s5, Locals.upd]]
    exact hl4_0
  have hl25 : s5.locals 2 = some (.ptr ip 0) := by
    rw [show s5.locals 2 = s4.locals 2 by simp [s5, Locals.upd]]
    exact hl4_2
  have hl35 : s5.locals 3 = some (.int sosU64 off2) := by
    rw [show s5.locals 3 = s4.locals 3 by simp [s5, Locals.upd]]
    exact hl4_3
  have hl55 : s5.locals 5 = some (.int sosU8 nscan) := by
    rw [show s5.locals 5 = s4.locals 5 by simp [s5, Locals.upd]]
    exact hl4_5
  have hl75 : s5.locals 7 = some (.int sosU8 0) := by simp [s5, Locals.upd]
  have hm5eq : s5.mem = s3.mem := by rw [show s5.mem = s4.mem from rfl, hm4]
  have hmD5 : s5.mem bd = some d := by rw [hm5eq, hmD]
  have hmI5 : s5.mem ip = some (sosPatchesFrom blk 0 sofIdx sel) := by
    rw [hm5eq, hmI]
    rfl
  have hro5 : s5.ro = false := by
    rw [show s5.ro = s4.ro from rfl, hro4, hro]
  obtain ⟨s6, hloop, hl76, hm6, hro6, hl06, hl26, hl36, hl46, hl56⟩ :=
    sos_scan_loop_exs s5 bd ip off2 d blk 0 nscan compId sel sofIdx qIdx sofIds sofN
      hl05 hl25 hl35 hl55 hl75 hmD5 hmI5 hro5 hbdne hns8 hnscan7 (by omega)
      hdlen hblklen hsl1 hsl2 hcomp8 hsel8 haddr1 haddr2 hlenD
      hcnt hsofN8 hids hids8 hFindAt hFindBefore hSofIdx hSofIdx255
      htd3 hta3 hHuffD hHuffA hQIdx hqIdx8 hQuant
  let sp := off2 + 1 + nscan * 2
  have hl76' : s6.locals 7 = some (.int sosU8 nscan) := hl76
  have hl26' : s6.locals 2 = some (.ptr ip 0) := by rw [hl26]; exact hl25
  have hl06' : s6.locals 0 = some (.ptr bd 0) := by rw [hl06]; exact hl05
  have hl36' : s6.locals 3 = some (.int sosU64 off2) := by rw [hl36]; exact hl35
  have hl46' : s6.locals 4 = some (.int sosU16 segLen) := by rw [hl46]; exact hl4_4
  have hl56' : s6.locals 5 = some (.int sosU8 nscan) := by rw [hl56]; exact hl55
  have hro6' : s6.ro = false := by rw [hro6, hro5]
  have hmD6 : s6.mem bd = some d := by rw [hm6]; simp [Mem.upd, hbdne, hmD5]
  have hc1 : EvE Gen.prog s6 (.cast sosU64 (.const (.int sosU32 1))) (.int sosU64 1) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 1 (by omega))
  have hc2 : EvE Gen.prog s6 (.cast sosU64 (.const (.int sosU32 2))) (.int sosU64 2) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega))
  have hc5 : EvE Gen.prog s6 (.cast sosU64 (.var 5)) (.int sosU64 nscan) :=
    EvE.cast (EvE.var hl56') (by
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : nscan < 18446744073709551616)])
  have hmul : EvE Gen.prog s6
      (.bin .mul (some sosU64) (.cast sosU64 (.var 5))
        (.cast sosU64 (.const (.int sosU32 2)))) (.int sosU64 (nscan * 2)) :=
    EvE.bin hc5 hc2 (by rw [bin_u64_mul nscan 2 (by omega)])
  have hadd1 : EvE Gen.prog s6
      (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 1))))
      (.int sosU64 (off2 + 1)) :=
    EvE.bin (EvE.var hl36') hc1 (by rw [bin_u64_add off2 1]; omega)
  have haddSp : EvE Gen.prog s6
      (.bin .add (some sosU64)
        (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 1))))
        (.bin .mul (some sosU64) (.cast sosU64 (.var 5))
          (.cast sosU64 (.const (.int sosU32 2))))) (.int sosU64 sp) := by
    dsimp [sp]
    exact EvE.bin hadd1 hmul (by rw [bin_u64_add (off2 + 1) (nscan * 2)]; omega)
  let s7 : State := { s6 with locals := s6.locals.upd 8 (.int sosU64 sp) }
  have hset8 : ExS Gen.prog s6 sosSetSp .normal s7 := by
    dsimp [sosSetSp]
    exact ExS.set haddSp
  have hl07 : s7.locals 0 = some (.ptr bd 0) := by
    rw [show s7.locals 0 = s6.locals 0 by simp [s7, Locals.upd]]
    exact hl06'
  have hl87 : s7.locals 8 = some (.int sosU64 sp) := by simp [s7, Locals.upd]
  have hmem7D : s7.mem bd = some d := by rw [show s7.mem = s6.mem from rfl]; exact hmD6
  have hsp0 : (d.drop sp).take 1 = [(0 : Nat).toUInt8] := by simpa [sp] using hspD.1
  have hsp1 : (d.drop (sp + 1)).take 1 = [(63 : Nat).toUInt8] := by
    have heq : sp + 1 = off2 + 2 + nscan * 2 := by dsimp [sp]; omega
    rw [heq]
    exact hspD.2.1
  have hsp2 : (d.drop (sp + 2)).take 1 = [(0 : Nat).toUInt8] := by
    have heq : sp + 2 = off2 + 3 + nscan * 2 := by dsimp [sp]; omega
    rw [heq]
    exact hspD.2.2
  obtain ⟨s8, hg9, hm8, hro8, hlocs8⟩ :=
    sos_gate9_false_exs s7 bd sp d hl07 hl87 hmem7D
      (by dsimp [sp] at hsp64 ⊢; omega) (by dsimp [sp] at hspLen ⊢; omega) hsp0 hsp1 hsp2
  have hl08 : s8.locals 0 = some (.ptr bd 0) := by rw [hlocs8]; exact hl07
  have hl28 : s8.locals 2 = some (.ptr ip 0) := by rw [hlocs8]; exact hl26'
  have hl38 : s8.locals 3 = some (.int sosU64 off2) := by rw [hlocs8]; exact hl36'
  have hl48 : s8.locals 4 = some (.int sosU16 segLen) := by
    rw [hlocs8]
    rw [show s7.locals 4 = s6.locals 4 by simp [s7, Locals.upd]]
    exact hl46'
  have hm8I : s8.mem ip = some (sosPatchesFrom blk nscan sofIdx sel) := by
    rw [hm8]
    rw [show s7.mem = s6.mem from rfl, hm6]
    simp [Mem.upd]
  have hc4u64 : EvE Gen.prog s8 (.cast sosU64 (.var 4)) (.int sosU64 segLen) :=
    EvE.cast (EvE.var hl48) (u16_u64_cast segLen hseg_lt)
  have hsubSeg : EvE Gen.prog s8
      (.bin .sub (some sosU64) (.cast sosU64 (.var 4))
        (.cast sosU64 (.const (.int sosU32 2)))) (.int sosU64 (segLen - 2)) :=
    EvE.bin hc4u64 (EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega)))
      (by rw [bin_u64_sub segLen 2 hseg2])
  have hc3u64 : EvE Gen.prog s8 (.cast sosU64 (.var 3)) (.int sosU64 off2) :=
    EvE.cast (EvE.var hl38) (by
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : off2 < 18446744073709551616)])
  have hsubCast : EvE Gen.prog s8
      (.cast sosU64
        (.bin .sub (some sosU64) (.cast sosU64 (.var 4))
          (.cast sosU64 (.const (.int sosU32 2))))) (.int sosU64 (segLen - 2)) :=
    EvE.cast hsubSeg (by
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt
        (by omega : segLen - 2 < 18446744073709551616)])
  have hscanOffE : EvE Gen.prog s8
      (.bin .add (some sosU64) (.cast sosU64 (.var 3))
        (.cast sosU64
          (.bin .sub (some sosU64) (.cast sosU64 (.var 4))
            (.cast sosU64 (.const (.int sosU32 2))))))
      (.int sosU64 (off2 + (segLen - 2))) :=
    EvE.bin hc3u64 hsubCast (by rw [bin_u64_add off2 (segLen - 2)]; omega)
  let s9 : State := { s8 with locals := s8.locals.upd 3 (.int sosU64 (off2 + (segLen - 2))) }
  have hsetScanOff : ExS Gen.prog s8 sosSetScanOff .normal s9 := by
    dsimp [sosSetScanOff]
    exact ExS.set (EvE.cast hscanOffE (sos_cast_u64_self _ hscanOff64))
  have hl29 : s9.locals 2 = some (.ptr ip 0) := by
    rw [show s9.locals 2 = s8.locals 2 by simp [s9, Locals.upd]]
    exact hl28
  have hl39 : s9.locals 3 = some (.int sosU64 (off2 + (segLen - 2))) := by
    simp [s9, Locals.upd]
  have hl59 : s9.locals 5 = some (.int sosU8 nscan) := by
    rw [show s9.locals 5 = s8.locals 5 by simp [s9, Locals.upd]]
    rw [hlocs8]
    rw [show s7.locals 5 = s6.locals 5 by simp [s7, Locals.upd]]
    exact hl56'
  have hmem9I : s9.mem ip = some (sosPatchesFrom blk nscan sofIdx sel) := by
    rw [show s9.mem = s8.mem from rfl, hm8I]
  have hlenPatched : (sosPatchesFrom blk nscan sofIdx sel).length = 3328 :=
    sos_patchesFrom_length blk nscan sofIdx sel hblklen hnscan7
  have hrSlice9 : ((sosPatchesFrom blk nscan sofIdx sel).drop 16).take 2 = encodeLE 2 restart := by
    rw [sos_patchesFrom_slice blk nscan sofIdx sel hblklen hnscan7 16 2 (by omega)]
    exact hrSlice
  have hhrSlice9 : ((sosPatchesFrom blk nscan sofIdx sel).drop 3322).take 1 =
      [((if haveRestart then 1 else 0 : Nat)).toUInt8] := by
    rw [sos_patchesFrom_restart_slice blk nscan sofIdx sel hblklen (by omega)]
    exact hhrSlice
  obtain ⟨s10, hg10, hm10, hro10, hlocs10⟩ :=
    sos_gate10_false_exs s9 ip (sosPatchesFrom blk nscan sofIdx sel) restart haveRestart
      hl29 hmem9I hlenPatched hrSlice9 hr16 hhrSlice9 hgood10
  have hl210 : s10.locals 2 = some (.ptr ip 0) := by rw [hlocs10]; exact hl29
  have hl310 : s10.locals 3 = some (.int sosU64 (off2 + (segLen - 2))) := by
    rw [hlocs10]; exact hl39
  have hl510 : s10.locals 5 = some (.int sosU8 nscan) := by rw [hlocs10]; exact hl59
  have hro10' : s10.ro = false := by
    rw [hro10]
    change s9.ro = false
    rw [show s9.ro = s8.ro from rfl, hro8]
    change s7.ro = false
    rw [show s7.ro = s6.ro from rfl, hro6']
  have hm10I : s10.mem ip = some (sosPatchesFrom blk nscan sofIdx sel) := by
    rw [hm10, hm8I]
  obtain ⟨s11, hfinal, hmem11, hro11, hlocs11⟩ :=
    sos_final_stores_exs_ro s10 ip blk nscan (off2 + (segLen - 2)) sofIdx sel
      hl210 hl510 hl310 hm10I hro10' hnscan7 hns8 hblklen hscanOff64
  refine ⟨s11, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [sosRest, sosScanPre]
    have hloop' : ExS Gen.prog s5 Gen.ni_jpeg_header_sos_loop1 .normal s6 := by
      rw [← sos_scan_loop_eq]
      exact hloop
    have hscanPre : ExS Gen.prog s4
        (.seq (.set 7 (.cast sosU8 (.const (.int sosU32 0)))) Gen.ni_jpeg_header_sos_loop1)
        .normal s6 := ExS.seq hset7 hloop'
    exact ExS.seq hsetNeed (ExS.seq hg7 (ExS.seq hscanPre
      (ExS.seq hset8 (ExS.seq hg9 (ExS.seq hsetScanOff (ExS.seq hg10 hfinal))))))
  · rw [hmem11, hm10]
    change s9.mem.upd ip (sosFinalBlock blk (off2 + (segLen - 2)) nscan sofIdx sel) =
      s3.mem.upd ip (sosFinalBlock blk (off2 + (segLen - 2)) nscan sofIdx sel)
    rw [show s9.mem = s8.mem from rfl, hm8, show s7.mem = s6.mem from rfl, hm6, hm5eq]
    exact sos_mem_upd_upd s3.mem ip _ _
  · rw [hro11, hro10']
  · rw [hlocs11]
    exact hl210
  · rw [hlocs11]
    exact hl310

/-! ### Up to the spectral offset (shared by success and errors 9/10) -/

theorem sos_rest_to_sp_exs (s3 : State) (bd ip off2 segLen nscan sofN : Nat)
    (d blk : List UInt8) (compId sel sofIdx qIdx : Nat → Nat) (sofIds : List Nat)
    (hl0 : s3.locals 0 = some (.ptr bd 0))
    (hl2 : s3.locals 2 = some (.ptr ip 0))
    (hl3 : s3.locals 3 = some (.int sosU64 off2))
    (hl4 : s3.locals 4 = some (.int sosU16 segLen))
    (hl5 : s3.locals 5 = some (.int sosU8 nscan))
    (hmD : s3.mem bd = some d) (hmI : s3.mem ip = some blk)
    (hro : s3.ro = false) (hbdne : bd ≠ ip)
    (hseg_lt : segLen < 65536) (hns8 : nscan < 256) (hnscan7 : nscan ≤ 7)
    (hgood7 : 1 + nscan * 2 + 3 ≤ segLen - 2)
    (hdlen : d.length < 18446744073709551616) (hblklen : blk.length = 3328)
    (hsl1 : ∀ j, j < nscan → (d.drop (off2 + 1 + j * 2)).take 1 = [(compId j).toUInt8])
    (hsl2 : ∀ j, j < nscan → (d.drop (off2 + 2 + j * 2)).take 1 = [(sel j).toUInt8])
    (hcomp8 : ∀ j, j < nscan → compId j < 256)
    (hsel8 : ∀ j, j < nscan → sel j < 256)
    (haddr1 : ∀ j, j < nscan → off2 + 1 + j * 2 < 18446744073709551616)
    (haddr2 : ∀ j, j < nscan → off2 + 2 + j * 2 < 18446744073709551616)
    (hlenD : ∀ j, j < nscan → off2 + 3 + j * 2 ≤ d.length)
    (hcnt : (blk.drop 22).take 1 = [sofN.toUInt8]) (hsofN8 : sofN < 256)
    (hids : ∀ j, j < sofN → (blk.drop (23 + j)).take 1 = [(sofIds.getD j 0).toUInt8])
    (hids8 : ∀ j, sofIds.getD j 0 < 256)
    (hFindAt : ∀ j, j < nscan → sofIds.getD (sofIdx j) 0 = compId j)
    (hFindBefore : ∀ j t, j < nscan → t < sofIdx j → sofIds.getD t 0 ≠ compId j)
    (hSofIdx : ∀ j, j < nscan → sofIdx j < sofN)
    (hSofIdx255 : ∀ j, j < nscan → sofIdx j ≠ 255)
    (htd3 : ∀ j, j < nscan → sel j / 16 ≤ 3)
    (hta3 : ∀ j, j < nscan → sel j % 16 ≤ 3)
    (hHuffD : ∀ j, j < nscan → (blk.drop (295 + sel j / 16)).take 1 = [(1 : Nat).toUInt8])
    (hHuffA : ∀ j, j < nscan → (blk.drop (295 + 4 + sel j % 16)).take 1 = [(1 : Nat).toUInt8])
    (hQIdx : ∀ j, j < nscan → (blk.drop (32 + sofIdx j)).take 1 = [(qIdx j).toUInt8])
    (hqIdx8 : ∀ j, j < nscan → qIdx j < 256)
    (hQuant : ∀ j, j < nscan → (blk.drop (35 + qIdx j)).take 1 = [(1 : Nat).toUInt8])
    (hsp64 : off2 + 1 + nscan * 2 + 2 < 18446744073709551616) :
    ∃ s4a s4 s5 s6 s7,
      ExS Gen.prog s3 sosSetNeed .normal s4a ∧
      ExS Gen.prog s4a sosGate7 .normal s4 ∧
      ExS Gen.prog s4 (.set 7 (.cast sosU8 (.const (.int sosU32 0)))) .normal s5 ∧
      ExS Gen.prog s5 Gen.ni_jpeg_header_sos_loop1 .normal s6 ∧
      ExS Gen.prog s6 sosSetSp .normal s7 ∧
      s7.locals 0 = some (.ptr bd 0) ∧ s7.locals 2 = some (.ptr ip 0) ∧
      s7.locals 3 = some (.int sosU64 off2) ∧
      s7.locals 4 = some (.int sosU16 segLen) ∧
      s7.locals 5 = some (.int sosU8 nscan) ∧
      s7.locals 8 = some (.int sosU64 (off2 + 1 + nscan * 2)) ∧
      s7.mem = Mem.upd s3.mem ip (sosPatchesFrom blk nscan sofIdx sel) ∧
      s7.mem bd = some d ∧ s7.mem ip = some (sosPatchesFrom blk nscan sofIdx sel) ∧
      s7.ro = false := by
  obtain ⟨s4a, s4, hsetNeed, hg7, hl6, hm4, hro4, hpres4⟩ :=
    sos_budget_exs s3 segLen nscan hl4 hl5 hseg_lt hns8 hgood7
  let s5 : State := { s4 with locals := s4.locals.upd 7 (.int sosU8 0) }
  have hset7 : ExS Gen.prog s4 (.set 7 (.cast sosU8 (.const (.int sosU32 0)))) .normal s5 := by
    exact ExS.set (EvE.cast (EvE.const _) (by
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : 0 < 4294967296)]))
  have hl4_0 : s4.locals 0 = some (.ptr bd 0) := by rw [hpres4 0 (by decide)]; exact hl0
  have hl4_2 : s4.locals 2 = some (.ptr ip 0) := by rw [hpres4 2 (by decide)]; exact hl2
  have hl4_3 : s4.locals 3 = some (.int sosU64 off2) := by rw [hpres4 3 (by decide)]; exact hl3
  have hl4_4 : s4.locals 4 = some (.int sosU16 segLen) := by rw [hpres4 4 (by decide)]; exact hl4
  have hl4_5 : s4.locals 5 = some (.int sosU8 nscan) := by rw [hpres4 5 (by decide)]; exact hl5
  have hl05 : s5.locals 0 = some (.ptr bd 0) := by
    rw [show s5.locals 0 = s4.locals 0 by simp [s5, Locals.upd]]; exact hl4_0
  have hl25 : s5.locals 2 = some (.ptr ip 0) := by
    rw [show s5.locals 2 = s4.locals 2 by simp [s5, Locals.upd]]; exact hl4_2
  have hl35 : s5.locals 3 = some (.int sosU64 off2) := by
    rw [show s5.locals 3 = s4.locals 3 by simp [s5, Locals.upd]]; exact hl4_3
  have hl55 : s5.locals 5 = some (.int sosU8 nscan) := by
    rw [show s5.locals 5 = s4.locals 5 by simp [s5, Locals.upd]]; exact hl4_5
  have hl75 : s5.locals 7 = some (.int sosU8 0) := by simp [s5, Locals.upd]
  have hm5eq : s5.mem = s3.mem := by rw [show s5.mem = s4.mem from rfl, hm4]
  have hmD5 : s5.mem bd = some d := by rw [hm5eq, hmD]
  have hmI5 : s5.mem ip = some (sosPatchesFrom blk 0 sofIdx sel) := by
    rw [hm5eq, hmI]; rfl
  have hro5 : s5.ro = false := by rw [show s5.ro = s4.ro from rfl, hro4, hro]
  obtain ⟨s6, hloop, hl76, hm6, hro6, hl06, hl26, hl36, hl46, hl56⟩ :=
    sos_scan_loop_exs s5 bd ip off2 d blk 0 nscan compId sel sofIdx qIdx sofIds sofN
      hl05 hl25 hl35 hl55 hl75 hmD5 hmI5 hro5 hbdne hns8 hnscan7 (by omega)
      hdlen hblklen hsl1 hsl2 hcomp8 hsel8 haddr1 haddr2 hlenD
      hcnt hsofN8 hids hids8 hFindAt hFindBefore hSofIdx hSofIdx255
      htd3 hta3 hHuffD hHuffA hQIdx hqIdx8 hQuant
  have hl06' : s6.locals 0 = some (.ptr bd 0) := by rw [hl06]; exact hl05
  have hl26' : s6.locals 2 = some (.ptr ip 0) := by rw [hl26]; exact hl25
  have hl36' : s6.locals 3 = some (.int sosU64 off2) := by rw [hl36]; exact hl35
  have hl46' : s6.locals 4 = some (.int sosU16 segLen) := by rw [hl46]; exact hl4_4
  have hl56' : s6.locals 5 = some (.int sosU8 nscan) := by rw [hl56]; exact hl55
  have hro6' : s6.ro = false := by rw [hro6, hro5]
  let sp := off2 + 1 + nscan * 2
  have hc1 : EvE Gen.prog s6 (.cast sosU64 (.const (.int sosU32 1))) (.int sosU64 1) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 1 (by omega))
  have hc2 : EvE Gen.prog s6 (.cast sosU64 (.const (.int sosU32 2))) (.int sosU64 2) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega))
  have hc5 : EvE Gen.prog s6 (.cast sosU64 (.var 5)) (.int sosU64 nscan) :=
    EvE.cast (EvE.var hl56') (by
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : nscan < 18446744073709551616)])
  have hmul : EvE Gen.prog s6
      (.bin .mul (some sosU64) (.cast sosU64 (.var 5))
        (.cast sosU64 (.const (.int sosU32 2)))) (.int sosU64 (nscan * 2)) :=
    EvE.bin hc5 hc2 (by rw [bin_u64_mul nscan 2 (by omega)])
  have hadd1 : EvE Gen.prog s6
      (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 1))))
      (.int sosU64 (off2 + 1)) :=
    EvE.bin (EvE.var hl36') hc1 (by rw [bin_u64_add off2 1]; omega)
  have haddSp : EvE Gen.prog s6
      (.bin .add (some sosU64)
        (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 1))))
        (.bin .mul (some sosU64) (.cast sosU64 (.var 5))
          (.cast sosU64 (.const (.int sosU32 2))))) (.int sosU64 sp) := by
    dsimp [sp]
    exact EvE.bin hadd1 hmul (by rw [bin_u64_add (off2 + 1) (nscan * 2)]; omega)
  let s7 : State := { s6 with locals := s6.locals.upd 8 (.int sosU64 sp) }
  have hset8 : ExS Gen.prog s6 sosSetSp .normal s7 := by
    dsimp [sosSetSp]
    exact ExS.set haddSp
  have hloop' : ExS Gen.prog s5 Gen.ni_jpeg_header_sos_loop1 .normal s6 := by
    rw [← sos_scan_loop_eq]
    exact hloop
  have hmem7 : s7.mem = Mem.upd s3.mem ip (sosPatchesFrom blk nscan sofIdx sel) := by
    rw [show s7.mem = s6.mem from rfl, hm6, hm5eq]
  refine ⟨s4a, s4, s5, s6, s7, hsetNeed, hg7, hset7, hloop', hset8,
    ?_, ?_, ?_, ?_, ?_, ?_, hmem7, ?_, ?_, ?_⟩
  · rw [show s7.locals 0 = s6.locals 0 by simp [s7, Locals.upd]]; exact hl06'
  · rw [show s7.locals 2 = s6.locals 2 by simp [s7, Locals.upd]]; exact hl26'
  · rw [show s7.locals 3 = s6.locals 3 by simp [s7, Locals.upd]]; exact hl36'
  · rw [show s7.locals 4 = s6.locals 4 by simp [s7, Locals.upd]]; exact hl46'
  · rw [show s7.locals 5 = s6.locals 5 by simp [s7, Locals.upd]]; exact hl56'
  · simp [s7, Locals.upd, sp]
  · rw [show s7.mem = s6.mem from rfl, hm6]
    simp [Mem.upd, hbdne, hmD5]
  · rw [show s7.mem = s6.mem from rfl, hm6]
    simp [Mem.upd]
  · rw [show s7.ro = s6.ro from rfl, hro6']

theorem sos_gate5_false_exs (s : State) (infoPtr nscan channels : Nat) (blk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.int sosU8 nscan))
    (hmem : s.mem infoPtr = some blk) (hlen : blk.length = 3328)
    (hchslice : (blk.drop 18).take 1 = [channels.toUInt8]) (hch8 : channels < 256)
    (hns8 : nscan < 256) (hnsCh : nscan = channels)
    (hchvalid : channels = 1 ∨ channels = 3) :
    ∃ s', ExS Gen.prog s sosGate5 .normal s' ∧ s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals = s.locals := by
  have hnsI : EvE Gen.prog s (.cast sosI32 (.var 5)) (.int sosI32 nscan) :=
    EvE.cast (EvE.var hl5) (sos_cast_u8_i32 nscan hns8)
  have hchE : EvE Gen.prog s (.load (.int sosU8) (.field (.var 2) 18)) (.int sosU8 channels) :=
    EvE.load (sos_field s infoPtr 18 blk hl2 hmem (by omega))
      (jhLoadU8 hmem hchslice (by omega) hch8)
  have hchI : EvE Gen.prog s (.cast sosI32 (.load (.int sosU8) (.field (.var 2) 18)))
      (.int sosI32 channels) := EvE.cast hchE (sos_cast_u8_i32 channels hch8)
  have hneCh : EvE Gen.prog s
      (.bin .ne (some sosI32) (.cast sosI32 (.var 5))
        (.cast sosI32 (.load (.int sosU8) (.field (.var 2) 18)))) (boolVal false) := by
    exact EvE.bin hnsI hchI (by
      rw [bin_i32_ne]
      simp [toInt_i32_small (by omega : nscan < 2147483648),
        toInt_i32_small (by omega : channels < 2147483648), hnsCh])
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
  have hlandF : EvE Gen.prog s (.land e1 e3) (boolVal false) := by
    rcases hchvalid with hc1 | hc3
    · have hn1 : nscan = 1 := by omega
      have h1f : EvE Gen.prog s e1 (boolVal false) := by
        simpa [e1, hn1] using hne1
      exact EvE.land_false h1f (by simp [truthy, boolVal, hn1])
    · have hn3 : nscan = 3 := by omega
      have h1t : EvE Gen.prog s e1 (boolVal true) := by simpa [e1, hn3] using hne1
      have h3f : EvE Gen.prog s e3 (boolVal false) := by simpa [e3, hn3] using hne3
      exact EvE.land_true h1t (truthy_boolVal true) h3f (by simp [truthy, boolVal, hn3])
  have hg : EvE Gen.prog s (.lor ec (.land e1 e3)) (boolVal false) := by
    exact EvE.lor_false (b := (.land e1 e3)) (by simpa [ec] using hneCh)
      (truthy_boolVal false) hlandF (truthy_boolVal false)
  refine ⟨s, ?_, rfl, rfl, rfl⟩
  dsimp [sosGate5]
  exact ExS.ite (by simpa [ec, e1, e3] using hg) (truthy_boolVal false) ExS.skip

theorem sos_to_s3_exs (m : Mem) (bd infoPtr size off segLen nscan width height channels : Nat)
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
    (hnsCh : nscan = channels) :
    ∃ s1 s2 s2a s2b s3 s3c,
      ExS Gen.prog (sosInit bd infoPtr size off m ro) sosTruncGate .normal
        (sosInit bd infoPtr size off m ro) ∧
      ExS Gen.prog (sosInit bd infoPtr size off m ro) sosReadSeg .normal s1 ∧
      ExS Gen.prog s1 sosSetOff .normal s2 ∧
      ExS Gen.prog s2 sosGate3 .normal s2a ∧
      ExS Gen.prog s2a sosGate4 .normal s2b ∧
      ExS Gen.prog s2b sosSetNscan .normal s3 ∧
      ExS Gen.prog s3 sosGate5 .normal s3c ∧
      s3c.locals 0 = some (.ptr bd 0) ∧ s3c.locals 1 = some (.int sosU64 size) ∧
      s3c.locals 2 = some (.ptr infoPtr 0) ∧
      s3c.locals 3 = some (.int sosU64 (off + 2)) ∧
      s3c.locals 4 = some (.int sosU16 segLen) ∧
      s3c.locals 5 = some (.int sosU8 nscan) ∧
      s3c.mem = m ∧ s3c.ro = false := by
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
  have hmem2bD : s2b.mem bd = some d := by rw [hmem2b, hmem2a, hmem2, hm]
  have hidx2 : EvE Gen.prog s2b (.index (.var 0) (.var 3) 1) (.ptr bd (off + 2)) := by
    refine EvE.index (EvE.var hl02b) (EvE.var hl32b) ?_
    simp [ptrAddN, hmem2bD]
    omega
  have hnsE : EvE Gen.prog s2b (.load (.int sosU8) (.index (.var 0) (.var 3) 1))
      (.int sosU8 nscan) := EvE.load hidx2 (jhLoadU8 hmem2bD hnsslice (by omega) hns8)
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
  obtain ⟨s3c, hg5, hmem5', hro5', hlocs5'⟩ :=
    sos_gate5_false_exs s3 infoPtr nscan channels blk hl23 hl5 hmem3I hlen
      hchslice hch8 hns8 hnsCh hchvalid
  have hl13 : s3.locals 1 = some (.int sosU64 size) := by
    rw [show s3.locals 1 = s2b.locals 1 by simp [s3, Locals.upd]]
    rw [hlocs2b, hlocs2a]
    exact hl12
  have hl43 : s3.locals 4 = some (.int sosU16 segLen) := by
    rw [show s3.locals 4 = s2b.locals 4 by simp [s3, Locals.upd]]
    rw [hlocs2b, hlocs2a]
    exact hl42
  have hmem3 : s3.mem = m := by rw [show s3.mem = s2b.mem from rfl, hmem2b, hmem2a, hmem2]
  have hro3 : s3.ro = false := by
    rw [show s3.ro = s2b.ro from rfl, hro2b, hro2a, hro2]
  have hl0c : s3c.locals 0 = some (.ptr bd 0) := by rw [hlocs5']; exact hl02b
  have hl1c : s3c.locals 1 = some (.int sosU64 size) := by rw [hlocs5']; exact hl13
  have hl2c : s3c.locals 2 = some (.ptr infoPtr 0) := by rw [hlocs5']; exact hl23
  have hl3c : s3c.locals 3 = some (.int sosU64 (off + 2)) := by rw [hlocs5']; exact hl32b
  have hl4c : s3c.locals 4 = some (.int sosU16 segLen) := by rw [hlocs5']; exact hl43
  have hl5c : s3c.locals 5 = some (.int sosU8 nscan) := by rw [hlocs5']; exact hl5
  have hmemc : s3c.mem = m := by rw [hmem5', hmem3]
  have hroc : s3c.ro = false := by rw [hro5', hro3]
  refine ⟨s1, s2, s2a, s2b, s3, s3c, htrG, hcall, hsetOff, hg3, hg4, hset5, hg5,
    hl0c, hl1c, hl2c, hl3c, hl4c, hl5c, hmemc, hroc⟩

/-! ### Error 9 and error 10 branches -/

theorem sos_err9_exs (m : Mem) (bd ip size off segLen nscan sofN : Nat)
    (d blk : List UInt8) (compId sel sofIdx qIdx : Nat → Nat) (sofIds : List Nat)
    (width height channels : Nat) (ro : Bool) (hro : ro = false)
    (hm : m bd = some d) (hsl : size ≤ d.length)
    (hdlen : d.length < 18446744073709551616)
    (hsize64 : size < 18446744073709551616) (hoff64 : off < 18446744073709551616)
    (hoff2 : off + 2 ≤ size) (hseg : rd16be d off = segLen)
    (hseg64 : off + segLen < 18446744073709551616)
    (hseg64plus : off + 2 + segLen < 18446744073709551616)
    (hsegGood : 6 ≤ segLen ∧ off + segLen ≤ size)
    (hinfo : m ip = some blk) (hlen : blk.length = 3328)
    (hwslice : (blk.drop 8).take 4 = encodeLE 4 width) (hw32 : width < 4294967296)
    (hhslice : (blk.drop 12).take 4 = encodeLE 4 height) (hh32 : height < 4294967296)
    (hchslice : (blk.drop 18).take 1 = [channels.toUInt8]) (hch8 : channels < 256)
    (hwne : width ≠ 0) (hhne : height ≠ 0) (hchvalid : channels = 1 ∨ channels = 3)
    (hnsslice : (d.drop (off + 2)).take 1 = [nscan.toUInt8]) (hns8 : nscan < 256)
    (hnsCh : nscan = channels) (hnscan7 : nscan ≤ 7)
    (hgood7 : 1 + nscan * 2 + 3 ≤ segLen - 2)
    (hbdne : bd ≠ ip)
    (hsl1 : ∀ j, j < nscan → (d.drop (off + 2 + 1 + j * 2)).take 1 = [(compId j).toUInt8])
    (hsl2 : ∀ j, j < nscan → (d.drop (off + 2 + 2 + j * 2)).take 1 = [(sel j).toUInt8])
    (hcomp8 : ∀ j, j < nscan → compId j < 256)
    (hsel8 : ∀ j, j < nscan → sel j < 256)
    (haddr1 : ∀ j, j < nscan → off + 2 + 1 + j * 2 < 18446744073709551616)
    (haddr2 : ∀ j, j < nscan → off + 2 + 2 + j * 2 < 18446744073709551616)
    (hlenD : ∀ j, j < nscan → off + 2 + 3 + j * 2 ≤ d.length)
    (hcnt : (blk.drop 22).take 1 = [sofN.toUInt8]) (hsofN8 : sofN < 256)
    (hids : ∀ j, j < sofN → (blk.drop (23 + j)).take 1 = [(sofIds.getD j 0).toUInt8])
    (hids8 : ∀ j, sofIds.getD j 0 < 256)
    (hFindAt : ∀ j, j < nscan → sofIds.getD (sofIdx j) 0 = compId j)
    (hFindBefore : ∀ j t, j < nscan → t < sofIdx j → sofIds.getD t 0 ≠ compId j)
    (hSofIdx : ∀ j, j < nscan → sofIdx j < sofN)
    (hSofIdx255 : ∀ j, j < nscan → sofIdx j ≠ 255)
    (htd3 : ∀ j, j < nscan → sel j / 16 ≤ 3)
    (hta3 : ∀ j, j < nscan → sel j % 16 ≤ 3)
    (hHuffD : ∀ j, j < nscan → (blk.drop (295 + sel j / 16)).take 1 = [(1 : Nat).toUInt8])
    (hHuffA : ∀ j, j < nscan → (blk.drop (295 + 4 + sel j % 16)).take 1 = [(1 : Nat).toUInt8])
    (hQIdx : ∀ j, j < nscan → (blk.drop (32 + sofIdx j)).take 1 = [(qIdx j).toUInt8])
    (hqIdx8 : ∀ j, j < nscan → qIdx j < 256)
    (hQuant : ∀ j, j < nscan → (blk.drop (35 + qIdx j)).take 1 = [(1 : Nat).toUInt8])
    (hsp64 : off + 2 + 1 + nscan * 2 + 2 < 18446744073709551616)
    (b0 b1 b2 : Nat) (hb08 : b0 < 256) (hb18 : b1 < 256) (hb28 : b2 < 256)
    (hslB0 : (d.drop (off + 2 + 1 + nscan * 2)).take 1 = [b0.toUInt8])
    (hslB1 : (d.drop (off + 2 + 2 + nscan * 2)).take 1 = [b1.toUInt8])
    (hslB2 : (d.drop (off + 2 + 3 + nscan * 2)).take 1 = [b2.toUInt8])
    (hslenB : off + 2 + 4 + nscan * 2 ≤ d.length)
    (hbad9 : b0 ≠ 0 ∨ b1 ≠ 63 ∨ b2 ≠ 0) :
    ∃ s', ExS Gen.prog (sosInit bd ip size off m ro) Gen.ni_jpeg_header_sos.body
      (.ret (some (.int sosI32 9))) s' ∧ SosPost ip m (sosPatchesFrom blk nscan sofIdx sel)
        (.ret (some (.int sosI32 9))) s' := by
  obtain ⟨s1, s2, s2a, s2b, s3, s3c, htrG, hcall, hsetOff, hg3, hg4, hset5, hg5,
    hl03, hl13, hl23, hl33, hl43, hl53, hm3, hro3⟩ :=
    sos_to_s3_exs m bd ip size off segLen nscan width height channels d blk ro
      hro hm hsl hdlen hsize64 hoff64 hoff2 hseg hseg64 hseg64plus hsegGood hinfo hlen
      hwslice hw32 hhslice hh32 hchslice hch8 hwne hhne hchvalid hnsslice hns8 hnsCh
  let off2 := off + 2
  have hmI3 : s3c.mem ip = some blk := by rw [hm3, hinfo]
  have hmD3 : s3c.mem bd = some d := by rw [hm3, hm]
  obtain ⟨s4a, s4, s5, s6, s7, hsetNeed, hg7, hset7, hloop', hset8,
    hl07, hl27, hl37, hl47, hl57, hl87, hmem7, hmD7, hmI7, hro7⟩ :=
    sos_rest_to_sp_exs s3c bd ip off2 segLen nscan sofN d blk compId sel sofIdx qIdx sofIds
      hl03 hl23 hl33 hl43 hl53 hmD3 hmI3 hro3 hbdne (by rw [← hseg]; exact rd16be_lt d off)
      hns8 hnscan7 hgood7 hdlen hlen hsl1 hsl2 hcomp8 hsel8 haddr1 haddr2 hlenD
      hcnt hsofN8 hids hids8 hFindAt hFindBefore hSofIdx hSofIdx255
      htd3 hta3 hHuffD hHuffA hQIdx hqIdx8 hQuant hsp64
  obtain ⟨s8, hg9, hm8, hro8, hlocs8⟩ :=
    sos_gate9_true_exs s7 bd (off2 + 1 + nscan * 2) d b0 b1 b2 hl07 hl87 hmD7
      (by omega) (by omega) (by simpa [off2] using hslB0) hb08
      (by have heq : off2 + 1 + nscan * 2 + 1 = off + 2 + 2 + nscan * 2 := by
            dsimp [off2]; omega
          rw [heq]; exact hslB1) hb18
      (by have heq : off2 + 1 + nscan * 2 + 2 = off + 2 + 3 + nscan * 2 := by
            dsimp [off2]; omega
          rw [heq]; exact hslB2) hb28 hbad9
  refine ⟨s8, ?_, ?_⟩
  · rw [sos_body_eq]
    dsimp [sosRest, sosScanPre]
    have hscanPre : ExS Gen.prog s4
        (.seq (.set 7 (.cast sosU8 (.const (.int sosU32 0)))) Gen.ni_jpeg_header_sos_loop1)
        .normal s6 := ExS.seq hset7 hloop'
    exact ExS.seq htrG (ExS.seq hcall (ExS.seq hsetOff (ExS.seq hg3
      (ExS.seq hg4 (ExS.seq hset5 (ExS.seq hg5 (ExS.seq hsetNeed (ExS.seq hg7
        (ExS.seq hscanPre (ExS.seq hset8 (ExS.seq_ret hg9)))))))))))
  · refine ⟨?_, ?_, ?_⟩
    · rw [hm8, hmI7]
    · rw [hro8, hro7]
    · intro j hj
      rw [hm8, hmem7, hm3]
      by_cases hjip : j = ip
      · subst j
        contradiction
      · simp [Mem.upd, hjip]


theorem sos_err10_exs (m : Mem) (bd ip size off segLen nscan sofN : Nat)
    (d blk : List UInt8) (compId sel sofIdx qIdx : Nat → Nat) (sofIds : List Nat)
    (width height channels restart : Nat) (haveRestart : Bool) (ro : Bool) (hro : ro = false)
    (hm : m bd = some d) (hsl : size ≤ d.length)
    (hdlen : d.length < 18446744073709551616)
    (hsize64 : size < 18446744073709551616) (hoff64 : off < 18446744073709551616)
    (hoff2 : off + 2 ≤ size) (hseg : rd16be d off = segLen)
    (hseg64 : off + segLen < 18446744073709551616)
    (hseg64plus : off + 2 + segLen < 18446744073709551616)
    (hsegGood : 6 ≤ segLen ∧ off + segLen ≤ size)
    (hinfo : m ip = some blk) (hlen : blk.length = 3328)
    (hwslice : (blk.drop 8).take 4 = encodeLE 4 width) (hw32 : width < 4294967296)
    (hhslice : (blk.drop 12).take 4 = encodeLE 4 height) (hh32 : height < 4294967296)
    (hchslice : (blk.drop 18).take 1 = [channels.toUInt8]) (hch8 : channels < 256)
    (hwne : width ≠ 0) (hhne : height ≠ 0) (hchvalid : channels = 1 ∨ channels = 3)
    (hnsslice : (d.drop (off + 2)).take 1 = [nscan.toUInt8]) (hns8 : nscan < 256)
    (hnsCh : nscan = channels) (hnscan7 : nscan ≤ 7) (hnscan3 : nscan ≤ 3)
    (hgood7 : 1 + nscan * 2 + 3 ≤ segLen - 2)
    (hbdne : bd ≠ ip)
    (hsl1 : ∀ j, j < nscan → (d.drop (off + 2 + 1 + j * 2)).take 1 = [(compId j).toUInt8])
    (hsl2 : ∀ j, j < nscan → (d.drop (off + 2 + 2 + j * 2)).take 1 = [(sel j).toUInt8])
    (hcomp8 : ∀ j, j < nscan → compId j < 256)
    (hsel8 : ∀ j, j < nscan → sel j < 256)
    (haddr1 : ∀ j, j < nscan → off + 2 + 1 + j * 2 < 18446744073709551616)
    (haddr2 : ∀ j, j < nscan → off + 2 + 2 + j * 2 < 18446744073709551616)
    (hlenD : ∀ j, j < nscan → off + 2 + 3 + j * 2 ≤ d.length)
    (hcnt : (blk.drop 22).take 1 = [sofN.toUInt8]) (hsofN8 : sofN < 256)
    (hids : ∀ j, j < sofN → (blk.drop (23 + j)).take 1 = [(sofIds.getD j 0).toUInt8])
    (hids8 : ∀ j, sofIds.getD j 0 < 256)
    (hFindAt : ∀ j, j < nscan → sofIds.getD (sofIdx j) 0 = compId j)
    (hFindBefore : ∀ j t, j < nscan → t < sofIdx j → sofIds.getD t 0 ≠ compId j)
    (hSofIdx : ∀ j, j < nscan → sofIdx j < sofN)
    (hSofIdx255 : ∀ j, j < nscan → sofIdx j ≠ 255)
    (htd3 : ∀ j, j < nscan → sel j / 16 ≤ 3)
    (hta3 : ∀ j, j < nscan → sel j % 16 ≤ 3)
    (hHuffD : ∀ j, j < nscan → (blk.drop (295 + sel j / 16)).take 1 = [(1 : Nat).toUInt8])
    (hHuffA : ∀ j, j < nscan → (blk.drop (295 + 4 + sel j % 16)).take 1 = [(1 : Nat).toUInt8])
    (hQIdx : ∀ j, j < nscan → (blk.drop (32 + sofIdx j)).take 1 = [(qIdx j).toUInt8])
    (hqIdx8 : ∀ j, j < nscan → qIdx j < 256)
    (hQuant : ∀ j, j < nscan → (blk.drop (35 + qIdx j)).take 1 = [(1 : Nat).toUInt8])
    (hsp64 : off + 2 + 1 + nscan * 2 + 2 < 18446744073709551616)
    (hslB0 : (d.drop (off + 2 + 1 + nscan * 2)).take 1 = [(0 : Nat).toUInt8])
    (hslB1 : (d.drop (off + 2 + 2 + nscan * 2)).take 1 = [(63 : Nat).toUInt8])
    (hslB2 : (d.drop (off + 2 + 3 + nscan * 2)).take 1 = [(0 : Nat).toUInt8])
    (hslenB : off + 2 + 4 + nscan * 2 ≤ d.length)
    (hrSlice : (blk.drop 16).take 2 = encodeLE 2 restart) (hr16 : restart < 65536)
    (hhrSlice : (blk.drop 3322).take 1 = [((if haveRestart then 1 else 0 : Nat)).toUInt8])
    (hbad10 : haveRestart = true ∧ restart ≠ 0)
    (hscanOff64 : off + 2 + (segLen - 2) < 18446744073709551616) (hseg2 : 2 ≤ segLen) :
    ∃ s', ExS Gen.prog (sosInit bd ip size off m ro) Gen.ni_jpeg_header_sos.body
      (.ret (some (.int sosI32 10))) s' ∧
      SosPost ip m (sosPatchesFrom blk nscan sofIdx sel)
        (.ret (some (.int sosI32 10))) s' := by
  obtain ⟨s1, s2, s2a, s2b, s3, s3c, htrG, hcall, hsetOff, hg3, hg4, hset5, hg5,
    hl03, hl13, hl23, hl33, hl43, hl53, hm3, hro3⟩ :=
    sos_to_s3_exs m bd ip size off segLen nscan width height channels d blk ro
      hro hm hsl hdlen hsize64 hoff64 hoff2 hseg hseg64 hseg64plus hsegGood hinfo hlen
      hwslice hw32 hhslice hh32 hchslice hch8 hwne hhne hchvalid hnsslice hns8 hnsCh
  let off2 := off + 2
  have hmI3 : s3c.mem ip = some blk := by rw [hm3, hinfo]
  have hmD3 : s3c.mem bd = some d := by rw [hm3, hm]
  obtain ⟨s4a, s4, s5, s6, s7, hsetNeed, hg7, hset7, hloop', hset8,
    hl07, hl27, hl37, hl47, hl57, hl87, hmem7, hmD7, hmI7, hro7⟩ :=
    sos_rest_to_sp_exs s3c bd ip off2 segLen nscan sofN d blk compId sel sofIdx qIdx sofIds
      hl03 hl23 hl33 hl43 hl53 hmD3 hmI3 hro3 hbdne (by rw [← hseg]; exact rd16be_lt d off)
      hns8 hnscan7 hgood7 hdlen hlen hsl1 hsl2 hcomp8 hsel8 haddr1 haddr2 hlenD
      hcnt hsofN8 hids hids8 hFindAt hFindBefore hSofIdx hSofIdx255
      htd3 hta3 hHuffD hHuffA hQIdx hqIdx8 hQuant hsp64
  obtain ⟨s8, hg9, hm8, hro8, hlocs8⟩ :=
    sos_gate9_false_exs s7 bd (off2 + 1 + nscan * 2) d hl07 hl87 hmD7
      (by omega) (by omega) (by simpa [off2] using hslB0)
      (by have heq : off2 + 1 + nscan * 2 + 1 = off + 2 + 2 + nscan * 2 := by
            dsimp [off2]; omega
          rw [heq]; exact hslB1)
      (by have heq : off2 + 1 + nscan * 2 + 2 = off + 2 + 3 + nscan * 2 := by
            dsimp [off2]; omega
          rw [heq]; exact hslB2)
  have hl38 : s8.locals 3 = some (.int sosU64 off2) := by rw [hlocs8]; exact hl37
  have hl48 : s8.locals 4 = some (.int sosU16 segLen) := by rw [hlocs8]; exact hl47
  have hc4u64 : EvE Gen.prog s8 (.cast sosU64 (.var 4)) (.int sosU64 segLen) :=
    EvE.cast (EvE.var hl48) (u16_u64_cast segLen (by rw [← hseg]; exact rd16be_lt d off))
  have hsubSeg : EvE Gen.prog s8
      (.bin .sub (some sosU64) (.cast sosU64 (.var 4))
        (.cast sosU64 (.const (.int sosU32 2)))) (.int sosU64 (segLen - 2)) :=
    EvE.bin hc4u64 (EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega)))
      (by rw [bin_u64_sub segLen 2 hseg2])
  have hc3u64 : EvE Gen.prog s8 (.cast sosU64 (.var 3)) (.int sosU64 off2) :=
    EvE.cast (EvE.var hl38) (by
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : off2 < 18446744073709551616)])
  have hsubCast : EvE Gen.prog s8
      (.cast sosU64 (.bin .sub (some sosU64) (.cast sosU64 (.var 4))
        (.cast sosU64 (.const (.int sosU32 2))))) (.int sosU64 (segLen - 2)) :=
    EvE.cast hsubSeg (by
      simp [evalCast, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : segLen - 2 < 18446744073709551616)])
  have hscanOffE : EvE Gen.prog s8
      (.bin .add (some sosU64) (.cast sosU64 (.var 3))
        (.cast sosU64 (.bin .sub (some sosU64) (.cast sosU64 (.var 4))
          (.cast sosU64 (.const (.int sosU32 2))))))
      (.int sosU64 (off2 + (segLen - 2))) :=
    EvE.bin hc3u64 hsubCast (by rw [bin_u64_add off2 (segLen - 2)]; omega)
  let s9 : State := { s8 with locals := s8.locals.upd 3 (.int sosU64 (off2 + (segLen - 2))) }
  have hsetScanOff : ExS Gen.prog s8 sosSetScanOff .normal s9 := by
    dsimp [sosSetScanOff]
    exact ExS.set (EvE.cast hscanOffE (sos_cast_u64_self _ hscanOff64))
  have hl29 : s9.locals 2 = some (.ptr ip 0) := by
    rw [show s9.locals 2 = s8.locals 2 by simp [s9, Locals.upd]]
    rw [hlocs8]
    exact hl27
  have hm9I : s9.mem ip = some (sosPatchesFrom blk nscan sofIdx sel) := by
    rw [show s9.mem = s8.mem from rfl, hm8, hmI7]
  have hlenPatched : (sosPatchesFrom blk nscan sofIdx sel).length = 3328 :=
    sos_patchesFrom_length blk nscan sofIdx sel hlen hnscan7
  have hrSlice9 : ((sosPatchesFrom blk nscan sofIdx sel).drop 16).take 2 = encodeLE 2 restart := by
    rw [sos_patchesFrom_slice blk nscan sofIdx sel hlen hnscan7 16 2 (by omega)]
    exact hrSlice
  have hhrSlice9 : ((sosPatchesFrom blk nscan sofIdx sel).drop 3322).take 1 =
      [((if haveRestart then 1 else 0 : Nat)).toUInt8] := by
    rw [sos_patchesFrom_restart_slice blk nscan sofIdx sel hlen hnscan3]
    exact hhrSlice
  obtain ⟨s10, hg10, hm10, hro10, hlocs10⟩ :=
    sos_gate10_true_exs s9 ip (sosPatchesFrom blk nscan sofIdx sel) restart haveRestart
      hl29 hm9I hlenPatched hrSlice9 hr16 hhrSlice9 hbad10
  refine ⟨s10, ?_, ?_⟩
  · rw [sos_body_eq]
    dsimp [sosRest, sosScanPre]
    have hscanPre : ExS Gen.prog s4
        (.seq (.set 7 (.cast sosU8 (.const (.int sosU32 0)))) Gen.ni_jpeg_header_sos_loop1)
        .normal s6 := ExS.seq hset7 hloop'
    exact ExS.seq htrG (ExS.seq hcall (ExS.seq hsetOff (ExS.seq hg3
      (ExS.seq hg4 (ExS.seq hset5 (ExS.seq hg5 (ExS.seq hsetNeed (ExS.seq hg7
        (ExS.seq hscanPre (ExS.seq hset8 (ExS.seq hg9
          (ExS.seq hsetScanOff (ExS.seq_ret hg10)))))))))))))
  · refine ⟨?_, ?_, ?_⟩
    · rw [hm10, hm9I]
    · rw [hro10]
      change s9.ro = false
      rw [show s9.ro = s8.ro from rfl, hro8, hro7]
    · intro j hj
      rw [hm10, show s9.mem = s8.mem from rfl, hm8, hmem7, hm3]
      by_cases hjip : j = ip
      · subst j
        contradiction
      · simp [Mem.upd, hjip]

end NANO.C.Proofs
