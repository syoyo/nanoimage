/-
  Full refinement of the SOS segment helper `ni_jpeg_header_sos` (fid 52).

  This file complements `NiJpegHeaderSos.lean` (the early truncation gate) and
  proves the rest of the generated helper: the segment-length, frame-layout and
  scan-count gates, the per-component scan loop, the spectral/restart checks
  and the three final `ni_jpeg_info` stores.  The success path returns 0,
  writes exactly the specified bytes, preserves all other memory, and matches
  the SOS branch of `NANO.jpegSOS` / `jpegSeg`.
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

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

abbrev sosU8 : IntTy := ⟨8, false⟩
abbrev sosU16 : IntTy := ⟨16, false⟩
abbrev sosU32 : IntTy := ⟨32, false⟩
abbrev sosU64 : IntTy := ⟨64, false⟩
abbrev sosI32 : IntTy := ⟨32, true⟩

theorem sos_cast_u64_self (n : Nat) (hn : n < 18446744073709551616) :
    evalCast sosU64 (.int sosU64 n) = .ok (.int sosU64 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hn]

theorem sos_cast_u32_u64 (n : Nat) (hn : n < 4294967296) :
    evalCast sosU64 (.int sosU32 n) = .ok (.int sosU64 n) := u32_u64_cast n hn

theorem sos_cast_u16_u32 (n : Nat) (hn : n < 65536) :
    evalCast sosU32 (.int sosU16 n) = .ok (.int sosU32 n) := u16_u32_cast n hn

theorem sos_cast_u8_u32 (n : Nat) (hn : n < 256) :
    evalCast sosU32 (.int sosU8 n) = .ok (.int sosU32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

theorem sos_cast_u8_i32 (n : Nat) (hn : n < 256) :
    evalCast sosI32 (.int sosU8 n) = .ok (.int sosI32 n) := by
  simp [evalCast, IntTy.modulus, IntTy.toInt, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

private theorem sos_ptrAddN {m : Mem} {b o k : Nat} {blk : List UInt8}
    (hm : m b = some blk) (hk : o + k ≤ blk.length) :
    ptrAddN m (.ptr b o) k = .ok (.ptr b (o + k)) := by
  simp [ptrAddN, hm, ite_eq_left_iff]
  omega

theorem sos_field (s : State) (ip off : Nat) (blk : List UInt8)
    (hl : s.locals 2 = some (.ptr ip 0)) (hm : s.mem ip = some blk)
    (hoff : off ≤ blk.length) :
    EvE Gen.prog s (.field (.var 2) off) (.ptr ip off) := by
  exact EvE.field (EvE.var hl) (by
    simp [ptrAddN, hm, ite_eq_left_iff]
    omega)

private theorem sos_load_u8_at {s : State} {a : Expr} {bd k v : Nat} {d : List UInt8}
    (ha : EvE Gen.prog s a (.ptr bd k)) (hm : s.mem bd = some d)
    (hs : (d.drop k).take 1 = [v.toUInt8]) (hk : k + 1 ≤ d.length) (hv : v < 256) :
    EvE Gen.prog s (.load (.int sosU8) a) (.int sosU8 v) :=
  EvE.load ha (jhLoadU8 hm hs hk hv)

private theorem sos_eval_un_lnot (b : Bool) :
    evalUn .lnot sosI32 (boolVal b) = .ok (boolVal (!b)) := by
  simp [evalUn, truthy, boolVal]

private theorem sos_byteAt_of_slice {d : List UInt8} {k v : Nat} (hv : v < 256)
    (h : (d.drop k).take 1 = [v.toUInt8]) : byteAt d k = v := by
  rw [byteAt]
  have h0 : (d.drop k).getD 0 (0 : UInt8) = v.toUInt8 := by
    rw [← show ([v.toUInt8] : List UInt8).getD 0 (0 : UInt8) = v.toUInt8 by simp]
    rw [← h]
    simp
  have h1 := congrArg UInt8.toNat h0
  simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hv] using h1

/-! ### Statement aliases (definitionally equal to the generated body) -/

def sosTruncGate : Stmt :=
  .ite (.bin .gt (some sosU64)
    (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 2))))
    (.var 1))
    (.ret (some (.const (.int sosI32 2)))) .skip

def sosReadSeg : Stmt :=
  .call (some 4) 3 [(.index (.var 0) (.var 3) 1)]

def sosSetOff : Stmt :=
  .set 3 (.cast sosU64 (.bin .add (some sosU64) (.cast sosU64 (.var 3))
    (.cast sosU64 (.cast sosU64 (.const (.int sosU32 2))))))

def sosGate3 : Stmt :=
  .ite (.lor
    (.bin .lt (some sosU32) (.cast sosU32 (.var 4)) (.const (.int sosU32 6)))
    (.bin .gt (some sosU64)
      (.bin .sub (some sosU64)
        (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.var 4)))
        (.cast sosU64 (.const (.int sosU32 2))))
      (.var 1)))
    (.ret (some (.const (.int sosI32 3)))) .skip

def sosGate4 : Stmt :=
  .ite (.lor
    (.lor
      (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 8))
        (.const (.int sosU32 0)))
      (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 12))
        (.const (.int sosU32 0))))
    (.un .lnot sosI32 (.lor
      (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
        (.const (.int sosU32 1)))
      (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
        (.const (.int sosU32 3))))))
    (.ret (some (.const (.int sosI32 4)))) .skip

def sosSetNscan : Stmt :=
  .set 5 (.load (.int sosU8) (.index (.var 0) (.var 3) 1))

def sosGate5 : Stmt :=
  .ite (.lor
    (.bin .ne (some sosI32) (.cast sosI32 (.var 5))
      (.cast sosI32 (.load (.int sosU8) (.field (.var 2) 18))))
    (.land
      (.bin .ne (some sosU32) (.cast sosU32 (.var 5)) (.const (.int sosU32 1)))
      (.bin .ne (some sosU32) (.cast sosU32 (.var 5)) (.const (.int sosU32 3)))))
    (.ret (some (.const (.int sosI32 5)))) .skip

def sosSetNeed : Stmt :=
  .set 6 (.bin .add (some sosU64)
    (.bin .add (some sosU64) (.cast sosU64 (.const (.int sosU32 1)))
      (.bin .mul (some sosU64) (.cast sosU64 (.var 5))
        (.cast sosU64 (.const (.int sosU32 2)))))
    (.cast sosU64 (.const (.int sosU32 3))))

def sosGate7 : Stmt :=
  .ite (.bin .lt (some sosU64)
    (.bin .sub (some sosU64) (.cast sosU64 (.var 4))
      (.cast sosU64 (.const (.int sosU32 2))))
    (.var 6))
    (.ret (some (.const (.int sosI32 7)))) .skip

def sosScanPre : Stmt :=
  .seq (.set 7 (.cast sosU8 (.const (.int sosU32 0)))) Gen.ni_jpeg_header_sos_loop1

def sosSetSp : Stmt :=
  .set 8 (.bin .add (some sosU64)
    (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 1))))
    (.bin .mul (some sosU64) (.cast sosU64 (.var 5))
      (.cast sosU64 (.const (.int sosU32 2)))))

def sosGate9 : Stmt :=
  .ite (.lor (.lor
      (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8) (.index (.var 0) (.var 8) 1)))
        (.const (.int sosU32 0)))
      (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8)
        (.index (.var 0) (.bin .add (some sosU64) (.var 8)
          (.cast sosU64 (.const (.int sosU32 1)))) 1)))
        (.const (.int sosU32 63))))
    (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8)
      (.index (.var 0) (.bin .add (some sosU64) (.var 8)
        (.cast sosU64 (.const (.int sosU32 2)))) 1)))
      (.const (.int sosU32 0))))
    (.ret (some (.const (.int sosI32 9)))) .skip

def sosSetScanOff : Stmt :=
  .set 3 (.cast sosU64 (.bin .add (some sosU64) (.cast sosU64 (.var 3))
    (.cast sosU64 (.bin .sub (some sosU64) (.cast sosU64 (.var 4))
      (.cast sosU64 (.const (.int sosU32 2)))))))

def sosGate10 : Stmt :=
  .ite (.land
    (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 3322)))
      (.const (.int sosU32 0)))
    (.bin .ne (some sosU32) (.cast sosU32 (.load (.int sosU16) (.field (.var 2) 16)))
      (.const (.int sosU32 0))))
    (.ret (some (.const (.int sosI32 10)))) .skip

def sosFinalStores : Stmt :=
  .seq (.store (.int sosU8) (.field (.var 2) 3312) (.var 5))
  (.seq (.store (.int sosU8) (.field (.var 2) 18) (.var 5))
    (.seq (.store (.int sosU64) (.field (.var 2) 0) (.var 3))
      (.ret (some (.const (.int sosI32 0))))))

def sosRest : Stmt :=
  .seq sosSetNeed (.seq sosGate7 (.seq sosScanPre
    (.seq sosSetSp (.seq sosGate9 (.seq sosSetScanOff
      (.seq sosGate10 sosFinalStores))))))

theorem sos_body_eq : Gen.ni_jpeg_header_sos.body =
  .seq sosTruncGate (.seq sosReadSeg (.seq sosSetOff (.seq sosGate3
    (.seq sosGate4 (.seq sosSetNscan (.seq sosGate5 sosRest)))))) := by
  rfl

/-! ### Prologue: truncation, segment length, frame layout, scan count -/

def sosPrologueChain : Stmt :=
  .seq sosTruncGate (.seq sosReadSeg (.seq sosSetOff (.seq sosGate3
    (.seq sosGate4 (.seq sosSetNscan sosGate5)))))

theorem sos_prologue_exs (m : Mem) (bd infoPtr size off segLen width height channels nscan : Nat)
    (d blk : List UInt8) (ro : Bool) (hro : ro = false)
    (hm : m bd = some d) (hinfo : m infoPtr = some blk)
    (hdlen : d.length < 18446744073709551616) (hsl : size ≤ d.length)
    (hsize64 : size < 18446744073709551616) (hoff64 : off < 18446744073709551616)
    (hoff2 : off + 2 ≤ size)
    (hseg : rd16be d off = segLen)
    (hseg6 : 6 ≤ segLen) (hsegoff : off + segLen ≤ size)
    (hseg64 : off + 2 + segLen < 18446744073709551616)
    (hblklen : 23 ≤ blk.length)
    (hwslice : (blk.drop 8).take 4 = encodeLE 4 width) (hw32 : width < 4294967296) (hwne : width ≠ 0)
    (hhslice : (blk.drop 12).take 4 = encodeLE 4 height) (hh32 : height < 4294967296) (hhne : height ≠ 0)
    (hchslice : (blk.drop 18).take 1 = [channels.toUInt8]) (hch8 : channels < 256)
    (hchvalid : channels = 1 ∨ channels = 3)
    (hnsslice : (d.drop (off + 2)).take 1 = [nscan.toUInt8]) (hns8 : nscan < 256)
    (hnsCh : nscan = channels) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .int sosU64 size, .ptr infoPtr 0, .int sosU64 off], m, ro⟩
      sosPrologueChain .normal s' ∧ s'.mem = m ∧
      s'.locals 3 = some (.int sosU64 (off + 2)) ∧
      s'.locals 4 = some (.int sosU16 segLen) ∧
      s'.locals 5 = some (.int sosU8 nscan) ∧
      s'.locals 0 = some (.ptr bd 0) ∧ s'.locals 1 = some (.int sosU64 size) ∧
      s'.locals 2 = some (.ptr infoPtr 0) ∧ s'.ro = false := by
  subst ro
  let s0 : State := ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .int sosU64 size, .ptr infoPtr 0, .int sosU64 off], m, false⟩
  have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s0.locals 1 = some (.int sosU64 size) := rfl
  have hl2 : s0.locals 2 = some (.ptr infoPtr 0) := rfl
  have hl3 : s0.locals 3 = some (.int sosU64 off) := rfl
  -- truncation gate is false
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
  -- segment length reader
  have hidx0 : EvE Gen.prog s0 (.index (.var 0) (.var 3) 1) (.ptr bd off) := by
    refine EvE.index (EvE.var hl0) (EvE.var hl3) ?_
    have hoffd : off ≤ d.length := by omega
    simp [s0, ptrAddN, hm, hoffd]
  let s1 : State := { s0 with locals := s0.locals.upd 4 (.int sosU16 segLen), mem := m }
  have hcall : ExS Gen.prog s0 sosReadSeg .normal s1 := by
    dsimp [sosReadSeg]
    simpa [s1, hseg] using
      (ExS.call_dst (d := 4) (EvArgs.cons hidx0 EvArgs.nil)
        (show Gen.prog 3 = some Gen.ni_read_u16be from rfl)
        (show Gen.ni_read_u16be.params.length = 1 from rfl)
        (ni_read_u16be_exs m bd d hm off (by omega) hdlen false))
  -- advance off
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
  -- segment length gate 3
  have hl4s2 : s2.locals 4 = some (.int sosU16 segLen) := by simp [s2, s1, s0, frameLocals, Locals.upd]
  have hl3s2 : s2.locals 3 = some (.int sosU64 (off + 2)) := by simp [s2, s1, s0, frameLocals, Locals.upd]
  have hl1s2 : s2.locals 1 = some (.int sosU64 size) := by
    rw [show s2.locals 1 = s0.locals 1 by simp [s2, s1, Locals.upd]]
    exact hl1
  have hl2s2 : s2.locals 2 = some (.ptr infoPtr 0) := by
    rw [show s2.locals 2 = s0.locals 2 by simp [s2, s1, Locals.upd]]
    exact hl2
  have hseg_lt : segLen < 65536 := by rw [← hseg]; exact rd16be_lt d off
  have hc4s2 : EvE Gen.prog s2 (.cast sosU32 (.var 4)) (.int sosU32 segLen) :=
    EvE.cast (EvE.var hl4s2) (sos_cast_u16_u32 segLen hseg_lt)
  have hs3a : EvE Gen.prog s2 (.bin .lt (some sosU32) (.cast sosU32 (.var 4))
      (.const (.int sosU32 6))) (boolVal false) := by
    exact EvE.bin hc4s2 (EvE.const _) (by rw [bin_u32_lt]; simp [show ¬ segLen < 6 by omega])
  have hc4u64 : EvE Gen.prog s2 (.cast sosU64 (.var 4)) (.int sosU64 segLen) :=
    EvE.cast (EvE.var hl4s2) (u16_u64_cast segLen hseg_lt)
  have hadd3 : EvE Gen.prog s2
      (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.var 4)))
      (.int sosU64 (off + 2 + segLen)) := by
    exact EvE.bin (EvE.var hl3s2) hc4u64 (by rw [bin_u64_add (off + 2) segLen]; omega)
  have hc2s2 : EvE Gen.prog s2 (.cast sosU64 (.const (.int sosU32 2))) (.int sosU64 2) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega))
  have hsub3 : EvE Gen.prog s2
      (.bin .sub (some sosU64)
        (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.var 4)))
        (.cast sosU64 (.const (.int sosU32 2)))) (.int sosU64 (off + segLen)) := by
    have h := EvE.bin hadd3 hc2s2 (by
      rw [bin_u64_sub (off + 2 + segLen) 2 (by omega)])
    have heq : off + 2 + segLen - 2 = off + segLen := by omega
    simpa [heq] using h
  have hgt3 : EvE Gen.prog s2
      (.bin .gt (some sosU64)
        (.bin .sub (some sosU64)
          (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.var 4)))
          (.cast sosU64 (.const (.int sosU32 2)))) (.var 1)) (boolVal false) := by
    exact EvE.bin hsub3 (EvE.var hl1s2) (by
      rw [bin_u64_gt]
      simp [show ¬ off + segLen > size by omega])
  have hg3 : EvE Gen.prog s2
      (.lor (.bin .lt (some sosU32) (.cast sosU32 (.var 4)) (.const (.int sosU32 6)))
        (.bin .gt (some sosU64)
          (.bin .sub (some sosU64)
            (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.var 4)))
            (.cast sosU64 (.const (.int sosU32 2)))) (.var 1))) (boolVal false) :=
    EvE.lor_false hs3a (truthy_boolVal false) hgt3 (truthy_boolVal false)
  have hG3 : ExS Gen.prog s2 sosGate3 .normal s2 :=
    ExS.ite hg3 (truthy_boolVal false) ExS.skip
  -- frame layout gate 4
  have hwE : EvE Gen.prog s2 (.load (.int sosU32) (.field (.var 2) 8)) (.int sosU32 width) :=
    EvE.load (sos_field s2 infoPtr 8 blk hl2s2 hinfo (by omega)) (jhLoadU32 hinfo hwslice (by omega) hw32)
  have hhE : EvE Gen.prog s2 (.load (.int sosU32) (.field (.var 2) 12)) (.int sosU32 height) :=
    EvE.load (sos_field s2 infoPtr 12 blk hl2s2 hinfo (by omega)) (jhLoadU32 hinfo hhslice (by omega) hh32)
  have hchE : EvE Gen.prog s2 (.load (.int sosU8) (.field (.var 2) 18)) (.int sosU8 channels) :=
    EvE.load (sos_field s2 infoPtr 18 blk hl2s2 hinfo (by omega)) (jhLoadU8 hinfo hchslice (by omega) hch8)
  have hzW : EvE Gen.prog s2
      (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 8)) (.const (.int sosU32 0)))
      (boolVal false) := by
    exact EvE.bin hwE (EvE.const _) (by rw [bin_u32_eq]; simp [hwne])
  have hzH : EvE Gen.prog s2
      (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 12)) (.const (.int sosU32 0)))
      (boolVal false) := by
    exact EvE.bin hhE (EvE.const _) (by rw [bin_u32_eq]; simp [hhne])
  have hcch : EvE Gen.prog s2
      (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18))) (.int sosU32 channels) :=
    EvE.cast hchE (sos_cast_u8_u32 channels hch8)
  have heq1 : EvE Gen.prog s2
      (.bin .eq (some sosU32)
        (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18))) (.const (.int sosU32 1)))
      (boolVal (channels = 1)) := EvE.bin hcch (EvE.const _) (by rw [bin_u32_eq])
  have heq3 : EvE Gen.prog s2
      (.bin .eq (some sosU32)
        (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18))) (.const (.int sosU32 3)))
      (boolVal (channels = 3)) := EvE.bin hcch (EvE.const _) (by rw [bin_u32_eq])
  have hlorCh : EvE Gen.prog s2
      (.lor
        (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
          (.const (.int sosU32 1)))
        (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
          (.const (.int sosU32 3)))) (boolVal true) := by
    rcases hchvalid with hc1 | hc3
    · exact EvE.lor_true heq1 (by simpa [hc1] using (truthy_boolVal true))
    · exact EvE.lor_false heq1 (by simpa [hc3] using (truthy_boolVal false))
        heq3 (by simpa [hc3] using (truthy_boolVal true))
  have hnotCh : EvE Gen.prog s2 (.un .lnot sosI32
      (.lor
        (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
          (.const (.int sosU32 1)))
        (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
          (.const (.int sosU32 3))))) (boolVal false) := by
    simpa using EvE.un hlorCh (sos_eval_un_lnot true)
  have hg4 : EvE Gen.prog s2
      (.lor (.lor
        (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 8)) (.const (.int sosU32 0)))
        (.bin .eq (some sosU32) (.load (.int sosU32) (.field (.var 2) 12)) (.const (.int sosU32 0))))
        (.un .lnot sosI32
          (.lor
            (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
              (.const (.int sosU32 1)))
            (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.field (.var 2) 18)))
              (.const (.int sosU32 3)))))) (boolVal false) :=
    EvE.lor_false (EvE.lor_false hzW (truthy_boolVal false) hzH (truthy_boolVal false))
      (truthy_boolVal false) hnotCh (truthy_boolVal false)
  have hG4 : ExS Gen.prog s2 sosGate4 .normal s2 :=
    ExS.ite hg4 (truthy_boolVal false) ExS.skip
  -- scan count load
  have hidx2 : EvE Gen.prog s2 (.index (.var 0) (.var 3) 1) (.ptr bd (off + 2)) := by
    refine EvE.index (EvE.var hl0) (EvE.var hl3s2) ?_
    have hoffd2 : off + 2 ≤ d.length := by omega
    simp [s2, s1, ptrAddN, hm, hoffd2]
  have hnsE : EvE Gen.prog s2 (.load (.int sosU8) (.index (.var 0) (.var 3) 1)) (.int sosU8 nscan) :=
    sos_load_u8_at hidx2 hm hnsslice (by omega) hns8
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.int sosU8 nscan) }
  have hset5 : ExS Gen.prog s2 sosSetNscan .normal s3 := by
    dsimp [sosSetNscan]
    exact ExS.set hnsE
  -- scan count gate 5
  have hl5 : s3.locals 5 = some (.int sosU8 nscan) := by simp [s3]
  have hnsI : EvE Gen.prog s3 (.cast sosI32 (.var 5)) (.int sosI32 nscan) :=
    EvE.cast (EvE.var hl5) (sos_cast_u8_i32 nscan hns8)
  have hchI' : EvE Gen.prog s3
      (.cast sosI32 (.load (.int sosU8) (.field (.var 2) 18))) (.int sosI32 channels) := by
    have hl2s3 : s3.locals 2 = some (.ptr infoPtr 0) := by
      rw [show s3.locals 2 = s2.locals 2 by simp [s3, Locals.upd]]
      exact hl2s2
    have hchE3 : EvE Gen.prog s3 (.load (.int sosU8) (.field (.var 2) 18)) (.int sosU8 channels) :=
      EvE.load (sos_field s3 infoPtr 18 blk hl2s3 hinfo (by omega))
        (jhLoadU8 hinfo hchslice (by omega) hch8)
    exact EvE.cast hchE3 (sos_cast_u8_i32 channels hch8)
  have hneCh : EvE Gen.prog s3
      (.bin .ne (some sosI32) (.cast sosI32 (.var 5))
        (.cast sosI32 (.load (.int sosU8) (.field (.var 2) 18)))) (boolVal false) := by
    exact EvE.bin hnsI hchI' (by
      rw [bin_i32_ne]
      simp [toInt_i32_small (by omega : nscan < 2147483648),
        toInt_i32_small (by omega : channels < 2147483648), hnsCh])
  have hl5u : EvE Gen.prog s3 (.cast sosU32 (.var 5)) (.int sosU32 nscan) :=
    EvE.cast (EvE.var hl5) (sos_cast_u8_u32 nscan hns8)
  have hne1E : EvE Gen.prog s3
      (.bin .ne (some sosU32) (.cast sosU32 (.var 5)) (.const (.int sosU32 1)))
      (boolVal (nscan ≠ 1)) := EvE.bin hl5u (EvE.const _) (by rw [bin_u32_ne])
  have hne3E : EvE Gen.prog s3
      (.bin .ne (some sosU32) (.cast sosU32 (.var 5)) (.const (.int sosU32 3)))
      (boolVal (nscan ≠ 3)) := EvE.bin hl5u (EvE.const _) (by rw [bin_u32_ne])
  have hland : EvE Gen.prog s3
      (.land
        (.bin .ne (some sosU32) (.cast sosU32 (.var 5)) (.const (.int sosU32 1)))
        (.bin .ne (some sosU32) (.cast sosU32 (.var 5)) (.const (.int sosU32 3)))) (boolVal false) := by
    rcases hchvalid with hc1 | hc3
    · have hn1 : nscan = 1 := by omega
      exact EvE.land_false hne1E (by simpa [hn1] using (truthy_boolVal false))
    · have hn3 : nscan = 3 := by omega
      exact EvE.land_true hne1E (by simpa [hn3] using (truthy_boolVal true))
        hne3E (by simpa [hn3] using (truthy_boolVal false))
  have hg5 : EvE Gen.prog s3
      (.lor
        (.bin .ne (some sosI32) (.cast sosI32 (.var 5))
          (.cast sosI32 (.load (.int sosU8) (.field (.var 2) 18))))
        (.land
          (.bin .ne (some sosU32) (.cast sosU32 (.var 5)) (.const (.int sosU32 1)))
          (.bin .ne (some sosU32) (.cast sosU32 (.var 5)) (.const (.int sosU32 3))))) (boolVal false) :=
    EvE.lor_false hneCh (truthy_boolVal false) hland (truthy_boolVal false)
  have hG5 : ExS Gen.prog s3 sosGate5 .normal s3 :=
    ExS.ite hg5 (truthy_boolVal false) ExS.skip
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [sosPrologueChain]
    exact ExS.seq hGtr (ExS.seq hcall (ExS.seq hsetOff
      (ExS.seq hG3 (ExS.seq hG4 (ExS.seq hset5 hG5)))))
  · rfl
  · rw [show s3.locals 3 = s2.locals 3 by simp [s3, Locals.upd]]
    exact hl3s2
  · rw [show s3.locals 4 = s2.locals 4 by simp [s3, Locals.upd]]
    exact hl4s2
  · simp [s3, Locals.upd]
  · rw [show s3.locals 0 = s2.locals 0 by simp [s3, Locals.upd]]
    rw [show s2.locals 0 = s1.locals 0 by simp [s2, Locals.upd]]
    rw [show s1.locals 0 = s0.locals 0 by simp [s1, Locals.upd]]
    rfl
  · rw [show s3.locals 1 = s2.locals 1 by simp [s3, Locals.upd]]
    rw [show s2.locals 1 = s1.locals 1 by simp [s2, Locals.upd]]
    rfl
  · rw [show s3.locals 2 = s2.locals 2 by simp [s3, Locals.upd]]
    rw [show s2.locals 2 = s1.locals 2 by simp [s2, Locals.upd]]
    rfl
  · rfl

/-! ### Scan loop statement aliases -/

def sosSet9 : Stmt := (.set 9 (.load (.int sosU8) (.index (.var 0) (.bin .add (some sosU64) (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 1)))) (.bin .mul (some sosU64) (.cast sosU64 (.var 7)) (.cast sosU64 (.const (.int sosU32 2))))) 1)))
def sosSet10 : Stmt := (.set 10 (.load (.int sosU8) (.index (.var 0) (.bin .add (some sosU64) (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 2)))) (.bin .mul (some sosU64) (.cast sosU64 (.var 7)) (.cast sosU64 (.const (.int sosU32 2))))) 1)))
def sosSet11 : Stmt := (.set 11 (.cast sosU8 (.bin .shr (some sosI32) (.cast sosI32 (.var 10)) (.const (.int sosU32 4)))))
def sosSet12 : Stmt := (.set 12 (.cast sosU8 (.bin .band (some sosU32) (.cast sosU32 (.var 10)) (.const (.int sosU32 15)))))
def sosSet13 : Stmt := (.set 13 (.cast sosU8 (.const (.int sosU32 255))))
def sosLookupInit : Stmt := (.set 14 (.cast sosU8 (.const (.int sosU32 0))))

def sosGate8 : Stmt :=
  (.ite (.lor (.lor (.lor (.lor (.lor (.bin .eq (some sosU32) (.cast sosU32 (.var 13)) (.const (.int sosU32 255))) (.bin .gt (some sosU32) (.cast sosU32 (.var 11)) (.const (.int sosU32 3)))) (.bin .gt (some sosU32) (.cast sosU32 (.var 12)) (.const (.int sosU32 3)))) (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.index (.field (.var 2) 295) (.var 11) 1))) (.const (.int sosU32 0)))) (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.index (.field (.var 2) 295) (.bin .add (some sosU32) (.const (.int sosU32 4)) (.cast sosU32 (.var 12))) 1))) (.const (.int sosU32 0)))) (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.index (.field (.var 2) 35) (.load (.int sosU8) (.index (.field (.var 2) 32) (.var 13) 1)) 1))) (.const (.int sosU32 0)))) (.ret (some (.const (.int sosI32 8)))) .skip)

def sosStoreComp : Stmt := (.store (.int sosU8) (.index (.field (.var 2) 3313) (.var 7) 1) (.var 13))
def sosStoreDc : Stmt := (.store (.int sosU8) (.index (.field (.var 2) 3316) (.var 7) 1) (.var 11))
def sosStoreAc : Stmt := (.store (.int sosU8) (.index (.field (.var 2) 3319) (.var 7) 1) (.var 12))

def sosLookupCond : Expr :=
  .bin .lt (some sosI32) (.cast sosI32 (.var 14))
    (.cast sosI32 (.load (.int sosU8) (.field (.var 2) 22)))
def sosLookupStep : Stmt :=
  .set 14 (.cast sosU8 (.bin .add (some sosI32) (.cast sosI32 (.var 14))
    (.const (.int sosI32 1))))
def sosLookupBody : Stmt :=
  .ite (.bin .eq (some sosI32)
    (.cast sosI32 (.load (.int sosU8) (.index (.field (.var 2) 23) (.var 14) 1)))
    (.cast sosI32 (.var 9))) (.seq (.set 13 (.var 14)) .brk) .skip

def sosScanCond : Expr :=
  .bin .lt (some sosI32) (.cast sosI32 (.var 7)) (.cast sosI32 (.var 5))
def sosScanStep : Stmt :=
  .set 7 (.cast sosU8 (.bin .add (some sosI32) (.cast sosI32 (.var 7))
    (.const (.int sosI32 1))))

def sosScanBody : Stmt :=
  .seq sosSet9 (.seq sosSet10 (.seq sosSet11 (.seq sosSet12
    (.seq sosSet13 (.seq (.seq sosLookupInit Gen.ni_jpeg_header_sos_loop0)
      (.seq sosGate8 (.seq sosStoreComp (.seq sosStoreDc sosStoreAc))))))))

def sosScanLoop : Stmt := .loop (.ite sosScanCond sosScanBody .brk) sosScanStep

theorem sos_scan_loop_eq : sosScanLoop = Gen.ni_jpeg_header_sos_loop1 := by
  rfl

theorem sos_i32_add_one_u8 (i : Nat) (hi : i + 1 < 256) :
    evalBin .add (some sosI32) (.int sosI32 i) (.int sosI32 1) = .ok (.int sosI32 (i + 1)) := by
  rw [bin_i32_add]
  simp only [toInt_i32_small (by omega : i < 2147483648),
    toInt_i32_small (by omega : 1 < 2147483648), Int.natCast_one]
  change arith IntTy.i32 ((i : Int) + 1) = .ok (.int IntTy.i32 (i + 1))
  rw [arith_i32_small (by omega : 0 ≤ ((i : Int) + 1)) (by omega : (i : Int) + 1 < 2147483648)]
  have hc : ((i : Int) + 1) = ((i + 1 : Nat) : Int) := by omega
  rw [hc, wrap_i32_ofNat (by omega : i + 1 < 2147483648)]

theorem sos_cast_i32_u8 (n : Nat) (hn : n < 256) :
    evalCast sosU8 (.int sosI32 n) = .ok (.int sosU8 n) := by
  have hmod : ((n : Int) % 256) = (n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt,
    toInt_i32_small (by omega : n < 2147483648),
    show ¬ 2147483648 ≤ n from by omega, hmod]

/-- The inner `sof_id` lookup loop.  Fuel is `sofIdx - i`; the loop stops at
    the first matching component id. -/
theorem sos_lookup_exs (s : State) (i k sofIdx ip sofN compId : Nat) (blk : List UInt8)
    (sofIds : List Nat)
    (hl2 : s.locals 2 = some (.ptr ip 0))
    (hl9 : s.locals 9 = some (.int sosU8 compId))
    (hl14 : s.locals 14 = some (.int sosU8 i))
    (hmem : s.mem ip = some blk) (hlen : blk.length = 3328)
    (hcnt : (blk.drop 22).take 1 = [sofN.toUInt8]) (hsofN8 : sofN < 256)
    (hids : ∀ j, j < sofN → (blk.drop (23 + j)).take 1 = [(sofIds.getD j 0).toUInt8])
    (hids8 : ∀ j, sofIds.getD j 0 < 256)
    (hcomp8 : compId < 256)
    (hik : i + k = sofIdx) (hsofIdx : sofIdx < sofN)
    (hAt : sofIds.getD sofIdx 0 = compId)
    (hBefore : ∀ j, i ≤ j → j < sofIdx → sofIds.getD j 0 ≠ compId) :
    ∃ s', ExS Gen.prog s Gen.ni_jpeg_header_sos_loop0 .normal s' ∧
      s'.mem = s.mem ∧ s'.locals 13 = some (.int sosU8 sofIdx) ∧
      s'.locals 14 = some (.int sosU8 sofIdx) ∧
      s'.ro = s.ro ∧
      (∀ j, j ≠ 13 → j ≠ 14 → s'.locals j = s.locals j) := by
  induction k generalizing s i with
  | zero =>
      have hi : i = sofIdx := by omega
      subst i
      have hsofIdx8 : sofIdx < 256 := by omega
      have hcond : EvE Gen.prog s sosLookupCond (boolVal true) := by
        have hc14 : EvE Gen.prog s (.cast sosI32 (.var 14)) (.int sosI32 sofIdx) :=
          EvE.cast (EvE.var hl14) (sos_cast_u8_i32 sofIdx hsofIdx8)
        have hc22 : EvE Gen.prog s (.cast sosI32 (.load (.int sosU8) (.field (.var 2) 22)))
            (.int sosI32 sofN) := by
          have hf : EvE Gen.prog s (.field (.var 2) 22) (.ptr ip 22) := sos_field s ip 22 blk hl2 hmem (by omega)
          exact EvE.cast (EvE.load hf (jhLoadU8 hmem hcnt (by omega) hsofN8)) (sos_cast_u8_i32 sofN hsofN8)
        exact EvE.bin hc14 hc22 (by
          rw [bin_i32_lt]
          simp [toInt_i32_small (by omega : sofIdx < 2147483648),
            toInt_i32_small (by omega : sofN < 2147483648), hsofIdx])
      have hfield : EvE Gen.prog s (.field (.var 2) 23) (.ptr ip 23) :=
        sos_field s ip 23 blk hl2 hmem (by omega)
      have hidx : EvE Gen.prog s (.index (.field (.var 2) 23) (.var 14) 1)
          (.ptr ip (23 + sofIdx)) := by
        refine EvE.index hfield (EvE.var hl14) ?_
        simp [ptrAddN, hmem]
        omega
      have hidE : EvE Gen.prog s (.load (.int sosU8) (.index (.field (.var 2) 23) (.var 14) 1))
          (.int sosU8 compId) := by
        have hAt' : sofIds[sofIdx]?.getD 0 = compId := by simpa [List.getD] using hAt
        have hs : (blk.drop (23 + sofIdx)).take 1 = [compId.toUInt8] := by
          simpa [hAt'] using hids sofIdx hsofIdx
        exact sos_load_u8_at hidx hmem hs (by omega) hcomp8
      have hcId : EvE Gen.prog s
          (.cast sosI32 (.load (.int sosU8) (.index (.field (.var 2) 23) (.var 14) 1)))
          (.int sosI32 compId) := EvE.cast hidE (sos_cast_u8_i32 compId hcomp8)
      have hcmp : EvE Gen.prog s
          (.bin .eq (some sosI32)
            (.cast sosI32 (.load (.int sosU8) (.index (.field (.var 2) 23) (.var 14) 1)))
            (.cast sosI32 (.var 9))) (boolVal true) := by
        have hc9 : EvE Gen.prog s (.cast sosI32 (.var 9)) (.int sosI32 compId) :=
          EvE.cast (EvE.var hl9) (sos_cast_u8_i32 compId hcomp8)
        exact EvE.bin hcId hc9 (by
          rw [bin_i32_eq]
          simp [toInt_i32_small (by omega : compId < 2147483648)])
      have hbody : ExS Gen.prog s sosLookupBody .brk
          { s with locals := s.locals.upd 13 (.int sosU8 sofIdx) } := by
        dsimp [sosLookupBody]
        exact ExS.ite hcmp (truthy_boolVal true)
          (ExS.seq (ExS.set (EvE.var hl14)) ExS.brk)
      have hloopBody : ExS Gen.prog s (.ite sosLookupCond sosLookupBody .brk) .brk
          { s with locals := s.locals.upd 13 (.int sosU8 sofIdx) } :=
        ExS.ite hcond (truthy_boolVal true) hbody
      have hloop : ExS Gen.prog s Gen.ni_jpeg_header_sos_loop0 .normal
          { s with locals := s.locals.upd 13 (.int sosU8 sofIdx) } := by
        rw [show Gen.ni_jpeg_header_sos_loop0 = .loop (.ite sosLookupCond sosLookupBody .brk) sosLookupStep from rfl]
        exact ExS.loop_brk hloopBody
      refine ⟨{ s with locals := s.locals.upd 13 (.int sosU8 sofIdx) }, hloop, rfl, ?_, ?_, rfl, ?_⟩
      · simp [Locals.upd]
      · simp [Locals.upd, hl14]
      · intro j hj13 hj14
        simp [Locals.upd, hj13]
  | succ k ih =>
      have hiLt : i < sofIdx := by omega
      have hiN : i < sofN := by omega
      have hcond : EvE Gen.prog s sosLookupCond (boolVal true) := by
        have hc14 : EvE Gen.prog s (.cast sosI32 (.var 14)) (.int sosI32 i) :=
          EvE.cast (EvE.var hl14) (sos_cast_u8_i32 i (by omega))
        have hc22 : EvE Gen.prog s (.cast sosI32 (.load (.int sosU8) (.field (.var 2) 22)))
            (.int sosI32 sofN) := by
          have hf : EvE Gen.prog s (.field (.var 2) 22) (.ptr ip 22) := sos_field s ip 22 blk hl2 hmem (by omega)
          exact EvE.cast (EvE.load hf (jhLoadU8 hmem hcnt (by omega) hsofN8)) (sos_cast_u8_i32 sofN hsofN8)
        exact EvE.bin hc14 hc22 (by
          rw [bin_i32_lt]
          simp [toInt_i32_small (by omega : i < 2147483648),
            toInt_i32_small (by omega : sofN < 2147483648), hiN])
      have hfield : EvE Gen.prog s (.field (.var 2) 23) (.ptr ip 23) :=
        sos_field s ip 23 blk hl2 hmem (by omega)
      have hidx : EvE Gen.prog s (.index (.field (.var 2) 23) (.var 14) 1)
          (.ptr ip (23 + i)) := by
        refine EvE.index hfield (EvE.var hl14) ?_
        simp [ptrAddN, hmem]
        omega
      have hv8 : sofIds.getD i 0 < 256 := hids8 i
      have hidE : EvE Gen.prog s (.load (.int sosU8) (.index (.field (.var 2) 23) (.var 14) 1))
          (.int sosU8 (sofIds.getD i 0)) := by
        exact sos_load_u8_at hidx hmem (hids i hiN) (by omega) hv8
      have hcId : EvE Gen.prog s
          (.cast sosI32 (.load (.int sosU8) (.index (.field (.var 2) 23) (.var 14) 1)))
          (.int sosI32 (sofIds.getD i 0)) := EvE.cast hidE (sos_cast_u8_i32 (sofIds.getD i 0) hv8)
      have hneId : EvE Gen.prog s
          (.bin .eq (some sosI32)
            (.cast sosI32 (.load (.int sosU8) (.index (.field (.var 2) 23) (.var 14) 1)))
            (.cast sosI32 (.var 9))) (boolVal false) := by
        have hc9 : EvE Gen.prog s (.cast sosI32 (.var 9)) (.int sosI32 compId) :=
          EvE.cast (EvE.var hl9) (sos_cast_u8_i32 compId hcomp8)
        have hneq : sofIds.getD i 0 ≠ compId := hBefore i le_rfl hiLt
        have hneq' : (sofIds.getD i 0 : Int) ≠ (compId : Int) := by exact_mod_cast hneq
        have hnotBig : ¬ 2147483648 ≤ sofIds[i]?.getD 0 := by
          simpa [List.getD] using (show ¬ 2147483648 ≤ sofIds.getD i 0 from by omega)
        have hneq'' : sofIds[i]?.getD 0 ≠ compId := by simpa [List.getD] using hneq
        exact EvE.bin hcId hc9 (by
          rw [bin_i32_eq]
          simp [IntTy.toInt, hnotBig, show ¬ 2147483648 ≤ compId from by omega, hneq''])
      have hbody : ExS Gen.prog s sosLookupBody .normal s := by
        dsimp [sosLookupBody]
        exact ExS.ite hneId (truthy_boolVal false) ExS.skip
      have hloopBody : ExS Gen.prog s (.ite sosLookupCond sosLookupBody .brk) .normal s :=
        ExS.ite hcond (truthy_boolVal true) hbody
      have hl14i32 : EvE Gen.prog s (.cast sosI32 (.var 14)) (.int sosI32 i) :=
        EvE.cast (EvE.var hl14) (sos_cast_u8_i32 i (by omega))
      have haddE : EvE Gen.prog s
          (.bin .add (some sosI32) (.cast sosI32 (.var 14)) (.const (.int sosI32 1)))
          (.int sosI32 (i + 1)) :=
        EvE.bin hl14i32 (EvE.const _) (sos_i32_add_one_u8 i (by omega))
      have hl14' : s.locals 14 = some (.int sosU8 i) := hl14
      let s' : State := { s with locals := s.locals.upd 14 (.int sosU8 (i + 1)) }
      have hstep : ExS Gen.prog s sosLookupStep .normal s' := by
        dsimp [sosLookupStep]
        exact ExS.set (EvE.cast haddE (sos_cast_i32_u8 (i + 1) (by omega)))
      have hik' : (i + 1) + k = sofIdx := by omega
      have hBefore' : ∀ j, i + 1 ≤ j → j < sofIdx → sofIds.getD j 0 ≠ compId := by
        intro j hj1 hj2
        exact hBefore j (by omega) hj2
      obtain ⟨sfin, hrec, hmemfin, h13, h14, hrofin, hpresfin⟩ := ih s' (i + 1)
        (by rw [show s'.locals 2 = s.locals 2 by simp [s', Locals.upd]]; exact hl2)
        (by rw [show s'.locals 9 = s.locals 9 by simp [s', Locals.upd]]; exact hl9)
        (by simp [s', Locals.upd])
        (by rw [show s'.mem = s.mem from rfl]; exact hmem) hik' hBefore'
      refine ⟨sfin, ?_, hmemfin, h13, h14, ?_, ?_⟩
      · rw [show Gen.ni_jpeg_header_sos_loop0 = .loop (.ite sosLookupCond sosLookupBody .brk) sosLookupStep from rfl]
        exact ExS.loop_next hloopBody (Or.inl rfl) hstep hrec
      · rw [hrofin, show s'.ro = s.ro from rfl]
      · intro j hj13 hj14
        rw [hpresfin j hj13 hj14]
        simp [s', Locals.upd, hj14]

private theorem sos_and15 (x : Nat) : x &&& 15 = x % 16 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 4
  simpa using this

private theorem sos_band_u32_15 (x : Nat) (hx : x < 256) :
    evalBin .band (some sosU32) (.int sosU32 x) (.int sosU32 15) = .ok (.int sosU32 (x % 16)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, sos_and15,
    Nat.mod_eq_of_lt (by omega : x < 4294967296)]

private theorem sos_shr_i32_4 (x : Nat) (hx : x < 256) :
    evalBin .shr (some sosI32) (.int sosI32 x) (.int sosU32 4) = .ok (.int sosI32 (x / 16)) := by
  change evalBin .shr (some sosI32) (.int sosI32 x) (.int sosI32 4) = .ok (.int sosI32 (x / 16))
  exact bin_shr_i32 (by omega : x < 2147483648) (by omega : 4 < 32)

/-- The three scan-table bytes written by one loop iteration. -/
def sosScanPatch (blk : List UInt8) (c vComp vDc vAc : Nat) : List UInt8 :=
  jbrPatch (jbrPatch (jbrPatch blk (3313 + c) (encodeLE 1 vComp))
    (3316 + c) (encodeLE 1 vDc)) (3319 + c) (encodeLE 1 vAc)

private theorem sos_cast_u32_u8 (n : Nat) (hn : n < 256) :
    evalCast sosU8 (.int sosU32 n) = .ok (.int sosU8 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hn]

private theorem sos_cast_u8_u64 (n : Nat) (hn : n < 256) :
    evalCast sosU64 (.int sosU8 n) = .ok (.int sosU64 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 18446744073709551616)]

theorem sos_u32_gt_false (n k : Nat) (h : ¬ n > k) :
    evalBin .gt (some sosU32) (.int sosU32 n) (.int sosU32 k) = .ok (boolVal false) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, boolVal, h]

theorem sos_u32_add (n k : Nat) (h : n + k < 4294967296) :
    evalBin .add (some sosU32) (.int sosU32 n) (.int sosU32 k) = .ok (.int sosU32 (n + k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, h]

/-- One iteration of the generated SOS scan loop body. -/
theorem sos_scan_step_exs (s : State) (bd ip off2 : Nat) (d blk : List UInt8)
    (c nscan compId sel sofIdx td ta sofN qIdx : Nat) (sofIds : List Nat)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl2 : s.locals 2 = some (.ptr ip 0))
    (hl3 : s.locals 3 = some (.int sosU64 off2))
    (hl7 : s.locals 7 = some (.int sosU8 c))
    (hmD : s.mem bd = some d) (hmI : s.mem ip = some blk) (hro : s.ro = false)
    (hcns : c < nscan) (hns8 : nscan < 256) (hc6 : c ≤ 6)
    (hdlen : d.length < 18446744073709551616) (hblklen : blk.length = 3328)
    (haddr1 : off2 + 1 + c * 2 < 18446744073709551616)
    (haddr2 : off2 + 2 + c * 2 < 18446744073709551616)
    (hlenD : off2 + 3 + c * 2 ≤ d.length)
    (hsl1 : (d.drop (off2 + 1 + c * 2)).take 1 = [compId.toUInt8])
    (hsl2 : (d.drop (off2 + 2 + c * 2)).take 1 = [sel.toUInt8])
    (hcomp8 : compId < 256) (hsel8 : sel < 256)
    (htdEq : sel / 16 = td) (htaEq : sel % 16 = ta)
    (hcnt : (blk.drop 22).take 1 = [sofN.toUInt8]) (hsofN8 : sofN < 256)
    (hids : ∀ j, j < sofN → (blk.drop (23 + j)).take 1 = [(sofIds.getD j 0).toUInt8])
    (hids8 : ∀ j, sofIds.getD j 0 < 256)
    (hfindAt : sofIds.getD sofIdx 0 = compId)
    (hfindBefore : ∀ j, j < sofIdx → sofIds.getD j 0 ≠ compId)
    (hsofIdx : sofIdx < sofN) (hsofIdx255 : sofIdx ≠ 255)
    (htd3 : td ≤ 3) (hta3 : ta ≤ 3)
    (hHuffD : (blk.drop (295 + td)).take 1 = [(1 : Nat).toUInt8])
    (hHuffA : (blk.drop (295 + 4 + ta)).take 1 = [(1 : Nat).toUInt8])
    (hQIdx : (blk.drop (32 + sofIdx)).take 1 = [qIdx.toUInt8]) (hqIdx8 : qIdx < 256)
    (hQuant : (blk.drop (35 + qIdx)).take 1 = [(1 : Nat).toUInt8]) :
    ∃ s', ExS Gen.prog s sosScanBody .normal s' ∧
      s'.mem = s.mem.upd ip (sosScanPatch blk c sofIdx td ta) ∧
      s'.locals 9 = some (.int sosU8 compId) ∧
      s'.locals 10 = some (.int sosU8 sel) ∧
      s'.locals 11 = some (.int sosU8 td) ∧
      s'.locals 12 = some (.int sosU8 ta) ∧
      s'.locals 13 = some (.int sosU8 sofIdx) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 2 = s.locals 2 ∧
      s'.locals 3 = s.locals 3 ∧ s'.locals 4 = s.locals 4 ∧
      s'.locals 5 = s.locals 5 ∧
      s'.locals 7 = s.locals 7 ∧ s'.ro = s.ro := by
  have hc32 : c < 4294967296 := by omega
  have hc1_256 : c + 1 < 256 := by omega
  have hc2_64 : c * 2 < 18446744073709551616 := by
    exact lt_of_le_of_lt (by omega : c * 2 ≤ off2 + 1 + c * 2) haddr1
  have hseltd : sel / 16 < 256 := by omega
  have hselta : sel % 16 < 256 := by omega
  have htd8 : td < 256 := by omega
  have hta8 : ta < 256 := by omega
  have hsofIdx8 : sofIdx < 256 := by omega
  -- shared address pieces
  have hc_i64 : evalCast sosU64 (.int sosU8 c) = .ok (.int sosU64 c) :=
    sos_cast_u8_u64 c (by omega)
  have hcU64 : EvE Gen.prog s (.cast sosU64 (.var 7)) (.int sosU64 c) :=
    EvE.cast (EvE.var hl7) hc_i64
  have htwoU64 : EvE Gen.prog s (.cast sosU64 (.const (.int sosU32 2))) (.int sosU64 2) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega))
  have hmul : EvE Gen.prog s
      (.bin .mul (some sosU64) (.cast sosU64 (.var 7)) (.cast sosU64 (.const (.int sosU32 2))))
      (.int sosU64 (c * 2)) :=
    EvE.bin hcU64 htwoU64 (by rw [bin_u64_mul c 2 hc2_64])
  have honeU64s : EvE Gen.prog s (.cast sosU64 (.const (.int sosU32 1))) (.int sosU64 1) :=
    EvE.cast (EvE.const _) (sos_cast_u32_u64 1 (by omega))
  have hbase1 : EvE Gen.prog s
      (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 1))))
      (.int sosU64 (off2 + 1)) :=
    EvE.bin (EvE.var hl3) honeU64s (by rw [bin_u64_add off2 1]; omega)
  have hbase2 : EvE Gen.prog s
      (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 2))))
      (.int sosU64 (off2 + 2)) :=
    EvE.bin (EvE.var hl3) htwoU64 (by rw [bin_u64_add off2 2]; omega)
  have haddrE1 : EvE Gen.prog s
      (.bin .add (some sosU64)
        (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 1))))
        (.bin .mul (some sosU64) (.cast sosU64 (.var 7)) (.cast sosU64 (.const (.int sosU32 2)))))
      (.int sosU64 (off2 + 1 + c * 2)) :=
    EvE.bin hbase1 hmul (by rw [bin_u64_add (off2 + 1) (c * 2)]; omega)
  have haddrE2 : EvE Gen.prog s
      (.bin .add (some sosU64)
        (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 2))))
        (.bin .mul (some sosU64) (.cast sosU64 (.var 7)) (.cast sosU64 (.const (.int sosU32 2)))))
      (.int sosU64 (off2 + 2 + c * 2)) :=
    EvE.bin hbase2 hmul (by rw [bin_u64_add (off2 + 2) (c * 2)]; omega)
  have hptr1 : EvE Gen.prog s
      (.index (.var 0)
        (.bin .add (some sosU64)
          (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 1))))
          (.bin .mul (some sosU64) (.cast sosU64 (.var 7)) (.cast sosU64 (.const (.int sosU32 2))))) 1)
      (.ptr bd (off2 + 1 + c * 2)) := by
    refine EvE.index (EvE.var hl0) haddrE1 ?_
    simp [ptrAddN, hmD]
    omega
  have hptr2 : EvE Gen.prog s
      (.index (.var 0)
        (.bin .add (some sosU64)
          (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 2))))
          (.bin .mul (some sosU64) (.cast sosU64 (.var 7)) (.cast sosU64 (.const (.int sosU32 2))))) 1)
      (.ptr bd (off2 + 2 + c * 2)) := by
    refine EvE.index (EvE.var hl0) haddrE2 ?_
    simp [ptrAddN, hmD]
    omega
  have hlen1d : off2 + 1 + c * 2 + 1 ≤ d.length := by omega
  have hlen2d : off2 + 2 + c * 2 + 1 ≤ d.length := by omega
  have hcompE : EvE Gen.prog s (.load (.int sosU8)
      (.index (.var 0)
        (.bin .add (some sosU64)
          (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 1))))
          (.bin .mul (some sosU64) (.cast sosU64 (.var 7)) (.cast sosU64 (.const (.int sosU32 2))))) 1))
      (.int sosU8 compId) := sos_load_u8_at hptr1 hmD hsl1 hlen1d hcomp8
  have hselE : EvE Gen.prog s (.load (.int sosU8)
      (.index (.var 0)
        (.bin .add (some sosU64)
          (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 2))))
          (.bin .mul (some sosU64) (.cast sosU64 (.var 7)) (.cast sosU64 (.const (.int sosU32 2))))) 1))
      (.int sosU8 sel) := sos_load_u8_at hptr2 hmD hsl2 hlen2d hsel8
  let s1 : State := { s with locals := s.locals.upd 9 (.int sosU8 compId) }
  have hset9 : ExS Gen.prog s sosSet9 .normal s1 := by
    dsimp [sosSet9]
    exact ExS.set (by simpa [s1] using hcompE)
  have hl7s1 : s1.locals 7 = some (.int sosU8 c) := by
    rw [show s1.locals 7 = s.locals 7 by simp [s1, Locals.upd]]
    exact hl7
  have hl3s1 : s1.locals 3 = some (.int sosU64 off2) := by
    rw [show s1.locals 3 = s.locals 3 by simp [s1, Locals.upd]]
    exact hl3
  let s2 : State := { s1 with locals := s1.locals.upd 10 (.int sosU8 sel) }
  have hset10 : ExS Gen.prog s1 sosSet10 .normal s2 := by
    dsimp [sosSet10]
    have hselE2 : EvE Gen.prog s1 (.load (.int sosU8)
        (.index (.var 0)
          (.bin .add (some sosU64)
            (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 2))))
            (.bin .mul (some sosU64) (.cast sosU64 (.var 7)) (.cast sosU64 (.const (.int sosU32 2))))) 1))
        (.int sosU8 sel) := by
      have hcU64' : EvE Gen.prog s1 (.cast sosU64 (.var 7)) (.int sosU64 c) :=
        EvE.cast (EvE.var hl7s1) hc_i64
      have hmul' : EvE Gen.prog s1
          (.bin .mul (some sosU64) (.cast sosU64 (.var 7)) (.cast sosU64 (.const (.int sosU32 2))))
          (.int sosU64 (c * 2)) := EvE.bin hcU64' (EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega)))
            (by rw [bin_u64_mul c 2 hc2_64])
      have hb2' : EvE Gen.prog s1
          (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 2))))
          (.int sosU64 (off2 + 2)) :=
        EvE.bin (EvE.var hl3s1) (EvE.cast (EvE.const _) (sos_cast_u32_u64 2 (by omega)))
          (by rw [bin_u64_add off2 2]; omega)
      have hp' : EvE Gen.prog s1 (.index (.var 0)
          (.bin .add (some sosU64)
            (.bin .add (some sosU64) (.var 3) (.cast sosU64 (.const (.int sosU32 2))))
            (.bin .mul (some sosU64) (.cast sosU64 (.var 7)) (.cast sosU64 (.const (.int sosU32 2))))) 1)
          (.ptr bd (off2 + 2 + c * 2)) := by
        refine EvE.index (EvE.var (by rw [show s1.locals 0 = s.locals 0 by simp [s1, Locals.upd]]; exact hl0))
          (EvE.bin hb2' hmul' (by rw [bin_u64_add (off2 + 2) (c * 2)]; omega)) ?_
        simp [s1, ptrAddN, hmD]
        omega
      exact sos_load_u8_at hp' hmD hsl2 hlen2d hsel8
    exact ExS.set (by simpa [s2] using hselE2)
  let s3 : State := { s2 with locals := s2.locals.upd 11 (.int sosU8 td) }
  have hset11 : ExS Gen.prog s2 sosSet11 .normal s3 := by
    dsimp [sosSet11]
    have hl10s2 : s2.locals 10 = some (.int sosU8 sel) := by simp [s2, Locals.upd]
    have hselI : EvE Gen.prog s2 (.cast sosI32 (.var 10)) (.int sosI32 sel) :=
      EvE.cast (EvE.var hl10s2) (sos_cast_u8_i32 sel hsel8)
    have hshr : EvE Gen.prog s2
        (.bin .shr (some sosI32) (.cast sosI32 (.var 10)) (.const (.int sosU32 4)))
        (.int sosI32 (sel / 16)) := EvE.bin hselI (EvE.const _) (sos_shr_i32_4 sel hsel8)
    have hcast : EvE Gen.prog s2
        (.cast sosU8 (.bin .shr (some sosI32) (.cast sosI32 (.var 10)) (.const (.int sosU32 4))))
        (.int sosU8 td) := by
      rw [← htdEq]
      exact EvE.cast hshr (sos_cast_i32_u8 (sel / 16) hseltd)
    exact ExS.set (by simpa [s3] using hcast)
  let s4 : State := { s3 with locals := s3.locals.upd 12 (.int sosU8 ta) }
  have hset12 : ExS Gen.prog s3 sosSet12 .normal s4 := by
    dsimp [sosSet12]
    have hl10s3 : s3.locals 10 = some (.int sosU8 sel) := by
      rw [show s3.locals 10 = s2.locals 10 by simp [s3, Locals.upd]]
      simp [s2, Locals.upd]
    have hselU : EvE Gen.prog s3 (.cast sosU32 (.var 10)) (.int sosU32 sel) :=
      EvE.cast (EvE.var hl10s3) (sos_cast_u8_u32 sel hsel8)
    have hband : EvE Gen.prog s3
        (.bin .band (some sosU32) (.cast sosU32 (.var 10)) (.const (.int sosU32 15)))
        (.int sosU32 (sel % 16)) := EvE.bin hselU (EvE.const _) (sos_band_u32_15 sel hsel8)
    have hcast : EvE Gen.prog s3
        (.cast sosU8 (.bin .band (some sosU32) (.cast sosU32 (.var 10)) (.const (.int sosU32 15))))
        (.int sosU8 ta) := by
      rw [← htaEq]
      exact EvE.cast hband (sos_cast_u32_u8 (sel % 16) hselta)
    exact ExS.set (by simpa [s4] using hcast)
  let s5 : State := { s4 with locals := s4.locals.upd 13 (.int sosU8 255) }
  have hset13 : ExS Gen.prog s4 sosSet13 .normal s5 := by
    dsimp [sosSet13]
    exact ExS.set (by simpa [s5] using EvE.cast (EvE.const (v := .int sosU32 255)) (sos_cast_u32_u8 255 (by omega)))
  let s6 : State := { s5 with locals := s5.locals.upd 14 (.int sosU8 0) }
  have hset14 : ExS Gen.prog s5 sosLookupInit .normal s6 := by
    dsimp [sosLookupInit]
    exact ExS.set (by simpa [s6] using EvE.cast (EvE.const (v := .int sosU32 0)) (sos_cast_u32_u8 0 (by omega)))
  have hl2s6 : s6.locals 2 = some (.ptr ip 0) := by
    rw [show (s6.locals 2) = s.locals 2 by simp [s6, s5, s4, s3, s2, s1, Locals.upd]]
    exact hl2
  have hl9s6 : s6.locals 9 = some (.int sosU8 compId) := by
    rw [show s6.locals 9 = s1.locals 9 by simp [s6, s5, s4, s3, s2, Locals.upd]]
    simp [s1, Locals.upd]
  have hl14s6 : s6.locals 14 = some (.int sosU8 0) := by simp [s6, Locals.upd]
  have hmIs6 : s6.mem ip = some blk := by
    rw [show s6.mem = s.mem from rfl]
    exact hmI
  have hfindBefore0 : ∀ j, 0 ≤ j → j < sofIdx → sofIds.getD j 0 ≠ compId := by
    intro j _ hj
    exact hfindBefore j hj
  obtain ⟨s7, hlookup, hmem7, h13s7, h14s7, hro7base, hpres7⟩ :=
    sos_lookup_exs s6 0 sofIdx sofIdx ip sofN compId blk sofIds hl2s6 hl9s6 hl14s6 hmIs6 hblklen
      hcnt hsofN8 hids hids8 hcomp8 (by omega) hsofIdx hfindAt hfindBefore0
  -- gate 8 is false
  have hro7 : s7.ro = false := by
    rw [hro7base, show s6.ro = s.ro from rfl]
    exact hro
  have hl2s7 : s7.locals 2 = some (.ptr ip 0) := by
    rw [hpres7 2 (by decide) (by decide)]
    exact hl2s6
  have hl11s7 : s7.locals 11 = some (.int sosU8 td) := by
    rw [hpres7 11 (by decide) (by decide)]
    have h11s6 : s6.locals 11 = s3.locals 11 := by
      rw [show s6.locals 11 = s5.locals 11 by simp [s6, Locals.upd]]
      rw [show s5.locals 11 = s4.locals 11 by simp [s5, Locals.upd]]
      rw [show s4.locals 11 = s3.locals 11 by simp [s4, Locals.upd]]
    rw [h11s6]
    simp [s3, Locals.upd]
  have hl12s7 : s7.locals 12 = some (.int sosU8 ta) := by
    rw [hpres7 12 (by decide) (by decide)]
    have h12s6 : s6.locals 12 = s4.locals 12 := by
      rw [show s6.locals 12 = s5.locals 12 by simp [s6, Locals.upd]]
      rw [show s5.locals 12 = s4.locals 12 by simp [s5, Locals.upd]]
    rw [h12s6]
    simp [s4, Locals.upd]
  have hmIs7 : s7.mem ip = some blk := by
    rw [hmem7, show s6.mem = s.mem from rfl]
    exact hmI
  have h13u : EvE Gen.prog s7 (.cast sosU32 (.var 13)) (.int sosU32 sofIdx) :=
    EvE.cast (EvE.var h13s7) (sos_cast_u8_u32 sofIdx hsofIdx8)
  have hc255 : EvE Gen.prog s7
      (.bin .eq (some sosU32) (.cast sosU32 (.var 13)) (.const (.int sosU32 255))) (boolVal false) :=
    EvE.bin h13u (EvE.const _) (by rw [bin_u32_eq]; simp [hsofIdx255])
  have h11u : EvE Gen.prog s7 (.cast sosU32 (.var 11)) (.int sosU32 td) :=
    EvE.cast (EvE.var hl11s7) (sos_cast_u8_u32 td htd8)
  have htdGt : EvE Gen.prog s7
      (.bin .gt (some sosU32) (.cast sosU32 (.var 11)) (.const (.int sosU32 3))) (boolVal false) :=
    EvE.bin h11u (EvE.const _) (sos_u32_gt_false td 3 (by omega))
  have h12u : EvE Gen.prog s7 (.cast sosU32 (.var 12)) (.int sosU32 ta) :=
    EvE.cast (EvE.var hl12s7) (sos_cast_u8_u32 ta hta8)
  have htaGt : EvE Gen.prog s7
      (.bin .gt (some sosU32) (.cast sosU32 (.var 12)) (.const (.int sosU32 3))) (boolVal false) :=
    EvE.bin h12u (EvE.const _) (sos_u32_gt_false ta 3 (by omega))
  have hf295 : EvE Gen.prog s7 (.field (.var 2) 295) (.ptr ip 295) :=
    sos_field s7 ip 295 blk hl2s7 hmIs7 (by omega)
  have hidx295 : EvE Gen.prog s7 (.index (.field (.var 2) 295) (.var 11) 1) (.ptr ip (295 + td)) := by
    refine EvE.index hf295 (EvE.var hl11s7) ?_
    simp [ptrAddN, hmIs7]
    omega
  have hHuffDE : EvE Gen.prog s7 (.load (.int sosU8) (.index (.field (.var 2) 295) (.var 11) 1))
      (.int sosU8 1) := sos_load_u8_at hidx295 hmIs7 hHuffD (by omega) (by decide)
  have hHuffDz : EvE Gen.prog s7
      (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.index (.field (.var 2) 295) (.var 11) 1)))
        (.const (.int sosU32 0))) (boolVal false) := by
    exact EvE.bin (EvE.cast hHuffDE (sos_cast_u8_u32 1 (by omega))) (EvE.const _)
      (by rw [bin_u32_eq]; simp)
  have hc4ta : EvE Gen.prog s7
      (.bin .add (some sosU32) (.const (.int sosU32 4)) (.cast sosU32 (.var 12)))
      (.int sosU32 (4 + ta)) := by
    exact EvE.bin (EvE.const _) h12u (sos_u32_add 4 ta (by omega))
  have hidx295b : EvE Gen.prog s7
      (.index (.field (.var 2) 295)
        (.bin .add (some sosU32) (.const (.int sosU32 4)) (.cast sosU32 (.var 12))) 1)
      (.ptr ip (295 + 4 + ta)) := by
    refine EvE.index hf295 hc4ta ?_
    have hs : sosU32.signed = false := rfl
    simp [hs, ptrAddN, hmIs7, hblklen]
    rw [if_pos (by omega)]
    have hptr : 295 + (4 + ta) = 299 + ta := by omega
    rw [hptr]


  have hHuffAE : EvE Gen.prog s7 (.load (.int sosU8)
      (.index (.field (.var 2) 295)
        (.bin .add (some sosU32) (.const (.int sosU32 4)) (.cast sosU32 (.var 12))) 1))
      (.int sosU8 1) := sos_load_u8_at hidx295b hmIs7 hHuffA (by omega) (by decide)
  have hHuffAz : EvE Gen.prog s7
      (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8)
        (.index (.field (.var 2) 295)
          (.bin .add (some sosU32) (.const (.int sosU32 4)) (.cast sosU32 (.var 12))) 1)))
        (.const (.int sosU32 0))) (boolVal false) := by
    exact EvE.bin (EvE.cast hHuffAE (sos_cast_u8_u32 1 (by omega))) (EvE.const _)
      (by rw [bin_u32_eq]; simp)
  have hf32 : EvE Gen.prog s7 (.field (.var 2) 32) (.ptr ip 32) :=
    sos_field s7 ip 32 blk hl2s7 hmIs7 (by omega)
  have hidx32 : EvE Gen.prog s7 (.index (.field (.var 2) 32) (.var 13) 1) (.ptr ip (32 + sofIdx)) := by
    refine EvE.index hf32 (EvE.var h13s7) ?_
    simp [ptrAddN, hmIs7]
    omega
  have hqE : EvE Gen.prog s7 (.load (.int sosU8) (.index (.field (.var 2) 32) (.var 13) 1))
      (.int sosU8 qIdx) := sos_load_u8_at hidx32 hmIs7 hQIdx (by omega) hqIdx8
  have hf35 : EvE Gen.prog s7 (.field (.var 2) 35) (.ptr ip 35) :=
    sos_field s7 ip 35 blk hl2s7 hmIs7 (by omega)
  have hidx35 : EvE Gen.prog s7
      (.index (.field (.var 2) 35) (.load (.int sosU8) (.index (.field (.var 2) 32) (.var 13) 1)) 1)
      (.ptr ip (35 + qIdx)) := by
    refine EvE.index hf35 hqE ?_
    simp [ptrAddN, hmIs7]
    omega
  have hQuantE : EvE Gen.prog s7 (.load (.int sosU8)
      (.index (.field (.var 2) 35) (.load (.int sosU8) (.index (.field (.var 2) 32) (.var 13) 1)) 1))
      (.int sosU8 1) := sos_load_u8_at hidx35 hmIs7 hQuant (by omega) (by decide)
  have hQuantz : EvE Gen.prog s7
      (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8)
        (.index (.field (.var 2) 35) (.load (.int sosU8) (.index (.field (.var 2) 32) (.var 13) 1)) 1)))
        (.const (.int sosU32 0))) (boolVal false) := by
    exact EvE.bin (EvE.cast hQuantE (sos_cast_u8_u32 1 (by omega))) (EvE.const _)
      (by rw [bin_u32_eq]; simp)
  have hgate8 : EvE Gen.prog s7
      (.lor (.lor (.lor (.lor (.lor
        (.bin .eq (some sosU32) (.cast sosU32 (.var 13)) (.const (.int sosU32 255)))
        (.bin .gt (some sosU32) (.cast sosU32 (.var 11)) (.const (.int sosU32 3))))
        (.bin .gt (some sosU32) (.cast sosU32 (.var 12)) (.const (.int sosU32 3))))
        (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.index (.field (.var 2) 295) (.var 11) 1))) (.const (.int sosU32 0))))
        (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.index (.field (.var 2) 295) (.bin .add (some sosU32) (.const (.int sosU32 4)) (.cast sosU32 (.var 12))) 1))) (.const (.int sosU32 0))))
        (.bin .eq (some sosU32) (.cast sosU32 (.load (.int sosU8) (.index (.field (.var 2) 35) (.load (.int sosU8) (.index (.field (.var 2) 32) (.var 13) 1)) 1))) (.const (.int sosU32 0))))
      (boolVal false) := by
    exact EvE.lor_false
      (EvE.lor_false
        (EvE.lor_false
          (EvE.lor_false
            (EvE.lor_false hc255 (truthy_boolVal false) htdGt (truthy_boolVal false))
            (truthy_boolVal false) htaGt (truthy_boolVal false))
          (truthy_boolVal false) hHuffDz (truthy_boolVal false))
        (truthy_boolVal false) hHuffAz (truthy_boolVal false))
      (truthy_boolVal false) hQuantz (truthy_boolVal false)
  have hG8 : ExS Gen.prog s7 sosGate8 .normal s7 :=
    ExS.ite hgate8 (truthy_boolVal false) ExS.skip
  have hl7s7 : s7.locals 7 = some (.int sosU8 c) := by
    rw [hpres7 7 (by decide) (by decide)]
    rw [show s6.locals 7 = s5.locals 7 by simp [s6, Locals.upd]]
    rw [show s5.locals 7 = s4.locals 7 by simp [s5, Locals.upd]]
    rw [show s4.locals 7 = s3.locals 7 by simp [s4, Locals.upd]]
    rw [show s3.locals 7 = s2.locals 7 by simp [s3, Locals.upd]]
    rw [show s2.locals 7 = s1.locals 7 by simp [s2, Locals.upd]]
    rw [show s1.locals 7 = s.locals 7 by simp [s1, Locals.upd]]
    exact hl7
  have hl11s7' : s7.locals 11 = some (.int sosU8 td) := hl11s7
  have hl12s7' : s7.locals 12 = some (.int sosU8 ta) := hl12s7
  -- store scan_comp
  let blk1 : List UInt8 := jbrPatch blk (3313 + c) (encodeLE 1 sofIdx)
  let s8 : State := { s7 with mem := s7.mem.upd ip blk1 }
  have hf3313 : EvE Gen.prog s7 (.field (.var 2) 3313) (.ptr ip 3313) :=
    sos_field s7 ip 3313 blk hl2s7 hmIs7 (by omega)
  have hi3313 : EvE Gen.prog s7 (.index (.field (.var 2) 3313) (.var 7) 1) (.ptr ip (3313 + c)) := by
    refine EvE.index hf3313 (EvE.var hl7s7) ?_
    simp [ptrAddN, hmIs7]
    omega
  have hstore1 : ExS Gen.prog s7 sosStoreComp .normal s8 := by
    dsimp [sosStoreComp]
    exact ExS.store hi3313 (EvE.var h13s7) hro7
      (by
        dsimp [s8, blk1]
        rw [hmem7, show s6.mem = s.mem from rfl]
        exact jhStoreU8 hmI (by omega) hsofIdx8)
  -- store scan_dc
  have hmIs8 : s8.mem ip = some blk1 := by
    dsimp [s8, Mem.upd]
    simp [hmIs7]
  have hlen1 : blk1.length = 3328 := by
    dsimp [blk1]
    simp [jbrPatch, hblklen]
    omega
  have hl7s8 : s8.locals 7 = some (.int sosU8 c) := by
    rw [show s8.locals 7 = s7.locals 7 from rfl]
    exact hl7s7
  have hl11s8 : s8.locals 11 = some (.int sosU8 td) := by
    rw [show s8.locals 11 = s7.locals 11 from rfl]
    exact hl11s7
  let blk2 : List UInt8 := jbrPatch blk1 (3316 + c) (encodeLE 1 td)
  let s9 : State := { s8 with mem := s8.mem.upd ip blk2 }
  have hf3316 : EvE Gen.prog s8 (.field (.var 2) 3316) (.ptr ip 3316) :=
    sos_field s8 ip 3316 blk1 hl2s7 hmIs8 (by rw [hlen1]; omega)
  have hi3316 : EvE Gen.prog s8 (.index (.field (.var 2) 3316) (.var 7) 1) (.ptr ip (3316 + c)) := by
    refine EvE.index hf3316 (EvE.var hl7s8) ?_
    simp [ptrAddN, hmIs8]
    omega
  have hstore2 : ExS Gen.prog s8 sosStoreDc .normal s9 := by
    dsimp [sosStoreDc]
    exact ExS.store hi3316 (EvE.var hl11s8) (by rw [show s8.ro = s7.ro from rfl]; exact hro7)
      (by
        dsimp [s9, blk2]
        rw [show s8.mem = s7.mem.upd ip blk1 from rfl]
        exact jhStoreU8 hmIs8 (by rw [hlen1]; omega) htd8)
  -- store scan_ac
  have hmIs9 : s9.mem ip = some blk2 := by
    dsimp [s9, Mem.upd]
    simp [hmIs8]
  have hlen2 : blk2.length = 3328 := by
    dsimp [blk2]
    simp [jbrPatch, hlen1]
    omega
  have hl7s9 : s9.locals 7 = some (.int sosU8 c) := by
    rw [show s9.locals 7 = s8.locals 7 from rfl]
    exact hl7s8
  have hl12s9 : s9.locals 12 = some (.int sosU8 ta) := by
    rw [show s9.locals 12 = s8.locals 12 from rfl]
    rw [show s8.locals 12 = s7.locals 12 from rfl]
    exact hl12s7
  let blk3 : List UInt8 := jbrPatch blk2 (3319 + c) (encodeLE 1 ta)
  let s10 : State := { s9 with mem := s9.mem.upd ip blk3 }
  have hf3319 : EvE Gen.prog s9 (.field (.var 2) 3319) (.ptr ip 3319) :=
    sos_field s9 ip 3319 blk2 hl2s7 hmIs9 (by rw [hlen2]; omega)
  have hi3319 : EvE Gen.prog s9 (.index (.field (.var 2) 3319) (.var 7) 1) (.ptr ip (3319 + c)) := by
    refine EvE.index hf3319 (EvE.var hl7s9) ?_
    simp [ptrAddN, hmIs9]
    omega
  have hstore3 : ExS Gen.prog s9 sosStoreAc .normal s10 := by
    dsimp [sosStoreAc]
    exact ExS.store hi3319 (EvE.var hl12s9) (by rw [show s9.ro = s8.ro from rfl, show s8.ro = s7.ro from rfl]; exact hro7)
      (by
        dsimp [s10, blk3]
        rw [show s9.mem = s8.mem.upd ip blk2 from rfl]
        exact jhStoreU8 hmIs9 (by rw [hlen2]; omega) hta8)
  have hbodyEx : ExS Gen.prog s sosScanBody .normal s10 := by
    dsimp [sosScanBody]
    exact ExS.seq hset9 (ExS.seq hset10 (ExS.seq hset11 (ExS.seq hset12
      (ExS.seq hset13 (ExS.seq (ExS.seq hset14 hlookup)
        (ExS.seq hG8 (ExS.seq hstore1 (ExS.seq hstore2 hstore3))))))))
  have hl9s6 : s6.locals 9 = some (.int sosU8 compId) := by
    rw [show s6.locals 9 = s5.locals 9 by simp [s6, Locals.upd]]
    rw [show s5.locals 9 = s4.locals 9 by simp [s5, Locals.upd]]
    rw [show s4.locals 9 = s3.locals 9 by simp [s4, Locals.upd]]
    rw [show s3.locals 9 = s2.locals 9 by simp [s3, Locals.upd]]
    rw [show s2.locals 9 = s1.locals 9 by simp [s2, Locals.upd]]
    simp [s1, Locals.upd]
  have hl10s6 : s6.locals 10 = some (.int sosU8 sel) := by
    rw [show s6.locals 10 = s5.locals 10 by simp [s6, Locals.upd]]
    rw [show s5.locals 10 = s4.locals 10 by simp [s5, Locals.upd]]
    rw [show s4.locals 10 = s3.locals 10 by simp [s4, Locals.upd]]
    rw [show s3.locals 10 = s2.locals 10 by simp [s3, Locals.upd]]
    simp [s2, Locals.upd]
  have hl11s6 : s6.locals 11 = some (.int sosU8 td) := by
    rw [show s6.locals 11 = s5.locals 11 by simp [s6, Locals.upd]]
    rw [show s5.locals 11 = s4.locals 11 by simp [s5, Locals.upd]]
    rw [show s4.locals 11 = s3.locals 11 by simp [s4, Locals.upd]]
    simp [s3, Locals.upd]
  have hl12s6 : s6.locals 12 = some (.int sosU8 ta) := by
    rw [show s6.locals 12 = s5.locals 12 by simp [s6, Locals.upd]]
    rw [show s5.locals 12 = s4.locals 12 by simp [s5, Locals.upd]]
    simp [s4, Locals.upd]
  have hl0s6 : s6.locals 0 = s.locals 0 := by
    rw [show (s6.locals 0) = s5.locals 0 by simp [s6, Locals.upd]]
    rw [show s5.locals 0 = s4.locals 0 by simp [s5, Locals.upd]]
    rw [show s4.locals 0 = s3.locals 0 by simp [s4, Locals.upd]]
    rw [show s3.locals 0 = s2.locals 0 by simp [s3, Locals.upd]]
    rw [show s2.locals 0 = s1.locals 0 by simp [s2, Locals.upd]]
    simp [s1, Locals.upd]
  have hl2s6' : s6.locals 2 = s.locals 2 := by
    rw [show (s6.locals 2) = s5.locals 2 by simp [s6, Locals.upd]]
    rw [show s5.locals 2 = s4.locals 2 by simp [s5, Locals.upd]]
    rw [show s4.locals 2 = s3.locals 2 by simp [s4, Locals.upd]]
    rw [show s3.locals 2 = s2.locals 2 by simp [s3, Locals.upd]]
    rw [show s2.locals 2 = s1.locals 2 by simp [s2, Locals.upd]]
    simp [s1, Locals.upd]
  have hl3s6' : s6.locals 3 = s.locals 3 := by
    rw [show (s6.locals 3) = s5.locals 3 by simp [s6, Locals.upd]]
    rw [show s5.locals 3 = s4.locals 3 by simp [s5, Locals.upd]]
    rw [show s4.locals 3 = s3.locals 3 by simp [s4, Locals.upd]]
    rw [show s3.locals 3 = s2.locals 3 by simp [s3, Locals.upd]]
    rw [show s2.locals 3 = s1.locals 3 by simp [s2, Locals.upd]]
    simp [s1, Locals.upd]
  have hl5s6' : s6.locals 5 = s.locals 5 := by
    rw [show (s6.locals 5) = s5.locals 5 by simp [s6, Locals.upd]]
    rw [show s5.locals 5 = s4.locals 5 by simp [s5, Locals.upd]]
    rw [show s4.locals 5 = s3.locals 5 by simp [s4, Locals.upd]]
    rw [show s3.locals 5 = s2.locals 5 by simp [s3, Locals.upd]]
    rw [show s2.locals 5 = s1.locals 5 by simp [s2, Locals.upd]]
    simp [s1, Locals.upd]
  have hl7s6' : s6.locals 7 = s.locals 7 := by
    rw [show s6.locals 7 = s5.locals 7 by simp [s6, Locals.upd]]
    rw [show s5.locals 7 = s4.locals 7 by simp [s5, Locals.upd]]
    rw [show s4.locals 7 = s3.locals 7 by simp [s4, Locals.upd]]
    rw [show s3.locals 7 = s2.locals 7 by simp [s3, Locals.upd]]
    rw [show s2.locals 7 = s1.locals 7 by simp [s2, Locals.upd]]
    simp [s1, Locals.upd]
  refine ⟨s10, hbodyEx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext b'
    by_cases hb : b' = ip
    · subst b'
      simp [s10, s9, s8, Mem.upd, blk3, blk2, blk1, sosScanPatch, hmem7,
        show s6.mem = s.mem from rfl]
    · simp [s10, s9, s8, Mem.upd, hb]
      rw [hmem7, show s6.mem = s.mem from rfl]
  · rw [show s10.locals 9 = s7.locals 9 from rfl, hpres7 9 (by decide) (by decide)]
    exact hl9s6
  · rw [show s10.locals 10 = s7.locals 10 from rfl, hpres7 10 (by decide) (by decide)]
    exact hl10s6
  · rw [show s10.locals 11 = s7.locals 11 from rfl, hpres7 11 (by decide) (by decide)]
    exact hl11s6
  · rw [show s10.locals 12 = s7.locals 12 from rfl, hpres7 12 (by decide) (by decide)]
    exact hl12s6
  · rw [show s10.locals 13 = s7.locals 13 from rfl]
    exact h13s7
  · rw [show s10.locals 0 = s7.locals 0 from rfl, hpres7 0 (by decide) (by decide)]
    exact hl0s6
  · rw [show s10.locals 2 = s7.locals 2 from rfl, hpres7 2 (by decide) (by decide)]
    exact hl2s6'
  · rw [show s10.locals 3 = s7.locals 3 from rfl, hpres7 3 (by decide) (by decide)]
    exact hl3s6'
  · rw [show (s10.locals 4) = s7.locals 4 from rfl, hpres7 4 (by decide) (by decide)]
    have hl4s6 : s6.locals 4 = s.locals 4 := by
      rw [show (s6.locals 4) = (s5.locals 4) by simp [s6, Locals.upd]]
      rw [show (s5.locals 4) = (s4.locals 4) by simp [s5, Locals.upd]]
      rw [show s4.locals 4 = s3.locals 4 by simp [s4, Locals.upd]]
      rw [show s3.locals 4 = s2.locals 4 by simp [s3, Locals.upd]]
      rw [show s2.locals 4 = s1.locals 4 by simp [s2, Locals.upd]]
      simp [s1, Locals.upd]
    exact hl4s6
  · rw [show s10.locals 5 = s7.locals 5 from rfl, hpres7 5 (by decide) (by decide)]
    exact hl5s6'
  · rw [show s10.locals 7 = s7.locals 7 from rfl, hpres7 7 (by decide) (by decide)]
    exact hl7s6'
  · rw [show s10.ro = s7.ro from rfl, hro7base, show s6.ro = s.ro from rfl]

/-! The folded-patch loop, final stores and full composition live in
    `NANO.C.Proofs.NiJpegHeaderSosLoop`. -/

end NANO.C.Proofs
