/-
  Refinement of the generated SOF0 segment helper `ni_jpeg_header_sof`
  (fid 50) against the SOF0 branch of `NANO.jpegSeg`.

  The full helper has a straight-line prologue (precision/height/width/ncomp,
  gates 21/22/6/23), a component loop (gate 24 plus max_h/max_v tracking),
  and two final field stores.  This file proves the first gate: with a
  truncated SOF payload (`sdl < 6`) the generated MiniC returns
  `NI_JPEG_ERR_TRUNC_SOF` (21), touches no memory, and the spec returns the
  same error.  The remaining gates and the component loop are the blocker
  recorded in the report.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegHeaderSpec

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 2000000

namespace NANO.C.Proofs
open NANO NANO.C

abbrev sofU8 : IntTy := ⟨8, false⟩
abbrev sofU32 : IntTy := ⟨32, false⟩
abbrev sofU64 : IntTy := ⟨64, false⟩
abbrev sofI32 : IntTy := ⟨32, true⟩

private theorem sof_cast_one (v : Nat) (hv : v < 256) :
    evalCast sofU8 (.int sofU32 v) = .ok (.int sofU8 v) := by
  rw [evalCast]
  simp [IntTy.modulus, Nat.mod_eq_of_lt hv]

/-- The truncated-SOF gate of `ni_jpeg_header_sof` fails; no memory is read or
    written.  `sdl` is the segment payload length and `off` the payload start;
    `hseg` ties the two length bytes at `off` to `sdl + 2` as `jpegSeg` expects. -/
theorem ni_jpeg_header_sof_exs (m : Mem) (bd infoPtr off sdl : Nat) (d : List UInt8)
    (hseg : rd16be d off = sdl + 2) (hlt : sdl < 6)
    (ro : Bool) (hro : ro = false) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr infoPtr 0, .int sofU64 off, .int sofU64 sdl], m, ro⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int sofI32 21))) s' ∧
      s'.mem = m ∧ jpegSeg d (off + sdl + 2) 0xC0 off {} = .error 21 := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .ptr infoPtr 0, .int sofU64 off, .int sofU64 sdl], m, ro⟩
  have h5 : EvE Gen.prog s0 (.cast sofU8 (.const (.int sofU32 1))) (.int sofU8 1) :=
    EvE.cast (EvE.const _) (sof_cast_one 1 (by omega))
  have hs5 : ExS Gen.prog s0 (.set 5 (.cast sofU8 (.const (.int sofU32 1)))) .normal
      { s0 with locals := s0.locals.upd 5 (.int sofU8 1) } := ExS.set h5
  let s1 : State := { s0 with locals := s0.locals.upd 5 (.int sofU8 1) }
  have hs6 : ExS Gen.prog s1 (.set 6 (.cast sofU8 (.const (.int sofU32 1)))) .normal
      { s1 with locals := s1.locals.upd 6 (.int sofU8 1) } := ExS.set (by
    have h6 : EvE Gen.prog s1 (.cast sofU8 (.const (.int sofU32 1))) (.int sofU8 1) :=
      EvE.cast (EvE.const _) (sof_cast_one 1 (by omega))
    exact h6)
  let s2 : State := { s1 with locals := s1.locals.upd 6 (.int sofU8 1) }
  have hl3 : s2.locals 3 = some (.int sofU64 sdl) := by rfl
  have hc6 : EvE Gen.prog s2 (.cast sofU64 (.const (.int sofU32 6))) (.int sofU64 6) :=
    EvE.cast (EvE.const _) (u32_u64_cast 6 (by omega))
  have hgate : EvE Gen.prog s2 (.bin .lt (some sofU64) (.var 3)
      (.cast sofU64 (.const (.int sofU32 6)))) (boolVal true) :=
    EvE.bin (EvE.var hl3) hc6 (by rw [bin_u64_lt]; simp [hlt])
  have hret : ExS Gen.prog s2
      (.ite (.bin .lt (some sofU64) (.var 3) (.cast sofU64 (.const (.int sofU32 6))))
        (.ret (some (.const (.int sofI32 21)))) .skip)
      (.ret (some (.int sofI32 21))) s2 :=
    ExS.ite hgate (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine ⟨s2, ?_, ?_, ?_⟩
  · dsimp [Gen.ni_jpeg_header_sof]
    exact ExS.seq hs5 (ExS.seq hs6 (ExS.seq_ret hret))
  · rfl
  · have hsz1 : ¬ off + 2 > off + sdl + 2 := by omega
    have hsz2 : ¬ (sdl + 2 < 2 ∨ off + 2 + (sdl + 2) - 2 > off + sdl + 2) := by omega
    have hsz3 : ¬ off + sdl + 2 < off + 2 + (sdl + 2) - 2 := by omega
    simp [jpegSeg, hseg, hsz1, hsz2, hsz3, hlt]
    rfl


/-! ## Post-store gates of `ni_jpeg_header_sof` -/

private theorem sof_field (s : State) (ip off : Nat) (blk : List UInt8)
    (hl1 : s.locals 1 = some (.ptr ip 0)) (hinfo : s.mem ip = some blk)
    (h : off ≤ blk.length) :
    EvE Gen.prog s (.field (.var 1) off) (.ptr ip off) := by
  exact EvE.field (EvE.var hl1) (by
    simp [ptrAddN, hinfo, ite_eq_left_iff]
    omega)

private theorem sof_bin_u32_add (n k : Nat) (h : n + k < 4294967296) :
    evalBin .add (some sofU32) (.int sofU32 n) (.int sofU32 k) = .ok (.int sofU32 (n+k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, h]

private theorem sof_bin_u32_mul (n k : Nat) (h : n * k < 4294967296) :
    evalBin .mul (some sofU32) (.int sofU32 n) (.int sofU32 k) = .ok (.int sofU32 (n*k)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, h]

private theorem sof_cast_u8_u32 {n : Nat} (hn : n < 256) :
    evalCast sofU32 (.int sofU8 n) = .ok (.int sofU32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

/-- Gate 22 (precision / zero width / zero height). -/
theorem sof_gate22_exs (m : Mem) (infoPtr prec wid hgt sdl : Nat) (blk : List UInt8)
    (s : State) (hl1 : s.locals 1 = some (.ptr infoPtr 0))
    (hinfo : s.mem infoPtr = some blk) (hlen : 35 ≤ blk.length)
    (hp : (blk.drop 19).take 1 = [prec.toUInt8])
    (hw : (blk.drop 8).take 4 = encodeLE 4 wid)
    (hh : (blk.drop 12).take 4 = encodeLE 4 hgt)
    (hprec : prec < 256) (hwidB : wid < 4294967296) (hhgtB : hgt < 4294967296)
    (hcond : prec ≠ 8 ∨ (prec = 8 ∧ wid = 0) ∨ (prec = 8 ∧ wid ≠ 0 ∧ hgt = 0)) :
    ∃ s', ExS Gen.prog s
      (.ite (.lor (.lor (.bin .ne (some sofU32) (.cast sofU32
              (.load (.int sofU8) (.field (.var 1) 19))) (.const (.int sofU32 8)))
            (.bin .eq (some sofU32) (.load (.int sofU32) (.field (.var 1) 8))
              (.const (.int sofU32 0))))
          (.bin .eq (some sofU32) (.load (.int sofU32) (.field (.var 1) 12))
            (.const (.int sofU32 0))))
        (.ret (some (.const (.int sofI32 22)))) .skip)
      (.ret (some (.int sofI32 22))) s' ∧ s'.mem = s.mem := by
  have hpE : EvE Gen.prog s (.load (.int sofU8) (.field (.var 1) 19))
      (.int sofU8 prec) := EvE.load (sof_field s infoPtr 19 blk hl1 hinfo (by omega))
        (jhLoadU8 hinfo hp (by omega) hprec)
  have hwE : EvE Gen.prog s (.load (.int sofU32) (.field (.var 1) 8))
      (.int sofU32 wid) := EvE.load (sof_field s infoPtr 8 blk hl1 hinfo (by omega))
        (jhLoadU32 hinfo hw (by omega) hwidB)
  have hhE : EvE Gen.prog s (.load (.int sofU32) (.field (.var 1) 12))
      (.int sofU32 hgt) := EvE.load (sof_field s infoPtr 12 blk hl1 hinfo (by omega))
        (jhLoadU32 hinfo hh (by omega) hhgtB)
  have hcP : EvE Gen.prog s (.cast sofU32 (.load (.int sofU8) (.field (.var 1) 19)))
      (.int sofU32 prec) := EvE.cast hpE (sof_cast_u8_u32 hprec)
  have hneP (h : prec ≠ 8) : EvE Gen.prog s
      (.bin .ne (some sofU32) (.cast sofU32 (.load (.int sofU8) (.field (.var 1) 19)))
        (.const (.int sofU32 8))) (boolVal true) :=
    EvE.bin hcP (EvE.const _) (by rw [bin_u32_ne]; simp [h])
  have hnePF (h : ¬ prec ≠ 8) : EvE Gen.prog s
      (.bin .ne (some sofU32) (.cast sofU32 (.load (.int sofU8) (.field (.var 1) 19)))
        (.const (.int sofU32 8))) (boolVal false) :=
    EvE.bin hcP (EvE.const _) (by rw [bin_u32_ne]; simp [h])
  have hzW (h : wid = 0) : EvE Gen.prog s
      (.bin .eq (some sofU32) (.load (.int sofU32) (.field (.var 1) 8))
        (.const (.int sofU32 0))) (boolVal true) :=
    EvE.bin hwE (EvE.const _) (by rw [bin_u32_eq]; simp [h])
  have hzWF (h : wid ≠ 0) : EvE Gen.prog s
      (.bin .eq (some sofU32) (.load (.int sofU32) (.field (.var 1) 8))
        (.const (.int sofU32 0))) (boolVal false) :=
    EvE.bin hwE (EvE.const _) (by rw [bin_u32_eq]; simp [h])
  have hzH (h : hgt = 0) : EvE Gen.prog s
      (.bin .eq (some sofU32) (.load (.int sofU32) (.field (.var 1) 12))
        (.const (.int sofU32 0))) (boolVal true) :=
    EvE.bin hhE (EvE.const _) (by rw [bin_u32_eq]; simp [h])
  have hgate : EvE Gen.prog s
      (.lor (.lor (.bin .ne (some sofU32) (.cast sofU32
              (.load (.int sofU8) (.field (.var 1) 19))) (.const (.int sofU32 8)))
            (.bin .eq (some sofU32) (.load (.int sofU32) (.field (.var 1) 8))
              (.const (.int sofU32 0))))
          (.bin .eq (some sofU32) (.load (.int sofU32) (.field (.var 1) 12))
            (.const (.int sofU32 0)))) (boolVal true) := by
    rcases hcond with hpNe | hz
    · exact EvE.lor_true (EvE.lor_true (hneP hpNe) (truthy_boolVal true)) (truthy_boolVal true)
    · rcases hz with hz | hz
      · exact EvE.lor_true (EvE.lor_false (hnePF (by omega)) (truthy_boolVal false)
          (hzW hz.2) (truthy_boolVal true)) (truthy_boolVal true)
      · exact EvE.lor_false
          (EvE.lor_false (hnePF (by omega)) (truthy_boolVal false)
            (hzWF hz.2.1) (truthy_boolVal false))
          (truthy_boolVal false) (hzH hz.2.2) (truthy_boolVal true)
  exact ⟨s, ExS.ite hgate (truthy_boolVal true) (ExS.ret (EvE.const _)), rfl⟩

/-- Gate 6 (unsupported component count). -/
theorem sof_gate6_exs (m : Mem) (infoPtr ncomp : Nat) (blk : List UInt8) (s : State)
    (hl1 : s.locals 1 = some (.ptr infoPtr 0))
    (hinfo : s.mem infoPtr = some blk) (hlen : 23 ≤ blk.length)
    (hn : (blk.drop 22).take 1 = [ncomp.toUInt8])
    (hncompB : ncomp < 256) (hbad : ncomp ≠ 1 ∧ ncomp ≠ 3) :
    ∃ s', ExS Gen.prog s
      (.ite (.land (.bin .ne (some sofU32) (.cast sofU32
              (.load (.int sofU8) (.field (.var 1) 22))) (.const (.int sofU32 1)))
            (.bin .ne (some sofU32) (.cast sofU32
              (.load (.int sofU8) (.field (.var 1) 22))) (.const (.int sofU32 3))))
        (.ret (some (.const (.int sofI32 6)))) .skip)
      (.ret (some (.int sofI32 6))) s' ∧ s'.mem = s.mem := by
  have hnE : EvE Gen.prog s (.load (.int sofU8) (.field (.var 1) 22)) (.int sofU8 ncomp) :=
    EvE.load (sof_field s infoPtr 22 blk hl1 hinfo (by omega)) (jhLoadU8 hinfo hn (by omega) hncompB)
  have hc : EvE Gen.prog s (.cast sofU32 (.load (.int sofU8) (.field (.var 1) 22)))
      (.int sofU32 ncomp) := EvE.cast hnE (sof_cast_u8_u32 hncompB)
  have hne1 : EvE Gen.prog s (.bin .ne (some sofU32)
      (.cast sofU32 (.load (.int sofU8) (.field (.var 1) 22))) (.const (.int sofU32 1)))
      (boolVal true) := EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [hbad.1])
  have hne3 : EvE Gen.prog s (.bin .ne (some sofU32)
      (.cast sofU32 (.load (.int sofU8) (.field (.var 1) 22))) (.const (.int sofU32 3)))
      (boolVal true) := EvE.bin hc (EvE.const _) (by rw [bin_u32_ne]; simp [hbad.2])
  have hgate : EvE Gen.prog s
      (.land (.bin .ne (some sofU32) (.cast sofU32 (.load (.int sofU8) (.field (.var 1) 22)))
          (.const (.int sofU32 1)))
        (.bin .ne (some sofU32) (.cast sofU32 (.load (.int sofU8) (.field (.var 1) 22)))
          (.const (.int sofU32 3)))) (boolVal true) :=
    EvE.land_true hne1 (truthy_boolVal true) hne3 (truthy_boolVal true)
  exact ⟨s, ExS.ite hgate (truthy_boolVal true) (ExS.ret (EvE.const _)), rfl⟩

/-- Gate 23 (truncated component descriptors). -/
theorem sof_gate23_exs (m : Mem) (infoPtr sdl ncomp : Nat) (blk : List UInt8) (s : State)
    (hl1 : s.locals 1 = some (.ptr infoPtr 0))
    (hl3 : s.locals 3 = some (.int sofU64 sdl))
    (hinfo : s.mem infoPtr = some blk) (hlen : 23 ≤ blk.length)
    (hn : (blk.drop 22).take 1 = [ncomp.toUInt8])
    (hncompB : ncomp < 256) (hbad : sdl < 6 + 3 * ncomp) :
    ∃ s', ExS Gen.prog s
      (.ite (.bin .lt (some sofU64) (.var 3)
        (.cast sofU64 (.bin .add (some sofU32) (.const (.int sofU32 6))
          (.bin .mul (some sofU32) (.const (.int sofU32 3))
            (.cast sofU32 (.load (.int sofU8) (.field (.var 1) 22)))))))
        (.ret (some (.const (.int sofI32 23)))) .skip)
      (.ret (some (.int sofI32 23))) s' ∧ s'.mem = s.mem := by
  have hnE : EvE Gen.prog s (.load (.int sofU8) (.field (.var 1) 22)) (.int sofU8 ncomp) :=
    EvE.load (sof_field s infoPtr 22 blk hl1 hinfo (by omega)) (jhLoadU8 hinfo hn (by omega) hncompB)
  have hc : EvE Gen.prog s (.cast sofU32 (.load (.int sofU8) (.field (.var 1) 22)))
      (.int sofU32 ncomp) := EvE.cast hnE (sof_cast_u8_u32 hncompB)
  have hmul : EvE Gen.prog s (.bin .mul (some sofU32) (.const (.int sofU32 3))
      (.cast sofU32 (.load (.int sofU8) (.field (.var 1) 22)))) (.int sofU32 (3*ncomp)) :=
    EvE.bin (EvE.const _) hc (by rw [sof_bin_u32_mul 3 ncomp (by omega)])
  have hadd : EvE Gen.prog s (.bin .add (some sofU32) (.const (.int sofU32 6))
      (.bin .mul (some sofU32) (.const (.int sofU32 3))
        (.cast sofU32 (.load (.int sofU8) (.field (.var 1) 22)))))
      (.int sofU32 (6 + 3*ncomp)) :=
    EvE.bin (EvE.const _) hmul (by rw [sof_bin_u32_add 6 (3*ncomp) (by omega)])
  have hcast : EvE Gen.prog s (.cast sofU64 (.bin .add (some sofU32) (.const (.int sofU32 6))
      (.bin .mul (some sofU32) (.const (.int sofU32 3))
        (.cast sofU32 (.load (.int sofU8) (.field (.var 1) 22))))))
      (.int sofU64 (6 + 3*ncomp)) := EvE.cast hadd (u32_u64_cast (6+3*ncomp) (by omega))
  have hgate : EvE Gen.prog s (.bin .lt (some sofU64) (.var 3)
      (.cast sofU64 (.bin .add (some sofU32) (.const (.int sofU32 6))
        (.bin .mul (some sofU32) (.const (.int sofU32 3))
          (.cast sofU32 (.load (.int sofU8) (.field (.var 1) 22))))))) (boolVal true) :=
    EvE.bin (EvE.var hl3) hcast (by rw [bin_u64_lt]; simp [hbad])
  exact ⟨s, ExS.ite hgate (truthy_boolVal true) (ExS.ret (EvE.const _)), rfl⟩

end NANO.C.Proofs
