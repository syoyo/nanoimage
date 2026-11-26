/-
  Concrete callee witnesses for the SOF and DHT error branches of the
  marker walk.  The abstract `(hcallee : ∃ sF, ExS ... )` hypotheses of
  `walkTrace_sof` / `walkTrace_dht` are replaced here by explicit `ExS`
  compositions: each gate is reached from the generated body's entry state
  with one `ExS.seq` step at a time, and the resulting `WalkTrace` is fed to
  `ni_jpeg_header_exs_of_trace`.  No `WalkTrace` hypothesis and no callee
  witness hypothesis remains in the specialized theorems below.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Mono
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderSof
import NANO.C.Proofs.NiJpegHeaderSofFull
import NANO.C.Proofs.NiJpegHeaderSofTop2
import NANO.C.Proofs.NiJpegHeaderSofTop3
import NANO.C.Proofs.NiJpegHeaderDht
import NANO.C.Proofs.NiJpegHeaderDhtLoop
import NANO.C.Proofs.NiJpegHeaderDhtSegment
import NANO.C.Proofs.NiJpegHeaderDhtTop3
import NANO.C.Proofs.NiJpegHeaderWalkFull
import NANO.C.Proofs.NiJpegHeaderWalkSegments

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.deprecated false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs.Full
open NANO NANO.C

/-! ### Common bounds -/

private theorem err_sof_seg_bounds (d : List UInt8) (segLen : Nat)
    (hSegLen : rd16be d 3 = segLen) :
    segLen < 65536 ∧ segLen < U64MAX := by
  have h16 : segLen < 65536 := by rw [← hSegLen]; exact rd16be_lt d 3
  constructor
  · exact h16
  · change segLen < 18446744073709551616
    omega

private theorem err_offseg_bound (segLen : Nat) (h : segLen < 65536) :
    2 + 3 + segLen < U64MAX := by
  change 2 + 3 + segLen < 18446744073709551616
  omega

/-! ### SOF error 21 (truncated SOF payload) -/

/-- The SOF callee returns error 21 without touching memory.  This is an
    explicit composition of the generated body's two initializers and its
    first gate; the final state is written down, not chosen. -/
private theorem sof_callee21 (m : Mem) (bd ip sdl : Nat) (d : List UInt8)
    (hseg : rd16be d 3 = sdl + 2) (hlt : sdl < 6) :
    ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 (2 + 3), .int u64 sdl], m, false⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 21))) sF ∧
      sF.mem = m ∧ sF.ro = false := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .ptr ip 0, .int u64 (2 + 3), .int u64 sdl], m, false⟩
  let s1 : State := { s0 with locals := s0.locals.upd 5 (.int u8 1) }
  let s2 : State := { s1 with locals := s1.locals.upd 6 (.int u8 1) }
  have hs5 : ExS Gen.prog s0 NANO.C.Proofs.sof3Set5 .normal s1 := by
    dsimp [NANO.C.Proofs.sof3Set5, s1]
    exact ExS.set (EvE.cast (EvE.const _) NANO.C.Proofs.sf_cast_one_u8)
  have hs6 : ExS Gen.prog s1 NANO.C.Proofs.sof3Set6 .normal s2 := by
    dsimp [NANO.C.Proofs.sof3Set6, s2]
    exact ExS.set (EvE.cast (EvE.const _) NANO.C.Proofs.sf_cast_one_u8)
  have hl3 : s2.locals 3 = some (.int u64 sdl) := by rfl
  have hc6 : EvE Gen.prog s2 (.cast u64 (.const (.int u32 6))) (.int u64 6) :=
    EvE.cast (EvE.const _) (u32_u64_cast 6 (by omega))
  have hgate : EvE Gen.prog s2
      (.bin .lt (some u64) (.var 3) (.cast u64 (.const (.int u32 6)))) (boolVal true) :=
    EvE.bin (EvE.var hl3) hc6 (by rw [bin_u64_lt]; simp [hlt])
  have h21 : ExS Gen.prog s2 NANO.C.Proofs.sof3Gate21
      (.ret (some (.int i32 21))) s2 := by
    dsimp [NANO.C.Proofs.sof3Gate21]
    exact ExS.ite hgate (truthy_boolVal true) (ExS.ret (EvE.const _))
  have hbody : ExS Gen.prog s0 Gen.ni_jpeg_header_sof.body
      (.ret (some (.int i32 21))) s2 := by
    simpa [Gen.ni_jpeg_header_sof, NANO.C.Proofs.sof3Set5,
      NANO.C.Proofs.sof3Set6, NANO.C.Proofs.sof3Gate21] using
      (ExS.seq hs5 (ExS.seq hs6 (ExS.seq_ret h21)))
  refine ⟨s2, hbody, ?_, ?_⟩ <;> rfl

theorem ni_jpeg_header_exs_sof21 (m : Mem) (bd ip size mk segLen : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hsize : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (hlt : 2 + 1 < size) (hmark : byteAt d 2 = mk)
    (hmk255 : mk ≠ 255) (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218)
    (hnotTrunc : ¬ 2 + 3 > size) (hSegLen : rd16be d 3 = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ 2 + 3 + segLen - 2 > size))
    (hmkval : mk = 192) (hsdl6 : segLen - 2 < 6)
    (hspecSeg : jpegSeg d size mk 3 ({} : JpegSt) = .error 21)
    (hspecLoop : jpegHeaderLoop (size + 1) d size 2 {} = .error 21)
    (hspec : jpegHeader size d = .error 21) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 21))) s' ∧
      s'.mem = m ∧ jpegHeader size d = .error 21 := by
  have hs16 := (err_sof_seg_bounds d segLen hSegLen).1
  have hoff4 : 2 + 4 < U64MAX := by norm_num [U64MAX]
  have hoffseg : 2 + 3 + segLen < U64MAX :=
    err_offseg_bound segLen (err_sof_seg_bounds d segLen hSegLen).1
  have hseg : rd16be d 3 = (segLen - 2) + 2 := by omega
  have hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 (2 + 3), .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_sof.body (.ret (some (.int i32 21))) sF ∧
      sF.mem = m ∧ sF.ro = false :=
    sof_callee21 m bd ip (segLen - 2) d hseg hsdl6
  have H : WalkTrace bd ip size d ro m (size + 1) 2 ({} : JpegSt) 21 :=
    walkTrace_sof m bd ip size 2 mk segLen 21 d ro hro hm hsl hlen (by norm_num [U64MAX])
      hoff4 hoffseg (size + 1) (by omega) ({} : JpegSt) hlt hmark
      (by simpa [Nat.add_assoc] using hnotTrunc) hSegLen
      (by simpa [Nat.add_assoc] using hnotBad) hmkval (by omega)
      (by norm_num) (by intro h; norm_num at h) hcallee hspecSeg
  exact ni_jpeg_header_exs_of_trace m bd ip size d ro hro hm hsl hlen 21 H hspecLoop hspec hsize hd0 hd1

/-! ### DHT error branches at the first segment (p = 0) -/

private theorem dht_entry (m : Mem) (bd ip off sdl : Nat) (d : List UInt8)
    (hm : m bd = some d) (hsdl : 0 < sdl) :
    ∃ s1 : State,
      ExS Gen.prog
        ⟨frameLocals [0, 1, 2, 3] [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, false⟩
        (.set 4 (.cast dhtU64 (.const (.int dhtU32 0)))) .normal s1 ∧
      s1.locals 0 = some (.ptr bd 0) ∧ s1.locals 1 = some (.ptr ip 0) ∧
      s1.locals 2 = some (.int u64 off) ∧ s1.locals 3 = some (.int u64 sdl) ∧
      s1.locals 4 = some (.int u64 0) ∧ s1.mem = m ∧ s1.ro = false := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, false⟩
  let s1 : State := { s0 with locals := s0.locals.upd 4 (.int u64 0) }
  have hsetE : EvE Gen.prog s0 (.cast dhtU64 (.const (.int dhtU32 0))) (.int u64 0) :=
    EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega))
  have hSet : ExS Gen.prog s0 (.set 4 (.cast dhtU64 (.const (.int dhtU32 0)))) .normal s1 := by
    dsimp [s1]
    exact ExS.set hsetE
  exact ⟨s1, hSet, by rfl, by rfl, by rfl, by rfl, by rfl, rfl, rfl⟩

private theorem dht_zero_locals (s : State) :
    ∃ s1 s2 s3 : State,
      ExS Gen.prog s NANO.C.Proofs.dhtSet8Zero .normal s1 ∧
      ExS Gen.prog s1 NANO.C.Proofs.dhtSet11Zero .normal s2 ∧
      ExS Gen.prog s2 NANO.C.Proofs.dhtSet12Zero .normal s3 ∧
      s3.locals 0 = s.locals 0 ∧ s3.locals 1 = s.locals 1 ∧
      s3.locals 2 = s.locals 2 ∧ s3.locals 3 = s.locals 3 ∧
      s3.locals 4 = s.locals 4 ∧ s3.mem = s.mem ∧ s3.ro = s.ro := by
  let s1 : State := { s with locals := s.locals.upd 8 (.int u32 0) }
  let s2 : State := { s1 with locals := s1.locals.upd 11 (.int i32 0) }
  let s3 : State := { s2 with locals := s2.locals.upd 12 (.int u32 0) }
  have h1 : ExS Gen.prog s NANO.C.Proofs.dhtSet8Zero .normal s1 := by
    dsimp [NANO.C.Proofs.dhtSet8Zero, s1]
    exact ExS.set (EvE.const (.int u32 0))
  have h2 : ExS Gen.prog s1 NANO.C.Proofs.dhtSet11Zero .normal s2 := by
    dsimp [NANO.C.Proofs.dhtSet11Zero, s2]
    exact ExS.set (EvE.const (.int i32 0))
  have h3 : ExS Gen.prog s2 NANO.C.Proofs.dhtSet12Zero .normal s3 := by
    dsimp [NANO.C.Proofs.dhtSet12Zero, s3]
    exact ExS.set (EvE.const (.int u32 0))
  exact ⟨s1, s2, s3, h1, h2, h3, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dht_outer_true (s : State) (sdl : Nat)
    (hl3 : s.locals 3 = some (.int u64 sdl))
    (hl4 : s.locals 4 = some (.int u64 0)) (hsdl : 0 < sdl) :
    EvE Gen.prog s NANO.C.Proofs.dhtOuterCond (boolVal true) := by
  exact EvE.bin (EvE.var hl4) (EvE.var hl3) (by rw [bin_u64_lt]; simp [hsdl])

/-- Error 25: payload shorter than the 17-byte table-info block. -/
private theorem dht_callee25 (m : Mem) (bd ip off sdl : Nat) (d : List UInt8)
    (hm : m bd = some d) (hsdl : 0 < sdl) (hsdl64 : sdl < U64MAX)
    (hgtsdl : 17 > sdl) :
    ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3] [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 25))) sF ∧
      sF.mem = m ∧ sF.ro = false := by
  obtain ⟨s1, hSet4, hl0, hl1, hl2, hl3, hl4, hm1, hro1⟩ := dht_entry m bd ip off sdl d hm hsdl
  obtain ⟨s2, s3, s4, hz8, hz11, hz12, h0, h1, h2, h3, h4, hm3, hro3⟩ := dht_zero_locals s1
  have hL3 : s4.locals 3 = some (.int u64 sdl) := by rw [h3]; exact hl3
  have hL4 : s4.locals 4 = some (.int u64 0) := by rw [h4]; exact hl4
  have hGate : ExS Gen.prog s4 NANO.C.Proofs.dhtGate25
      (.ret (some (.int i32 25))) s4 :=
    NANO.C.Proofs.dht_gate25_exs s4 0 sdl hL3 hL4 hsdl hsdl64 (by omega) hgtsdl
  have hBody : ExS Gen.prog s1 NANO.C.Proofs.dhtSegBody
      (.ret (some (.int i32 25))) s4 := by
    simpa [NANO.C.Proofs.dhtSegBody, NANO.C.Proofs.dhtS1, NANO.C.Proofs.dhtS2,
      NANO.C.Proofs.dhtS3] using
      ExS.seq hz8 (ExS.seq hz11 (ExS.seq hz12 (ExS.seq_ret hGate)))
  have hOuter := dht_outer_true s1 sdl hl3 hl4 hsdl
  have hITE : ExS Gen.prog s1
      (.ite NANO.C.Proofs.dhtOuterCond NANO.C.Proofs.dhtSegBody .brk)
      (.ret (some (.int i32 25))) s4 :=
    ExS.ite hOuter (truthy_boolVal true) hBody
  have hLoop : ExS Gen.prog s1 NANO.C.Proofs.dhtSegLoop
      (.ret (some (.int i32 25))) s4 := by
    rw [NANO.C.Proofs.dhtSegLoop_eq]
    exact ExS.loop_ret hITE
  rw [NANO.C.Proofs.dhtSegLoop_eq] at hLoop
  have hbody : ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3] [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 25))) s4 := by
    simpa [Gen.ni_jpeg_header_dht] using ExS.seq hSet4 (ExS.seq_ret hLoop)
  exact ⟨s4, hbody, by rw [hm3, hm1], by rw [hro3, hro1]⟩

private theorem err_bin_shr_i32_u32 (x : Nat) (hx : x < 2147483648) :
    evalBin .shr (some dhtI32) (.int dhtI32 x) (.int dhtU32 4) =
      .ok (.int dhtI32 (x / 16)) := by
  have h := bin_shr_i32 (x := x) (k := 4) hx (by omega)
  simpa [evalBin, evalBinInt, binInt, isPtr, IntTy.toInt] using h

private theorem err_and15 (x : Nat) : x &&& 15 = x % 16 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 4
  simpa using this

private theorem err_u8_u32_cast (n : Nat) (h : n < 256) :
    evalCast dhtU32 (.int dhtU8 n) = .ok (.int dhtU32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

private theorem err_i32_u8_cast (k : Nat) (hk : k < 256) :
    evalCast dhtU8 (.int dhtI32 k) = .ok (.int dhtU8 k) := by
  simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt,
    show ¬ (2147483648 ≤ k) by omega, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ (k : Int))
      (by omega : (k : Int) < 256)]

private theorem err_u32_u8_cast (k : Nat) (hk : k < 256) :
    evalCast dhtU8 (.int dhtU32 k) = .ok (.int dhtU8 k) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hk]

/-- Error 26: bad table class or id in the first table-info byte.  Only local
    stores and one load happen before this gate, so memory is unchanged. -/
private theorem dht_callee26 (m : Mem) (bd ip off sdl : Nat) (d : List UInt8)
    (hm : m bd = some d) (hsdl : 0 < sdl) (hsdl64 : sdl < U64MAX)
    (hoff64 : off < U64MAX) (hinst : off + sdl ≤ d.length)
    (hnot25 : ¬ 17 > sdl) (info : Nat) (hinfo : byteAt d off = info)
    (hgate : info % 16 > 3 ∨ info / 16 > 1) :
    ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3] [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 26))) sF ∧
      sF.mem = m ∧ sF.ro = false := by
  obtain ⟨s1, hSet4, hl0, hl1, hl2, hl3, hl4, hm1, hro1⟩ := dht_entry m bd ip off sdl d hm hsdl
  obtain ⟨s2, s3, s4, hz8, hz11, hz12, hL0, hL1, hL2, hL3, hL4, hm4, hro4⟩ := dht_zero_locals s1
  have hmBD4 : s4.mem bd = some d := by rw [hm4, hm1]; exact hm
  have hskip25 : ExS Gen.prog s4 NANO.C.Proofs.dhtGate25 .normal s4 :=
    NANO.C.Proofs.dht_gate25_skip_exs s4 0 sdl (by rw [hL3]; exact hl3)
      (by rw [hL4]; exact hl4) (by omega) hnot25
  have hl4s4 : s4.locals 4 = some (.int u64 0) := by rw [hL4]; exact hl4
  have hl2s4 : s4.locals 2 = some (.int u64 off) := by rw [hL2]; exact hl2
  have hl0s4 : s4.locals 0 = some (.ptr bd 0) := by rw [hL0]; exact hl0
  have hAdd5 : EvE Gen.prog s4 (.bin .add (some u64) (.var 2) (.var 4))
      (.int u64 (off + 0)) :=
    EvE.bin (EvE.var hl2s4) (EvE.var hl4s4) (by rw [bin_u64_add]; omega)
  have hPtr5 : EvE Gen.prog s4 (.index (.var 0)
      (.bin .add (some u64) (.var 2) (.var 4)) 1) (.ptr bd off) := by
    refine EvE.index (EvE.var hl0s4) hAdd5 ?_
    simp [ptrAddN, hmBD4]
    omega
  have hLoad5 : EvE Gen.prog s4
      (.load (.int dhtU8) (.index (.var 0)
        (.bin .add (some u64) (.var 2) (.var 4)) 1)) (.int dhtU8 info) := by
    have h := EvE.load hPtr5 (load_u8_at s4.mem bd off d hmBD4 (by omega))
    simpa [hinfo] using h
  let s5 : State := { s4 with locals := s4.locals.upd 5 (.int dhtU8 info) }
  have hSet5 : ExS Gen.prog s4 NANO.C.Proofs.dhtSet5Load .normal s5 := by
    dsimp [NANO.C.Proofs.dhtSet5Load, s5]
    exact ExS.set hLoad5
  have hl4s5 : s5.locals 4 = some (.int u64 0) := by simpa [s5] using hl4s4
  have hl5s5 : s5.locals 5 = some (.int dhtU8 info) := by simp [s5]
  have hCast4 : EvE Gen.prog s5 (.cast dhtU64 (.var 4)) (.int dhtU64 0) :=
    EvE.cast (EvE.var hl4s5) (by simp [evalCast, IntTy.modulus, IntTy.toInt])
  have hAdd4 : EvE Gen.prog s5
      (.bin .add (some dhtU64) (.cast dhtU64 (.var 4)) (.const (.int dhtU64 1)))
      (.int dhtU64 1) :=
    EvE.bin hCast4 (EvE.const _) (by rw [bin_u64_add]; norm_num)
  have hCast4out : EvE Gen.prog s5
      (.cast dhtU64 (.bin .add (some dhtU64) (.cast dhtU64 (.var 4))
        (.const (.int dhtU64 1)))) (.int dhtU64 1) :=
    EvE.cast hAdd4 (by simp [evalCast, IntTy.modulus, IntTy.toInt])
  let s6 : State := { s5 with locals := s5.locals.upd 4 (.int dhtU64 1) }
  have hSet4Inc : ExS Gen.prog s5 NANO.C.Proofs.dhtSet4Inc1 .normal s6 := by
    dsimp [NANO.C.Proofs.dhtSet4Inc1, s6]
    exact ExS.set hCast4out
  have hl5s6 : s6.locals 5 = some (.int dhtU8 info) := by simpa [s6] using hl5s5
  have hinfo256 : info < 256 := by rw [← hinfo]; exact byteAt_lt d off
  have hCast5i32 : EvE Gen.prog s6 (.cast dhtI32 (.var 5)) (.int dhtI32 info) :=
    EvE.cast (EvE.var hl5s6) (u8_i32_cast (by omega : info < 4294967296))
  have hShr : EvE Gen.prog s6
      (.bin .shr (some dhtI32) (.cast dhtI32 (.var 5)) (.const (.int dhtU32 4)))
      (.int dhtI32 (info / 16)) :=
    EvE.bin hCast5i32 (EvE.const _) (err_bin_shr_i32_u32 info (by omega))
  have hCastCls : EvE Gen.prog s6
      (.cast dhtU8 (.bin .shr (some dhtI32) (.cast dhtI32 (.var 5))
        (.const (.int dhtU32 4)))) (.int dhtU8 (info / 16)) :=
    EvE.cast hShr (err_i32_u8_cast (info / 16)
      (lt_of_le_of_lt (Nat.div_le_self info 16) hinfo256))
  let s7 : State := { s6 with locals := s6.locals.upd 6 (.int dhtU8 (info / 16)) }
  have hSet6 : ExS Gen.prog s6 NANO.C.Proofs.dhtSet6Cls .normal s7 := by
    dsimp [NANO.C.Proofs.dhtSet6Cls, s7]
    exact ExS.set hCastCls
  have hl5s7 : s7.locals 5 = some (.int dhtU8 info) := by simpa [s7] using hl5s6
  have hl6s7 : s7.locals 6 = some (.int dhtU8 (info / 16)) := by simp [s7]
  have hCast5u32 : EvE Gen.prog s7 (.cast dhtU32 (.var 5)) (.int dhtU32 info) :=
    EvE.cast (EvE.var hl5s7) (err_u8_u32_cast info hinfo256)
  have hBand : EvE Gen.prog s7
      (.bin .band (some dhtU32) (.cast dhtU32 (.var 5)) (.const (.int dhtU32 15)))
      (.int dhtU32 (info &&& 15)) :=
    EvE.bin hCast5u32 (EvE.const _) (bin_u32_band info 15)
  have hBand' : EvE Gen.prog s7
      (.bin .band (some dhtU32) (.cast dhtU32 (.var 5)) (.const (.int dhtU32 15)))
      (.int dhtU32 (info % 16)) := by
    simpa [err_and15] using hBand
  have hCastId : EvE Gen.prog s7
      (.cast dhtU8 (.bin .band (some dhtU32) (.cast dhtU32 (.var 5))
        (.const (.int dhtU32 15)))) (.int dhtU8 (info % 16)) :=
    EvE.cast hBand' (err_u32_u8_cast (info % 16)
      (lt_of_lt_of_le (Nat.mod_lt info (by omega : 0 < 16)) (by norm_num : 16 ≤ 256)))
  let s8 : State := { s7 with locals := s7.locals.upd 7 (.int dhtU8 (info % 16)) }
  have hSet7 : ExS Gen.prog s7 NANO.C.Proofs.dhtSet7Id .normal s8 := by
    dsimp [NANO.C.Proofs.dhtSet7Id, s8]
    exact ExS.set hCastId
  have hl6s8 : s8.locals 6 = some (.int dhtU8 (info / 16)) := by simpa [s8] using hl6s7
  have hl7s8 : s8.locals 7 = some (.int dhtU8 (info % 16)) := by simp [s8]
  have hclsE : EvE Gen.prog s8 (.cast dhtU32 (.var 6)) (.int dhtU32 (info / 16)) :=
    EvE.cast (EvE.var hl6s8) (err_u8_u32_cast (info / 16)
      (lt_of_le_of_lt (Nat.div_le_self info 16) hinfo256))
  have hidE : EvE Gen.prog s8 (.cast dhtU32 (.var 7)) (.int dhtU32 (info % 16)) :=
    EvE.cast (EvE.var hl7s8) (err_u8_u32_cast (info % 16)
      (lt_of_lt_of_le (Nat.mod_lt info (by omega : 0 < 16)) (by norm_num : 16 ≤ 256)))
  have h1 : EvE Gen.prog s8
      (.bin .gt (some dhtU32) (.cast dhtU32 (.var 7)) (.const (.int dhtU32 3)))
      (boolVal (decide (info % 16 > 3))) :=
    EvE.bin hidE (EvE.const _) (by rw [bin_u32_gt])
  have h2 : EvE Gen.prog s8
      (.bin .gt (some dhtU32) (.cast dhtU32 (.var 6)) (.const (.int dhtU32 1)))
      (boolVal (decide (info / 16 > 1))) :=
    EvE.bin hclsE (EvE.const _) (by rw [bin_u32_gt])
  have hcond : EvE Gen.prog s8 NANO.C.Proofs.dhtCond26 (boolVal true) := by
    by_cases hidgt : info % 16 > 3
    · have h1t : EvE Gen.prog s8
          (.bin .gt (some dhtU32) (.cast dhtU32 (.var 7)) (.const (.int dhtU32 3)))
          (boolVal true) := by simpa [decide_eq_true hidgt] using h1
      exact EvE.lor_true h1t (truthy_boolVal true)
    · have h1f : EvE Gen.prog s8
          (.bin .gt (some dhtU32) (.cast dhtU32 (.var 7)) (.const (.int dhtU32 3)))
          (boolVal false) := by simpa [decide_eq_false hidgt] using h1
      have hclsgt : info / 16 > 1 := by
        rcases hgate with h | h
        · exact (hidgt h).elim
        · exact h
      have h2t : EvE Gen.prog s8
          (.bin .gt (some dhtU32) (.cast dhtU32 (.var 6)) (.const (.int dhtU32 1)))
          (boolVal true) := by simpa [decide_eq_true hclsgt] using h2
      exact EvE.lor_false h1f (truthy_boolVal false) h2t (truthy_boolVal true)
  have hGate26 : ExS Gen.prog s8 NANO.C.Proofs.dhtGate26
      (.ret (some (.int i32 26))) s8 := by
    dsimp [NANO.C.Proofs.dhtGate26]
    exact ExS.ite hcond (truthy_boolVal true) (ExS.ret (EvE.const _))
  have hBody : ExS Gen.prog s1 NANO.C.Proofs.dhtSegBody
      (.ret (some (.int i32 26))) s8 := by
    simpa [NANO.C.Proofs.dhtSegBody, NANO.C.Proofs.dhtS1, NANO.C.Proofs.dhtS2,
      NANO.C.Proofs.dhtS3, NANO.C.Proofs.dhtS4, NANO.C.Proofs.dhtS5,
      NANO.C.Proofs.dhtS6, NANO.C.Proofs.dhtS7] using
      ExS.seq hz8 (ExS.seq hz11 (ExS.seq hz12
        (ExS.seq hskip25 (ExS.seq hSet5 (ExS.seq hSet4Inc
          (ExS.seq hSet6 (ExS.seq hSet7 (ExS.seq_ret hGate26))))))))
  have hOuter := dht_outer_true s1 sdl hl3 hl4 hsdl
  have hITE : ExS Gen.prog s1
      (.ite NANO.C.Proofs.dhtOuterCond NANO.C.Proofs.dhtSegBody .brk)
      (.ret (some (.int i32 26))) s8 :=
    ExS.ite hOuter (truthy_boolVal true) hBody
  have hLoop : ExS Gen.prog s1 NANO.C.Proofs.dhtSegLoop
      (.ret (some (.int i32 26))) s8 := by
    rw [NANO.C.Proofs.dhtSegLoop_eq]
    exact ExS.loop_ret hITE
  rw [NANO.C.Proofs.dhtSegLoop_eq] at hLoop
  have hbody : ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3] [.ptr bd 0, .ptr ip 0, .int u64 off, .int u64 sdl], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 26))) s8 := by
    simpa [Gen.ni_jpeg_header_dht] using ExS.seq hSet4 (ExS.seq_ret hLoop)
  refine ⟨s8, hbody, ?_, ?_⟩
  · rw [hm4, hm1]
  · rw [hro4, hro1]

theorem ni_jpeg_header_exs_dht25 (m : Mem) (bd ip size mk segLen : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hsize : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (hlt : 2 + 1 < size) (hmark : byteAt d 2 = mk)
    (hmk255 : mk ≠ 255) (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218)
    (hnotTrunc : ¬ 2 + 3 > size) (hSegLen : rd16be d 3 = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ 2 + 3 + segLen - 2 > size))
    (hmkval : mk = 196) (hsdlpos : 0 < segLen - 2) (hgtsdl : 17 > segLen - 2)
    (hspecSeg : jpegSeg d size mk 3 ({} : JpegSt) = .error 25)
    (hspecLoop : jpegHeaderLoop (size + 1) d size 2 {} = .error 25)
    (hspec : jpegHeader size d = .error 25) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 25))) s' ∧
      s'.mem = m ∧ jpegHeader size d = .error 25 := by
  have hs16 := (err_sof_seg_bounds d segLen hSegLen).1
  have hoff4 : 2 + 4 < U64MAX := by norm_num [U64MAX]
  have hoffseg : 2 + 3 + segLen < U64MAX :=
    err_offseg_bound segLen (err_sof_seg_bounds d segLen hSegLen).1
  have hsdl64 : segLen - 2 < U64MAX := by
    change segLen - 2 < 18446744073709551616
    omega
  have hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 (2 + 3), .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 25))) sF ∧
      sF.mem = m ∧ sF.ro = false :=
    dht_callee25 m bd ip (2 + 3) (segLen - 2) d hm hsdlpos hsdl64 hgtsdl
  have H : WalkTrace bd ip size d ro m (size + 1) 2 ({} : JpegSt) 25 :=
    walkTrace_dht m bd ip size 2 mk segLen 25 d ro hro hm hsl hlen (by norm_num [U64MAX])
      hoff4 hoffseg (size + 1) (by omega) ({} : JpegSt) hlt hmark
      (by simpa [Nat.add_assoc] using hnotTrunc) hSegLen
      (by simpa [Nat.add_assoc] using hnotBad) hmkval (by omega)
      (by norm_num) (by intro h; norm_num at h) hcallee hspecSeg
  exact ni_jpeg_header_exs_of_trace m bd ip size d ro hro hm hsl hlen 25 H hspecLoop hspec hsize hd0 hd1

theorem ni_jpeg_header_exs_dht26 (m : Mem) (bd ip size mk segLen info : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hsize : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (hlt : 2 + 1 < size) (hmark : byteAt d 2 = mk)
    (hmk255 : mk ≠ 255) (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218)
    (hnotTrunc : ¬ 2 + 3 > size) (hSegLen : rd16be d 3 = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ 2 + 3 + segLen - 2 > size))
    (hmkval : mk = 196) (hsdlpos : 0 < segLen - 2) (hnot25 : ¬ 17 > segLen - 2)
    (hinst : 2 + 3 + (segLen - 2) ≤ d.length)
    (hinfo : byteAt d (2 + 3) = info) (hgate : info % 16 > 3 ∨ info / 16 > 1)
    (hspecSeg : jpegSeg d size mk 3 ({} : JpegSt) = .error 26)
    (hspecLoop : jpegHeaderLoop (size + 1) d size 2 {} = .error 26)
    (hspec : jpegHeader size d = .error 26) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 26))) s' ∧
      s'.mem = m ∧ jpegHeader size d = .error 26 := by
  have hs16 := (err_sof_seg_bounds d segLen hSegLen).1
  have hoff4 : 2 + 4 < U64MAX := by norm_num [U64MAX]
  have hoffseg : 2 + 3 + segLen < U64MAX :=
    err_offseg_bound segLen (err_sof_seg_bounds d segLen hSegLen).1
  have hsdl64 : segLen - 2 < U64MAX := by
    change segLen - 2 < 18446744073709551616
    omega
  have hcallee : ∃ sF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int u64 (2 + 3), .int u64 (segLen - 2)], m, false⟩
      Gen.ni_jpeg_header_dht.body (.ret (some (.int i32 26))) sF ∧
      sF.mem = m ∧ sF.ro = false :=
    dht_callee26 m bd ip (2 + 3) (segLen - 2) d hm hsdlpos hsdl64
      (by norm_num [U64MAX]) hinst hnot25 info hinfo hgate
  have H : WalkTrace bd ip size d ro m (size + 1) 2 ({} : JpegSt) 26 :=
    walkTrace_dht m bd ip size 2 mk segLen 26 d ro hro hm hsl hlen (by norm_num [U64MAX])
      hoff4 hoffseg (size + 1) (by omega) ({} : JpegSt) hlt hmark
      (by simpa [Nat.add_assoc] using hnotTrunc) hSegLen
      (by simpa [Nat.add_assoc] using hnotBad) hmkval (by omega)
      (by norm_num) (by intro h; norm_num at h) hcallee hspecSeg
  exact ni_jpeg_header_exs_of_trace m bd ip size d ro hro hm hsl hlen 26 H hspecLoop hspec hsize hd0 hd1

end NANO.C.Proofs.Full
