/-
  Split out of `NiPngHeaderStep.lean` to keep per-module elaboration memory
  within budget.  Do not change proof content here without re-checking the split.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiPngHeaderInv
import NANO.C.Proofs.NiPngHeaderChunk
import NANO.C.Proofs.NiPngHeaderGates
import NANO.C.Proofs.NiPngCrc
import NANO.C.Proofs.NiPngHeaderStep

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- IHDR gate 4 taken: returns ret 4. -/
theorem png_ihdr_gate4_ret {s : State} {clen saw : Nat}
    (hsaw : saw = 0 ∨ saw = 1)
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ saw))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hclen : clen < 4294967296)
    (hbad : saw ≠ 0 ∨ clen ≠ 13) :
    ExS Gen.prog s
      (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 4))) s := by
  have hgate : EvE Gen.prog s
      (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13))))
      (boolVal true) := by
    have h := png_ihdr_clen_gate hsaw l4 l28 hclen
    have hbf : ((saw ≠ 0) || (clen ≠ 13)) = true := by
      rcases hbad with h | h <;> simp [h]
    rw [hbf] at h
    exact h
  exact ExS.ite hgate (truthy_boolVal true) (ExS.ret (EvE.const _))

/-- IHDR arm returns 5 when dimensions are invalid. -/
theorem png_ihdr_arm_ret5 {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (ho : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hbad : rd32be d (off + 8) = 0 ∨ rd32be d (off + 12) = 0) :
    ∃ s', ExS Gen.prog s pngIhdrArm (.ret (some (.int ⟨32, true⟩ 5))) s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  unfold pngIhdrArm
  have hw := png_load_u32be_set (dst := 10) (k := 8) hm (by omega) hlen l0 l3 (by omega)
  let t1 : State := { s with locals := s.locals.upd 10 (.int ⟨32, false⟩ (rd32be d (off + 8))) }
  have hm1 : t1.mem bd = some d := by simpa [t1] using hm
  have l0_1 : t1.locals 0 = some (.ptr bd 0) := by simpa [t1, Locals.upd_ne] using l0
  have l3_1 : t1.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t1, Locals.upd_ne] using l3
  have hh := png_load_u32be_set (dst := 11) (k := 12) hm1 (by omega) hlen l0_1 l3_1 (by omega)
  let t2 : State := { t1 with locals := t1.locals.upd 11 (.int ⟨32, false⟩ (rd32be d (off + 12))) }
  have hm2 : t2.mem bd = some d := by simpa [t2] using hm1
  have l0_2 : t2.locals 0 = some (.ptr bd 0) := by simpa [t2, Locals.upd_ne] using l0_1
  have l3_2 : t2.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t2, Locals.upd_ne] using l3_1
  have h12 := png_load_byte_set (dst := 12) (k := 16) hm2 (by omega) hlen l0_2 l3_2 (by omega)
  let t3 : State := { t2 with locals := t2.locals.upd 12 (.int ⟨32, false⟩ (byteAt d (off + 16))) }
  have hm3 : t3.mem bd = some d := by simpa [t3] using hm2
  have l0_3 : t3.locals 0 = some (.ptr bd 0) := by simpa [t3, Locals.upd_ne] using l0_2
  have l3_3 : t3.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t3, Locals.upd_ne] using l3_2
  have h13 := png_load_byte_set (dst := 13) (k := 17) hm3 (by omega) hlen l0_3 l3_3 (by omega)
  let t4 : State := { t3 with locals := t3.locals.upd 13 (.int ⟨32, false⟩ (byteAt d (off + 17))) }
  have hw10 : t4.locals 10 = some (.int ⟨32, false⟩ (rd32be d (off + 8))) := by simp [t4, t3, t2, t1]
  have hw11 : t4.locals 11 = some (.int ⟨32, false⟩ (rd32be d (off + 12))) := by simp [t4, t3, t2, t1]
  have h10lt : rd32be d (off + 8) < 4294967296 := by have := rd32be_lt d (off + 8); omega
  have h11lt : rd32be d (off + 12) < 4294967296 := by have := rd32be_lt d (off + 12); omega
  have hgate : EvE Gen.prog t4
      (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0)))) (boolVal true) := by
    have h := png_ihdr_dims_gate hw10 hw11 h10lt h11lt
    rcases hbad with hb | hb
    · have hb' : (rd32be d (off + 8) = 0 || rd32be d (off + 12) = 0) = true := by simp [hb]
      rw [hb'] at h; exact h
    · have hb' : (rd32be d (off + 8) = 0 || rd32be d (off + 12) = 0) = true := by simp [hb]
      rw [hb'] at h; exact h
  have hret : ExS Gen.prog t4
      (.ite (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 5))) t4 :=
    ExS.ite hgate (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine ⟨t4, ?_, ?_, ?_⟩
  · exact ExS.seq hw (ExS.seq hh (ExS.seq h12 (ExS.seq h13 (ExS.seq_ret hret))))
  · rfl
  · rfl

/-- IHDR arm returns 6 when compression/filter method is invalid. -/
theorem png_ihdr_arm_ret6 {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (ho : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hdimW : rd32be d (off + 8) ≠ 0) (hdimH : rd32be d (off + 12) ≠ 0)
    (hbad : byteAt d (off + 18) ≠ 0 ∨ byteAt d (off + 19) ≠ 0) :
    ∃ s', ExS Gen.prog s pngIhdrArm (.ret (some (.int ⟨32, true⟩ 6))) s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  unfold pngIhdrArm
  have hw := png_load_u32be_set (dst := 10) (k := 8) hm (by omega) hlen l0 l3 (by omega)
  let t1 : State := { s with locals := s.locals.upd 10 (.int ⟨32, false⟩ (rd32be d (off + 8))) }
  have hm1 : t1.mem bd = some d := by simpa [t1] using hm
  have l0_1 : t1.locals 0 = some (.ptr bd 0) := by simpa [t1, Locals.upd_ne] using l0
  have l3_1 : t1.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t1, Locals.upd_ne] using l3
  have hh := png_load_u32be_set (dst := 11) (k := 12) hm1 (by omega) hlen l0_1 l3_1 (by omega)
  let t2 : State := { t1 with locals := t1.locals.upd 11 (.int ⟨32, false⟩ (rd32be d (off + 12))) }
  have hm2 : t2.mem bd = some d := by simpa [t2] using hm1
  have l0_2 : t2.locals 0 = some (.ptr bd 0) := by simpa [t2, Locals.upd_ne] using l0_1
  have l3_2 : t2.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t2, Locals.upd_ne] using l3_1
  have h12 := png_load_byte_set (dst := 12) (k := 16) hm2 (by omega) hlen l0_2 l3_2 (by omega)
  let t3 : State := { t2 with locals := t2.locals.upd 12 (.int ⟨32, false⟩ (byteAt d (off + 16))) }
  have hm3 : t3.mem bd = some d := by simpa [t3] using hm2
  have l0_3 : t3.locals 0 = some (.ptr bd 0) := by simpa [t3, Locals.upd_ne] using l0_2
  have l3_3 : t3.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t3, Locals.upd_ne] using l3_2
  have h13 := png_load_byte_set (dst := 13) (k := 17) hm3 (by omega) hlen l0_3 l3_3 (by omega)
  let t4 : State := { t3 with locals := t3.locals.upd 13 (.int ⟨32, false⟩ (byteAt d (off + 17))) }
  have hw10 : t4.locals 10 = some (.int ⟨32, false⟩ (rd32be d (off + 8))) := by simp [t4, t3, t2, t1]
  have hw11 : t4.locals 11 = some (.int ⟨32, false⟩ (rd32be d (off + 12))) := by simp [t4, t3, t2, t1]
  have h10lt : rd32be d (off + 8) < 4294967296 := by have := rd32be_lt d (off + 8); omega
  have h11lt : rd32be d (off + 12) < 4294967296 := by have := rd32be_lt d (off + 12); omega
  have hdims : EvE Gen.prog t4
      (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0)))) (boolVal false) := by
    have h := png_ihdr_dims_gate hw10 hw11 h10lt h11lt
    have hbf : (rd32be d (off + 8) = 0 || rd32be d (off + 12) = 0) = false := by simp [hdimW, hdimH]
    rw [hbf] at h; exact h
  have hg5 : ExS Gen.prog t4 (.ite (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip) .normal t4 :=
    ExS.ite hdims (truthy_boolVal false) ExS.skip
  -- gate 6
  have hm4 : t4.mem bd = some d := by simpa [t4, t3, t2, t1] using hm
  have l0_4 : t4.locals 0 = some (.ptr bd 0) := by simpa [t4, t3, t2, t1] using l0
  have l3_4 : t4.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t4, t3, t2, t1] using l3
  have hgate6 : EvE Gen.prog t4
      (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 18)))) 1)))
          (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 19)))) 1)))
          (.const (.int ⟨32, false⟩ 0))))
      (boolVal true) := by
    have h := png_ihdr_method_gate hm4 (by omega) hlen l0_4 l3_4
    rcases hbad with hb | hb
    · have hb' : (byteAt d (off + 18) ≠ 0 || byteAt d (off + 19) ≠ 0) = true := by simp [hb]
      rw [hb'] at h; exact h
    · have hb' : (byteAt d (off + 18) ≠ 0 || byteAt d (off + 19) ≠ 0) = true := by simp [hb]
      rw [hb'] at h; exact h
  have hret6 : ExS Gen.prog t4
      (.ite (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 18)))) 1)))
          (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 19)))) 1)))
          (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 6)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 6))) t4 :=
    ExS.ite hgate6 (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine ⟨t4, ?_, ?_, ?_⟩
  · exact ExS.seq hw (ExS.seq hh (ExS.seq h12 (ExS.seq h13 (ExS.seq hg5 (ExS.seq_ret hret6)))))
  · rfl
  · rfl

/-- IHDR arm returns 7 when interlace is invalid. -/
theorem png_ihdr_arm_ret7 {s : State} {bd off : Nat} {d : List UInt8}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (ho : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (hdimW : rd32be d (off + 8) ≠ 0) (hdimH : rd32be d (off + 12) ≠ 0)
    (hmeth : byteAt d (off + 18) = 0 ∧ byteAt d (off + 19) = 0)
    (hbad : byteAt d (off + 20) ≠ 0 ∧ byteAt d (off + 20) ≠ 1) :
    ∃ s', ExS Gen.prog s pngIhdrArm (.ret (some (.int ⟨32, true⟩ 7))) s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  unfold pngIhdrArm
  have hw := png_load_u32be_set (dst := 10) (k := 8) hm (by omega) hlen l0 l3 (by omega)
  let t1 : State := { s with locals := s.locals.upd 10 (.int ⟨32, false⟩ (rd32be d (off + 8))) }
  have hm1 : t1.mem bd = some d := by simpa [t1] using hm
  have l0_1 : t1.locals 0 = some (.ptr bd 0) := by simpa [t1, Locals.upd_ne] using l0
  have l3_1 : t1.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t1, Locals.upd_ne] using l3
  have hh := png_load_u32be_set (dst := 11) (k := 12) hm1 (by omega) hlen l0_1 l3_1 (by omega)
  let t2 : State := { t1 with locals := t1.locals.upd 11 (.int ⟨32, false⟩ (rd32be d (off + 12))) }
  have hm2 : t2.mem bd = some d := by simpa [t2] using hm1
  have l0_2 : t2.locals 0 = some (.ptr bd 0) := by simpa [t2, Locals.upd_ne] using l0_1
  have l3_2 : t2.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t2, Locals.upd_ne] using l3_1
  have h12 := png_load_byte_set (dst := 12) (k := 16) hm2 (by omega) hlen l0_2 l3_2 (by omega)
  let t3 : State := { t2 with locals := t2.locals.upd 12 (.int ⟨32, false⟩ (byteAt d (off + 16))) }
  have hm3 : t3.mem bd = some d := by simpa [t3] using hm2
  have l0_3 : t3.locals 0 = some (.ptr bd 0) := by simpa [t3, Locals.upd_ne] using l0_2
  have l3_3 : t3.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t3, Locals.upd_ne] using l3_2
  have h13 := png_load_byte_set (dst := 13) (k := 17) hm3 (by omega) hlen l0_3 l3_3 (by omega)
  let t4 : State := { t3 with locals := t3.locals.upd 13 (.int ⟨32, false⟩ (byteAt d (off + 17))) }
  have hw10 : t4.locals 10 = some (.int ⟨32, false⟩ (rd32be d (off + 8))) := by simp [t4, t3, t2, t1]
  have hw11 : t4.locals 11 = some (.int ⟨32, false⟩ (rd32be d (off + 12))) := by simp [t4, t3, t2, t1]
  have h10lt : rd32be d (off + 8) < 4294967296 := by have := rd32be_lt d (off + 8); omega
  have h11lt : rd32be d (off + 12) < 4294967296 := by have := rd32be_lt d (off + 12); omega
  have hdims : EvE Gen.prog t4
      (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0)))) (boolVal false) := by
    have h := png_ihdr_dims_gate hw10 hw11 h10lt h11lt
    have hbf : (rd32be d (off + 8) = 0 || rd32be d (off + 12) = 0) = false := by simp [hdimW, hdimH]
    rw [hbf] at h; exact h
  have hg5 : ExS Gen.prog t4 (.ite (.lor (.bin .eq (some ⟨32, false⟩) (.var 10) (.const (.int ⟨32, false⟩ 0)))
        (.bin .eq (some ⟨32, false⟩) (.var 11) (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 5)))) .skip) .normal t4 :=
    ExS.ite hdims (truthy_boolVal false) ExS.skip
  have hm4 : t4.mem bd = some d := by simpa [t4, t3, t2, t1] using hm
  have l0_4 : t4.locals 0 = some (.ptr bd 0) := by simpa [t4, t3, t2, t1] using l0
  have l3_4 : t4.locals 3 = some (.int ⟨64, false⟩ off) := by simpa [t4, t3, t2, t1] using l3
  have hgate6 : EvE Gen.prog t4
      (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 18)))) 1)))
          (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 19)))) 1)))
          (.const (.int ⟨32, false⟩ 0))))
      (boolVal false) := by
    have h := png_ihdr_method_gate hm4 (by omega) hlen l0_4 l3_4
    have hbf : (byteAt d (off + 18) ≠ 0 || byteAt d (off + 19) ≠ 0) = false := by simp [hmeth.1, hmeth.2]
    rw [hbf] at h; exact h
  have hg6 : ExS Gen.prog t4 (.ite (.lor
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 18)))) 1)))
          (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 19)))) 1)))
          (.const (.int ⟨32, false⟩ 0))))
        (.ret (some (.const (.int ⟨32, true⟩ 6)))) .skip) .normal t4 :=
    ExS.ite hgate6 (truthy_boolVal false) ExS.skip
  -- gate 7
  have hgate7 : EvE Gen.prog t4
      (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1)))
        (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1)))
          (.const (.int ⟨32, false⟩ 1))))
      (boolVal true) := by
    have h := png_ihdr_interlace_gate hm4 (by omega) hlen l0_4 l3_4
    have hbf : (byteAt d (off + 20) ≠ 0 && byteAt d (off + 20) ≠ 1) = true := by
      simp [hbad.1, hbad.2]
    rw [hbf] at h; exact h
  have hret7 : ExS Gen.prog t4
      (.ite (.land (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1)))
        (.const (.int ⟨32, false⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
          (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 20)))) 1)))
          (.const (.int ⟨32, false⟩ 1))))
        (.ret (some (.const (.int ⟨32, true⟩ 7)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 7))) t4 :=
    ExS.ite hgate7 (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine ⟨t4, ?_, ?_, ?_⟩
  · exact ExS.seq hw (ExS.seq hh (ExS.seq h12 (ExS.seq h13 (ExS.seq hg5 (ExS.seq hg6 (ExS.seq_ret hret7))))))
  · rfl
  · rfl

/-- Body error: IHDR gate 4 (saw_ihdr or bad clen) returns 4. -/
theorem pngBody_ihdr_ret4 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIHDR)
    (hbad : (if st.sawIhdr then 1 else 0) ≠ 0 ∨ rd32be d off ≠ 13)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hdlen : off + 8 + rd32be d off + 4 ≤ d.length) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 4))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ (if st.sawIhdr then 1 else 0)) := by
    rw [hfr2 4 (by omega) (by omega)]; exact match_.sawIhdr
  have hsaw : (if st.sawIhdr then 1 else 0) = 0 ∨ (if st.sawIhdr then 1 else 0) = 1 := by
    by_cases h : st.sawIhdr <;> simp [h]
  have hg4 : ExS Gen.prog s2
      (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 4))) s2 :=
    png_ihdr_gate4_ret hsaw l4_2 l28_2 (by have := rd32be_lt d off; omega) hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 4))) s2 := by
    rw [pngBDispatch_eq]
    have hkI : EvE Gen.prog s2 (pngKindTest 73 72 68 82) (boolVal true) :=
      kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
        (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
        (by rw [hk]; unfold cIHDR; rfl)
    exact ExS.ite hkI (truthy_boolVal true) (ExS.seq_ret hg4)
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        (.ret (some (.int ⟨32, true⟩ 4))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']




theorem png_plte_arm_ret8 {s : State} {off clen ct sihdr splte sidat : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l5 : s.locals 5 = some (.int ⟨32, true⟩ splte))
    (l7 : s.locals 7 = some (.int ⟨32, true⟩ sidat))
    (hclen : clen < 4294967296)
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hsplte : splte = 0 ∨ splte = 1) (hsidat : sidat = 0 ∨ sidat = 1)
    (hbad : sihdr = 0 ∨ splte ≠ 0 ∨ sidat ≠ 0 ∨ clen = 0 ∨ clen % 3 ≠ 0) :
    ExS Gen.prog s pngPlteArm (.ret (some (.int ⟨32, true⟩ 8))) s := by
  unfold pngPlteArm
  have h := png_plte_order_gate hsihdr hsplte hsidat l4 l5 l7 l28 hclen
  have hbf : (sihdr = 0 || splte ≠ 0 || sidat ≠ 0 || clen = 0 || clen % 3 ≠ 0) = true := by
    rcases hbad with h | h | h | h | h <;> simp [h]
  rw [hbf] at h
  exact ExS.seq_ret (ExS.ite h (truthy_boolVal true) (ExS.ret (EvE.const _)))

theorem png_plte_arm_ret9 {s : State} {off clen ct sihdr splte sidat : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l5 : s.locals 5 = some (.int ⟨32, true⟩ splte))
    (l7 : s.locals 7 = some (.int ⟨32, true⟩ sidat))
    (l13 : s.locals 13 = some (.int ⟨32, false⟩ ct))
    (hclen : clen < 4294967296) (hct : ct < 4294967296)
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hsplte : splte = 0 ∨ splte = 1) (hsidat : sidat = 0 ∨ sidat = 1)
    (hg1ok : ¬ (sihdr = 0 ∨ splte ≠ 0 ∨ sidat ≠ 0 ∨ clen = 0 ∨ clen % 3 ≠ 0))
    (hbad : ct ≠ 2 ∧ ct ≠ 3 ∧ ct ≠ 6) :
    ExS Gen.prog s pngPlteArm (.ret (some (.int ⟨32, true⟩ 9))) s := by
  unfold pngPlteArm
  have h1 := png_plte_order_gate hsihdr hsplte hsidat l4 l5 l7 l28 hclen
  have hbf1 : (sihdr = 0 || splte ≠ 0 || sidat ≠ 0 || clen = 0 || clen % 3 ≠ 0) = false := by
    revert hg1ok; cases sihdr <;> cases splte <;> cases sidat <;> simp <;> omega
  rw [hbf1] at h1
  have h2 := png_plte_type_gate l13 hct
  have hbf2 : (ct ≠ 2 && ct ≠ 3 && ct ≠ 6) = true := by simp [hbad.1, hbad.2.1, hbad.2.2]
  rw [hbf2] at h2
  exact ExS.seq (ExS.ite h1 (truthy_boolVal false) ExS.skip)
    (ExS.seq_ret (ExS.ite h2 (truthy_boolVal true) (ExS.ret (EvE.const _))))

theorem png_plte_arm_ret10 {s : State} {off clen ct sihdr splte sidat : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l5 : s.locals 5 = some (.int ⟨32, true⟩ splte))
    (l7 : s.locals 7 = some (.int ⟨32, true⟩ sidat))
    (l13 : s.locals 13 = some (.int ⟨32, false⟩ ct))
    (hclen : clen < 4294967296) (hct : ct < 4294967296)
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hsplte : splte = 0 ∨ splte = 1) (hsidat : sidat = 0 ∨ sidat = 1)
    (hg1ok : ¬ (sihdr = 0 ∨ splte ≠ 0 ∨ sidat ≠ 0 ∨ clen = 0 ∨ clen % 3 ≠ 0))
    (hg2ok : ¬ (ct ≠ 2 ∧ ct ≠ 3 ∧ ct ≠ 6))
    (hbad : 256 < clen / 3) :
    ExS Gen.prog s pngPlteArm (.ret (some (.int ⟨32, true⟩ 10))) s := by
  unfold pngPlteArm
  have h1 := png_plte_order_gate hsihdr hsplte hsidat l4 l5 l7 l28 hclen
  have hbf1 : (sihdr = 0 || splte ≠ 0 || sidat ≠ 0 || clen = 0 || clen % 3 ≠ 0) = false := by
    revert hg1ok; cases sihdr <;> cases splte <;> cases sidat <;> simp <;> omega
  rw [hbf1] at h1
  have h2 := png_plte_type_gate l13 hct
  have hbf2 : (ct ≠ 2 && ct ≠ 3 && ct ≠ 6) = false := by
    revert hg2ok; simp only [Bool.and_eq_false_iff, bne_iff_ne, ne_eq, decide_eq_false_iff_not, not_and, not_not]; intro h; tauto
  rw [hbf2] at h2
  have h3 := png_plte_size_gate l28 hclen
  have hbf3 : (256 < clen / 3) = true := by simp [hbad]
  simp only [hbf3] at h3
  exact ExS.seq (ExS.ite h1 (truthy_boolVal false) ExS.skip)
    (ExS.seq (ExS.ite h2 (truthy_boolVal false) ExS.skip)
      (ExS.seq_ret (ExS.ite h3 (truthy_boolVal true) (ExS.ret (EvE.const _)))))

theorem png_cgbi_arm_ret11 {s : State} {sihdr scgbi : Nat}
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l9 : s.locals 9 = some (.int ⟨32, true⟩ scgbi))
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hscgbi : scgbi = 0 ∨ scgbi = 1)
    (hbad : sihdr ≠ 0 ∨ scgbi ≠ 0) :
    ExS Gen.prog s pngCgbiArm (.ret (some (.int ⟨32, true⟩ 11))) s := by
  unfold pngCgbiArm
  have h := png_cgbi_gate hsihdr hscgbi l4 l9
  have hbf : (sihdr ≠ 0 || scgbi ≠ 0) = true := by
    rcases hbad with h | h <;> simp [h]
  rw [hbf] at h
  exact ExS.seq_ret (ExS.ite h (truthy_boolVal true) (ExS.ret (EvE.const _)))

/-- tRNS arm returns 12 when order gate fails. -/
theorem png_trns_arm_ret12 {s : State} {off clen ct pe sihdr strns sidat : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l6 : s.locals 6 = some (.int ⟨32, true⟩ strns))
    (l7 : s.locals 7 = some (.int ⟨32, true⟩ sidat))
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hstrns : strns = 0 ∨ strns = 1) (hsidat : sidat = 0 ∨ sidat = 1)
    (hbad : sihdr = 0 ∨ strns ≠ 0 ∨ sidat ≠ 0) :
    ExS Gen.prog s pngTrnsArm (.ret (some (.int ⟨32, true⟩ 12))) s := by
  unfold pngTrnsArm
  have h := png_trns_order_gate hsihdr hstrns hsidat l4 l6 l7
  have hbf : (sihdr = 0 || strns ≠ 0 || sidat ≠ 0) = true := by
    rcases hbad with h | h | h <;> simp [h]
  rw [hbf] at h
  exact ExS.seq_ret (ExS.ite h (truthy_boolVal true) (ExS.ret (EvE.const _)))

/-- tRNS arm returns 13 when palette gate fails. -/
theorem png_trns_arm_ret13 {s : State} {off clen ct pe sihdr strns sidat : Nat}
    (l3 : s.locals 3 = some (.int ⟨64, false⟩ off))
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (l6 : s.locals 6 = some (.int ⟨32, true⟩ strns))
    (l7 : s.locals 7 = some (.int ⟨32, true⟩ sidat))
    (l13 : s.locals 13 = some (.int ⟨32, false⟩ ct))
    (l16 : s.locals 16 = some (.int ⟨32, false⟩ pe))
    (hclen : clen < 4294967296) (hct : ct < 4294967296) (hpe : pe < 4294967296)
    (hsihdr : sihdr = 0 ∨ sihdr = 1) (hstrns : strns = 0 ∨ strns = 1) (hsidat : sidat = 0 ∨ sidat = 1)
    (hg1ok : ¬ (sihdr = 0 ∨ strns ≠ 0 ∨ sidat ≠ 0))
    (hbad : ct = 3 ∧ (pe = 0 ∨ pe < clen)) :
    ExS Gen.prog s pngTrnsArm (.ret (some (.int ⟨32, true⟩ 13))) s := by
  unfold pngTrnsArm
  have h1 := png_trns_order_gate hsihdr hstrns hsidat l4 l6 l7
  have hbf1 : (sihdr = 0 || strns ≠ 0 || sidat ≠ 0) = false := by
    revert hg1ok; cases sihdr <;> cases strns <;> cases sidat <;> simp <;> omega
  rw [hbf1] at h1
  have h2 := png_trns_size_gate l13 l16 l28 hct hpe hclen
  have hbf2 : (ct = 3 && (pe = 0 || clen > pe)) = true := by
    rcases hbad.2 with h | h <;> simp [hbad.1, h]
  rw [hbf2] at h2
  exact ExS.seq (ExS.ite h1 (truthy_boolVal false) ExS.skip)
    (ExS.seq_ret (ExS.ite h2 (truthy_boolVal true) (ExS.ret (EvE.const _))))

/-- IDAT arm returns 14 when sawIhdr is false. -/
theorem png_idat_arm_ret14 {s : State} {clen isz sihdr : Nat}
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (l19 : s.locals 19 = some (.int ⟨64, false⟩ isz))
    (l4 : s.locals 4 = some (.int ⟨32, true⟩ sihdr))
    (hsihdr : sihdr = 0 ∨ sihdr = 1)
    (hbad : sihdr = 0) :
    ExS Gen.prog s pngIdatArm (.ret (some (.int ⟨32, true⟩ 14))) s := by
  unfold pngIdatArm
  have h := png_idat_order_gate hsihdr l4
  have hbf : (sihdr = 0) = true := by simp [hbad]
  simp only [hbf] at h
  exact ExS.seq_ret (ExS.ite h (truthy_boolVal true) (ExS.ret (EvE.const _)))

/-- IEND arm returns 16 when clen != 0. -/
theorem png_iend_arm_ret16 {s : State} {clen : Nat}
    (l28 : s.locals 28 = some (.int ⟨32, false⟩ clen))
    (hclen : clen < 4294967296)
    (hbad : clen ≠ 0) :
    ExS Gen.prog s pngIendArm (.ret (some (.int ⟨32, true⟩ 16))) s := by
  unfold pngIendArm
  have h := png_iend_gate l28 hclen
  have hbf : (clen ≠ 0) = true := by simp [hbad]
  simp only [hbf] at h
  exact ExS.seq_ret (ExS.ite h (truthy_boolVal true) (ExS.ret (EvE.const _)))


/-- Body ret 8: PLTE order/length gate. -/
theorem pngBody_plte_ret8 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cPLTE)
    (hsihdr : st.sawIhdr = true) (hsplte : st.sawPlte = false) (hsidat : st.sawIdat = false)
    (hbad : (1:Nat) = 0 ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ rd32be d off = 0 ∨ rd32be d off % 3 ≠ 0)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 8))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 1) := by rw [hfr2 4 (by omega) (by omega)]; rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 1 from by simp [hsihdr]]
  have l5_2 : s2.locals 5 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 5 (by omega) (by omega)]; rw [match_.sawPlte, show (if st.sawPlte then 1 else 0) = 0 from by simp [hsplte]]
  have l7_2 : s2.locals 7 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 7 (by omega) (by omega)]; rw [match_.sawIdat, show (if st.sawIdat then 1 else 0) = 0 from by simp [hsidat]]
  have hsihdr' : (1:Nat) = 0 ∨ (1:Nat) = 1 := Or.inr rfl
  have hsplte' : (0:Nat) = 0 ∨ (0:Nat) = 1 := Or.inl rfl
  have hsidat' : (0:Nat) = 0 ∨ (0:Nat) = 1 := Or.inl rfl
  have harm := png_plte_arm_ret8 (off:=off) (ct:=st.colorType) (sihdr:=1) (splte:=0) (sidat:=0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) l28_2 l4_2 l5_2 l7_2
      (by have := rd32be_lt d off; omega) hsihdr' hsplte' hsidat' (by
        rcases hbad with h | h | h | h | h
        · exact Or.inl h
        · simp [hsplte] at h
        · simp [hsidat] at h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 8))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
      (by rw [hk]; decide)
    have hkP := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide)
      (by rw [hk]; unfold cPLTE; rfl)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    exact ExS.ite hkP (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        (.ret (some (.int ⟨32, true⟩ 8))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body ret 9: PLTE color type gate. -/
theorem pngBody_plte_ret9 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cPLTE)
    (hsihdr : st.sawIhdr = true) (hsplte : st.sawPlte = false) (hsidat : st.sawIdat = false)
    (hg1ok : ¬ ((1:Nat) = 0 ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ rd32be d off = 0 ∨ rd32be d off % 3 ≠ 0))
    (hbad : st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hranges : PngRanges st) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 9))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 1) := by rw [hfr2 4 (by omega) (by omega)]; rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 1 from by simp [hsihdr]]
  have l5_2 : s2.locals 5 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 5 (by omega) (by omega)]; rw [match_.sawPlte, show (if st.sawPlte then 1 else 0) = 0 from by simp [hsplte]]
  have l7_2 : s2.locals 7 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 7 (by omega) (by omega)]; rw [match_.sawIdat, show (if st.sawIdat then 1 else 0) = 0 from by simp [hsidat]]
  have l13_2 : s2.locals 13 = some (.int ⟨32, false⟩ st.colorType) := by rw [hfr2 13 (by omega) (by omega)]; exact match_.colorType
  have harm := png_plte_arm_ret9 (off:=off) (clen:=rd32be d off) (ct:=st.colorType) (sihdr:=1) (splte:=0) (sidat:=0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) l28_2 l4_2 l5_2 l7_2 l13_2
      (by have := rd32be_lt d off; omega) hranges.colorType32
      (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
      (by intro h; apply hg1ok; rcases h with h|h|h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inl (by simp_all))
          · exact Or.inr (Or.inr (Or.inl (by simp_all)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 9))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    have hkP := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; unfold cPLTE; rfl)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    exact ExS.ite hkP (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv))))) (.ret (some (.int ⟨32, true⟩ 9))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body ret 10: PLTE palette size gate. -/
theorem pngBody_plte_ret10 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cPLTE)
    (hsihdr : st.sawIhdr = true) (hsplte : st.sawPlte = false) (hsidat : st.sawIdat = false)
    (hg1ok : ¬ ((1:Nat) = 0 ∨ st.sawPlte = true ∨ st.sawIdat = true ∨ rd32be d off = 0 ∨ rd32be d off % 3 ≠ 0))
    (hg2ok : ¬ (st.colorType ≠ 2 ∧ st.colorType ≠ 3 ∧ st.colorType ≠ 6))
    (hbad : 256 < rd32be d off / 3)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 10))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 1) := by rw [hfr2 4 (by omega) (by omega)]; rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 1 from by simp [hsihdr]]
  have l5_2 : s2.locals 5 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 5 (by omega) (by omega)]; rw [match_.sawPlte, show (if st.sawPlte then 1 else 0) = 0 from by simp [hsplte]]
  have l7_2 : s2.locals 7 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 7 (by omega) (by omega)]; rw [match_.sawIdat, show (if st.sawIdat then 1 else 0) = 0 from by simp [hsidat]]
  have l13_2 : s2.locals 13 = some (.int ⟨32, false⟩ st.colorType) := by rw [hfr2 13 (by omega) (by omega)]; exact match_.colorType
  have harm := png_plte_arm_ret10 (off:=off) (clen:=rd32be d off) (ct:=st.colorType) (sihdr:=1) (splte:=0) (sidat:=0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) l28_2 l4_2 l5_2 l7_2 l13_2
      (by have := rd32be_lt d off; omega) (by omega)
      (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
      (by intro h; apply hg1ok; rcases h with h|h|h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inl (by simp_all))
          · exact Or.inr (Or.inr (Or.inl (by simp_all)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      hg2ok hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 10))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    have hkP := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; unfold cPLTE; rfl)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    exact ExS.ite hkP (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv))))) (.ret (some (.int ⟨32, true⟩ 10))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body ret 11: CgBI gate. -/
theorem pngBody_cgbi_ret11 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cCgBI)
    (hbad : st.sawIhdr = true ∨ st.cgbi = true)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 11))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ (if st.sawIhdr then 1 else 0)) := by rw [hfr2 4 (by omega) (by omega)]; exact match_.sawIhdr
  have l9_2 : s2.locals 9 = some (.int ⟨32, true⟩ (if st.cgbi then 1 else 0)) := by rw [hfr2 9 (by omega) (by omega)]; exact match_.isCgbi
  have hsihdr' : (if st.sawIhdr then 1 else 0) = 0 ∨ (if st.sawIhdr then 1 else 0) = 1 := by by_cases h : st.sawIhdr <;> simp [h]
  have hscgbi' : (if st.cgbi then 1 else 0) = 0 ∨ (if st.cgbi then 1 else 0) = 1 := by by_cases h : st.cgbi <;> simp [h]
  have harm := png_cgbi_arm_ret11 l4_2 l9_2 hsihdr' hscgbi' (by
    rcases hbad with h | h <;> simp [h])
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 11))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    have hkP := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkP (truthy_boolVal false) ?_
    rw [pngDCgbi_eq]
    have hkC := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 67 103 66 73 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; unfold cCgBI; rfl)
    exact ExS.ite hkC (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv))))) (.ret (some (.int ⟨32, true⟩ 11))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body ret 12: tRNS order gate. -/
theorem pngBody_trns_ret12 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = ctRNS)
    (hbad : st.sawIhdr = false ∨ st.sawTrns = true ∨ st.sawIdat = true)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 12))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ (if st.sawIhdr then 1 else 0)) := by rw [hfr2 4 (by omega) (by omega)]; exact match_.sawIhdr
  have l6_2 : s2.locals 6 = some (.int ⟨32, true⟩ (if st.sawTrns then 1 else 0)) := by rw [hfr2 6 (by omega) (by omega)]; exact match_.sawTrns
  have l7_2 : s2.locals 7 = some (.int ⟨32, true⟩ (if st.sawIdat then 1 else 0)) := by rw [hfr2 7 (by omega) (by omega)]; exact match_.sawIdat
  have hsihdr' : (if st.sawIhdr then 1 else 0) = 0 ∨ (if st.sawIhdr then 1 else 0) = 1 := by by_cases h : st.sawIhdr <;> simp [h]
  have hstrns' : (if st.sawTrns then 1 else 0) = 0 ∨ (if st.sawTrns then 1 else 0) = 1 := by by_cases h : st.sawTrns <;> simp [h]
  have hsidat' : (if st.sawIdat then 1 else 0) = 0 ∨ (if st.sawIdat then 1 else 0) = 1 := by by_cases h : st.sawIdat <;> simp [h]
  have harm := png_trns_arm_ret12 (off:=off) (clen:=rd32be d off) (ct:=st.colorType) (pe:=st.palEntries)
      (sihdr:=(if st.sawIhdr then 1 else 0)) (strns:=(if st.sawTrns then 1 else 0)) (sidat:=(if st.sawIdat then 1 else 0))
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) l28_2 l4_2 l6_2 l7_2 hsihdr' hstrns' hsidat' (by
        rcases hbad with h | h | h <;> simp [h])
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 12))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    have hkP := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkP (truthy_boolVal false) ?_
    rw [pngDCgbi_eq]
    have hkC := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 67 103 66 73 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkC (truthy_boolVal false) ?_
    rw [pngDTrns_eq]
    have hkT := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 116 82 78 83 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; unfold ctRNS; rfl)
    exact ExS.ite hkT (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv))))) (.ret (some (.int ⟨32, true⟩ 12))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body ret 13: tRNS palette gate. -/
theorem pngBody_trns_ret13 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = ctRNS)
    (hsihdr : st.sawIhdr = true) (hstrns : st.sawTrns = false) (hsidat : st.sawIdat = false)
    (hbad : st.colorType = 3 ∧ (st.palEntries = 0 ∨ st.palEntries < rd32be d off))
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hranges : PngRanges st) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 13))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 1) := by rw [hfr2 4 (by omega) (by omega)]; rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 1 from by simp [hsihdr]]
  have l6_2 : s2.locals 6 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 6 (by omega) (by omega)]; rw [match_.sawTrns, show (if st.sawTrns then 1 else 0) = 0 from by simp [hstrns]]
  have l7_2 : s2.locals 7 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 7 (by omega) (by omega)]; rw [match_.sawIdat, show (if st.sawIdat then 1 else 0) = 0 from by simp [hsidat]]
  have l13_2 : s2.locals 13 = some (.int ⟨32, false⟩ st.colorType) := by rw [hfr2 13 (by omega) (by omega)]; exact match_.colorType
  have l16_2 : s2.locals 16 = some (.int ⟨32, false⟩ st.palEntries) := by rw [hfr2 16 (by omega) (by omega)]; exact match_.palEntries
  have harm := png_trns_arm_ret13 (off:=off) (clen:=rd32be d off) (ct:=st.colorType) (pe:=st.palEntries)
      (sihdr:=1) (strns:=0) (sidat:=0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) l28_2 l4_2 l6_2 l7_2 l13_2 l16_2
      (by have := rd32be_lt d off; omega) hranges.colorType32 hranges.palEntries32
      (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
      (by intro h; rcases h with h|h|h <;> simp_all)
      hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 13))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    have hkP := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkP (truthy_boolVal false) ?_
    rw [pngDCgbi_eq]
    have hkC := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 67 103 66 73 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkC (truthy_boolVal false) ?_
    rw [pngDTrns_eq]
    have hkT := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 116 82 78 83 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; unfold ctRNS; rfl)
    exact ExS.ite hkT (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv))))) (.ret (some (.int ⟨32, true⟩ 13))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body ret 14: IDAT order gate. -/
theorem pngBody_idat_ret14 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIDAT)
    (hbad : st.sawIhdr = false)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 14))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 0) := by rw [hfr2 4 (by omega) (by omega)]; rw [match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 0 from by simp [hbad]]
  have harm := png_idat_arm_ret14 (clen:=rd32be d off) (isz:=st.idatSize) (sihdr:=0) l28_2
      (by rw [hfr2 19 (by omega) (by omega)]; exact match_.idatSize) l4_2 (Or.inl rfl) rfl
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 14))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    have hkP := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkP (truthy_boolVal false) ?_
    rw [pngDCgbi_eq]
    have hkC := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 67 103 66 73 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkC (truthy_boolVal false) ?_
    rw [pngDTrns_eq]
    have hkT := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 116 82 78 83 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkT (truthy_boolVal false) ?_
    rw [pngDIdat_eq]
    have hkD := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 68 65 84 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; unfold cIDAT; rfl)
    exact ExS.ite hkD (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv))))) (.ret (some (.int ⟨32, true⟩ 14))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body ret 16: IEND clen gate. -/
theorem pngBody_iend_ret16 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIEND)
    (hbad : rd32be d off ≠ 0)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true)) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 16))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have harm := png_iend_arm_ret16 l28_2 (by have := rd32be_lt d off; omega) hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 16))) s2 := by
    rw [pngBDispatch_eq]
    have hkI := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkI (truthy_boolVal false) ?_
    rw [pngDPlte_eq]
    have hkP := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 80 76 84 69 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkP (truthy_boolVal false) ?_
    rw [pngDCgbi_eq]
    have hkC := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 67 103 66 73 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkC (truthy_boolVal false) ?_
    rw [pngDTrns_eq]
    have hkT := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 116 82 78 83 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkT (truthy_boolVal false) ?_
    rw [pngDIdat_eq]
    have hkD := kindtest_false_of_ne hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 68 65 84 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; decide)
    refine ExS.ite hkD (truthy_boolVal false) ?_
    rw [pngDIend_eq]
    have hkE := kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0) (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 69 78 68 (by decide) (by decide) (by decide) (by decide) (by rw [hk]; unfold cIEND; rfl)
    exact ExS.ite hkE (truthy_boolVal true) harm
  refine ⟨s2, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv))))) (.ret (some (.int ⟨32, true⟩ 16))) s2 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem2']
  · rw [hro2']

/-- Body error: IHDR bad dims returns 5. -/
theorem pngBody_ihdr_ret5 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (ho21 : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIHDR)
    (hsaw : st.sawIhdr = false) (hclen13 : rd32be d off = 13)
    (hbad : rd32be d (off + 8) = 0 ∨ rd32be d (off + 12) = 0)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hdlen : off + 8 + rd32be d off + 4 ≤ d.length) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 5))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 0) := by
    rw [hfr2 4 (by omega) (by omega), match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 0 from by simp [hsaw]]
  have hg4ok : ExS Gen.prog s2
      (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip)
      .normal s2 :=
    png_ihdr_gate4_exS (saw := 0) (Or.inl rfl) rfl l4_2 l28_2 (by have := rd32be_lt d off; omega) hclen13
  obtain ⟨s5, harm, hmem5, hro5⟩ := png_ihdr_arm_ret5 hmem2 hlen ho21 (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 5))) s5 := by
    rw [pngBDispatch_eq]
    have hkI : EvE Gen.prog s2 (pngKindTest 73 72 68 82) (boolVal true) :=
      kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
        (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
        (by rw [hk]; unfold cIHDR; rfl)
    exact ExS.ite hkI (truthy_boolVal true) (ExS.seq hg4ok harm)
  refine ⟨s5, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        (.ret (some (.int ⟨32, true⟩ 5))) s5 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem5, hmem2']
  · rw [hro5, hro2']

/-- Body error: IHDR bad compression/filter returns 6. -/
theorem pngBody_ihdr_ret6 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (ho21 : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIHDR)
    (hsaw : st.sawIhdr = false) (hclen13 : rd32be d off = 13)
    (hdimW : rd32be d (off + 8) ≠ 0) (hdimH : rd32be d (off + 12) ≠ 0)
    (hbad : byteAt d (off + 18) ≠ 0 ∨ byteAt d (off + 19) ≠ 0)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hdlen : off + 8 + rd32be d off + 4 ≤ d.length) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 6))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 0) := by
    rw [hfr2 4 (by omega) (by omega), match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 0 from by simp [hsaw]]
  have hg4ok : ExS Gen.prog s2
      (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip)
      .normal s2 :=
    png_ihdr_gate4_exS (saw := 0) (Or.inl rfl) rfl l4_2 l28_2 (by have := rd32be_lt d off; omega) hclen13
  obtain ⟨s6, harm, hmem6, hro6⟩ := png_ihdr_arm_ret6 hmem2 hlen ho21 (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) hdimW hdimH hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 6))) s6 := by
    rw [pngBDispatch_eq]
    have hkI : EvE Gen.prog s2 (pngKindTest 73 72 68 82) (boolVal true) :=
      kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
        (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
        (by rw [hk]; unfold cIHDR; rfl)
    exact ExS.ite hkI (truthy_boolVal true) (ExS.seq hg4ok harm)
  refine ⟨s6, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        (.ret (some (.int ⟨32, true⟩ 6))) s6 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem6, hmem2']
  · rw [hro6, hro2']

/-- Body error: IHDR bad interlace returns 7. -/
theorem pngBody_ihdr_ret7 {s : State} {bd off size : Nat} {d : List UInt8} {st : PngSt}
    (hm : s.mem bd = some d) (hlen : d.length < 18446744073709551616)
    (hsz : size ≤ d.length) (h4 : off + 4 ≤ d.length)
    (hcrc : off + 4 + (rd32be d off + 4) ≤ d.length)
    (ho21 : off + 21 ≤ d.length)
    (l0 : s.locals 0 = some (.ptr bd 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ size))
    (match_ : PngLocalsMatch off st s) (hro : s.ro = false)
    (hk : (d.drop (off + 4)).take 4 = cIHDR)
    (hsaw : st.sawIhdr = false) (hclen13 : rd32be d off = 13)
    (hdimW : rd32be d (off + 8) ≠ 0) (hdimH : rd32be d (off + 12) ≠ 0)
    (hmeth : byteAt d (off + 18) = 0 ∧ byteAt d (off + 19) = 0)
    (hbad : byteAt d (off + 20) ≠ 0 ∧ byteAt d (off + 20) ≠ 1)
    (hnt : ¬ (size < off + (8 + rd32be d off + 4)))
    (hcrcok : ¬ ((pngCrc32 ((d.drop (off + 4)).take (rd32be d off + 4)) != rd32be d (off + 8 + rd32be d off)) = true))
    (hdlen : off + 8 + rd32be d off + 4 ≤ d.length) :
    ∃ s2, ExS Gen.prog s pngBody (.ret (some (.int ⟨32, true⟩ 7))) s2 ∧
      s2.mem = s.mem ∧ s2.ro = s.ro := by
  obtain ⟨s1h, s2, h28, h29, htrunc, hcrcE, l28_2, l29_2, hfr2, hmem2', hro2'⟩ :=
    pngHead_exS (st := st) hm hlen hsz h4 hcrc l0 l1 match_.loff hnt hcrcok
  have hmem2 : s2.mem bd = some d := by rw [hmem2']; exact hm
  have ho8 : off + 8 ≤ d.length := by omega
  have l4_2 : s2.locals 4 = some (.int ⟨32, true⟩ 0) := by
    rw [hfr2 4 (by omega) (by omega), match_.sawIhdr, show (if st.sawIhdr then 1 else 0) = 0 from by simp [hsaw]]
  have hg4ok : ExS Gen.prog s2
      (.ite (.lor (.var 4) (.bin .ne (some ⟨32, false⟩) (.var 28) (.const (.int ⟨32, false⟩ 13)))) (.ret (some (.const (.int ⟨32, true⟩ 4)))) .skip)
      .normal s2 :=
    png_ihdr_gate4_exS (saw := 0) (Or.inl rfl) rfl l4_2 l28_2 (by have := rd32be_lt d off; omega) hclen13
  obtain ⟨s7, harm, hmem7, hro7⟩ := png_ihdr_arm_ret7 hmem2 hlen ho21 (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
      (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) hdimW hdimH hmeth hbad
  have hdisp : ExS Gen.prog s2 pngBDispatch (.ret (some (.int ⟨32, true⟩ 7))) s7 := by
    rw [pngBDispatch_eq]
    have hkI : EvE Gen.prog s2 (pngKindTest 73 72 68 82) (boolVal true) :=
      kindtest_true_of_eq hmem2 ho8 hlen (by rw [hfr2 0 (by omega) (by omega)]; exact l0)
        (by rw [hfr2 3 (by omega) (by omega)]; exact match_.loff) 73 72 68 82 (by decide) (by decide) (by decide) (by decide)
        (by rw [hk]; unfold cIHDR; rfl)
    exact ExS.ite hkI (truthy_boolVal true) (ExS.seq hg4ok harm)
  refine ⟨s7, ?_, ?_, ?_⟩
  · have hb : ExS Gen.prog s
        (.seq pngB28 (.seq pngB29 (.seq pngBTrunc (.seq pngBCrc (.seq pngBDispatch pngBAdv)))))
        (.ret (some (.int ⟨32, true⟩ 7))) s7 :=
      ExS.seq h28 (ExS.seq h29 (ExS.seq htrunc (ExS.seq hcrcE (ExS.seq_ret hdisp))))
    simpa [pngBody_eq] using hb
  · rw [hmem7, hmem2']
  · rw [hro7, hro2']

