/-
  Top-level refinement of `ni_jpeg_header` (fid 38), SOI gate.

  When the truncated/SOI condition fires the generated MiniC returns
  `NI_JPEG_ERR_SOI` (1), touches no memory, and `jpegHeaderSt` returns
  `.error 1`.  The successful path is handled by the marker-walk proof, which
  composes the segment-helper refinements.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 1500000

namespace NANO.C.Proofs
open NANO NANO.C

theorem ni_jpeg_header_soi_exs (m : Mem) (bd infoPtr size : Nat) (d : List UInt8)
    (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hbad : size < 4 ∨ byteAt d 0 ≠ 255 ∨ byteAt d 1 ≠ 216)
    (ro : Bool) (hro : ro = false) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr infoPtr 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 1))) s' ∧
      s'.mem = m ∧ jpegHeaderSt size d = .error 1 := by
  let s0 : State := ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr infoPtr 0], m, ro⟩
  have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s0.locals 1 = some (.int u64 size) := rfl
  have hl2 : s0.locals 2 = some (.ptr infoPtr 0) := rfl
  have hNull0 : EvE Gen.prog s0 (.bin .eq none (.var 0) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl0) (EvE.const _) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  have hNull2 : EvE Gen.prog s0 (.bin .eq none (.var 2) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl2) (EvE.const _) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  have hNotNull : EvE Gen.prog s0
      (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
      (boolVal false) := EvE.lor_false hNull0 (truthy_boolVal false) hNull2 (truthy_boolVal false)
  have hnoNull : ExS Gen.prog s0
      (.ite (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
        (.ret (some (.const (.int i32 1)))) .skip) .normal s0 :=
    ExS.ite hNotNull (truthy_boolVal false) ExS.skip
  have hszE : EvE Gen.prog s0
      (.bin .lt (some u64) (.var 1) (.cast u64 (.const (.int u32 4))))
      (boolVal (decide (size < 4))) := by
    have hc : EvE Gen.prog s0 (.cast u64 (.const (.int u32 4))) (.int u64 4) :=
      EvE.cast (EvE.const _) (u32_u64_cast 4 (by omega))
    exact EvE.bin (EvE.var hl1) hc (by rw [bin_u64_lt])
  by_cases hlt : size < 4
  · have hszT : EvE Gen.prog s0
        (.bin .lt (some u64) (.var 1) (.cast u64 (.const (.int u32 4)))) (boolVal true) := by
      rw [show decide (size < 4) = true from decide_eq_true hlt] at hszE
      exact hszE
    have hgate : ExS Gen.prog s0
        (.ite (.lor (.lor (.bin .lt (some u64) (.var 1) (.cast u64 (.const (.int u32 4))))
                    (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))) (.const (.int u32 255))))
                  (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))) (.const (.int u32 216))))
          (.ret (some (.const (.int i32 1)))) .skip)
        (.ret (some (.int i32 1))) s0 :=
      ExS.ite (EvE.lor_true (EvE.lor_true hszT (truthy_boolVal true)) (truthy_boolVal true))
        (truthy_boolVal true) (ExS.ret (EvE.const _))
    refine ⟨s0, ?_, rfl, ?_⟩
    · dsimp [Gen.ni_jpeg_header]
      exact ExS.seq hnoNull (ExS.seq_ret hgate)
    · have hdisj : size < 4 ∨ byteAt d 0 ≠ 255 ∨ byteAt d 1 ≠ 216 := Or.inl hlt
      unfold jpegHeaderSt
      dsimp only [Except.bind]
      rw [if_pos hdisj]
      rfl
  · have hszF : EvE Gen.prog s0
        (.bin .lt (some u64) (.var 1) (.cast u64 (.const (.int u32 4)))) (boolVal false) := by
      rw [show decide (size < 4) = false from decide_eq_false (by omega)] at hszE
      exact hszE
    have h0lt : 0 < d.length := by omega
    have h1lt : 1 < d.length := by omega
    have hld0 : EvE Gen.prog s0
        (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1)))
        (.int u32 (byteAt d 0)) := by
      have hp : EvE Gen.prog s0 (.index (.var 0) (.const (.int i32 0)) 1) (.ptr bd 0) := by
        refine EvE.index (EvE.var hl0) (EvE.const _) ?_
        have hdne : d ≠ [] := by cases d <;> simp_all
        simp [s0, ptrAdd, IntTy.toInt, hm, hdne]
      have hlb : EvE Gen.prog s0 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))
          (.int u8 (byteAt d 0)) := EvE.load hp (load_u8_at m bd 0 d hm h0lt)
      exact EvE.cast hlb (by simp [evalCast, IntTy.modulus,
        show byteAt d 0 < 4294967296 by have := byteAt_lt d 0; omega])
    have hld1 : EvE Gen.prog s0
        (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1)))
        (.int u32 (byteAt d 1)) := by
      have hp : EvE Gen.prog s0 (.index (.var 0) (.const (.int i32 1)) 1) (.ptr bd 1) := by
        refine EvE.index (EvE.var hl0) (EvE.const _) ?_
        have hdne : d ≠ [] := by cases d <;> simp_all
        simp [s0, ptrAdd, IntTy.toInt, hm, hdne]
      have hlb : EvE Gen.prog s0 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))
          (.int u8 (byteAt d 1)) := EvE.load hp (load_u8_at m bd 1 d hm h1lt)
      exact EvE.cast hlb (by simp [evalCast, IntTy.modulus,
        show byteAt d 1 < 4294967296 by have := byteAt_lt d 1; omega])
    have hne0 : EvE Gen.prog s0
        (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))) (.const (.int u32 255)))
        (boolVal (decide (byteAt d 0 ≠ 255))) := by
      exact EvE.bin hld0 (EvE.const _) (by rw [bin_u32_ne])
    have hne1 : EvE Gen.prog s0
        (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))) (.const (.int u32 216)))
        (boolVal (decide (byteAt d 1 ≠ 216))) := by
      exact EvE.bin hld1 (EvE.const _) (by rw [bin_u32_ne])
    by_cases hb0 : byteAt d 0 ≠ 255
    · have he0 : EvE Gen.prog s0
          (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))) (.const (.int u32 255)))
          (boolVal true) := by
        rw [show decide (byteAt d 0 ≠ 255) = true from decide_eq_true hb0] at hne0
        exact hne0
      have hgate : ExS Gen.prog s0
          (.ite (.lor (.lor (.bin .lt (some u64) (.var 1) (.cast u64 (.const (.int u32 4))))
                      (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))) (.const (.int u32 255))))
                    (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))) (.const (.int u32 216))))
            (.ret (some (.const (.int i32 1)))) .skip)
          (.ret (some (.int i32 1))) s0 := by
        refine ExS.ite (EvE.lor_true
          (EvE.lor_false hszF (truthy_boolVal false) he0 (truthy_boolVal true))
          (truthy_boolVal true)) (truthy_boolVal true) (ExS.ret (EvE.const _))
      refine ⟨s0, ?_, rfl, ?_⟩
      · dsimp [Gen.ni_jpeg_header]
        exact ExS.seq hnoNull (ExS.seq_ret hgate)
      · have hdisj : size < 4 ∨ byteAt d 0 ≠ 255 ∨ byteAt d 1 ≠ 216 := Or.inr (Or.inl hb0)
        unfold jpegHeaderSt
        dsimp only [Except.bind]
        rw [if_pos hdisj]
        rfl
    · have hb1 : byteAt d 1 ≠ 216 := by omega
      have he0 : EvE Gen.prog s0
          (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))) (.const (.int u32 255)))
          (boolVal false) := by
        rw [show decide (byteAt d 0 ≠ 255) = false from decide_eq_false hb0] at hne0
        exact hne0
      have he1 : EvE Gen.prog s0
          (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))) (.const (.int u32 216)))
          (boolVal true) := by
        rw [show decide (byteAt d 1 ≠ 216) = true from decide_eq_true hb1] at hne1
        exact hne1
      have hgate : ExS Gen.prog s0
          (.ite (.lor (.lor (.bin .lt (some u64) (.var 1) (.cast u64 (.const (.int u32 4))))
                      (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))) (.const (.int u32 255))))
                    (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))) (.const (.int u32 216))))
            (.ret (some (.const (.int i32 1)))) .skip)
          (.ret (some (.int i32 1))) s0 := by
        refine ExS.ite (EvE.lor_false
          (EvE.lor_false hszF (truthy_boolVal false) he0 (truthy_boolVal false))
          (truthy_boolVal false) he1 (truthy_boolVal true))
          (truthy_boolVal true) (ExS.ret (EvE.const _))
      refine ⟨s0, ?_, rfl, ?_⟩
      · dsimp [Gen.ni_jpeg_header]
        exact ExS.seq hnoNull (ExS.seq_ret hgate)
      · have hdisj : size < 4 ∨ byteAt d 0 ≠ 255 ∨ byteAt d 1 ≠ 216 := Or.inr (Or.inr hb1)
        unfold jpegHeaderSt
        dsimp only [Except.bind]
        rw [if_pos hdisj]
        rfl

/-- The marker walk stops at EOI immediately after SOI (a 4-byte input). -/
theorem ni_jpeg_header_walk_eoi_exs (m : Mem) (bd infoPtr size : Nat) (d : List UInt8)
    (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize : size = 4) (hd2 : byteAt d 2 = 217) (ro : Bool) (hro : ro = false) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr infoPtr 0], m, ro⟩
      Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 32))) s' ∧ s'.mem = m := by
  let sw : State := ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr infoPtr 0], m, ro⟩
  have hl0 : sw.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : sw.locals 1 = some (.int u64 size) := rfl
  have hl2 : sw.locals 2 = some (.ptr infoPtr 0) := rfl
  have hdne : d ≠ [] := by cases d <;> simp_all
  have h2lt : 2 < d.length := by omega
  have h1lt2 : 1 < d.length := by omega
  have hidx2 : EvE Gen.prog sw (.index (.var 0) (.const (.int i32 2)) 1) (.ptr bd 2) := by
    refine EvE.index (EvE.var hl0) (EvE.const _) ?_
    simp [sw, ptrAdd, IntTy.toInt, hm, h1lt2]
  have hbyte2 : EvE Gen.prog sw (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 2)) 1))
      (.int u8 217) := by
    have hb := EvE.load hidx2 (load_u8_at m bd 2 d hm h2lt)
    simpa [hd2] using hb
  have hset3 : ExS Gen.prog sw (.set 3 (.cast u64 (.const (.int u32 2)))) .normal
      ⟨sw.locals.upd 3 (.int u64 2), m, ro⟩ :=
    ExS.set (EvE.cast (EvE.const _) (by simp [evalCast, IntTy.modulus]))
  let s3 : State := ⟨sw.locals.upd 3 (.int u64 2), m, ro⟩
  have hl0s3 : s3.locals 0 = some (.ptr bd 0) := by simp [s3, sw, frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hl1s3 : s3.locals 1 = some (.int u64 size) := by simp [s3, sw, frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hl3s3 : s3.locals 3 = some (.int u64 2) := by simp [s3, frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hbyte2s3 : EvE Gen.prog s3 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
      (.int u8 217) := by
    have hi : EvE Gen.prog s3 (.index (.var 0) (.var 3) 1) (.ptr bd 2) := by
      refine EvE.index (EvE.var hl0s3) (EvE.var hl3s3) ?_
      simp [s3, sw, ptrAddN, hm, h1lt2]
    have hb := EvE.load hi (load_u8_at m bd 2 d hm h2lt)
    simpa [hd2] using hb
  have hofflt : EvE Gen.prog s3 (.bin .lt (some u64) (.var 3) (.var 1)) (boolVal true) := by
    exact EvE.bin (EvE.var hl3s3) (EvE.var hl1s3) (by rw [bin_u64_lt, hsize]; norm_num)
  have hffeq_false : EvE Gen.prog s3
      (.bin .eq (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
        (.const (.int u32 255))) (boolVal false) := by
    have hc : EvE Gen.prog s3 (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
        (.int u32 217) := EvE.cast hbyte2s3 (by simp [evalCast, IntTy.modulus])
    exact EvE.bin hc (EvE.const _) (by rw [bin_u32_eq]; simp)
  have hskip : ExS Gen.prog s3 Gen.ni_jpeg_header_walk_loop0 .normal s3 := by
    dsimp [Gen.ni_jpeg_header_walk_loop0]
    exact ExS.loop_brk (ExS.ite (EvE.land_true hofflt (truthy_boolVal true)
      hffeq_false (truthy_boolVal false)) (truthy_boolVal false) ExS.brk)
  have hge_false : EvE Gen.prog s3
      (.bin .ge (some u64) (.var 3) (.var 1)) (boolVal false) := by
    exact EvE.bin (EvE.var hl3s3) (EvE.var hl1s3) (by rw [bin_u64_ge, hsize]; norm_num)
  have hnotge : ExS Gen.prog s3
      (.ite (.bin .ge (some u64) (.var 3) (.var 1)) .brk .skip) .normal s3 :=
    ExS.ite hge_false (truthy_boolVal false) ExS.skip
  have hset4 : ExS Gen.prog s3 (.set 4 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) .normal
      ⟨s3.locals.upd 4 (.int u8 217), m, ro⟩ := ExS.set hbyte2s3
  let s4 : State := ⟨s3.locals.upd 4 (.int u8 217), m, ro⟩
  have hl4s4 : s4.locals 4 = some (.int u8 217) := by simp [s4, s3, frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hl3s4 : s4.locals 3 = some (.int u64 2) := by simp [s4, s3, frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hinc3 : ExS Gen.prog s4
      (.set 3 (.cast u64 (.bin .add (some ⟨64, false⟩)
        (.cast u64 (.var 3)) (.cast u64 (.cast u64 (.const (.int u32 1))))))) .normal
      ⟨s4.locals.upd 3 (.int u64 3), m, ro⟩ := by
    apply ExS.set
    have hc3 : EvE Gen.prog s4 (.cast u64 (.var 3)) (.int u64 2) :=
      EvE.cast (EvE.var hl3s4) (by simp [evalCast, IntTy.modulus])
    have hc1a : EvE Gen.prog s4 (.cast u64 (.const (.int u32 1))) (.int u64 1) :=
      EvE.cast (EvE.const _) (by simp [evalCast, IntTy.modulus])
    have hc1b : EvE Gen.prog s4 (.cast u64 (.cast u64 (.const (.int u32 1)))) (.int u64 1) :=
      EvE.cast hc1a (by simp [evalCast, IntTy.modulus])
    have hadd : EvE Gen.prog s4
        (.bin .add (some ⟨64, false⟩) (.cast u64 (.var 3)) (.cast u64 (.cast u64 (.const (.int u32 1)))))
        (.int u64 3) := by
      have h := EvE.bin hc3 hc1b (bin_u64_add 2 1 (by omega))
      simpa using h
    exact EvE.cast hadd (by simp [evalCast, IntTy.modulus])
  let s5 : State := ⟨s4.locals.upd 3 (.int u64 3), m, ro⟩
  have hl4s5 : s5.locals 4 = some (.int u8 217) := by simp [s5, s4, s3, frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hmarker : EvE Gen.prog s5
      (.bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 217))) (boolVal true) := by
    have hc : EvE Gen.prog s5 (.cast u32 (.var 4)) (.int u32 217) :=
      EvE.cast (EvE.var hl4s5) (by simp [evalCast, IntTy.modulus])
    exact EvE.bin hc (EvE.const _) (by rw [bin_u32_eq]; simp)
  have hbrk : ExS Gen.prog s5
      (.ite (.bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 217))) .brk .skip)
      .brk s5 := ExS.ite hmarker (truthy_boolVal true) ExS.brk
  have hguard : EvE Gen.prog s3
      (.bin .lt (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.var 3) (.cast u64 (.const (.int u32 1)))) (.var 1))
      (boolVal true) := by
    have hc1 : EvE Gen.prog s3 (.cast u64 (.const (.int u32 1))) (.int u64 1) :=
      EvE.cast (EvE.const _) (by simp [evalCast, IntTy.modulus])
    have hadd : EvE Gen.prog s3
        (.bin .add (some ⟨64, false⟩) (.var 3) (.cast u64 (.const (.int u32 1))))
        (.int u64 3) := by
      have h := EvE.bin (EvE.var hl3s3) hc1 (bin_u64_add 2 1 (by omega))
      simpa using h
    have hv := EvE.bin hadd (EvE.var hl1s3) (by rw [bin_u64_lt, hsize])
    simpa [hsize] using hv
  refine ⟨s5, ?_, rfl⟩
  exact ExS.seq hset3 (ExS.seq (ExS.loop_brk (by
    exact ExS.ite hguard (truthy_boolVal true)
      (ExS.seq hskip (ExS.seq hnotge (ExS.seq hset4 (ExS.seq hinc3 (ExS.seq_brk hbrk))))))) (ExS.ret (EvE.const _)))

/-- End-to-end for the smallest valid-looking JPEG: SOI + EOI in 4 bytes.
    The C returns `NI_JPEG_ERR_NO_SCAN` (32), leaves memory untouched, and the
    spec `jpegHeader` returns `.error 32`. -/
theorem ni_jpeg_header_eoi_exs (m : Mem) (bd infoPtr : Nat) (d : List UInt8)
    (hm : m bd = some d) (hsl : 4 ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216) (hd2 : byteAt d 2 = 217)
    (ro : Bool) (hro : ro = false) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 4, .ptr infoPtr 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 32))) s' ∧
      s'.mem = m ∧ jpegHeader 4 d = .error 32 := by
  let s0 : State := ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 4, .ptr infoPtr 0], m, ro⟩
  have hdne : d ≠ [] := by cases d <;> simp_all
  have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hl2 : s0.locals 2 = some (.ptr infoPtr 0) := rfl
  have hld0 : EvE Gen.prog s0
      (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1)))
      (.int u32 255) := by
    have hp : EvE Gen.prog s0 (.index (.var 0) (.const (.int i32 0)) 1) (.ptr bd 0) := by
      refine EvE.index (EvE.var hl0) (EvE.const _) ?_
      simp [s0, ptrAdd, IntTy.toInt, hm, hdne]
    have hb : EvE Gen.prog s0 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))
        (.int u8 255) := by
      have hb' := EvE.load hp (load_u8_at m bd 0 d hm (by omega))
      simpa [hd0] using hb'
    exact EvE.cast hb (by simp [evalCast, IntTy.modulus])
  have hld1 : EvE Gen.prog s0
      (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1)))
      (.int u32 216) := by
    have hp : EvE Gen.prog s0 (.index (.var 0) (.const (.int i32 1)) 1) (.ptr bd 1) := by
      refine EvE.index (EvE.var hl0) (EvE.const _) ?_
      simp [s0, ptrAdd, IntTy.toInt, hm, hdne]
    have hb : EvE Gen.prog s0 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))
        (.int u8 216) := by
      have hb' := EvE.load hp (load_u8_at m bd 1 d hm (by omega))
      simpa [hd1] using hb'
    exact EvE.cast hb (by simp [evalCast, IntTy.modulus])
  have hne0 : EvE Gen.prog s0
      (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))) (.const (.int u32 255)))
      (boolVal false) := EvE.bin hld0 (EvE.const _) (by rw [bin_u32_ne]; simp)
  have hne1 : EvE Gen.prog s0
      (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))) (.const (.int u32 216)))
      (boolVal false) := EvE.bin hld1 (EvE.const _) (by rw [bin_u32_ne]; simp)
  have hszF : EvE Gen.prog s0
      (.bin .lt (some u64) (.var 1) (.cast u64 (.const (.int u32 4)))) (boolVal false) := by
    have hc : EvE Gen.prog s0 (.cast u64 (.const (.int u32 4))) (.int u64 4) :=
      EvE.cast (EvE.const _) (u32_u64_cast 4 (by omega))
    exact EvE.bin (EvE.var rfl) hc (by rw [bin_u64_lt]; norm_num)
  have hNull0 : EvE Gen.prog s0 (.bin .eq none (.var 0) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl0) (EvE.const _) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  have hNull2 : EvE Gen.prog s0 (.bin .eq none (.var 2) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl2) (EvE.const _) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  have hNotNull : EvE Gen.prog s0
      (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
      (boolVal false) := EvE.lor_false hNull0 (truthy_boolVal false) hNull2 (truthy_boolVal false)
  have hnoNull : ExS Gen.prog s0
      (.ite (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
        (.ret (some (.const (.int i32 1)))) .skip) .normal s0 :=
    ExS.ite hNotNull (truthy_boolVal false) ExS.skip
  have hgate : EvE Gen.prog s0
      (.lor (.lor (.bin .lt (some u64) (.var 1) (.cast u64 (.const (.int u32 4))))
                  (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))) (.const (.int u32 255))))
                (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))) (.const (.int u32 216))))
      (boolVal false) :=
    EvE.lor_false (EvE.lor_false hszF (truthy_boolVal false) hne0 (truthy_boolVal false))
      (truthy_boolVal false) hne1 (truthy_boolVal false)
  obtain ⟨sw, hwalk, hmem⟩ :=
    ni_jpeg_header_walk_eoi_exs m bd infoPtr 4 d hm (by omega) hlen rfl hd2 ro hro
  have hcall : ExS Gen.prog s0 (.call (some 3) 53 [(.var 0), (.var 1), (.var 2)]) .normal
      ⟨s0.locals.upd 3 (.int i32 32), sw.mem, ro⟩ := by
    exact ExS.call_dst (s' := sw) (v := .int i32 32)
      (EvArgs.cons (EvE.var hl0) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var hl2) EvArgs.nil)))
      (show Gen.prog 53 = some Gen.ni_jpeg_header_walk from rfl)
      (show Gen.ni_jpeg_header_walk.params.length = 3 from rfl) hwalk
  refine ⟨⟨s0.locals.upd 3 (.int i32 32), sw.mem, ro⟩, ?_, ?_, ?_⟩
  · dsimp [Gen.ni_jpeg_header]
    exact ExS.seq hnoNull (ExS.seq
      (ExS.ite hgate (truthy_boolVal false) ExS.skip)
      (ExS.seq hcall (ExS.ret (EvE.var rfl))))
  · simpa [hmem]
  · have hst : jpegHeaderSt 4 d = .error 32 := by
      unfold jpegHeaderSt
      dsimp only [Except.bind]
      rw [if_neg (by omega : ¬(4 < 4 ∨ byteAt d 0 ≠ 255 ∨ byteAt d 1 ≠ 216))]
      simp [jpegHeaderLoop, jpegSkipFF, hd2]
    simp [jpegHeader, hst]

end NANO.C.Proofs
