/-
  Lift a skip-aware loop trace through the walk body and the header shell.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegHeaderTraceSkip

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs.Trace
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.Full NANO.C.Proofs.Success
  NANO.C.Proofs.SuccessFull NANO.C.Proofs.StateInv

theorem walk_body_success_exs_from_loop (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (st stF : JpegSt) (fuel : Nat)
    (H : WalkTraceLoopI bd ip size d ro m fuel 2 st stF) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 0))) s' ∧
      s'.mem = m.upd ip blkF ∧ s'.ro = false ∧
      jpegHeaderLoop fuel d size 2 st = .ok stF ∧ InfoMatches blkF stF := by
  let s0 : State := ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
  let s1 : State := ⟨s0.locals.upd 3 (.int u64 2), m, false⟩
  have hs1 : StateAgree bd ip size 2 s1 := by
    simp [StateAgree, s1, s0, frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sL, blkF, hloop, hmem, hroL, hspec, hinfo⟩ :=
    walk_success_exs_from_loop m bd ip size 2 d ro hro hm hsl hlen hsize2 st stF fuel
      H s1 hs1 (by simp [s1]) (by simp [s1, s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
  refine ⟨sL, blkF, ?_, hmem, hroL, hspec, hinfo⟩
  dsimp [Gen.ni_jpeg_header_walk]
  exact ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
    (ExS.seq_ret (by simpa [s1] using hloop))

/-- After a valid signature the header forwards any walk result unchanged. -/
theorem header_from_walk (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (hm : m bd = some d) (hsl : size ≤ d.length)
    (hsize4 : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (code : Nat) (sL : State)
    (hwalk : ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 code))) sL) :
    ∃ t, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 code))) t ∧ t.mem = sL.mem := by
  let s0 : State := ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
  have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s0.locals 1 = some (.int u64 size) := rfl
  have hl2 : s0.locals 2 = some (.ptr ip 0) := rfl
  have hdne : d ≠ [] := by cases d with
    | nil => simp at hsl; omega
    | cons x xs => simp
  have h1lt : 1 < d.length := by omega
  have hld0 : EvE Gen.prog s0
      (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1)))
      (.int u32 255) := by
    have hp : EvE Gen.prog s0 (.index (.var 0) (.const (.int i32 0)) 1) (.ptr bd 0) := by
      refine EvE.index (EvE.var hl0) (EvE.const _) ?_
      simp [s0, ptrAdd, IntTy.toInt, hm, hdne]
    have hb : EvE Gen.prog s0
        (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))
        (.int ⟨8, false⟩ 255) := by
      have hb' := EvE.load hp (load_u8_at s0.mem bd 0 d hm (by omega))
      simpa [hd0] using hb'
    exact EvE.cast hb (by simp [evalCast, IntTy.modulus,
      show 255 < 4294967296 by omega])
  have hld1 : EvE Gen.prog s0
      (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1)))
      (.int u32 216) := by
    have hp : EvE Gen.prog s0 (.index (.var 0) (.const (.int i32 1)) 1) (.ptr bd 1) := by
      refine EvE.index (EvE.var hl0) (EvE.const _) ?_
      simp [s0, ptrAdd, IntTy.toInt, hm, h1lt, hdne, show 1 + 1 ≤ d.length by omega]
    have hb : EvE Gen.prog s0
        (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))
        (.int ⟨8, false⟩ 216) := by
      have hb' := EvE.load hp (load_u8_at s0.mem bd 1 d hm h1lt)
      simpa [hd1] using hb'
    exact EvE.cast hb (by simp [evalCast, IntTy.modulus,
      show 216 < 4294967296 by omega])
  have hne0 : EvE Gen.prog s0
      (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1)))
        (.const (.int u32 255))) (boolVal false) :=
    EvE.bin hld0 (EvE.const _) (by rw [bin_u32_ne]; simp)
  have hne1 : EvE Gen.prog s0
      (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1)))
        (.const (.int u32 216))) (boolVal false) :=
    EvE.bin hld1 (EvE.const _) (by rw [bin_u32_ne]; simp)
  have hszF : EvE Gen.prog s0
      (.bin .lt (some u64) (.var 1) (.cast u64 (.const (.int u32 4)))) (boolVal false) := by
    have hc : EvE Gen.prog s0 (.cast u64 (.const (.int u32 4))) (.int u64 4) :=
      EvE.cast (EvE.const _) (u32_u64_cast 4 (by omega))
    have h := EvE.bin (EvE.var hl1) hc (by rw [bin_u64_lt])
    rw [show decide (size < 4) = false from decide_eq_false (by omega)] at h
    exact h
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
  have hcall : ExS Gen.prog s0 (.call (some 3) 53 [(.var 0), (.var 1), (.var 2)]) .normal
      ⟨s0.locals.upd 3 (.int i32 code), sL.mem, false⟩ := by
    exact ExS.call_dst (s' := sL) (v := .int i32 code)
      (EvArgs.cons (EvE.var hl0) (EvArgs.cons (EvE.var hl1) (EvArgs.cons (EvE.var hl2) EvArgs.nil)))
      (show Gen.prog 53 = some Gen.ni_jpeg_header_walk from rfl)
      (show Gen.ni_jpeg_header_walk.params.length = 3 from rfl)
      (by simpa [s0, Gen.ni_jpeg_header_walk] using hwalk)
  refine ⟨⟨s0.locals.upd 3 (.int i32 code), sL.mem, false⟩, ?_, rfl⟩
  · dsimp [Gen.ni_jpeg_header]
    exact ExS.seq hnoNull (ExS.seq
      (ExS.ite hgate (truthy_boolVal false) ExS.skip)
      (ExS.seq hcall (ExS.ret (EvE.var rfl))))

theorem ni_jpeg_header_trace_exs_info (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (hdr : JpegHdr) (hspec : jpegHeader size d = .ok hdr)
    (hsize4 : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (stF : JpegSt) (fuel : Nat)
    (H : WalkTraceLoopI bd ip size d ro m fuel 2 ({} : JpegSt) stF) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 0))) s' ∧
      s'.mem = m.upd ip blkF ∧ InfoMatches blkF stF ∧
      jpegHeader size d = .ok hdr := by
  classical
  obtain ⟨sL, blkF, hwalk, hmem, hroL, hspecLoop, hinfoF⟩ :=
    walk_body_success_exs_from_loop m bd ip size d ro hro hm hsl hlen hsize2
      ({} : JpegSt) stF fuel H
  obtain ⟨t,run,eq⟩ := header_from_walk m bd ip size d hm hsl hsize4 hd0 hd1 0 sL hwalk
  exact ⟨t,blkF,run,eq.trans hmem,hinfoF,hspec⟩

end NANO.C.Proofs.Trace
