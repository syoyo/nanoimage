/-
  Reusable top-level composition for `ni_jpeg_header` (fid 38).

  Once the marker-walk theorem supplies an ExS run of
  `ni_jpeg_header_walk` (fid 53) from the post-SOI state, this lemma lifts it
  through the SOI gate into an ExS run of `ni_jpeg_header`.  The spec verdict
  is carried as a hypothesis so the walk proof can be instantiated
  independently of its final shape.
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

theorem ni_jpeg_header_of_walk_exs (m : Mem) (bd infoPtr size : Nat) (d : List UInt8)
    (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (code : Nat) (ro : Bool) (hro : ro = false)
    (Hwalk : ∃ sw,
      ExS Gen.prog
        ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr infoPtr 0], m, false⟩
        Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 code))) sw ∧
      sw.mem = m ∧ sw.ro = false)
    (hspec : jpegHeader size d = .error code) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr infoPtr 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 code))) s' ∧
      s'.mem = m ∧ jpegHeader size d = .error code := by
  let s0 : State := ⟨frameLocals [0, 1, 2]
    [.ptr bd 0, .int u64 size, .ptr infoPtr 0], m, ro⟩
  have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s0.locals 1 = some (.int u64 size) := rfl
  have hl2 : s0.locals 2 = some (.ptr infoPtr 0) := rfl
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
    have hb : EvE Gen.prog s0 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))
        (.int u8 255) := by
      have hb' := EvE.load hp (load_u8_at m bd 0 d hm (by omega))
      simpa [hd0] using hb'
    exact EvE.cast hb (by simp [evalCast, IntTy.modulus,
      show 255 < 4294967296 by omega])
  have hld1 : EvE Gen.prog s0
      (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1)))
      (.int u32 216) := by
    have hp : EvE Gen.prog s0 (.index (.var 0) (.const (.int i32 1)) 1) (.ptr bd 1) := by
      refine EvE.index (EvE.var hl0) (EvE.const _) ?_
      simp [s0, ptrAdd, IntTy.toInt, hm, h1lt, hdne, show 1 + 1 ≤ d.length by omega]
    have hb : EvE Gen.prog s0 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))
        (.int u8 216) := by
      have hb' := EvE.load hp (load_u8_at m bd 1 d hm h1lt)
      simpa [hd1] using hb'
    exact EvE.cast hb (by simp [evalCast, IntTy.modulus,
      show 216 < 4294967296 by omega])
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
  obtain ⟨sw, hwalk, hmemw, hrow⟩ := Hwalk
  have hcall : ExS Gen.prog s0 (.call (some 3) 53 [(.var 0), (.var 1), (.var 2)]) .normal
      ⟨s0.locals.upd 3 (.int i32 code), sw.mem, ro⟩ := by
    exact ExS.call_dst (s' := sw) (v := .int i32 code)
      (EvArgs.cons (EvE.var hl0) (EvArgs.cons (EvE.var hl1) (EvArgs.cons (EvE.var hl2) EvArgs.nil)))
      (show Gen.prog 53 = some Gen.ni_jpeg_header_walk from rfl)
      (show Gen.ni_jpeg_header_walk.params.length = 3 from rfl)
      (by simpa [s0, hro, Gen.ni_jpeg_header_walk] using hwalk)
  refine ⟨⟨s0.locals.upd 3 (.int i32 code), sw.mem, ro⟩, ?_, ?_, hspec⟩
  · dsimp [Gen.ni_jpeg_header]
    exact ExS.seq hnoNull (ExS.seq
      (ExS.ite hgate (truthy_boolVal false) ExS.skip)
      (ExS.seq hcall (ExS.ret (EvE.var rfl))))
  · simpa [hmemw]

end NANO.C.Proofs
