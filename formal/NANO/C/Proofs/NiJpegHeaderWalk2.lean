/-
  One iteration of the marker walk at an EOI marker (general offset).
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiGeometryTail

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 1500000

namespace NANO.C.Proofs
open NANO NANO.C

def walkBody : Stmt := match Gen.ni_jpeg_header_walk_loop1 with
  | .loop b _ => b
  | _ => .skip

theorem ni_jpeg_header_walk_eoi_at_exs (m : Mem) (bd infoPtr size : Nat)
    (d : List UInt8) (fuel : Nat)
    (hm : m bd = some d) (hlen : d.length < 18446744073709551616)
    (hsl : size ≤ d.length) (hsize64 : size < 18446744073709551616)
    (hofflen : (2 : Nat) ≤ d.length)
    (hsize4 : 3 < size) (hdoff : byteAt d (2 : Nat) = 217)
    (hfuel : 0 < fuel) (ro : Bool) (hro : ro = false) (st : JpegSt) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .int u64 size, .ptr infoPtr 0, .int u64 (2 : Nat)], m, ro⟩
      Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 32))) s' ∧
      s'.mem = m ∧ jpegHeaderLoop fuel d size (2 : Nat) st = .error 32 := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .int u64 size, .ptr infoPtr 0, .int u64 (2 : Nat)], m, ro⟩
  have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s0.locals 1 = some (.int u64 size) := rfl
  have hl2 : s0.locals 2 = some (.ptr infoPtr 0) := rfl
  have hl3 : s0.locals 3 = some (.int u64 (2 : Nat)) := rfl
  have hltTrue : EvE Gen.prog s0 (.bin .lt (some u64) (.var 3) (.var 1)) (boolVal true) :=
    EvE.bin (EvE.var hl3) (EvE.var hl1) (by rw [bin_u64_lt, decide_eq_true (by omega : (2 : Nat) < size)])
  have hffFalse : EvE Gen.prog s0
      (.bin .eq (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
        (.const (.int u32 255))) (boolVal false) := by
    have hp : EvE Gen.prog s0 (.index (.var 0) (.var 3) 1) (.ptr bd (2 : Nat)) := by
      refine EvE.index (EvE.var hl0) (EvE.var hl3) ?_
      simpa [ptrAddN] using (ptrAddN_ok (m := m) (b := bd) (o := 0) (k := (2 : Nat)) hm (by simpa using hofflen))
    have hb : EvE Gen.prog s0 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
        (.int u8 217) := by
      have h := EvE.load hp (load_u8_at m bd (2 : Nat) d hm (by omega))
      simpa [hdoff] using h
    have hc : EvE Gen.prog s0 (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
        (.int u32 217) := EvE.cast hb (by simp [evalCast, IntTy.modulus,
          show 217 < 4294967296 by omega])
    exact EvE.bin hc (EvE.const _) (by rw [bin_u32_eq]; norm_num)
  have hskip : ExS Gen.prog s0 Gen.ni_jpeg_header_walk_loop0 .normal s0 := by
    dsimp [Gen.ni_jpeg_header_walk_loop0]
    exact ExS.loop_brk (ExS.ite (EvE.land_true hltTrue (truthy_boolVal true)
      hffFalse (truthy_boolVal false)) (truthy_boolVal false) ExS.brk)
  have hgeFalse : EvE Gen.prog s0 (.bin .ge (some u64) (.var 3) (.var 1)) (boolVal false) :=
    EvE.bin (EvE.var hl3) (EvE.var hl1) (by rw [bin_u64_ge, decide_eq_false (by omega)])
  have hnotge : ExS Gen.prog s0
      (.ite (.bin .ge (some u64) (.var 3) (.var 1)) .brk .skip) .normal s0 :=
    ExS.ite hgeFalse (truthy_boolVal false) ExS.skip
  have hset4 : ExS Gen.prog s0
      (.set 4 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) .normal
      ⟨s0.locals.upd 4 (.int u8 217), m, ro⟩ := by
    have hp : EvE Gen.prog s0 (.index (.var 0) (.var 3) 1) (.ptr bd (2 : Nat)) := by
      refine EvE.index (EvE.var hl0) (EvE.var hl3) ?_
      simpa [ptrAddN] using (ptrAddN_ok (m := m) (b := bd) (o := 0) (k := (2 : Nat)) hm (by simpa using hofflen))
    have hb : EvE Gen.prog s0 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
        (.int u8 217) := by
      have h := EvE.load hp (load_u8_at m bd (2 : Nat) d hm (by omega))
      simpa [hdoff] using h
    exact ExS.set hb
  let s4 : State := ⟨s0.locals.upd 4 (.int u8 217), m, ro⟩
  have hl4s4 : s4.locals 4 = some (.int u8 217) := by
    simp [s4, frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hinc3 : ExS Gen.prog s4
      (.set 3 (.cast u64 (.bin .add (some u64) (.cast u64 (.var 3))
        (.cast u64 (.cast u64 (.const (.int u32 1))))))) .normal
      ⟨s4.locals.upd 3 (.int u64 ((2 : Nat) + 1)), m, ro⟩ := by
    apply ExS.set
    have hl3s4 : s4.locals 3 = some (.int u64 (2 : Nat)) := by
      simp [s4, s0, frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hc3 : EvE Gen.prog s4 (.cast u64 (.var 3)) (.int u64 (2 : Nat)) :=
      EvE.cast (EvE.var hl3s4) (by simp [evalCast, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : (2 : Nat) < 18446744073709551616)])
    have hc1a : EvE Gen.prog s4 (.cast u64 (.const (.int u32 1))) (.int u64 1) :=
      EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
    have hc1b : EvE Gen.prog s4 (.cast u64 (.cast u64 (.const (.int u32 1)))) (.int u64 1) :=
      EvE.cast hc1a (by simp [evalCast, IntTy.modulus,
        show 1 < 18446744073709551616 by omega])
    have hadd : EvE Gen.prog s4 (.bin .add (some u64) (.cast u64 (.var 3))
        (.cast u64 (.cast u64 (.const (.int u32 1))))) (.int u64 ((2 : Nat) + 1)) := by
      have h := EvE.bin hc3 hc1b (by rw [bin_u64_add (2 : Nat) 1]; omega)
      simpa using h
    exact EvE.cast hadd (by simp [evalCast, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : (2 : Nat) + 1 < 18446744073709551616)])
  let s5 : State := ⟨s4.locals.upd 3 (.int u64 ((2 : Nat) + 1)), m, ro⟩
  have hl4s5 : s5.locals 4 = some (.int u8 217) := by
    simp [s5, s4, frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hmarker5 : EvE Gen.prog s5
      (.bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 217))) (boolVal true) := by
    have hc : EvE Gen.prog s5 (.cast u32 (.var 4)) (.int u32 217) :=
      EvE.cast (EvE.var hl4s5) (by simp [evalCast, IntTy.modulus,
        show 217 < 4294967296 by omega])
    exact EvE.bin hc (EvE.const _) (by rw [bin_u32_eq]; norm_num)
  have hbrk : ExS Gen.prog s5
      (.ite (.bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 217))) .brk .skip)
      .brk s5 := ExS.ite hmarker5 (truthy_boolVal true) ExS.brk
  let s2 : State := ⟨s0.locals.upd 3 (.int u64 2), m, ro⟩
  have hs2eq : s2 = s0 := by
    dsimp [s2, s0]
    congr 1
    funext i
    by_cases hi : i = 3 <;> simp [hi, frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hl3s2 : s2.locals 3 = some (.int u64 2) := by
    simp [s2, frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hguard : EvE Gen.prog s2
      (.bin .lt (some u64)
        (.bin .add (some u64) (.var 3) (.cast u64 (.const (.int u32 1)))) (.var 1))
      (boolVal true) := by
    have hc1 : EvE Gen.prog s2 (.cast u64 (.const (.int u32 1))) (.int u64 1) :=
      EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
    have hadd2 : EvE Gen.prog s2
        (.bin .add (some u64) (.var 3) (.cast u64 (.const (.int u32 1)))) (.int u64 3) := by
      have h := EvE.bin (EvE.var hl3s2) hc1 (by rw [bin_u64_add 2 1]; omega)
      simpa using h
    exact EvE.bin hadd2 (EvE.var rfl) (by rw [bin_u64_lt, decide_eq_true hsize4])
  have hskip2 : ExS Gen.prog s2 Gen.ni_jpeg_header_walk_loop0 .normal s2 := by
    rwa [hs2eq]
  have hnotge2 : ExS Gen.prog s2
      (.ite (.bin .ge (some u64) (.var 3) (.var 1)) .brk .skip) .normal s2 := by
    rwa [hs2eq]
  have hset42 : ExS Gen.prog s2
      (.set 4 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))) .normal s4 := by
    rw [hs2eq]
    exact hset4
  refine ⟨s5, ?_, rfl, ?_⟩
  · dsimp [Gen.ni_jpeg_header_walk]
    exact ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
      (ExS.seq (ExS.loop_brk (by
        dsimp [walkBody]
        exact ExS.ite hguard (truthy_boolVal true)
          (ExS.seq hskip2 (ExS.seq hnotge2 (ExS.seq hset42
            (ExS.seq hinc3 (ExS.seq_brk hbrk))))))) (ExS.ret (EvE.const _)))
  · cases fuel with
    | zero => omega
    | succ f => simp [jpegHeaderLoop, jpegSkipFF, hdoff, hsize4]

end NANO.C.Proofs
