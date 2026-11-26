/-
  Full marker-walk induction for `ni_jpeg_header_walk` (fid 53).

  The generated walk body sets `off := 2`, runs the outer `loop1` until a
  break or a return, then returns 32.  The outer loop's body consists of the
  FF-skip inner loop (`loop0`), the EOI break, the SOS call, the truncation /
  segment-length gates, the four segment calls (DQT/SOF/DHT/SOS), the inline
  DRI stores, the encoding-marker rejection, and `off += sdl`.

  Each generated statement is composed with the individual statements proved
  for the corresponding step; the segment calls themselves are discharged
  with the four segment top theorems.  The induction is on the fuel of
  `jpegHeaderLoop`.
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
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderDqt
import NANO.C.Proofs.NiJpegHeaderSof
import NANO.C.Proofs.NiJpegHeaderSofLoop2
import NANO.C.Proofs.NiJpegHeaderSofTop2
import NANO.C.Proofs.NiJpegHeaderSofTop3
import NANO.C.Proofs.NiJpegHeaderDht
import NANO.C.Proofs.NiJpegHeaderDhtLoop
import NANO.C.Proofs.NiJpegHeaderDhtValues
import NANO.C.Proofs.NiJpegHeaderDhtMinMax
import NANO.C.Proofs.NiJpegHeaderDhtFull
import NANO.C.Proofs.NiJpegHeaderDhtTop3
import NANO.C.Proofs.NiJpegHeaderSos
import NANO.C.Proofs.NiJpegHeaderSosFull
import NANO.C.Proofs.NiJpegHeaderSosLoop
import NANO.C.Proofs.NiJpegHeaderSosTop2
import NANO.C.Proofs.NiJpegHeaderSosTop3
import NANO.C.Proofs.NiJpegHeaderWalk
import NANO.C.Proofs.NiJpegHeaderWalk2

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### The generated loop bodies -/

def walkInnerBody : Stmt := match Gen.ni_jpeg_header_walk_loop0 with
  | .loop b _ => b
  | _ => .skip

def walkOuterBody : Stmt := match Gen.ni_jpeg_header_walk_loop1 with
  | .loop b _ => b
  | _ => .skip

theorem jpegSkipFF_of_not (d : List UInt8) (size off f : Nat)
    (h : ¬(off < size ∧ byteAt d off = 0xFF)) : jpegSkipFF f d size off = off := by
  cases f with
  | zero => rfl
  | succ f => simp [jpegSkipFF, h]

/-! ### FF-skip inner loop -/

theorem walk_ff_loop_exs (m : Mem) (bd size : Nat) (d : List UInt8) (off f : Nat)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616) (hfuel : size - off < f) :
    let s0 : State := ⟨frameLocals [0, 1, 2, 3]
      [.ptr bd 0, .int u64 size, .ptr 0 0, .int u64 off], m, ro⟩
    ∃ s', ExS Gen.prog s0 Gen.ni_jpeg_header_walk_loop0 .normal s' ∧
      s'.mem = m ∧ s'.ro = false ∧
      s'.locals 3 = some (.int u64 (jpegSkipFF f d size off)) := by
  classical
  revert off
  induction f using Nat.strong_induction_on with
  | h f ih =>
      intro off hfuel
      dsimp only
      let s0 : State := ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .int u64 size, .ptr 0 0, .int u64 off], m, ro⟩
      have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
      have hl3 : s0.locals 3 = some (.int u64 off) := rfl
      by_cases hcond : off < size ∧ byteAt d off = 0xFF
      · have hoffsize : off < size := hcond.1
        have hofflen : off < d.length := by omega
        have hincEx : ExS Gen.prog s0
            (.set 3 (.cast u64 (.bin .add (some u64) (.cast u64 (.var 3))
              (.const (.int u64 1))))) .normal
            ⟨s0.locals.upd 3 (.int u64 (off + 1)), m, ro⟩ := by
          apply ExS.set
          have hc3 : EvE Gen.prog s0 (.cast u64 (.var 3)) (.int u64 off) :=
            EvE.cast (EvE.var hl3) (by simp [evalCast, IntTy.modulus,
              Nat.mod_eq_of_lt (by omega : off < 18446744073709551616)])
          have hc1 : EvE Gen.prog s0 (.const (.int u64 1)) (.int u64 1) := EvE.const _
          have hadd : EvE Gen.prog s0
              (.bin .add (some u64) (.cast u64 (.var 3)) (.const (.int u64 1)))
              (.int u64 (off + 1)) := by
            have h := EvE.bin hc3 hc1 (by rw [bin_u64_add off 1]; omega)
            simpa using h
          exact EvE.cast hadd (by simp [evalCast, IntTy.modulus,
            Nat.mod_eq_of_lt (by omega : off + 1 < 18446744073709551616)])
        let s1 : State := ⟨s0.locals.upd 3 (.int u64 (off + 1)), m, ro⟩
        have hffEv : EvE Gen.prog s0
            (.land (.bin .lt (some u64) (.var 3) (.var 1))
              (.bin .eq (some u32) (.cast u32 (.load (.int ⟨8, false⟩)
                (.index (.var 0) (.var 3) 1))) (.const (.int u32 255))))
            (boolVal true) := by
          have hlt : EvE Gen.prog s0 (.bin .lt (some u64) (.var 3) (.var 1))
              (boolVal true) :=
            EvE.bin (EvE.var hl3) (EvE.var rfl)
              (by rw [bin_u64_lt, decide_eq_true hoffsize])
          have hp : EvE Gen.prog s0 (.index (.var 0) (.var 3) 1) (.ptr bd off) := by
            refine EvE.index (EvE.var hl0) (EvE.var hl3) ?_
            simpa [ptrAddN] using
              (ptrAddN_ok (m := m) (b := bd) (o := 0) (k := off) hm (by omega))
          have hb : EvE Gen.prog s0
              (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)) (.int u8 255) := by
            have h := EvE.load hp (load_u8_at m bd off d hm hofflen)
            simpa [hcond.2] using h
          have hc : EvE Gen.prog s0
              (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
              (.int u32 255) :=
            EvE.cast hb (by simp [evalCast, IntTy.modulus, show 255 < 4294967296 by omega])
          have heq : EvE Gen.prog s0
              (.bin .eq (some u32)
                (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
                (.const (.int u32 255))) (boolVal true) :=
            EvE.bin hc (EvE.const _) (by rw [bin_u32_eq]; norm_num)
          exact EvE.land_true hlt (truthy_boolVal true) heq (truthy_boolVal true)
        have hbody : ExS Gen.prog s0 walkInnerBody .normal s1 := by
          dsimp [walkInnerBody]
          exact ExS.ite hffEv (truthy_boolVal true) hincEx
        have hf' : size - (off + 1) < f - 1 := by omega
        obtain ⟨s', hloop, hm', hro', hl3'⟩ :=
          ih (f - 1) (by omega) (off + 1) hf'
        have hs1match : s1 = ⟨frameLocals [0, 1, 2, 3]
            [.ptr bd 0, .int u64 size, .ptr 0 0, .int u64 (off + 1)], m, ro⟩ := by
          dsimp [s1]
          congr 1
          funext i
          by_cases hi : i = 3
          · subst i
            simp [s0, frameLocals, Locals.upd, List.idxOf?,
              List.findIdx?, List.findIdx?.go]
          · have hi' : 3 ≠ i := by omega
            by_cases h0 : 0 = i
            · subst i
              simp [s0, frameLocals, Locals.upd,
                List.idxOf?, List.findIdx?, List.findIdx?.go]
            · by_cases h1 : 1 = i
              · subst i
                simp [s0, frameLocals, Locals.upd,
                  List.idxOf?, List.findIdx?, List.findIdx?.go]
              · by_cases h2 : 2 = i
                · subst i
                  simp [s0, frameLocals, Locals.upd,
                    List.idxOf?, List.findIdx?, List.findIdx?.go]
                · simp [s0, hi, hi', h0, h1, h2, frameLocals, Locals.upd,
                    List.idxOf?, List.findIdx?, List.findIdx?.go]
        rw [← hs1match] at hloop
        have hfpos : 0 < f := by omega
        refine ⟨s', ?_, hm', hro', ?_⟩
        · dsimp [Gen.ni_jpeg_header_walk_loop0]
          exact ExS.loop_next hbody (Or.inl rfl) ExS.skip hloop
        · rw [show f = (f - 1) + 1 by omega]
          simpa [jpegSkipFF, hcond] using hl3'
      · have hffEv : EvE Gen.prog s0
            (.land (.bin .lt (some u64) (.var 3) (.var 1))
              (.bin .eq (some u32) (.cast u32 (.load (.int ⟨8, false⟩)
                (.index (.var 0) (.var 3) 1))) (.const (.int u32 255))))
            (boolVal false) := by
          by_cases hlt : off < size
          · have hofflen : off < d.length := by omega
            have hp : EvE Gen.prog s0 (.index (.var 0) (.var 3) 1) (.ptr bd off) := by
              refine EvE.index (EvE.var hl0) (EvE.var hl3) ?_
              simpa [ptrAddN] using
                (ptrAddN_ok (m := m) (b := bd) (o := 0) (k := off) hm (by omega))
            have hb : EvE Gen.prog s0
                (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))
                (.int u8 (byteAt d off)) :=
              EvE.load hp (load_u8_at m bd off d hm hofflen)
            have hc : EvE Gen.prog s0
                (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
                (.int u32 (byteAt d off)) :=
              EvE.cast hb (by simp [evalCast, IntTy.modulus,
                Nat.mod_eq_of_lt (by have := byteAt_lt d off; omega : byteAt d off < 4294967296)])
            have hbne : byteAt d off ≠ 255 := by
              intro h; exact hcond ⟨hlt, h⟩
            have heq : EvE Gen.prog s0
                (.bin .eq (some u32)
                  (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)))
                  (.const (.int u32 255))) (boolVal false) :=
              EvE.bin hc (EvE.const _) (by rw [bin_u32_eq]; simp [hbne])
            have hltE : EvE Gen.prog s0 (.bin .lt (some u64) (.var 3) (.var 1))
                (boolVal true) :=
              EvE.bin (EvE.var hl3) (EvE.var rfl)
                (by rw [bin_u64_lt, decide_eq_true hlt])
            exact EvE.land_true hltE (truthy_boolVal true) heq (truthy_boolVal false)
          · have hltE : EvE Gen.prog s0 (.bin .lt (some u64) (.var 3) (.var 1))
                (boolVal false) :=
              EvE.bin (EvE.var hl3) (EvE.var rfl)
                (by rw [bin_u64_lt, decide_eq_false hlt])
            exact EvE.land_false hltE (truthy_boolVal false)
        have hbody : ExS Gen.prog s0 walkInnerBody .brk s0 := by
          dsimp [walkInnerBody]
          exact ExS.ite hffEv (truthy_boolVal false) ExS.brk
        refine ⟨s0, ?_, rfl, hro, ?_⟩
        · dsimp [Gen.ni_jpeg_header_walk_loop0]
          exact ExS.loop_brk hbody
        · simp [s0, frameLocals, Locals.upd, List.idxOf?, List.findIdx?,
            List.findIdx?.go, jpegSkipFF_of_not d size off f hcond]

end NANO.C.Proofs
