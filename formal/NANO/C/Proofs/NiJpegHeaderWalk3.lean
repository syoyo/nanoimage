/-
  Marker-walk induction for `ni_jpeg_header_walk` (fid 53), covering the
  terminating branches of the outer `loop1`.

  The generated walk body sets `off := 2`, runs the outer `loop1` until a
  break or a return, then returns 32.  This module proves the FF-skip inner
  loop (`walk_ff_loop_exs`), the common iteration prologue
  (`walk_prologue_exs`), and the fuel-indexed `walk_loop_exs` for the two
  branches that terminate the walk with `NI_JPEG_ERR_NO_SCAN` (32): `off ≥
  size` and an EOI marker.  `ni_jpeg_header_walk_exs` lifts this to the whole
  walk body, and `ni_jpeg_header_exs` composes it with
  `ni_jpeg_header_of_walk_exs`.

  The remaining one-step branches (truncation, segment length, DQT/SOF/DHT/
  SOS dispatch, DRI, encoding-marker rejection and `off += sdl`) are not
  instantiated here; extending `WalkTrace` with their hypotheses is the
  remaining work for a fully general walk refinement.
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
set_option linter.unusedTactic false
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

theorem frameLocals_upd_eq (bd ip size off off' j : Nat) (hj : j ≠ 3) :
    (frameLocals [0, 1, 2, 3]
      [.ptr bd 0, .int u64 size, .ptr ip 0, .int u64 off]) j =
    (frameLocals [0, 1, 2, 3]
      [.ptr bd 0, .int u64 size, .ptr ip 0, .int u64 off']) j := by
  unfold frameLocals
  by_cases h0 : j = 0
  · subst j; rfl
  · by_cases h1 : j = 1
    · subst j; rfl
    · by_cases h2 : j = 2
      · subst j; rfl
      · have h0' : 0 ≠ j := by omega
        have h1' : 1 ≠ j := by omega
        have h2' : 2 ≠ j := by omega
        have h3' : 3 ≠ j := by omega
        simp [List.idxOf?, List.findIdx?, List.findIdx?.go, h0', h1', h2', h3']

theorem locals_upd_upd (l : Locals) (i : Nat) (v w : Val) :
    (l.upd i v).upd i w = l.upd i w := by
  funext j
  by_cases hj : j = i <;> simp [Locals.upd, hj]

theorem locals_upd_self (l : Locals) (i : Nat) (v : Val) (h : l i = some v) :
    l.upd i v = l := by
  funext j
  by_cases hj : j = i <;> simp [Locals.upd, hj, h]

theorem jpegSkipFF_of_not (d : List UInt8) (size off f : Nat)
    (h : ¬(off < size ∧ byteAt d off = 0xFF)) : jpegSkipFF f d size off = off := by
  cases f with
  | zero => rfl
  | succ f => simp [jpegSkipFF, h]

/-! ### FF-skip inner loop -/

theorem walk_ff_loop_exs (m : Mem) (bd ip size : Nat) (d : List UInt8) (off f : Nat)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616) (hfuel : size - off < f)
    (ls : Locals) (hl0i : ls 0 = some (.ptr bd 0)) (hl1i : ls 1 = some (.int u64 size))
    (hl3i : ls 3 = some (.int u64 off)) :
    let s0 : State := ⟨ls, m, ro⟩
    ∃ s', ExS Gen.prog s0 Gen.ni_jpeg_header_walk_loop0 .normal s' ∧
      s'.mem = m ∧ s'.ro = false ∧
      s'.locals = s0.locals.upd 3 (.int u64 (jpegSkipFF f d size off)) := by
  classical
  revert off ls
  induction f using Nat.strong_induction_on with
  | h f ih =>
      intro off hfuel ls hl0i hl1i hl3i
      dsimp only
      let s0 : State := ⟨ls, m, ro⟩
      have hl0 : s0.locals 0 = some (.ptr bd 0) := hl0i
      have hl1 : s0.locals 1 = some (.int u64 size) := hl1i
      have hl3 : s0.locals 3 = some (.int u64 off) := hl3i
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
            EvE.bin (EvE.var hl3) (EvE.var hl1)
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
        have hl0s1 : s1.locals 0 = some (.ptr bd 0) := by simpa [s1] using hl0
        have hl1s1 : s1.locals 1 = some (.int u64 size) := by simpa [s1] using hl1
        have hl3s1 : s1.locals 3 = some (.int u64 (off + 1)) := by simp [s1]
        obtain ⟨s', hloop, hm', hro', hl3'⟩ :=
          ih (f - 1) (by omega) (off + 1) hf' s1.locals hl0s1 hl1s1 hl3s1
        have hfpos : 0 < f := by omega
        refine ⟨s', ?_, hm', hro', ?_⟩
        · dsimp [Gen.ni_jpeg_header_walk_loop0]
          exact ExS.loop_next hbody (Or.inl rfl) ExS.skip hloop
        · rw [show f = (f - 1) + 1 by omega]
          simp only [jpegSkipFF, hcond, ite_true]
          simpa [s1, locals_upd_upd] using hl3'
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
              EvE.bin (EvE.var hl3) (EvE.var hl1)
                (by rw [bin_u64_lt, decide_eq_true hlt])
            exact EvE.land_true hltE (truthy_boolVal true) heq (truthy_boolVal false)
          · have hltE : EvE Gen.prog s0 (.bin .lt (some u64) (.var 3) (.var 1))
                (boolVal false) :=
              EvE.bin (EvE.var hl3) (EvE.var hl1)
                (by rw [bin_u64_lt, decide_eq_false hlt])
            exact EvE.land_false hltE (truthy_boolVal false)
        have hbody : ExS Gen.prog s0 walkInnerBody .brk s0 := by
          dsimp [walkInnerBody]
          exact ExS.ite hffEv (truthy_boolVal false) ExS.brk
        refine ⟨s0, ?_, rfl, hro, ?_⟩
        · dsimp [Gen.ni_jpeg_header_walk_loop0]
          exact ExS.loop_brk hbody
        · rw [jpegSkipFF_of_not d size off f hcond]
          exact (locals_upd_self ls 3 (.int u64 off) hl3i).symm


/-! ### Statement aliases matching the generated outer body -/

def wGe : Stmt := .ite (.bin .ge (some u64) (.var 3) (.var 1)) .brk .skip

def wSetMarker : Stmt :=
  .set 4 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1))

def wInc1 : Stmt :=
  .set 3 (.cast u64 (.bin .add (some u64) (.cast u64 (.var 3))
    (.cast u64 (.cast u64 (.const (.int u32 1))))))

def wEoi : Stmt :=
  .ite (.bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 217))) .brk .skip

def wSosCall : Stmt :=
  .seq (.call (some 5) 52 [(.var 0), (.var 1), (.var 2), (.var 3)])
    (.ret (some (.var 5)))

def wTrunc : Stmt :=
  .ite (.bin .gt (some u64)
    (.bin .add (some u64) (.var 3) (.cast u64 (.const (.int u32 2)))) (.var 1))
    (.ret (some (.const (.int i32 2)))) .skip

def wSetSegLen : Stmt := .set 6 (.call 3 [(.index (.var 0) (.var 3) 1)])

def wInc2 : Stmt :=
  .set 3 (.cast u64 (.bin .add (some u64) (.cast u64 (.var 3))
    (.cast u64 (.cast u64 (.const (.int u32 2))))))

def wBadLen : Stmt :=
  .ite (.lor (.bin .lt (some u32) (.cast u32 (.var 6)) (.const (.int u32 2)))
    (.bin .gt (some u64)
      (.bin .sub (some u64)
        (.bin .add (some u64) (.var 3) (.cast u64 (.var 6)))
        (.cast u64 (.const (.int u32 2)))) (.var 1)))
    (.ret (some (.const (.int i32 3)))) .skip

def wSetSdl : Stmt :=
  .set 7 (.bin .sub (some u64) (.cast u64 (.var 6))
    (.cast u64 (.const (.int u32 2))))

def wAddSdl : Stmt :=
  .set 3 (.cast u64 (.bin .add (some u64) (.cast u64 (.var 3)) (.cast u64 (.var 7))))

def wEnc : Stmt :=
  .ite (.lor (.land (.land (.land (.land
    (.bin .ge (some u32) (.cast u32 (.var 4)) (.const (.int u32 193)))
    (.bin .le (some u32) (.cast u32 (.var 4)) (.const (.int u32 207))))
    (.bin .ne (some u32) (.cast u32 (.var 4)) (.const (.int u32 196))))
    (.bin .ne (some u32) (.cast u32 (.var 4)) (.const (.int u32 200))))
    (.bin .ne (some u32) (.cast u32 (.var 4)) (.const (.int u32 204))))
    (.bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 194))))
    (.ret (some (.const (.int i32 31)))) .skip

/-! ### The per-iteration trace -/

inductive WalkTrace (bd ip size : Nat) (d : List UInt8) (ro : Bool) :
    Mem → Nat → Nat → JpegSt → Nat → Prop where
  | off_ge : ∀ (m : Mem) (fuel off : Nat) (st : JpegSt), size ≤ off →
      WalkTrace bd ip size d ro m fuel off st 32
  | eoi : ∀ (m : Mem) (fuel off : Nat) (st : JpegSt), off + 1 < size → byteAt d off = 217 →
      WalkTrace bd ip size d ro m fuel off st 32


/-! ### Expression evaluation helpers -/

def wGuardExpr : Expr :=
  .bin .lt (some u64) (.bin .add (some u64) (.var 3)
    (.cast u64 (.const (.int u32 1)))) (.var 1)

def wGeExpr : Expr := .bin .ge (some u64) (.var 3) (.var 1)

def wEoiExpr : Expr :=
  .bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 217))

def wSosExpr : Expr :=
  .bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 218))

def wTruncExpr : Expr :=
  .bin .gt (some u64) (.bin .add (some u64) (.var 3)
    (.cast u64 (.const (.int u32 2)))) (.var 1)

def wBadLenExpr : Expr :=
  .lor (.bin .lt (some u32) (.cast u32 (.var 6)) (.const (.int u32 2)))
    (.bin .gt (some u64)
      (.bin .sub (some u64) (.bin .add (some u64) (.var 3) (.cast u64 (.var 6)))
        (.cast u64 (.const (.int u32 2)))) (.var 1))

def wDqtExpr : Expr :=
  .bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 219))

def wSofExpr : Expr :=
  .bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 192))

def wDhtExpr : Expr :=
  .bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 196))

def wDriExpr : Expr :=
  .bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 221))

def wRcNeZeroExpr : Expr :=
  .bin .ne (some i32) (.var 8) (.const (.int i32 0))

def wInc1Expr : Expr :=
  .cast u64 (.bin .add (some u64) (.cast u64 (.var 3)) (.cast u64 (.cast u64 (.const (.int u32 1)))))

def wInc2Expr : Expr :=
  .cast u64 (.bin .add (some u64) (.cast u64 (.var 3)) (.cast u64 (.cast u64 (.const (.int u32 2)))))

def wAddSdlExpr : Expr :=
  .cast u64 (.bin .add (some u64) (.var 3) (.cast u64 (.var 7)))

theorem w_inc1_ev (s : State) (off : Nat)
    (hl3 : s.locals 3 = some (.int u64 off))
    (hoff3 : off + 3 < 18446744073709551616) :
    EvE Gen.prog s wInc1Expr (.int u64 (off + 1)) := by
  have hc1a : EvE Gen.prog s (.cast u64 (.const (.int u32 1))) (.int u64 1) :=
    EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
  have hc1 : EvE Gen.prog s (.cast u64 (.cast u64 (.const (.int u32 1)))) (.int u64 1) :=
    EvE.cast hc1a (show evalCast u64 (.int u64 1) = .ok (.int u64 1) from
      by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : off + 1 < 18446744073709551616)])
  have hc3 : EvE Gen.prog s (.cast u64 (.var 3)) (.int u64 off) :=
    EvE.cast (EvE.var hl3) (show evalCast u64 (.int u64 off) = .ok (.int u64 off) from
      by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : off < 18446744073709551616)])
  have h := EvE.bin hc3 hc1 (bin_u64_add off 1 (by omega))
  dsimp [wInc1Expr]
  exact EvE.cast h (show evalCast u64 (.int u64 (off+1)) = .ok (.int u64 (off+1)) from
    by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : off + 1 < 18446744073709551616)])

theorem w_inc2_ev (s : State) (off : Nat)
    (hl3 : s.locals 3 = some (.int u64 off))
    (hoff3 : off + 3 < 18446744073709551616) :
    EvE Gen.prog s wInc2Expr (.int u64 (off + 2)) := by
  have hc2a : EvE Gen.prog s (.cast u64 (.const (.int u32 2))) (.int u64 2) :=
    EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))
  have hc2 : EvE Gen.prog s (.cast u64 (.cast u64 (.const (.int u32 2)))) (.int u64 2) :=
    EvE.cast hc2a (show evalCast u64 (.int u64 2) = .ok (.int u64 2) from
      by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega)])
  have hc3 : EvE Gen.prog s (.cast u64 (.var 3)) (.int u64 off) :=
    EvE.cast (EvE.var hl3) (show evalCast u64 (.int u64 off) = .ok (.int u64 off) from
      by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : off < 18446744073709551616)])
  have h := EvE.bin hc3 hc2 (bin_u64_add off 2 (by omega))
  dsimp [wInc2Expr]
  exact EvE.cast h (show evalCast u64 (.int u64 (off+2)) = .ok (.int u64 (off+2)) from
    by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : off + 2 < 18446744073709551616)])

theorem w_addsdl_ev (s : State) (off sdl : Nat)
    (hl3 : s.locals 3 = some (.int u64 off)) (hl7 : s.locals 7 = some (.int u64 sdl))
    (hbound : off + sdl < 18446744073709551616) :
    EvE Gen.prog s wAddSdlExpr (.int u64 (off + sdl)) := by
  have hcs : EvE Gen.prog s (.cast u64 (.var 7)) (.int u64 sdl) :=
    EvE.cast (EvE.var hl7) (show evalCast u64 (.int u64 sdl) = .ok (.int u64 sdl) from
      by simp [evalCast, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : sdl < 18446744073709551616)])
  have h := EvE.bin (EvE.var hl3) hcs (bin_u64_add off sdl (by omega))
  dsimp [wAddSdlExpr]
  exact EvE.cast h (show evalCast u64 (.int u64 (off+sdl)) = .ok (.int u64 (off+sdl)) from
    by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega)])

theorem w_guard_ev (s : State) (size off : Nat)
    (hl3 : s.locals 3 = some (.int u64 off)) (hl1 : s.locals 1 = some (.int u64 size))
    (hoff3 : off + 3 < 18446744073709551616)
    (b : Bool) (h : decide (off + 1 < size) = b) :
    EvE Gen.prog s wGuardExpr (boolVal b) := by
  have hc1 : EvE Gen.prog s (.cast u64 (.const (.int u32 1))) (.int u64 1) :=
    EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
  have hadd : EvE Gen.prog s
      (.bin .add (some u64) (.var 3) (.cast u64 (.const (.int u32 1))))
      (.int u64 (off + 1)) := by
    have hb := EvE.bin (EvE.var hl3) hc1 (bin_u64_add off 1 (by omega))
    simpa using hb
  have hlt : EvE Gen.prog s wGuardExpr (boolVal (decide (off + 1 < size))) := by
    dsimp [wGuardExpr]
    exact EvE.bin hadd (EvE.var hl1) (by rw [bin_u64_lt])
  simpa [h] using hlt

theorem w_ge_ev (s : State) (size off : Nat)
    (hl3 : s.locals 3 = some (.int u64 off)) (hl1 : s.locals 1 = some (.int u64 size))
    (b : Bool) (h : decide (size ≤ off) = b) :
    EvE Gen.prog s wGeExpr (boolVal b) := by
  have hge : EvE Gen.prog s wGeExpr (boolVal (decide (size ≤ off))) := by
    dsimp [wGeExpr]
    exact EvE.bin (EvE.var hl3) (EvE.var hl1) (by rw [bin_u64_ge])
  simpa [h] using hge

theorem w_marker_ev (s : State) (mk : Nat)
    (hl4 : s.locals 4 = some (.int u8 mk)) (k : Nat) (hmk32 : mk < 4294967296)
    (b : Bool) (h : decide (mk = k) = b) :
    EvE Gen.prog s
      (.bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 k))) (boolVal b) := by
  have hc : EvE Gen.prog s (.cast u32 (.var 4)) (.int u32 mk) :=
    EvE.cast (EvE.var hl4) (by simp [evalCast, IntTy.modulus,
      Nat.mod_eq_of_lt hmk32])
  have heq : EvE Gen.prog s
      (.bin .eq (some u32) (.cast u32 (.var 4)) (.const (.int u32 k)))
      (boolVal (decide (mk = k))) :=
    EvE.bin hc (EvE.const _) (by rw [bin_u32_eq])
  simpa [h] using heq

theorem w_trunc_ev (s : State) (size off2 : Nat)
    (hl3 : s.locals 3 = some (.int u64 off2)) (hl1 : s.locals 1 = some (.int u64 size))
    (hoff2 : off2 + 2 < 18446744073709551616)
    (b : Bool) (h : decide (off2 + 2 > size) = b) :
    EvE Gen.prog s wTruncExpr (boolVal b) := by
  have hc2 : EvE Gen.prog s (.cast u64 (.const (.int u32 2))) (.int u64 2) :=
    EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))
  have hadd : EvE Gen.prog s
      (.bin .add (some u64) (.var 3) (.cast u64 (.const (.int u32 2))))
      (.int u64 (off2 + 2)) := by
    have hb := EvE.bin (EvE.var hl3) hc2 (bin_u64_add off2 2 (by omega))
    simpa using hb
  have hgt : EvE Gen.prog s wTruncExpr (boolVal (decide (off2 + 2 > size))) := by
    dsimp [wTruncExpr]
    exact EvE.bin hadd (EvE.var hl1) (by rw [bin_u64_gt])
  simpa [h] using hgt

theorem w_badlen_ev (s : State) (size segLen off : Nat)
    (hl3 : s.locals 3 = some (.int u64 (off + 2)))
    (hl1 : s.locals 1 = some (.int u64 size))
    (hl6 : s.locals 6 = some (.int u32 segLen))
    (hoffseg : off + 2 + segLen < 18446744073709551616) (hsegLen32 : segLen < 4294967296)
    (b : Bool) (h : decide (segLen < 2 ∨ off + 2 + segLen - 2 > size) = b) :
    EvE Gen.prog s wBadLenExpr (boolVal b) := by
  have hc2 : EvE Gen.prog s (.cast u64 (.const (.int u32 2))) (.int u64 2) :=
    EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))
  have hcsl : EvE Gen.prog s (.cast u64 (.var 6)) (.int u64 segLen) :=
    EvE.cast (EvE.var hl6) (u32_u64_cast segLen hsegLen32)
  have hadd : EvE Gen.prog s
      (.bin .add (some u64) (.var 3) (.cast u64 (.var 6)))
      (.int u64 (off + 2 + segLen)) := by
    have hb := EvE.bin (EvE.var hl3) hcsl (bin_u64_add (off+2) segLen (by omega))
    simpa using hb
  have hsub : EvE Gen.prog s
      (.bin .sub (some u64)
        (.bin .add (some u64) (.var 3) (.cast u64 (.var 6)))
        (.cast u64 (.const (.int u32 2)))) (.int u64 (off + 2 + segLen - 2)) := by
    exact EvE.bin hadd hc2 (by rw [bin_u64_sub]; omega)
  have hgt : EvE Gen.prog s
      (.bin .gt (some u64)
        (.bin .sub (some u64)
          (.bin .add (some u64) (.var 3) (.cast u64 (.var 6)))
          (.cast u64 (.const (.int u32 2)))) (.var 1))
      (boolVal (decide (off + 2 + segLen - 2 > size))) :=
    EvE.bin hsub (EvE.var hl1) (by rw [bin_u64_gt])
  have hlt : EvE Gen.prog s
      (.bin .lt (some u32) (.cast u32 (.var 6)) (.const (.int u32 2)))
      (boolVal (decide (segLen < 2))) :=
    EvE.bin (EvE.cast (EvE.var hl6)
      (show evalCast u32 (.int u32 segLen) = .ok (.int u32 segLen) from
        by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hsegLen32]))
      (EvE.const _) (by rw [bin_u32_ltu])
  by_cases hs : segLen < 2
  · rw [← h]
    simp [hs]
    have hltE : EvE Gen.prog s
        (.bin .lt (some u32) (.cast u32 (.var 6)) (.const (.int u32 2)))
        (boolVal true) := by
      rw [decide_eq_true hs] at hlt
      exact hlt
    dsimp [wBadLenExpr]
    exact EvE.lor_true (b := (.bin .gt (some u64)
      (.bin .sub (some u64) (.bin .add (some u64) (.var 3) (.cast u64 (.var 6)))
        (.cast u64 (.const (.int u32 2)))) (.var 1))) hltE (truthy_boolVal true)
  · rw [← h]
    simp [hs]
    have hltE : EvE Gen.prog s
        (.bin .lt (some u32) (.cast u32 (.var 6)) (.const (.int u32 2)))
        (boolVal false) := by
      rw [decide_eq_false hs] at hlt
      exact hlt
    have hres : EvE Gen.prog s wBadLenExpr
        (boolVal (decide (off + 2 + segLen - 2 > size))) := by
      dsimp [wBadLenExpr]
      exact EvE.lor_false hltE (truthy_boolVal false) hgt
        (truthy_boolVal (decide (off + 2 + segLen - 2 > size)))
    simpa using hres
/-! ### Common prologue of one `loop1` iteration -/

theorem walk_prologue_exs (m : Mem) (bd ip size off : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616) (hoff3 : off + 3 < 18446744073709551616)
    (mk : Nat) (hlt : off + 1 < size) (hmark : byteAt d off = mk) (hmk255 : mk ≠ 255) :
    let s0 : State := ⟨(frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0]).upd 3 (.int u64 off), m, ro⟩
    ∃ sN : State,
      ExS Gen.prog s0
        (.seq Gen.ni_jpeg_header_walk_loop0 (.seq wGe (.seq wSetMarker wInc1))) .normal sN ∧
      sN.locals 3 = some (.int u64 (off + 1)) ∧ sN.locals 4 = some (.int u8 mk) ∧
      sN.locals 1 = some (.int u64 size) ∧ sN.locals 0 = some (.ptr bd 0) ∧
      sN.locals 2 = some (.ptr ip 0) ∧ sN.mem = m ∧ sN.ro = false ∧
      EvE Gen.prog s0 wGuardExpr (boolVal true) := by
  dsimp only
  let s0 : State := ⟨(frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0]).upd 3 (.int u64 off), m, ro⟩
  have hguard : EvE Gen.prog s0 wGuardExpr (boolVal true) :=
    w_guard_ev s0 size off (by rfl) (by rfl) hoff3 true (decide_eq_true hlt)
  have hnotFF : ¬(off < size ∧ byteAt d off = 255) := by
    intro h; exact hmk255 (by simpa [hmark] using h.2)
  obtain ⟨sFF, hFF, hmFFeq, hroFF, hFFl⟩ :=
    walk_ff_loop_exs m bd ip size d off (size + 1) ro hro hm hsl hlen (by omega)
      s0.locals (by rfl) (by rfl) (by rfl)
  have hmFF : sFF.mem bd = some d := by rw [hmFFeq]; exact hm
  have hFFself : sFF.locals = s0.locals := by
    rw [hFFl]
    simp [jpegSkipFF_of_not d size off (size + 1) hnotFF]
    exact locals_upd_self s0.locals 3 (.int u64 off) (by rfl)
  have hl0FF : sFF.locals 0 = some (.ptr bd 0) := by rw [hFFself]; rfl
  have hl1FF : sFF.locals 1 = some (.int u64 size) := by rw [hFFself]; rfl
  have hl2FF : sFF.locals 2 = some (.ptr ip 0) := by rw [hFFself]; rfl
  have hl3FF : sFF.locals 3 = some (.int u64 off) := by rw [hFFself]; rfl
  have hgeE : EvE Gen.prog sFF wGeExpr (boolVal false) :=
    w_ge_ev sFF size off hl3FF hl1FF false (decide_eq_false (by omega : ¬size ≤ off))
  have hge : ExS Gen.prog sFF wGe .normal sFF :=
    ExS.ite hgeE (truthy_boolVal false) ExS.skip
  have hp : EvE Gen.prog sFF (.index (.var 0) (.var 3) 1) (.ptr bd off) := by
    refine EvE.index (EvE.var hl0FF) (EvE.var hl3FF) ?_
    simpa [ptrAddN] using
      (ptrAddN_ok (m := sFF.mem) (b := bd) (o := 0) (k := off) hmFF (by omega))
  have hb : EvE Gen.prog sFF
      (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)) (.int u8 mk) := by
    have h := EvE.load hp (load_u8_at sFF.mem bd off d hmFF (by omega))
    simpa [hmark] using h
  let sM : State := ⟨sFF.locals.upd 4 (.int u8 mk), sFF.mem, sFF.ro⟩
  have hset4 : ExS Gen.prog sFF wSetMarker .normal sM := by
    dsimp [sM, wSetMarker]
    exact ExS.set hb
  have hl3M : sM.locals 3 = some (.int u64 off) := by simpa [sM, hFFself] using hl3FF
  have hinc1E : EvE Gen.prog sM wInc1Expr (.int u64 (off + 1)) :=
    w_inc1_ev sM off hl3M hoff3
  let sN : State := ⟨sM.locals.upd 3 (.int u64 (off + 1)), sM.mem, sM.ro⟩
  have hinc1 : ExS Gen.prog sM wInc1 .normal sN := by
    dsimp [wInc1, sN]
    dsimp [wInc1Expr] at hinc1E
    exact ExS.set hinc1E
  refine ⟨sN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq (by simpa [hFFself] using hFF)
      (ExS.seq hge (ExS.seq hset4 hinc1))
  · simp [sN, sM, hFFself, s0]
  · simp [sN, sM]
  · simpa [sN, sM, hFFself, s0] using hl1FF
  · simpa [sN, sM, hFFself, s0] using hl0FF
  · simpa [sN, sM, hFFself, s0] using hl2FF
  · dsimp [sN, sM]
    rw [hmFFeq]
  · dsimp [sN, sM]
    exact hroFF
  · exact hguard

/-! ### One `loop1` iteration from a trace -/

theorem walk_loop_exs (m : Mem) (bd ip size off : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hoff3 : off + 3 < 18446744073709551616)
    (st : JpegSt) (fuel : Nat) (code : Nat)
    (H : WalkTrace bd ip size d ro m fuel off st code) :
    ∃ s' o, ExS Gen.prog
      ⟨(frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0]).upd 3 (.int u64 off), m, ro⟩
      Gen.ni_jpeg_header_walk_loop1 o s' ∧
      s'.mem = m ∧ s'.ro = false ∧
      ((o = .normal ∧ code = 32) ∨ o = .ret (some (.int i32 code))) ∧
      jpegHeaderLoop fuel d size off st = .error code := by
  induction H with
  | off_ge hge =>
      let s0 : State := ⟨(frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0]).upd 3 (.int u64 off), m, ro⟩
      have hl3 : s0.locals 3 = some (.int u64 off) := rfl
      have hl1 : s0.locals 1 = some (.int u64 size) := rfl
      have hguard : EvE Gen.prog s0 wGuardExpr (boolVal false) :=
        w_guard_ev s0 size off hl3 hl1 (by omega) false
          (decide_eq_false (by omega : ¬off + 1 < size))
      have hbody : ExS Gen.prog s0 walkOuterBody .brk s0 := by
        dsimp [walkOuterBody]
        exact ExS.ite hguard (truthy_boolVal false) ExS.brk
      refine ⟨s0, .normal, ?_, rfl, hro, Or.inl ⟨rfl, rfl⟩, ?_⟩
      · dsimp [Gen.ni_jpeg_header_walk_loop1]
        exact ExS.loop_brk hbody
      · cases fuel with
        | zero => simp [jpegHeaderLoop]
        | succ n =>
            have hguardF : ¬ off + 1 < size := by omega
            simp [jpegHeaderLoop, hguardF]
  | eoi hlt hmark =>
      let s0 : State := ⟨(frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0]).upd 3 (.int u64 off), m, ro⟩
      have hnotFF : ¬(off < size ∧ byteAt d off = 255) := by simp [hmark]
      obtain ⟨sFF, hFF, hmFFeq, hroFF, hFFl⟩ :=
        walk_ff_loop_exs m bd ip size d off (size + 1) ro hro hm hsl hlen (by omega)
          s0.locals (by rfl) (by rfl) (by rfl)
      have hmFF : sFF.mem bd = some d := by rw [hmFFeq]; exact hm
      have hFFself : sFF.locals = s0.locals := by
        rw [hFFl]
        simp [jpegSkipFF_of_not d size off (size + 1) hnotFF]
        exact locals_upd_self s0.locals 3 (.int u64 off) (by rfl)
      have hl0FF : sFF.locals 0 = some (.ptr bd 0) := by rw [hFFself]; rfl
      have hl1FF : sFF.locals 1 = some (.int u64 size) := by rw [hFFself]; rfl
      have hl2FF : sFF.locals 2 = some (.ptr ip 0) := by rw [hFFself]; rfl
      have hl3FF : sFF.locals 3 = some (.int u64 off) := by rw [hFFself]; rfl
      have hguard : EvE Gen.prog s0 wGuardExpr (boolVal true) :=
        w_guard_ev s0 size off (by rfl) (by rfl) (by omega) true
          (decide_eq_true hlt)
      have hgeE : EvE Gen.prog sFF wGeExpr (boolVal false) :=
        w_ge_ev sFF size off hl3FF hl1FF false
          (decide_eq_false (by omega : ¬size ≤ off))
      have hge : ExS Gen.prog sFF wGe .normal sFF :=
        ExS.ite hgeE (truthy_boolVal false) ExS.skip
      have hp : EvE Gen.prog sFF (.index (.var 0) (.var 3) 1) (.ptr bd off) := by
        refine EvE.index (EvE.var hl0FF) (EvE.var hl3FF) ?_
        simpa [ptrAddN] using (ptrAddN_ok (m := sFF.mem) (b := bd) (o := 0) (k := off) hmFF (by omega))
      have hb : EvE Gen.prog sFF
          (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)) (.int u8 217) := by
        have h := EvE.load hp (load_u8_at sFF.mem bd off d hmFF (by omega))
        simpa [hmark] using h
      let sM : State := ⟨sFF.locals.upd 4 (.int u8 217), sFF.mem, sFF.ro⟩
      have hset4 : ExS Gen.prog sFF wSetMarker .normal sM := by
        dsimp [sM, wSetMarker]
        exact ExS.set hb
      have hl3M : sM.locals 3 = some (.int u64 off) := by simpa [sM, hFFself] using hl3FF
      have hl4M : sM.locals 4 = some (.int u8 217) := by simp [sM]
      have hinc1E : EvE Gen.prog sM wInc1Expr (.int u64 (off + 1)) :=
        w_inc1_ev sM off hl3M (by omega)
      let sN : State := ⟨sM.locals.upd 3 (.int u64 (off + 1)), sM.mem, sM.ro⟩
      have hinc1 : ExS Gen.prog sM wInc1 .normal sN := by
        dsimp [wInc1, sN]
        dsimp [wInc1Expr] at hinc1E
        exact ExS.set hinc1E
      have hl4N : sN.locals 4 = some (.int u8 217) := by simp [sN, sM]
      have hEOI : EvE Gen.prog sN wEoiExpr (boolVal true) :=
        w_marker_ev sN 217 hl4N 217 (by omega) true (by norm_num)
      have hbrk : ExS Gen.prog sN wEoi .brk sN :=
        ExS.ite hEOI (truthy_boolVal true) ExS.brk
      have hseqFF : ExS Gen.prog s0 Gen.ni_jpeg_header_walk_loop0 .normal sFF := by
        simpa [hFFself] using hFF
      have hbody : ExS Gen.prog s0 walkOuterBody .brk sN := by
        dsimp [walkOuterBody, Gen.ni_jpeg_header_walk_loop1]
        exact ExS.ite hguard (truthy_boolVal true) (ExS.seq hseqFF
          (ExS.seq hge (ExS.seq hset4 (ExS.seq hinc1 (ExS.seq_brk hbrk)))))
      refine ⟨sN, .normal, ?_, ?_, ?_, Or.inl ⟨rfl, rfl⟩, ?_⟩
      · dsimp [Gen.ni_jpeg_header_walk_loop1]
        exact ExS.loop_brk hbody
      · dsimp [sN, sM]
        rw [hmFFeq]
      · dsimp [sN, sM]
        exact hroFF
      · cases fuel with
        | zero => simp [jpegHeaderLoop]
        | succ n =>
            simp [jpegHeaderLoop, jpegSkipFF_of_not d size off (size + 1) hnotFF,
              hlt, hmark]

/-! ### Top-level walk and header theorems -/

theorem ni_jpeg_header_walk_exs (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (H : WalkTrace bd ip size d ro m (size + 1) 2 ({} : JpegSt) 32) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 32))) s' ∧
      s'.mem = m ∧ s'.ro = false ∧ jpegHeaderLoop (size + 1) d size 2 {} = .error 32 := by
  obtain ⟨sL, o, hloop, hmF, hroF, ho, hspec⟩ :=
    walk_loop_exs m bd ip size 2 d ro hro hm (by omega) hlen (by omega)
      ({} : JpegSt) (size + 1) 32 H
  refine ⟨sL, ?_, hmF, hroF, by simpa using hspec⟩
  · dsimp [Gen.ni_jpeg_header_walk]
    rcases ho with ho | ho
    · rcases ho with ⟨hoN, _⟩
      subst o
      exact ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
        (ExS.seq (by simpa using hloop) (ExS.ret (EvE.const _)))
    · subst o
      exact ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
        (ExS.seq_ret (by simpa using hloop))

theorem ni_jpeg_header_exs (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (hsl : size ≤ d.length) (hlen : d.length < 18446744073709551616)
    (hsize : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (H : WalkTrace bd ip size d ro m (size + 1) 2 ({} : JpegSt) 32)
    (hspec : jpegHeader size d = .error 32) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 32))) s' ∧
      s'.mem = m ∧ jpegHeader size d = .error 32 := by
  obtain ⟨sw, hwalk, hmemw, hrow, hspecLoop⟩ :=
    ni_jpeg_header_walk_exs m bd ip size d ro hro hm hsl hlen H
  exact ni_jpeg_header_of_walk_exs m bd ip size d hm hsl hlen hsize hd0 hd1 32 ro hro
    ⟨sw, by simpa [hro] using hwalk, hmemw, by simpa [hro] using hrow⟩ hspec

end NANO.C.Proofs
