/-
  Full marker-walk induction for `ni_jpeg_header_walk` (fid 53).

  Extends `NiJpegHeaderWalk3` with the remaining `loop1` branches (truncation,
  segment-length gate, encoding rejection, SOS, DQT/SOF/DHT/DRI dispatch and
  the `off += sdl` continuation).  A `WalkTrace` records the branch conditions,
  the callee refinements and the spec verdict; `walk_loop_exs` composes the
  generated body's statements right-nested, one `ExS.seq` step at a time.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Mono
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
import NANO.C.Proofs.NiJpegHeaderWalk3

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs.Full
open NANO NANO.C

abbrev U64MAX : Nat := 18446744073709551616

def is0 (bd ip size off : Nat) (m : Mem) (ro : Bool) : State :=
  ⟨(frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0]).upd 3 (.int u64 off), m, ro⟩

def stateAfterPrologue (bd ip size off : Nat) (m : Mem) (ro : Bool) (mk : Nat) : State :=
  let s0 := is0 bd ip size off m ro
  ⟨(s0.locals.upd 4 (.int u8 mk)).upd 3 (.int u64 (off + 1)), m, false⟩

def walkTailStmt : Stmt :=
  match Gen.ni_jpeg_header_walk_loop1 with
  | .loop body _ =>
      match body with
      | .ite _ b0 _ =>
          match b0 with
          | .seq _ b1 =>
              match b1 with
              | .seq _ b2 =>
                  match b2 with
                  | .seq _ b3 =>
                      match b3 with
                      | .seq _ t => t
                      | _ => .skip
                  | _ => .skip
              | _ => .skip
          | _ => .skip
      | _ => .skip
  | _ => .skip

def walkBranchStmt : Stmt := match Gen.ni_jpeg_header_walk_loop1 with
  | .loop (.ite _ b _) _ => b
  | _ => .skip

/-- A trace of one `loop1` iteration.  All relevant data is carried explicitly
    (no indexed family), so elimination never needs dependent transports. -/
inductive WalkTrace (bd ip size : Nat) (d : List UInt8) (ro : Bool)
    (m : Mem) (fuel off : Nat) (st : JpegSt) (code : Nat) where
  | step : ∀ (kind mk : Nat) (sEnd : State) (o : Outcome),
      off + 1 < size → byteAt d off = mk → mk ≠ 255 → 0 < fuel →
      (kind = 32 → size ≤ off) → (kind = 32 → mk = 217) →
      ExS Gen.prog (stateAfterPrologue bd ip size off m ro mk) walkTailStmt o sEnd →
      sEnd.mem = m → sEnd.ro = false →
      ((o = .normal ∧ code = 32 ∧ kind = 32) ∨ o = .ret (some (.int i32 code))) →
      jpegHeaderLoop fuel d size off st = .error code →
      WalkTrace bd ip size d ro m fuel off st code

theorem prologue_parts (m : Mem) (bd ip size off : Nat) (d : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (mk : Nat) (hlt : off + 1 < size) (hmark : byteAt d off = mk) (hmk255 : mk ≠ 255) :
    ∃ sFF sM : State,
      ExS Gen.prog (is0 bd ip size off m ro) Gen.ni_jpeg_header_walk_loop0 .normal sFF ∧
      sFF.locals = (is0 bd ip size off m ro).locals ∧ sFF.mem = m ∧ sFF.ro = false ∧
      ExS Gen.prog sFF NANO.C.Proofs.wGe .normal sFF ∧
      ExS Gen.prog sFF NANO.C.Proofs.wSetMarker .normal sM ∧
      sM = ⟨sFF.locals.upd 4 (.int u8 mk), m, false⟩ ∧
      ExS Gen.prog sM NANO.C.Proofs.wInc1 .normal
        (stateAfterPrologue bd ip size off m ro mk) ∧
      EvE Gen.prog (is0 bd ip size off m ro) NANO.C.Proofs.wGuardExpr (boolVal true) := by
  classical
  let s0 : State := is0 bd ip size off m ro
  have hguard : EvE Gen.prog s0 NANO.C.Proofs.wGuardExpr (boolVal true) :=
    NANO.C.Proofs.w_guard_ev s0 size off (by rfl) (by rfl) hoff3 true (decide_eq_true hlt)
  have hnotFF : ¬(off < size ∧ byteAt d off = 255) := by
    intro h; exact hmk255 (by simpa [hmark] using h.2)
  obtain ⟨sFF, hFF, hmFFeq, hroFF, hFFl⟩ :=
    NANO.C.Proofs.walk_ff_loop_exs m bd ip size d off (size + 1) ro hro hm hsl hlen (by omega)
      s0.locals (by rfl) (by rfl) (by rfl)
  have hmFF : sFF.mem bd = some d := by rw [hmFFeq]; exact hm
  have hFFself : sFF.locals = s0.locals := by
    rw [hFFl]
    simp [NANO.C.Proofs.jpegSkipFF_of_not d size off (size + 1) hnotFF]
    exact NANO.C.Proofs.locals_upd_self s0.locals 3 (.int u64 off) (by rfl)
  have hl3FF : sFF.locals 3 = some (.int u64 off) := by rw [hFFself]; rfl
  have hl1FF : sFF.locals 1 = some (.int u64 size) := by rw [hFFself]; rfl
  have hgeE : EvE Gen.prog sFF NANO.C.Proofs.wGeExpr (boolVal false) :=
    NANO.C.Proofs.w_ge_ev sFF size off hl3FF hl1FF false
      (decide_eq_false (by omega : ¬size ≤ off))
  have hGe : ExS Gen.prog sFF NANO.C.Proofs.wGe .normal sFF :=
    ExS.ite hgeE (truthy_boolVal false) ExS.skip
  have hp : EvE Gen.prog sFF (.index (.var 0) (.var 3) 1) (.ptr bd off) := by
    refine EvE.index (EvE.var (by rw [hFFself]; rfl : sFF.locals 0 = some (.ptr bd 0)))
      (EvE.var hl3FF) ?_
    simpa [ptrAddN] using
      (ptrAddN_ok (m := sFF.mem) (b := bd) (o := 0) (k := off) hmFF (by omega))
  have hb : EvE Gen.prog sFF
      (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 3) 1)) (.int u8 mk) := by
    have h := EvE.load hp (load_u8_at sFF.mem bd off d hmFF (by omega))
    simpa [hmark] using h
  let sM : State := ⟨sFF.locals.upd 4 (.int u8 mk), m, false⟩
  have hSet4 : ExS Gen.prog sFF NANO.C.Proofs.wSetMarker .normal sM := by
    dsimp [sM, NANO.C.Proofs.wSetMarker]
    simpa [sM, NANO.C.Proofs.wSetMarker, hmFFeq, hroFF] using (ExS.set hb)
  have hl3M : sM.locals 3 = some (.int u64 off) := by simp [sM, hFFself, s0, is0]
  have hinc1E : EvE Gen.prog sM NANO.C.Proofs.wInc1Expr (.int u64 (off + 1)) :=
    NANO.C.Proofs.w_inc1_ev sM off hl3M hoff3
  have hInc1 : ExS Gen.prog sM NANO.C.Proofs.wInc1 .normal
      (stateAfterPrologue bd ip size off m ro mk) := by
    dsimp [NANO.C.Proofs.wInc1, NANO.C.Proofs.wInc1Expr] at hinc1E ⊢
    simpa [stateAfterPrologue, is0, sM, hFFself, s0] using (ExS.set hinc1E)
  exact ⟨sFF, sM, hFF, hFFself, hmFFeq, hroFF, hGe, hSet4, rfl, hInc1, hguard⟩

theorem walk_loop_exs (m : Mem) (bd ip size off : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (hoff3 : off + 3 < U64MAX)
    (st : JpegSt) (fuel code : Nat)
    (H : WalkTrace bd ip size d ro m fuel off st code) :
    ∃ s' o, ExS Gen.prog (is0 bd ip size off m ro)
      Gen.ni_jpeg_header_walk_loop1 o s' ∧
      s'.mem = m ∧ s'.ro = false ∧
      ((o = .normal ∧ code = 32) ∨ o = .ret (some (.int i32 code))) ∧
      jpegHeaderLoop fuel d size off st = .error code := by
  rcases H with ⟨kind, mk, sEnd, o, hlt, hmark, hmk255,
    hf, hkindge, hkindeoi, htail, hmem, hroT, ho, hspec⟩
  by_cases hk32 : kind = 32
  · have htriv : size ≤ off ∨ byteAt d off = 217 := by
      by_cases hge : size ≤ off
      · exact Or.inl hge
      · exact Or.inr (by have := hkindeoi hk32; simpa [hmark] using this)
    rcases htriv with hge | heoi
    · obtain ⟨s', oo, hloop, hmem', hroF, hoo, hspec'⟩ :=
        NANO.C.Proofs.walk_loop_exs m bd ip size off d ro hro hm hsl hlen hoff3
          st fuel 32 (NANO.C.Proofs.WalkTrace.off_ge m fuel off st hge)
      have hcode32 : code = 32 := by
        have heq : (.error 32 : Except Nat JpegSt) = .error code := by rw [← hspec', hspec]
        simpa using heq.symm
      subst code
      exact ⟨s', oo, hloop, hmem', hroF, hoo, hspec'⟩
    · obtain ⟨s', oo, hloop, hmem', hroF, hoo, hspec'⟩ :=
        NANO.C.Proofs.walk_loop_exs m bd ip size off d ro hro hm hsl hlen hoff3
          st fuel 32 (NANO.C.Proofs.WalkTrace.eoi m fuel off st hlt heoi)
      have hcode32 : code = 32 := by
        have heq : (.error 32 : Except Nat JpegSt) = .error code := by rw [← hspec', hspec]
        simpa using heq.symm
      subst code
      exact ⟨s', oo, hloop, hmem', hroF, hoo, hspec'⟩
  · obtain ⟨sFF, sMloc, hFF, hFFl, hFFm, hFFro, hGe, hSet4, hMeq, hInc1, hguard⟩ :=
      prologue_parts m bd ip size off d ro hro hm hsl hlen hoff3 mk hlt hmark hmk255
    have htail' : ExS Gen.prog (stateAfterPrologue bd ip size off m ro mk) walkTailStmt o sEnd := by
      simpa [walkTailStmt, Gen.ni_jpeg_header_walk_loop1] using htail
    have hbody : ExS Gen.prog (is0 bd ip size off m ro) walkBranchStmt o sEnd :=
      ExS.seq hFF (ExS.seq hGe (ExS.seq hSet4 (ExS.seq hInc1 htail')))
    have hfull : ExS Gen.prog (is0 bd ip size off m ro) NANO.C.Proofs.walkOuterBody o sEnd := by
      dsimp [NANO.C.Proofs.walkOuterBody]
      exact ExS.ite hguard (truthy_boolVal true) hbody
    rcases ho with hoL | hoR
    · rcases hoL with ⟨hoN, hc32, hk⟩
      exfalso
      exact hk32 hk
    · subst o
      have hloop : ExS Gen.prog (is0 bd ip size off m ro) Gen.ni_jpeg_header_walk_loop1
          (.ret (some (.int i32 code))) sEnd := by
        dsimp [Gen.ni_jpeg_header_walk_loop1]
        exact ExS.loop_ret (by simpa [NANO.C.Proofs.walkOuterBody, Gen.ni_jpeg_header_walk_loop1] using hfull)
      exact ⟨sEnd, .ret (some (.int i32 code)), hloop, hmem, hroT, Or.inr rfl, hspec⟩

theorem ni_jpeg_header_walk_exs (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX)
    (H : WalkTrace bd ip size d ro m (size + 1) 2 ({} : JpegSt) 32) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 32))) s' ∧
      s'.mem = m ∧ s'.ro = false ∧ jpegHeaderLoop (size + 1) d size 2 {} = .error 32 := by
  obtain ⟨sL, o, hloop, hmF, hroF, ho, hspec⟩ :=
    walk_loop_exs m bd ip size 2 d ro hro hm hsl hlen (by norm_num [U64MAX])
      ({} : JpegSt) (size + 1) 32 H
  refine ⟨sL, ?_, hmF, hroF, by simpa using hspec⟩
  · dsimp [Gen.ni_jpeg_header_walk]
    rcases ho with ho | ho
    · rcases ho with ⟨hoN, _⟩
      subst o
      exact ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
        (ExS.seq (by simpa [is0] using hloop) (ExS.ret (EvE.const _)))
    · subst o
      exact ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
        (ExS.seq_ret (by simpa [is0] using hloop))

theorem ni_jpeg_header_exs (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (hsl : size ≤ d.length) (hlen : d.length < U64MAX)
    (hsize : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (H : WalkTrace bd ip size d ro m (size + 1) 2 ({} : JpegSt) 32)
    (hspecLoop : jpegHeaderLoop (size + 1) d size 2 {} = .error 32)
    (hspec : jpegHeader size d = .error 32) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, ro⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 32))) s' ∧
      s'.mem = m ∧ jpegHeader size d = .error 32 := by
  obtain ⟨sw, hwalk, hmemw, hrow, hspecW⟩ :=
    ni_jpeg_header_walk_exs m bd ip size d ro hro hm hsl hlen H
  exact ni_jpeg_header_of_walk_exs m bd ip size d hm hsl hlen hsize hd0 hd1 32 ro hro
    ⟨sw, by simpa [hro] using hwalk, hmemw, by simpa [hro] using hrow⟩ hspec

end NANO.C.Proofs.Full
