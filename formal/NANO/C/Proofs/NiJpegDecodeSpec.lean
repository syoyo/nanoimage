/-
  Loop-8 (MCU row) refinement for `ni_jpeg_decode_into` and the staged
  block-component adapter.

  The concrete per-MCU component loop is supplied as a single callback
  (`hMcuRun`).  M3-C will instantiate it from `NiJpegBlockRefine`; this module
  contains no bundle/provider hypotheses in its loop invariant and is staged
  so the final theorem can be closed without changing `JpegDecodeInv`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Mono
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeLoop8
import NANO.C.Proofs.NiJpegMcuRefine
import NANO.C.Proofs.NiJpegHeaderSpecOk
import NANO.C.Proofs.NiJpegSegMarker
import NANO.C.Proofs.NiJpegSosFields
import NANO.C.Proofs.NiJpegSosData
import NANO.C.Proofs.NiJpegSosGoC
import NANO.C.Proofs.NiJpegHeaderTrace
import NANO.C.Proofs.NiJpegGuardError

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C NANO.C.Proofs.StateInv


/-- Concrete loop-8 invariant: `kk` MCU rows have been completed. -/
structure JpegDecodeInv (ctx : JpegCtx) (kk : Nat) (out0 : List UInt8)
    (s : State) : Type where
  g : JpegGlobal ctx s
  hl20 : s.locals 20 = some (.int ⟨64, false⟩ kk)
  hout : s.mem ctx.p.outPtr = some out0
  houtlen : out0.length = ctx.st.width * ctx.st.channels * ctx.st.height
  hkkle : kk ≤ jpegMcuY ctx
  hheightpos : 0 < ctx.st.height

/-- Postcondition of the MCU-row loop. -/
structure JpegDecodeDone (ctx : JpegCtx) (outF : List UInt8) (s : State) : Prop where
  g : JpegGlobal ctx s
  hout : s.mem ctx.p.outPtr = some outF
  houtlen : outF.length = ctx.st.width * ctx.st.channels * ctx.st.height

/-- Loop-8 condition helper. -/
theorem jpegLoop8_cond (s : State) (kk mcuY : Nat)
    (hl20 : s.locals 20 = some (.int ⟨64, false⟩ kk))
    (hl18 : s.locals 18 = some (.int ⟨64, false⟩ mcuY)) :
    EvE Gen.prog s (loopCondOf loop8Body) (boolVal (decide (kk < mcuY))) := by
  dsimp [loopCondOf, loop8Body]
  exact EvE.bin (EvE.var hl20) (EvE.var hl18) (bin_u64_lt kk mcuY)


/-- Exact loop-8 induction, parameterized by the per-MCU component/block run. -/
theorem jpegDecodeLoop_exact (ctx : JpegCtx) (kk0 : Nat) (out0 : List UInt8)
    (s0 : State) (inv0 : JpegDecodeInv ctx kk0 out0 s0)
    (hMcuRun : ∀ (bx row : Nat) (out0 : List UInt8) (sA : State),
      bx < (ctx.st.width + ctx.st.maxH * 8 - 1) / (ctx.st.maxH * 8) →
      row < (ctx.st.height + ctx.st.maxV * 8 - 1) / (ctx.st.maxV * 8) →
      0 < ctx.st.height →
      sA.locals 21 = some (.int ⟨8, false⟩ 0) →
      JpegGlobal ctx sA →
      sA.locals 19 = some (.int ⟨64, false⟩ bx) →
      sA.locals 20 = some (.int ⟨64, false⟩ row) →
      sA.mem ctx.p.outPtr = some out0 →
      out0.length = ctx.st.width * ctx.st.channels * ctx.st.height →
      ∃ (dj1 : DJ) (sB : State),
        ExS Gen.prog sA Gen.ni_jpeg_decode_into_loop3 .normal sB ∧
        Nonempty (JpegRowInv ctx dj1 bx row 0 out0 (mcuSet40 sB))) :
    ∃ (outF : List UInt8) (sF : State),
      ExS Gen.prog s0 Gen.ni_jpeg_decode_into_loop8 .normal sF ∧
      JpegDecodeDone ctx outF sF := by
  let Motive : Nat → Prop := fun d =>
    ∀ (out0 : List UInt8) (kk : Nat) (s : State),
      kk + d = jpegMcuY ctx →
      JpegDecodeInv ctx kk out0 s →
      ∃ (outF : List UInt8) (sF : State),
        ExS Gen.prog s Gen.ni_jpeg_decode_into_loop8 .normal sF ∧
        JpegDecodeDone ctx outF sF
  have hmain : ∀ d, Motive d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro out0 kk s hkd inv
      have hmcuYle : jpegMcuY ctx ≤ ctx.st.height := by
        have hmcuHpos : 0 < ctx.st.maxV * 8 := by
          have := ctx.hLayout.maxV_pos; omega
        refine (Nat.div_le_iff_le_mul_add_pred hmcuHpos).2 ?_
        have hle : ctx.st.height ≤ ctx.st.maxV * 8 * ctx.st.height := by
          calc ctx.st.height = 1 * ctx.st.height := by ring
            _ ≤ ctx.st.maxV * 8 * ctx.st.height :=
              Nat.mul_le_mul_right _ (by have := ctx.hLayout.maxV_pos; omega)
        omega
      have hmcuY64 : jpegMcuY ctx < 18446744073709551616 := by
        have h32 := ctx.hInfoM.height32
        omega
      have hmcuX64 : (ctx.st.width + ctx.st.maxH * 8 - 1) / (ctx.st.maxH * 8) <
          18446744073709551616 := by
        have h32 := ctx.hInfoM.width32
        have hpos : 0 < ctx.st.maxH * 8 := by
          have := ctx.hLayout.maxH_pos; omega
        have hle : (ctx.st.width + ctx.st.maxH * 8 - 1) / (ctx.st.maxH * 8) ≤ ctx.st.width := by
          refine (Nat.div_le_iff_le_mul_add_pred hpos).2 ?_
          have h2 : ctx.st.width ≤ ctx.st.maxH * 8 * ctx.st.width := by
            calc ctx.st.width = 1 * ctx.st.width := by ring
              _ ≤ ctx.st.maxH * 8 * ctx.st.width := Nat.mul_le_mul_right _ (by
                have := ctx.hLayout.maxH_pos; omega)
          omega
        omega
      by_cases hd0 : d = 0
      · subst d
        have hkkeq : kk = jpegMcuY ctx := by omega
        have hcond : EvE Gen.prog s (loopCondOf loop8Body) (boolVal false) := by
          have hc := jpegLoop8_cond s kk (jpegMcuY ctx) inv.hl20 inv.g.hl18
          rw [show decide (kk < jpegMcuY ctx) = false by simp [hkkeq]] at hc
          exact hc
        have hbody : ExS Gen.prog s loop8Body .brk s := by
          rw [loop8Body_shape]
          exact ExS.ite hcond (truthy_boolVal false) ExS.brk
        have hloop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop8 .normal s := by
          rw [loop8_body_eq]
          exact ExS.loop_brk hbody
        exact ⟨out0, s, hloop, ⟨inv.g, inv.hout, inv.houtlen⟩⟩
      · have hklt : kk < jpegMcuY ctx := by omega
        have hcondTrue : EvE Gen.prog s (loopCondOf loop8Body) (boolVal true) := by
          have hc := jpegLoop8_cond s kk (jpegMcuY ctx) inv.hl20 inv.g.hl18
          simpa [hklt] using hc
        have hc64 : evalCast u64 (.int u32 0) = .ok (.int u64 0) :=
          u32_u64_cast 0 (by norm_num)
        let sA : State := { s with locals := s.locals.upd 19 (.int ⟨64, false⟩ 0) }
        have hSet19 : ExS Gen.prog s
            (.set 19 (.cast u64 (.const (.int u32 0)))) .normal sA := by
          apply ExS.set
          exact EvE.cast (loop5_ev_const_u32_zero s) hc64
        have hgA : JpegGlobal ctx sA := by
          have h := JpegGlobal.upd_locals ctx s inv.g 19 (.int ⟨64, false⟩ 0) (Or.inr (by omega))
          simpa [sA] using h
        have hl19A : sA.locals 19 = some (.int ⟨64, false⟩ 0) := by simp [sA]
        have hl20A : sA.locals 20 = some (.int ⟨64, false⟩ kk) := by
          simpa [sA, Locals.upd] using inv.hl20
        have houtA : sA.mem ctx.p.outPtr = some out0 := by simpa [sA] using inv.hout
        have hColInv : JpegColumnInv ctx 0 kk out0 sA :=
          ⟨hgA, hl19A, hl20A, houtA, inv.houtlen, hklt, inv.hheightpos⟩
        have hbx0le : 0 ≤ (ctx.st.width + ctx.st.maxH * 8 - 1) / (ctx.st.maxH * 8) :=
          Nat.zero_le _
        obtain ⟨outF, s2, hLoop7, hColDone⟩ :=
          jpegColumn_loop_exact ctx 0 kk out0 sA hColInv hbx0le hMcuRun
        have hThen : ExS Gen.prog s loop8Then .normal s2 := by
          simpa [loop8Then] using ExS.seq hSet19 hLoop7
        have hBody : ExS Gen.prog s loop8Body .normal s2 := by
          rw [loop8Body_shape]
          exact ExS.ite hcondTrue (truthy_boolVal true) hThen
        have hInc : ExS Gen.prog s2 loop8Step .normal
            { s2 with locals := s2.locals.upd 20 (.int ⟨64, false⟩ (kk + 1)) } := by
          apply loop8_inc_exs s2 kk hColDone.hl20
          omega
        let sNext := { s2 with locals := s2.locals.upd 20 (.int ⟨64, false⟩ (kk + 1)) }
        have hgNext : JpegGlobal ctx sNext := by
          have h := JpegGlobal.upd_locals ctx s2 hColDone.g 20
            (.int ⟨64, false⟩ (kk + 1)) (Or.inr (by omega))
          simpa [sNext] using h
        have houtNext : sNext.mem ctx.p.outPtr = some outF := by
          simpa [sNext, Locals.upd] using hColDone.hout
        have hInvNext : JpegDecodeInv ctx (kk + 1) outF sNext :=
          ⟨hgNext, by simp [sNext], houtNext, hColDone.houtlen, by omega, inv.hheightpos⟩
        have hkdnext : kk + 1 + (d - 1) = jpegMcuY ctx := by omega
        obtain ⟨outG, sF, hRec, hDone⟩ := ih (d - 1) (by omega) outF (kk + 1) sNext hkdnext hInvNext
        have hLoop : ExS Gen.prog s Gen.ni_jpeg_decode_into_loop8 .normal sF := by
          rw [loop8_body_eq]
          exact ExS.loop_next hBody (Or.inl rfl) hInc (by simpa [loop8_body_eq] using hRec)
        exact ⟨outG, sF, hLoop, hDone⟩
  have hkkle := inv0.hkkle
  exact hmain (jpegMcuY ctx - kk0) out0 kk0 s0 (by omega) inv0



/-- Adapter for the loop-8 theorem at the post-prologue entry state.  The
    prologue/header analysis and the concrete per-block component loop are
    supplied by the caller (`hMcuRun` is the block-refinement interface to be
    instantiated from M3-C); this lemma contains no bundle fields and no
    hypothesis about loop 8 itself. -/
theorem jpegDecodeInto_ok_inv_adapter (ctx : JpegCtx) (out0 : List UInt8)
    (s0 : State)
    (hg : JpegGlobal ctx s0)
    (hl20 : s0.locals 20 = some (.int ⟨64, false⟩ 0))
    (hout : s0.mem ctx.p.outPtr = some out0)
    (houtlen : out0.length = ctx.st.width * ctx.st.channels * ctx.st.height)
    (hheightpos : 0 < ctx.st.height)
    (hMcuRun : ∀ (bx row : Nat) (out0 : List UInt8) (sA : State),
      bx < (ctx.st.width + ctx.st.maxH * 8 - 1) / (ctx.st.maxH * 8) →
      row < (ctx.st.height + ctx.st.maxV * 8 - 1) / (ctx.st.maxV * 8) →
      0 < ctx.st.height →
      sA.locals 21 = some (.int ⟨8, false⟩ 0) →
      JpegGlobal ctx sA →
      sA.locals 19 = some (.int ⟨64, false⟩ bx) →
      sA.locals 20 = some (.int ⟨64, false⟩ row) →
      sA.mem ctx.p.outPtr = some out0 →
      out0.length = ctx.st.width * ctx.st.channels * ctx.st.height →
      ∃ (dj1 : DJ) (sB : State),
        ExS Gen.prog sA Gen.ni_jpeg_decode_into_loop3 .normal sB ∧
        Nonempty (JpegRowInv ctx dj1 bx row 0 out0 (mcuSet40 sB))) :
    ∃ (outF : List UInt8) (sF : State),
      ExS Gen.prog s0 Gen.ni_jpeg_decode_into_loop8 .normal sF ∧
      JpegDecodeDone ctx outF sF := by
  have hkkle : 0 ≤ jpegMcuY ctx := Nat.zero_le _
  exact jpegDecodeLoop_exact ctx 0 out0 s0
    ⟨hg, hl20, hout, houtlen, hkkle, hheightpos⟩ hMcuRun

/-! ## Header-layout construction from a successful header -/

structure SameSofCore (a b : JpegSt) : Prop where
  width : a.width = b.width
  height : a.height = b.height
  channels : a.channels = b.channels
  maxH : a.maxH = b.maxH
  maxV : a.maxV = b.maxV
  sofIds : a.sofIds = b.sofIds
  sofH : a.sofH = b.sofH
  sofV : a.sofV = b.sofV

namespace SameSofCore

theorem refl (a : JpegSt) : SameSofCore a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem trans {a b c : JpegSt} (h1 : SameSofCore a b) (h2 : SameSofCore b c) :
    SameSofCore a c :=
  ⟨h1.width.trans h2.width, h1.height.trans h2.height,
    h1.channels.trans h2.channels, h1.maxH.trans h2.maxH,
    h1.maxV.trans h2.maxV, h1.sofIds.trans h2.sofIds,
    h1.sofH.trans h2.sofH, h1.sofV.trans h2.sofV⟩

end SameSofCore

/-- Structural invariant maintained before the terminal SOS segment. -/
structure JpegSofInv (st : JpegSt) : Prop where
  maxH_pos : 0 < st.maxH
  maxH_le2 : st.maxH ≤ 2
  maxV_pos : 0 < st.maxV
  maxV_le2 : st.maxV ≤ 2
  width_lt : st.width < 65536
  height_lt : st.height < 65536
  sofH_len : st.sofH.length = st.sofIds.length
  sofV_len : st.sofV.length = st.sofIds.length
  sofIds_cases : st.sofIds = [] ∨ st.sofIds.length = 1 ∨ st.sofIds.length = 3
  channels_cases : st.channels = 0 ∨ st.channels = 1 ∨ st.channels = 3
  sofH_pos : ∀ j, j < st.sofIds.length → 0 < st.sofH.getD j 1
  sofH_le_max : ∀ j, j < st.sofIds.length → st.sofH.getD j 1 ≤ st.maxH
  sofH_le2 : ∀ j, j < st.sofIds.length → st.sofH.getD j 1 ≤ 2
  sofV_pos : ∀ j, j < st.sofIds.length → 0 < st.sofV.getD j 1
  sofV_le_max : ∀ j, j < st.sofIds.length → st.sofV.getD j 1 ≤ st.maxV
  sofV_le2 : ∀ j, j < st.sofIds.length → st.sofV.getD j 1 ≤ 2

theorem JpegSofInv.of_same {st st' : JpegSt} (h : JpegSofInv st)
    (hc : SameSofCore st st') : JpegSofInv st' := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩
  rcases hc with ⟨hwi,hhe,hch,hmh,hmv,hsi,hsh,hsv⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hmh]; exact h1
  · rw [← hmh]; exact h2
  · rw [← hmv]; exact h3
  · rw [← hmv]; exact h4
  · rw [← hwi]; exact h5
  · rw [← hhe]; exact h6
  · rw [← hsh, ← hsi]; exact h7
  · rw [← hsv, ← hsi]; exact h8
  · rw [← hsi]; exact h9
  · rw [← hch]; exact h10
  · intro j hj; rw [← hsi] at hj; rw [← hsh]; exact h11 j hj
  · intro j hj; rw [← hsi] at hj; rw [← hsh, ← hmh]; exact h12 j hj
  · intro j hj; rw [← hsi] at hj; rw [← hsh]; exact h13 j hj
  · intro j hj; rw [← hsi] at hj; rw [← hsv]; exact h14 j hj
  · intro j hj; rw [← hsi] at hj; rw [← hsv, ← hmv]; exact h15 j hj
  · intro j hj; rw [← hsi] at hj; rw [← hsv]; exact h16 j hj

theorem JpegSofInv.empty : JpegSofInv ({} : JpegSt) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

private theorem foldl_max_ge_init (l : List Nat) (a : Nat) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact le_trans (Nat.le_max_left a x) (ih (max a x))

private theorem foldl_max_le (l : List Nat) (a b : Nat) (ha : a ≤ b)
    (hl : ∀ x ∈ l, x ≤ b) : l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => simpa
  | cons x xs ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact max_le ha (hl x (by simp))
      · intro y hy; exact hl y (by simp [hy])

private theorem getD_le_foldl_max (l : List Nat) (j init : Nat)
    (hj : j < l.length) : l.getD j 0 ≤ l.foldl max init := by
  induction l generalizing j init with
  | nil => simp at hj
  | cons x xs ih =>
      cases j with
      | zero =>
          simp only [List.getD_cons_zero, List.foldl_cons]
          exact le_trans (Nat.le_max_right init x) (foldl_max_ge_init xs (max init x))
      | succ j =>
          simp only [List.getD_cons_succ, List.foldl_cons]
          apply ih
          simp at hj; omega

private theorem range_map_getD (n j : Nat) (f : Nat → Nat) (hj : j < n) :
    ((List.range n).map f).getD j 0 = f j := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, hj]

private theorem jpegDQT_go_succ_eq (d : List UInt8) (sdl off n p : Nat) (st : JpegSt) :
    jpegDQT.go d sdl off (n + 1) p st =
      (if p < sdl then
        if p + 1 > sdl then .error 18
        else
          let info := byteAt d (off + p)
          let prec := info / 16
          let tid := info % 16
          if tid > 3 ∨ prec ≠ 0 then .error 19
          else if p + 1 + 64 > sdl then .error 20
          else
            let vals := (List.range 64).map (fun i => byteAt d (off + p + 1 + i))
            let st := { st with quant := st.quant.set tid vals }
            let st := { st with haveQuant := st.haveQuant.set tid true }
            jpegDQT.go d sdl off n (p + 1 + 64) st
      else .ok st) := rfl

private theorem jpegDHT_go_succ_eq (d : List UInt8) (sdl off n p : Nat) (st : JpegSt) :
    jpegDHT.go d sdl off (n + 1) p st =
      (if p < sdl then
        if p + 17 > sdl then .error 25
        else
          let info := byteAt d (off + p)
          let cls := info / 16
          let id := info % 16
          if id > 3 ∨ cls > 1 then .error 26
          else
            let bits := (List.range 16).map (fun i => byteAt d (off + p + 1 + i))
            let count := bits.foldl (fun a b => a + b) 0
            if count = 0 ∨ count > 256 then .error 27
            else if p + 17 + count > sdl then .error 28
            else
              let vals := (List.range count).map (fun i => byteAt d (off + p + 17 + i))
              let idx := cls * 4 + id
              let st := { st with huffBits := st.huffBits.set idx bits }
              let st := { st with huffVals := st.huffVals.set idx vals }
              let st := { st with haveHuff := st.haveHuff.set idx true }
              jpegDHT.go d sdl off n (p + 17 + count) st
      else .ok st) := rfl

private theorem jpegDQT_go_sameSofCore (d : List UInt8) (sdl off : Nat) :
    ∀ (n p : Nat) (st stF : JpegSt),
      jpegDQT.go d sdl off n p st = .ok stF → SameSofCore st stF := by
  intro n
  induction n with
  | zero =>
      intro p st stF h
      simp only [jpegDQT.go, Except.ok.injEq] at h
      subst stF
      exact SameSofCore.refl st
  | succ n ih =>
      intro p st stF h
      rw [jpegDQT_go_succ_eq] at h
      by_cases hp : p < sdl
      · rw [if_pos hp] at h
        by_cases hp1 : p + 1 > sdl
        · rw [if_pos hp1] at h; simp at h
        rw [if_neg hp1] at h
        dsimp only at h
        set info := byteAt d (off + p)
        set prec := info / 16
        set tid := info % 16
        by_cases hbad : tid > 3 ∨ prec ≠ 0
        · rw [if_pos hbad] at h; simp at h
        rw [if_neg hbad] at h
        by_cases hp2 : p + 1 + 64 > sdl
        · rw [if_pos hp2] at h; simp at h
        rw [if_neg hp2] at h
        set vals := (List.range 64).map (fun i => byteAt d (off + p + 1 + i))
        set st1 : JpegSt := { st with quant := st.quant.set tid vals }
        set st2 : JpegSt := { st1 with haveQuant := st1.haveQuant.set tid true }
        change jpegDQT.go d sdl off n (p + 1 + 64) st2 = .ok stF at h
        have hst2 : SameSofCore st st2 := by
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact SameSofCore.trans hst2 (ih (p + 1 + 64) st2 stF h)
      · rw [if_neg hp] at h
        simp only [Except.ok.injEq] at h
        subst stF
        exact SameSofCore.refl st

private theorem jpegDQT_sameSofCore (d : List UInt8) (sdl off : Nat)
    (st stF : JpegSt) (h : jpegDQT d sdl off st = .ok stF) :
    SameSofCore st stF :=
  jpegDQT_go_sameSofCore d sdl off (sdl + 1) 0 st stF h

private theorem jpegDHT_go_sameSofCore (d : List UInt8) (sdl off : Nat) :
    ∀ (n p : Nat) (st stF : JpegSt),
      jpegDHT.go d sdl off n p st = .ok stF → SameSofCore st stF := by
  intro n
  induction n with
  | zero =>
      intro p st stF h
      simp only [jpegDHT.go, Except.ok.injEq] at h
      subst stF
      exact SameSofCore.refl st
  | succ n ih =>
      intro p st stF h
      rw [jpegDHT_go_succ_eq] at h
      by_cases hp : p < sdl
      · rw [if_pos hp] at h
        by_cases hp1 : p + 17 > sdl
        · rw [if_pos hp1] at h; simp at h
        rw [if_neg hp1] at h
        dsimp only at h
        set info := byteAt d (off + p)
        set cls := info / 16
        set id := info % 16
        by_cases hbad : id > 3 ∨ cls > 1
        · rw [if_pos hbad] at h; simp at h
        rw [if_neg hbad] at h
        set bits := (List.range 16).map (fun i => byteAt d (off + p + 1 + i))
        set count := bits.foldl (fun a b => a + b) 0
        by_cases hc0 : count = 0 ∨ count > 256
        · rw [if_pos hc0] at h; simp at h
        rw [if_neg hc0] at h
        by_cases hp2 : p + 17 + count > sdl
        · rw [if_pos hp2] at h; simp at h
        rw [if_neg hp2] at h
        set vals := (List.range count).map (fun i => byteAt d (off + p + 17 + i))
        set idx := cls * 4 + id
        set st1 : JpegSt := { st with huffBits := st.huffBits.set idx bits }
        set st2 : JpegSt := { st1 with huffVals := st1.huffVals.set idx vals }
        set st3 : JpegSt := { st2 with haveHuff := st2.haveHuff.set idx true }
        change jpegDHT.go d sdl off n (p + 17 + count) st3 = .ok stF at h
        have hst3 : SameSofCore st st3 := by
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact SameSofCore.trans hst3 (ih (p + 17 + count) st3 stF h)
      · rw [if_neg hp] at h
        simp only [Except.ok.injEq] at h
        subst stF
        exact SameSofCore.refl st

private theorem jpegDHT_sameSofCore (d : List UInt8) (sdl off : Nat)
    (st stF : JpegSt) (h : jpegDHT d sdl off st = .ok stF) :
    SameSofCore st stF :=
  jpegDHT_go_sameSofCore d sdl off (sdl + 1) 0 st stF h

private theorem jpegSeg_sof_facts (d : List UInt8) (size off : Nat)
    (st st' : JpegSt) (noff : Nat)
    (hseg : jpegSeg d size 192 off st = .ok (st', noff)) :
    (byteAt d (off + 7) = 1 ∨ byteAt d (off + 7) = 3) ∧
    (∀ i, i < byteAt d (off + 7) →
      let h := byteAt d (off + 2 + 7 + i * 3) / 16
      let v := byteAt d (off + 2 + 7 + i * 3) % 16
      1 ≤ h ∧ h ≤ 2 ∧ 1 ≤ v ∧ v ≤ 2) := by
  obtain ⟨hsz, hseg2, hbound⟩ := SegMarker.jpegSeg_gates d size 192 off st st' noff hseg
  unfold jpegSeg at hseg
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure,
    Except.pure] at hseg
  rw [if_neg (by omega), if_neg (by omega)] at hseg
  rw [if_neg (by omega : (192 : Nat) ≠ 219)] at hseg
  rw [if_neg (by omega : (192 : Nat) ≠ 196)] at hseg
  rw [if_neg (by omega : (192 : Nat) ≠ 221)] at hseg
  simp only [if_true] at hseg
  by_cases h1 : rd16be d off - 2 < 6
  · rw [if_pos h1] at hseg; exact absurd hseg (by simp)
  rw [if_neg h1] at hseg
  by_cases h2 : byteAt d (off + 2) ≠ 8 ∨ rd16be d (off + 2 + 3) = 0 ∨ rd16be d (off + 2 + 1) = 0
  · rw [if_pos h2] at hseg; exact absurd hseg (by simp)
  rw [if_neg h2] at hseg
  by_cases h3 : byteAt d (off + 2 + 5) ≠ 1 ∧ byteAt d (off + 2 + 5) ≠ 3
  · rw [if_pos h3] at hseg; exact absurd hseg (by simp)
  rw [if_neg h3] at hseg
  by_cases h4 : rd16be d off - 2 < 6 + 3 * byteAt d (off + 2 + 5)
  · rw [if_pos h4] at hseg; exact absurd hseg (by simp)
  rw [if_neg h4] at hseg
  by_cases h5 : (List.range (byteAt d (off + 2 + 5))).any (fun i =>
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 8 + j * 3))).getD i 0 > 3 ∨
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 7 + j * 3) / 16)).getD i 0 = 0 ∨
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 7 + j * 3) % 16)).getD i 0 = 0 ∨
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 7 + j * 3) / 16)).getD i 0 > 2 ∨
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 7 + j * 3) % 16)).getD i 0 > 2)
  · rw [if_pos h5] at hseg; exact absurd hseg (by simp)
  rw [if_neg h5] at hseg
  have hcompEq : off + 2 + 5 = off + 7 := by omega
  have hn13 : byteAt d (off + 7) = 1 ∨ byteAt d (off + 7) = 3 := by
    have hn13' : byteAt d (off + 2 + 5) = 1 ∨ byteAt d (off + 2 + 5) = 3 := by
      by_contra hh
      push_neg at hh
      exact h3 hh
    simpa [hcompEq] using hn13'
  refine ⟨hn13, ?_⟩
  intro i hi
  have hi2 : i < byteAt d (off + 2 + 5) := by simpa [hcompEq] using hi
  have hval : (List.range (byteAt d (off + 2 + 5))).any (fun i =>
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 8 + j * 3))).getD i 0 > 3 ∨
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 7 + j * 3) / 16)).getD i 0 = 0 ∨
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 7 + j * 3) % 16)).getD i 0 = 0 ∨
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 7 + j * 3) / 16)).getD i 0 > 2 ∨
      ((List.range (byteAt d (off + 2 + 5))).map (fun j =>
        byteAt d (off + 2 + 7 + j * 3) % 16)).getD i 0 > 2) = false :=
    Bool.eq_false_iff.mpr h5
  have hnone := (List.any_eq_false.mp hval) i (List.mem_range.mpr hi2)
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hi2] at hnone
  omega

private theorem jpegSeg_sof_inv (d : List UInt8) (size off : Nat)
    (st st' : JpegSt) (noff : Nat) (hpre : JpegSofInv st)
    (hseg : jpegSeg d size 192 off st = .ok (st', noff)) :
    JpegSofInv st' := by
  have hst := (SegMarker.jpegSeg_sof_ok d size off st st' noff hseg).1
  obtain ⟨hn13, hvals⟩ := jpegSeg_sof_facts d size off st st' noff hseg
  let ncomp := byteAt d (off + 7)
  let hs : List Nat := (List.range ncomp).map
    (fun i => byteAt d (off + 2 + 7 + i * 3) / 16)
  let vs : List Nat := (List.range ncomp).map
    (fun i => byteAt d (off + 2 + 7 + i * 3) % 16)
  have hids : st'.sofIds = (List.range ncomp).map
      (fun i => byteAt d (off + 2 + 6 + i * 3)) := by rw [hst]
  have hH : st'.sofH = hs := by rw [hst]
  have hV : st'.sofV = vs := by rw [hst]
  have hmh : st'.maxH = hs.foldl max 1 := by rw [hst]
  have hmv : st'.maxV = vs.foldl max 1 := by rw [hst]
  have hlenIds : st'.sofIds.length = ncomp := by rw [hids]; simp [ncomp]
  have hhsBound : ∀ x ∈ hs, x ≤ 2 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hi' : i < ncomp := by simpa using List.mem_range.mp hi
    exact (hvals i hi').2.1
  have hvsBound : ∀ x ∈ vs, x ≤ 2 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hi' : i < ncomp := by simpa using List.mem_range.mp hi
    exact (hvals i hi').2.2.2
  have hposH : ∀ j, j < st'.sofIds.length → 0 < st'.sofH.getD j 1 := by
    intro j hj
    rw [hids] at hj
    have hj' : j < ncomp := by simpa using hj
    have hget : ((List.range ncomp).map
        (fun i => byteAt d (off + 2 + 7 + i * 3) / 16)).getD j 1 = hs.getD j 1 := by rfl
    rw [hH]
    have hval := (hvals j hj').1
    have hget2 : hs.getD j 1 = hs.getD j 0 := by
      simp only [hs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
      simp [hj']
    have hget3 : hs.getD j 0 = byteAt d (off + 2 + 7 + j * 3) / 16 := by
      simpa [hs] using range_map_getD ncomp j
        (fun i => byteAt d (off + 2 + 7 + i * 3) / 16) hj'
    rw [hget2, hget3]
    exact hval
  have hleHmax : ∀ j, j < st'.sofIds.length →
      st'.sofH.getD j 1 ≤ st'.maxH := by
    intro j hj
    rw [hids] at hj
    have hj' : j < ncomp := by simpa using hj
    rw [hH, hmh]
    have hget : hs.getD j 1 = hs.getD j 0 := by
      simp only [hs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
      simp [hj']
    rw [hget]
    apply getD_le_foldl_max
    simpa [hs] using hj'
  have hleH2 : ∀ j, j < st'.sofIds.length → st'.sofH.getD j 1 ≤ 2 := by
    intro j hj
    rw [hids] at hj
    have hj' : j < ncomp := by simpa using hj
    rw [hH]
    have hget : hs.getD j 1 = hs.getD j 0 := by
      simp only [hs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
      simp [hj']
    rw [hget, range_map_getD ncomp j _ hj']
    exact (hvals j hj').2.1
  have hposV : ∀ j, j < st'.sofIds.length → 0 < st'.sofV.getD j 1 := by
    intro j hj
    rw [hids] at hj
    have hj' : j < ncomp := by simpa using hj
    rw [hV]
    have hget2 : vs.getD j 1 = vs.getD j 0 := by
      simp only [vs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
      simp [hj']
    have hget3 : vs.getD j 0 = byteAt d (off + 2 + 7 + j * 3) % 16 := by
      simpa [vs] using range_map_getD ncomp j
        (fun i => byteAt d (off + 2 + 7 + i * 3) % 16) hj'
    rw [hget2, hget3]
    exact (hvals j hj').2.2.1
  have hleVmax : ∀ j, j < st'.sofIds.length →
      st'.sofV.getD j 1 ≤ st'.maxV := by
    intro j hj
    rw [hids] at hj
    have hj' : j < ncomp := by simpa using hj
    rw [hV, hmv]
    have hget : vs.getD j 1 = vs.getD j 0 := by
      simp only [vs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
      simp [hj']
    rw [hget]
    apply getD_le_foldl_max
    simpa [vs] using hj'
  have hleV2 : ∀ j, j < st'.sofIds.length → st'.sofV.getD j 1 ≤ 2 := by
    intro j hj
    rw [hids] at hj
    have hj' : j < ncomp := by simpa using hj
    rw [hV]
    have hget : vs.getD j 1 = vs.getD j 0 := by
      simp only [vs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
      simp [hj']
    rw [hget, range_map_getD ncomp j _ hj']
    exact (hvals j hj').2.2.2
  have hchannels : st'.channels = 0 ∨ st'.channels = 1 ∨ st'.channels = 3 := by
    rw [hst]
    by_cases hc0 : st.channels = 0
    · simp [hc0, hn13]
    · rcases hpre.channels_cases with h | h | h
      · exact absurd h hc0
      · simp [hc0, h]
      · simp [hc0, h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hchannels,
    hposH, hleHmax, hleH2, hposV, hleVmax, hleV2⟩
  · rw [hmh]; exact foldl_max_ge_init hs 1
  · rw [hmh]; exact foldl_max_le hs 1 2 (by norm_num) hhsBound
  · rw [hmv]; exact foldl_max_ge_init vs 1
  · rw [hmv]; exact foldl_max_le vs 1 2 (by norm_num) hvsBound
  · rw [hst]; exact rd16be_lt d (off + 5)
  · rw [hst]; exact rd16be_lt d (off + 3)
  · rw [hH, hlenIds]; simp [hs, ncomp]
  · rw [hV, hlenIds]; simp [vs, ncomp]
  · rw [hids]
    simp only [List.length_map, List.length_range]
    right
    rcases hn13 with h | h
    · left; simpa [ncomp] using h
    · right; simpa [ncomp] using h

private theorem jpegSeg_sameSofCore_of_ne192 (d : List UInt8) (size off mk : Nat)
    (st st' : JpegSt) (noff : Nat)
    (hseg : jpegSeg d size mk off st = .ok (st', noff)) (hmk192 : mk ≠ 192) :
    SameSofCore st st' := by
  by_cases h219 : mk = 219
  · subst mk
    obtain ⟨stD, hdqt, hst, hnoff⟩ := SegMarker.jpegSeg_dqt_ok d size off st st' noff hseg
    rw [hst]
    exact jpegDQT_sameSofCore d _ _ st stD hdqt
  · by_cases h196 : mk = 196
    · subst mk
      obtain ⟨stD, hdht, hst, hnoff⟩ := SegMarker.jpegSeg_dht_ok d size off st st' noff hseg
      rw [hst]
      exact jpegDHT_sameSofCore d _ _ st stD hdht
    · by_cases h221 : mk = 221
      · subst mk
        obtain ⟨hsdl, hst, hnoff⟩ := SegMarker.jpegSeg_dri_ok d size off st st' noff hseg
        rw [hst]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · by_cases henc : (193 ≤ mk ∧ mk ≤ 207 ∧ mk ≠ 196 ∧ mk ≠ 200 ∧ mk ≠ 204) ∨ mk = 194
        · exact absurd henc (Trace.jpegSeg_not_enc d size off mk st st' noff hseg)
        · have hst := (SegMarker.jpegSeg_other_ok d size off mk st st' noff h219 hmk192 h196 h221 henc hseg).1
          rw [hst]
          exact SameSofCore.refl st

private theorem jpegSOS_layout (d : List UInt8) (size off : Nat)
    (st stF : JpegSt) (hsize : size < 18446744073709551616)
    (hpre : JpegSofInv st) (hsos : jpegSOS d size off st = .ok stF) :
    JpegLayout stF := by
  obtain ⟨hw, hh, hrestart, hhr, hsofIds, hsofQ, hhq, hquant, hhh, hchan, hnscan,
    hn13, hstch13, hsoff, hsz1, hseg6, hsz2, hsoff64, hhrr, htail, hn3, hspbound,
    hgoc, hwnz, hhnz, hnscanch⟩ :=
    SosFields.jpegSOS_fields d size off st stF hsize hsos
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ :=
    SosFields.jpegSOS_fields_extra d size off st stF hsize hsos
  have hscanLt : ∀ c, c < stF.nscan → stF.scanComp.getD c 0 < stF.sofIds.length := by
    intro c hc
    have hc' : c < byteAt d (off + 2) := by simpa [hnscan] using hc
    obtain ⟨htd, hta, hhd, hha, i, hfind, hhq'⟩ :=
      SosGoC.jpegSOS_goC_component_good d (off + 2) (byteAt d (off + 2)) 0 st st hgoc c hc'
    rw [e8, hsofIds]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hc']
    have hfind' : st.sofIds.findIdx?
        (fun y => y = byteAt d (off + 2 + 1 + c * 2)) = some i := by
      simpa [Nat.add_assoc] using hfind
    simpa [hfind'] using SosGoC.findIdx?_some_lt hfind'
  have hdc : ∀ c, c < stF.nscan → stF.scanDc.getD c 0 ≤ 3 := by
    intro c hc
    have hc' : c < byteAt d (off + 2) := by simpa [hnscan] using hc
    obtain ⟨htd, hta, hhd, hha, i, hfind, hhq'⟩ :=
      SosGoC.jpegSOS_goC_component_good d (off + 2) (byteAt d (off + 2)) 0 st st hgoc c hc'
    rw [e9]
    have hget := range_map_getD (byteAt d (off + 2)) c
      (fun x => byteAt d (off + 2 + 2 + x * 2) / 16) hc'
    rw [hget]
    simpa [Nat.add_assoc] using htd
  have hac : ∀ c, c < stF.nscan → stF.scanAc.getD c 0 ≤ 3 := by
    intro c hc
    have hc' : c < byteAt d (off + 2) := by simpa [hnscan] using hc
    obtain ⟨htd, hta, hhd, hha, i, hfind, hhq'⟩ :=
      SosGoC.jpegSOS_goC_component_good d (off + 2) (byteAt d (off + 2)) 0 st st hgoc c hc'
    rw [e10]
    have hget := range_map_getD (byteAt d (off + 2)) c
      (fun x => byteAt d (off + 2 + 2 + x * 2) % 16) hc'
    rw [hget]
    simpa [Nat.add_assoc] using hta
  have hwlt : stF.width < 65536 := by rw [hw]; exact hpre.width_lt
  have hhlt : stF.height < 65536 := by rw [hh]; exact hpre.height_lt
  have hchle : stF.channels ≤ 3 := by rw [hchan, hnscan]; exact hn3
  have hprodpos : 0 < stF.width * stF.channels := by
    apply Nat.mul_pos
    · rw [hw]; exact Nat.pos_of_ne_zero hwnz
    · rw [hchan, hnscan]; omega
  have htot : stF.height * (stF.width * stF.channels) ≤ 65535 * (65535 * 3) := by
    apply Nat.mul_le_mul
    · omega
    · exact Nat.mul_le_mul (by omega) hchle
  have htotbig : stF.height * (stF.width * stF.channels) ≤ 18446744073709551615 :=
    le_trans htot (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hchan, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact hpre.maxH_pos
  · rw [e2]; exact hpre.maxV_pos
  · exact Nat.pos_of_ne_zero (by rw [hh]; exact hhnz)
  · rw [e1]; exact hpre.maxH_le2
  · rw [e2]; exact hpre.maxV_le2
  · rw [hnscan, e8]; simp
  · rw [hnscan]; exact hn3
  · rw [hnscan]; exact hn13
  · exact hscanLt
  · rw [e3, hsofIds]; exact hpre.sofH_pos
  · rw [e4, hsofIds]; exact hpre.sofV_pos
  · rw [e3, hsofIds, e1]; exact hpre.sofH_le_max
  · rw [e4, hsofIds, e2]; exact hpre.sofV_le_max
  · rw [e3, hsofIds]; exact hpre.sofH_le2
  · rw [e4, hsofIds]; exact hpre.sofV_le2
  · exact hdc
  · exact hac
  · intro c hc
    have hidx := hscanLt c hc
    have hidx' : stF.scanComp.getD c 0 < st.sofIds.length := by
      rw [← hsofIds]; exact hidx
    have h1 := hpre.sofH_le2 (stF.scanComp.getD c 0) hidx'
    have h2 := hpre.sofV_le2 (stF.scanComp.getD c 0) hidx'
    rw [e3, e4]
    calc st.sofH.getD (stF.scanComp.getD c 0) 1 * st.sofV.getD (stF.scanComp.getD c 0) 1
        ≤ 2 * 2 := Nat.mul_le_mul h1 h2
      _ = 4 := by norm_num
  · rw [hw, hchan, hnscan]
    apply Nat.mul_pos (Nat.pos_of_ne_zero hwnz)
    omega
  · rw [Nat.le_div_iff_mul_le hprodpos]
    exact htotbig
  · calc stF.width * stF.channels * stF.height
        = stF.height * (stF.width * stF.channels) := by ring
      _ ≤ 18446744073709551616 := le_trans htot (by norm_num)

/-- The header loop maintains the pre-SOS structural invariant and finishes in
    a state satisfying all layout bounds consumed by the decoder. -/
theorem jpegHeaderLoop_layout (d : List UInt8) (size : Nat)
    (hsize : size < 18446744073709551616) :
    ∀ (fuel off : Nat) (st stF : JpegSt),
      JpegSofInv st →
      jpegHeaderLoop fuel d size off st = .ok stF → JpegLayout stF := by
  intro fuel
  induction fuel with
  | zero =>
      intro off st stF hsof hloop
      unfold jpegHeaderLoop at hloop
      cases hloop
  | succ n ih =>
      intro off st stF hsof hloop
      obtain ⟨off1, mk, hlt, hskip, hlt1, hmk, hmk255, hmk217, hcases⟩ :=
        SpecOk.loop_step (n + 1) size off d st stF (by omega) hloop
      rcases hcases with ⟨hmk218, hsos⟩ | ⟨hmk218, st', noff, hseg, hrec⟩
      · exact jpegSOS_layout d size (off1 + 1) st stF hsize hsof hsos
      · have hsof' : JpegSofInv st' := by
          have hseg' : jpegSeg d size mk (off1 + 1) st = .ok (st', noff) := by
            simpa [hmk] using hseg
          by_cases hmk192 : mk = 192
          · have hseg192 : jpegSeg d size 192 (off1 + 1) st = .ok (st', noff) := by
              simpa [hmk192] using hseg'
            exact jpegSeg_sof_inv d size (off1 + 1) st st' noff hsof hseg192
          · exact hsof.of_same (jpegSeg_sameSofCore_of_ne192 d size (off1 + 1) mk
              st st' noff hseg' hmk192)
        exact ih noff st' stF hsof' hrec

/-- A successful header determines every structural field consumed by the
    outer decoder loops. -/
theorem jpegLayout_of_headerSt (size : Nat) (d : List UInt8) (st : JpegSt)
    (hsize : size < 18446744073709551616)
    (h : jpegHeaderSt size d = .ok st) : JpegLayout st := by
  unfold jpegHeaderSt at h
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure,
    Except.pure] at h
  by_cases hbad : size < 4 ∨ byteAt d 0 ≠ 255 ∨ byteAt d 1 ≠ 216
  · simp [hbad] at h
  rw [if_neg hbad] at h
  exact jpegHeaderLoop_layout d size hsize (size + 1) 2 {} st JpegSofInv.empty h

/-- Caller-side preconditions of the concrete outer JPEG decoder, excluding
    the info-block write (which the header call performs) and the spec decode
    result itself. -/
structure JpegDecodeReady (m : Mem) (bd sz ip op bp dp tp brp outCap : Nat)
    (st : JpegSt) (data tmpblk : List UInt8) : Prop where
  layout : JpegLayout st
  dataMem : m bd = some data
  outInit : m op = some (jpegInitOut st)
  blkInit : m bp = some (jpegBlockWordsBytes (jpegDecodeInitDJ st).blocks)
  decInit : m dp = some (jpegDecodeInitDJ st).dec
  tmpInit : m tp = some tmpblk
  tmpLen : tmpblk.length = 512
  brInit : ∃ esize0 bp0 bb0 bc0 saw0 val0 sym0 : Nat,
    val0 < 4294967296 ∧ sym0 < 256 ∧ saw0 < 4294967296 ∧
    m brp = some (jbrBlockVO bd 0 esize0 bp0 bb0 bc0 saw0 val0 sym0 jpegReaderPadding)
  ptrNonzero : bd ≠ 0 ∧ ip ≠ 0 ∧ op ≠ 0 ∧ bp ≠ 0 ∧ dp ≠ 0 ∧ tp ≠ 0 ∧ brp ≠ 0
  ptrDist : JpegPtrDistinct (jpegPtrsOf bd ip op bp dp tp brp)
  bounds : st.scanOffset ≤ sz ∧ sz ≤ data.length ∧
    outCap < 18446744073709551616 ∧ sz < 18446744073709551616 ∧
    bd < 4294967296 ∧ st.scanOffset < 4294967295 ∧
    st.scanOffset < 18446744073709551616

theorem JpegDecodeReady.upd_info {m : Mem} {bd sz ip op bp dp tp brp outCap : Nat}
    {st : JpegSt} {infoBlkNew data tmpblk : List UInt8}
    (h : JpegDecodeReady m bd sz ip op bp dp tp brp outCap st data tmpblk) :
    JpegDecodeReady (m.upd ip infoBlkNew) bd sz ip op bp dp tp brp outCap st
      data tmpblk := by
  refine {
    layout := h.layout
    dataMem := ?_
    outInit := ?_
    blkInit := ?_
    decInit := ?_
    tmpInit := ?_
    tmpLen := h.tmpLen
    brInit := ?_
    ptrNonzero := h.ptrNonzero
    ptrDist := h.ptrDist
    bounds := h.bounds
    }
  · change (if bd = ip then some infoBlkNew else m bd) = some data
    rw [if_neg (fun hh : bd = ip => h.ptrDist.infoPtr_bd hh.symm)]
    exact h.dataMem
  · change (if op = ip then some infoBlkNew else m op) = some (jpegInitOut st)
    rw [if_neg (fun hh : op = ip => h.ptrDist.infoPtr_outPtr hh.symm)]
    exact h.outInit
  · change (if bp = ip then some infoBlkNew else m bp) =
      some (jpegBlockWordsBytes (jpegDecodeInitDJ st).blocks)
    rw [if_neg (fun hh : bp = ip => h.ptrDist.infoPtr_blockPtr hh.symm)]
    exact h.blkInit
  · change (if dp = ip then some infoBlkNew else m dp) =
      some (jpegDecodeInitDJ st).dec
    rw [if_neg (fun hh : dp = ip => h.ptrDist.infoPtr_declkPtr hh.symm)]
    exact h.decInit
  · change (if tp = ip then some infoBlkNew else m tp) = some tmpblk
    rw [if_neg (fun hh : tp = ip => h.ptrDist.infoPtr_tmpPtr hh.symm)]
    exact h.tmpInit
  · obtain ⟨esize0, bp0, bb0, bc0, saw0, val0, sym0,
      hv, hs, hsw, hm⟩ := h.brInit
    refine ⟨esize0, bp0, bb0, bc0, saw0, val0, sym0, hv, hs, hsw, ?_⟩
    change (if brp = ip then some infoBlkNew else m brp) =
      some (jbrBlockVO bd 0 esize0 bp0 bb0 bc0 saw0 val0 sym0 jpegReaderPadding)
    rw [if_neg (fun hh : brp = ip => h.ptrDist.infoPtr_brPtr hh.symm)]
    exact hm

namespace Final

/-- Concrete outer JPEG decode refinement from any spec result, `InfoMatches` and
    the caller-side memory/pointer contract. -/
theorem ni_jpeg_decode_into_result_exs
    (m : Mem) (ro : Bool) (hro : ro = false)
    (bd sz ip op bp dp tp brp outCap : Nat) (st : JpegSt)
    (infoBlk data tmpblk : List UInt8) (result : Except Nat (List UInt8))
    (hInfo : StateInv.InfoMatches infoBlk st)
    (hReady : JpegDecodeReady m bd sz ip op bp dp tp brp outCap st data tmpblk)
    (hInfoMem : m ip = some infoBlk)
    (hDec : jpegDecodeInto st sz data outCap = result) :
    ∃ s', ExS Gen.prog (jpegEntryState bd sz ip op bp dp tp brp outCap m ro)
        Gen.ni_jpeg_decode_into.body (.ret (some (.int ⟨32, true⟩ (jpegResultCode result)))) s' ∧
      ∀ outBlk, result = .ok outBlk → s'.mem op = some outBlk ∧ s'.ro = ro := by
  have stride := Nat.ne_of_gt hReady.layout.stride_pos
  by_cases guard : ∃ e, jpegGuardError st outCap e
  · obtain ⟨e, err⟩ := guard
    have eq := hDec.symm.trans (err.spec sz data)
    rw [eq]
    have hw : st.width ≠ 0 := by intro h; simp [h] at stride
    obtain ⟨t, ret, _⟩ := ni_jpeg_decode_guard_err_exs m ro bd sz ip op bp dp tp brp
      outCap e st infoBlk hInfoMem hInfo (hInfo.widthSlice hw)
      (hInfo.heightSlice (Nat.ne_of_gt hReady.layout.height_pos))
      hReady.bounds.2.2.1 err
    exact ⟨t, ret, fun _ h => by cases h⟩
  have hcap : st.width * st.channels * st.height ≤ outCap := by
    by_contra h
    exact guard ⟨11, by simp [jpegGuardError, stride, Nat.lt_of_not_ge h]⟩
  have hrestart : ¬ (st.haveRestart = true ∧ st.restart ≠ 0) := by
    intro h
    exact guard ⟨10, by simp [jpegGuardError, stride, Nat.not_lt_of_ge hcap, h.1, h.2]⟩
  have hsoLe := hReady.bounds.1
  have hsizeLe := hReady.bounds.2.1
  have hcap64 := hReady.bounds.2.2.1
  have hsize64 := hReady.bounds.2.2.2.1
  have hbd32 := hReady.bounds.2.2.2.2.1
  have hscan32 := hReady.bounds.2.2.2.2.2.1
  have hscan64 := hReady.bounds.2.2.2.2.2.2
  have hsoLeData : st.scanOffset ≤ data.length := by omega
  let ctx := mkJpegCtx st sz data infoBlk bd ip op bp dp tp brp hInfo hReady.layout
    hReady.ptrDist hsoLeData hsoLe hsizeLe hbd32 hscan32 hsize64 hscan64
  obtain ⟨hbd, hip, hop, hbp, hdp, htp, hbrp⟩ := hReady.ptrNonzero
  obtain ⟨esize0, bp0, bb0, bc0, saw0, val0, sym0,
    hval0, hsym0, hsaw0, hBrInit⟩ := hReady.brInit
  have hInfoMem' : m ctx.p.infoPtr = some ctx.infoBlk := by
    simpa [ctx, mkJpegCtx, jpegPtrsOf] using hInfoMem
  have hData' : m ctx.p.bd = some ctx.data := by
    simpa [ctx, mkJpegCtx, jpegPtrsOf] using hReady.dataMem
  have hOutMem' : m ctx.p.outPtr = some (jpegInitOut ctx.st) := by
    simpa [ctx, mkJpegCtx, jpegPtrsOf] using hReady.outInit
  have hBlkMem' : m ctx.p.blockPtr = some
      (jpegBlockWordsBytes (jpegDecodeInitDJ ctx.st).blocks) := by
    simpa [ctx, mkJpegCtx, jpegPtrsOf] using hReady.blkInit
  have hDecMem' : m ctx.p.declkPtr = some (jpegDecodeInitDJ ctx.st).dec := by
    simpa [ctx, mkJpegCtx, jpegPtrsOf] using hReady.decInit
  have hTmpMem' : m ctx.p.tmpPtr = some tmpblk := by
    simpa [ctx, mkJpegCtx, jpegPtrsOf] using hReady.tmpInit
  have hBrInit' : m ctx.p.brPtr = some
      (jbrBlockVO bd 0 esize0 bp0 bb0 bc0 saw0 val0 sym0 jpegReaderPadding) := by
    simpa [ctx, mkJpegCtx, jpegPtrsOf] using hBrInit
  exact ni_jpeg_decode_into_exs_concrete ctx m ro hro tmpblk result outCap
    esize0 bp0 bb0 bc0 saw0 val0 sym0
    hInfoMem' hData' hOutMem' hBlkMem' hDecMem' hTmpMem' hReady.tmpLen hBrInit'
    hval0 hsym0 hsaw0 hbd hip hop hbp hdp htp hbrp
    hsoLe hsoLeData (by simpa [ctx, mkJpegCtx] using hcap) hcap64 hrestart
    (by simpa [ctx, mkJpegCtx] using hDec)

/-- Concrete outer JPEG decode refinement from spec success, `InfoMatches` and
    the caller-side memory/pointer contract. -/
theorem ni_jpeg_decode_into_exs
    (m : Mem) (ro : Bool) (hro : ro = false)
    (bd sz ip op bp dp tp brp outCap : Nat) (st : JpegSt)
    (infoBlk data outBlk tmpblk : List UInt8)
    (hInfo : StateInv.InfoMatches infoBlk st)
    (hReady : JpegDecodeReady m bd sz ip op bp dp tp brp outCap st data tmpblk)
    (hInfoMem : m ip = some infoBlk)
    (hDec : jpegDecodeInto st sz data outCap = .ok outBlk) :
    ∃ s', ExS Gen.prog (jpegEntryState bd sz ip op bp dp tp brp outCap m ro)
        Gen.ni_jpeg_decode_into.body (.ret (some (.int ⟨32, true⟩ 0))) s' ∧
      s'.mem op = some outBlk ∧ s'.ro = ro := by
  obtain ⟨t, ret, post⟩ := ni_jpeg_decode_into_result_exs m ro hro bd sz ip op bp dp tp brp
    outCap st infoBlk data tmpblk (.ok outBlk) hInfo hReady hInfoMem hDec
  exact ⟨t, ret, post outBlk rfl⟩

end Final

end NANO.C.Proofs
