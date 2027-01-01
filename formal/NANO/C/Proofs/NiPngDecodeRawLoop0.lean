/-
  Refinement of the innermost PNG sample loop (`ni_png_decode_raw_into_loop0`)
  against the column loop of `NANO.pngDecodeRaw`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.NiPngDecodeRawHelpers
import NANO.C.Proofs.NiPngDecodeRawCopy
import NANO.C.Proofs.NiPngDecodeRawBranches
import NANO.C.Proofs.NiPngDecodeRawBranchProofs
import NANO.C.Proofs.NiPngDecodeRawGeom

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 16000000

namespace NANO.C.Proofs
open NANO NANO.C

theorem pdr_colLoop_succ (d : List UInt8) (h : PngInfo) (rs lw lh fuel pw x xs xst dy : Nat)
    (row ob : List UInt8) :
    pngDecodeRaw.colLoop d h rs lw lh (fuel + 1) pw x xs xst dy row ob =
      if x ≥ pw then .ok ob
      else
        let dstX := xs + x * xst
        if dstX ≥ lw ∨ dy ≥ lh then
          pngDecodeRaw.colLoop d h rs lw lh fuel pw (x + 1) xs xst dy row ob
        else
          match pngSample d h row x with
          | none => .error 29
          | some smp =>
            let o := dy * (lw * rs) + dstX * rs
            pngDecodeRaw.colLoop d h rs lw lh fuel pw (x + 1) xs xst dy row
              (pngSetBytes ob o smp) := by
  rw [pngDecodeRaw.colLoop.eq_1]
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  rfl

theorem pdr_colLoop_zero (d : List UInt8) (h : PngInfo) (rs lw lh pw x xs xst dy : Nat)
    (row ob : List UInt8) :
    pngDecodeRaw.colLoop d h rs lw lh 0 pw x xs xst dy row ob = .ok ob := by
  rw [pngDecodeRaw.colLoop.eq_1]
  rfl

theorem pdr_stride_pos (h : PngInfo) {bc : Nat} (hv : PdrValid h bc) :
    0 < h.outChannels * h.outSampleBytes := by
  have hch := hv.outChannelsEq
  have hosb := hv.outSampleBytesEq
  rcases pdr_base_cases hv.baseOk with ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ |
    ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩
  · subst hbc; rw [hct] at hch
    simp [pngOutChannels] at hch
    rcases hbd with hb | hb | hb | hb | hb <;>
      (rw [hb] at hosb; simp [pngOutSampleBytes] at hosb; rw [hch, hosb]; omega)
  · subst hbc; rw [hct] at hch
    simp [pngOutChannels] at hch
    rcases hbd with hb | hb <;>
      (rw [hb] at hosb; simp [pngOutSampleBytes] at hosb; rw [hch, hosb]; omega)
  · subst hbc; rw [hct] at hch
    have hosb1 : h.outSampleBytes = 1 := by
      rw [hosb]
      rcases hbd with hb | hb | hb | hb <;> (rw [hb]; decide)
    by_cases ht : h.trnsEntries > 0 <;> simp [pngOutChannels, ht] at hch
    · rw [hch, hosb1]; omega
    · rw [hch, hosb1]; omega
  · subst hbc; rw [hct] at hch
    simp [pngOutChannels] at hch
    rcases hbd with hb | hb <;>
      (rw [hb] at hosb; simp [pngOutSampleBytes] at hosb; rw [hch, hosb]; omega)
  · subst hbc; rw [hct] at hch
    simp [pngOutChannels] at hch
    rcases hbd with hb | hb <;>
      (rw [hb] at hosb; simp [pngOutSampleBytes] at hosb; rw [hch, hosb]; omega)

/-- Arithmetic facts around one output pixel offset. -/
theorem pdr_offset_arith (h : PngInfo) {bc : Nat} (hv : PdrValid h bc)
    (dstX dstY : Nat) (hdx : dstX < h.width) (hdy : dstY < h.height) :
    let stride := h.outChannels * h.outSampleBytes
    let o := (dstY * h.width) * stride + dstX * stride
    o = dstY * (h.width * stride) + dstX * stride ∧
    dstY * h.width < 18446744073709551616 ∧
    (dstY * h.width) * stride < 18446744073709551616 ∧
    dstX * stride < 18446744073709551616 ∧
    o < 18446744073709551616 ∧
    o + stride ≤ h.outputSize := by
  intro stride o
  have hout64 := hv.output64
  have hstridePos : 0 < stride := pdr_stride_pos h hv
  have houteq := hv.outputSizeEq
  have hoeq : h.outputSize = h.height * (h.width * stride) := by
    rw [houteq]
    dsimp [stride, pngOutputSize]
    ring
  have hdx1 : dstX + 1 ≤ h.width := by omega
  have hdy1 : dstY + 1 ≤ h.height := by omega
  have h1 : (dstX + 1) * stride ≤ h.width * stride := Nat.mul_le_mul_right _ hdx1
  have h2 : (dstY + 1) * (h.width * stride) ≤ h.height * (h.width * stride) :=
    Nat.mul_le_mul_right _ hdy1
  have h3 : (dstY+1)*(h.width*stride) = dstY*(h.width*stride) + h.width*stride := by
    rw [Nat.add_mul, Nat.one_mul]
  have h4 : (dstX+1)*stride = dstX*stride + stride := by rw [Nat.add_mul, Nat.one_mul]
  have hsum : o + stride = dstY*(h.width*stride) + (dstX+1)*stride := by
    dsimp [o]
    rw [show dstY * h.width * stride = dstY * (h.width * stride) by rw [Nat.mul_assoc]]
    rw [h4]
    ring
  have hle : o + stride ≤ h.outputSize := by
    rw [hoeq, hsum]
    omega
  have hdyw : dstY * h.width ≤ h.height * h.width := Nat.mul_le_mul_right _ (by omega)
  have hdywS : (dstY * h.width) * stride < 18446744073709551616 := by
    have hle2 : (dstY * h.width) * stride ≤ h.height * (h.width * stride) := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_right stride hdyw
    have : h.height * (h.width * stride) = h.outputSize := hoeq.symm
    omega
  have hdxS : dstX * stride < 18446744073709551616 := by
    have hle2 : dstX * stride ≤ h.width * stride := Nat.mul_le_mul_right stride (by omega)
    have hhpos : 0 < h.height := by omega
    have hle3 : h.width * stride * 1 ≤ h.width * stride * h.height :=
      Nat.mul_le_mul_left _ hhpos
    have heq : h.height * (h.width * stride) = h.outputSize := hoeq.symm
    have : h.width * stride ≤ h.outputSize := by
      have := hle3
      rw [Nat.mul_one, Nat.mul_comm (h.width * stride) h.height] at this
      omega
    omega
  have holt : o < 18446744073709551616 := by omega
  have hdywlt : dstY * h.width < 18446744073709551616 := by
    have hle' : dstY * h.width * stride ≤ h.outputSize := by
      rcases Nat.eq_zero_or_pos stride with hs | hs
      · rw [hs, Nat.mul_zero]; omega
      · have : dstY * h.width * stride ≤ (dstY * h.width) * stride := by rfl
        have hb2 : (dstY * h.width) * stride ≤ h.height * (h.width * stride) := by
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_right stride hdyw
        have heq : h.height * (h.width * stride) = h.outputSize := hoeq.symm
        omega
    have : dstY * h.width ≤ dstY * h.width * stride := by
      calc dstY * h.width = dstY * h.width * 1 := (Nat.mul_one _).symm
        _ ≤ dstY * h.width * stride := Nat.mul_le_mul_left _ (by omega)
    omega
  exact ⟨by dsimp [o]; rw [Nat.mul_assoc], hdywlt, hdywS, hdxS, holt, hle⟩


structure PdrColCfg
    (s : State) (h : PngInfo) (bc : Nat)
    (d curRow rawBlk : List UInt8)
    (bytesBd rawBd outBd curOff xs xst pw dstY rowbytes : Nat) : Prop where
  hv : PdrValid h bc
  h0 : s.locals 0 = some (.ptr bytesBd 0)
  h1 : s.locals 1 = some (.ptr rawBd 0)
  h4 : s.locals 4 = some (.ptr outBd 0)
  h6 : s.locals 6 = some (.int u32 h.width)
  h7 : s.locals 7 = some (.int u32 h.height)
  h8 : s.locals 8 = some (.int u32 h.colorType)
  h9 : s.locals 9 = some (.int u32 h.bitDepth)
  h11 : s.locals 11 = some (.int u32 h.cgbi)
  h12 : s.locals 12 = some (.int u32 h.outChannels)
  h15 : s.locals 15 = some (.int u64 h.paletteOffset)
  h16 : s.locals 16 = some (.int u32 h.paletteEntries)
  h17 : s.locals 17 = some (.int u64 h.trnsOffset)
  h18 : s.locals 18 = some (.int u32 h.trnsEntries)
  h21 : s.locals 21 = some (.int u64 (h.outChannels * h.outSampleBytes))
  h25 : s.locals 25 = some (.int u32 xs)
  h27 : s.locals 27 = some (.int u32 xst)
  h29 : s.locals 29 = some (.int u32 pw)
  h34 : s.locals 34 = some (.int u64 curOff)
  h38 : s.locals 38 = some (.int u32 dstY)
  hmemD : s.mem bytesBd = some d
  hmemRaw : s.mem rawBd = some rawBlk
  hneOR : outBd ≠ rawBd
  hneOB : outBd ≠ bytesBd
  hro : s.ro = false
  hraw64 : rawBlk.length < 18446744073709551616
  hd64 : d.length < 18446744073709551616
  hrowEq : (rawBlk.drop curOff).take rowbytes = curRow
  hcurBound : curOff + rowbytes ≤ rawBlk.length
  hpal32 : h.paletteEntries < 4294967296
  htrns32 : h.trnsEntries < 4294967296
  hpalBound : h.paletteOffset + h.paletteEntries * 3 ≤ d.length
  htrnsBound : h.trnsOffset + h.trnsEntries ≤ d.length
  hrowbytesEq : rowbytes = pngRowBytes pw (pngBitsPerPixel bc h.bitDepth)
  hxs32 : xs < 4294967296
  hxst32 : xst < 4294967296
  hpw32 : pw < 4294967296
  hdstxall : ∀ k, k < pw → xs + k * xst < 4294967296

theorem PdrColCfg.transport
    {s s' : State} {h : PngInfo} {bc : Nat} {d curRow rawBlk : List UInt8}
    {bytesBd rawBd outBd curOff xs xst pw dstY rowbytes : Nat}
    (cfg : PdrColCfg s h bc d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes)
    (hL : ∀ k, k < 42 → k ≠ 39 → k ≠ 40 → k ≠ 41 → s'.locals k = s.locals k)
    (hPres : ∀ b, b ≠ outBd → s'.mem b = s.mem b)
    (hro' : s'.ro = s.ro) :
    PdrColCfg s' h bc d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes := by
  refine {
    hv := cfg.hv,
    h0 := ?_, h1 := ?_, h4 := ?_, h6 := ?_, h7 := ?_, h8 := ?_, h9 := ?_,
    h11 := ?_, h12 := ?_, h15 := ?_, h16 := ?_, h17 := ?_, h18 := ?_,
    h21 := ?_, h25 := ?_, h27 := ?_, h29 := ?_, h34 := ?_, h38 := ?_,
    hmemD := ?_, hmemRaw := ?_, hneOR := cfg.hneOR, hneOB := cfg.hneOB,
    hro := ?_, hraw64 := cfg.hraw64, hd64 := cfg.hd64,
    hrowEq := cfg.hrowEq, hcurBound := cfg.hcurBound,
    hpal32 := cfg.hpal32, htrns32 := cfg.htrns32,
    hpalBound := cfg.hpalBound, htrnsBound := cfg.htrnsBound,
    hrowbytesEq := cfg.hrowbytesEq, hxs32 := cfg.hxs32, hxst32 := cfg.hxst32,
    hpw32 := cfg.hpw32, hdstxall := cfg.hdstxall }
  · rw [hL 0 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h0
  · rw [hL 1 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h1
  · rw [hL 4 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h4
  · rw [hL 6 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h6
  · rw [hL 7 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h7
  · rw [hL 8 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h8
  · rw [hL 9 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h9
  · rw [hL 11 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h11
  · rw [hL 12 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h12
  · rw [hL 15 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h15
  · rw [hL 16 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h16
  · rw [hL 17 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h17
  · rw [hL 18 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h18
  · rw [hL 21 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h21
  · rw [hL 25 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h25
  · rw [hL 27 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h27
  · rw [hL 29 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h29
  · rw [hL 34 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h34
  · rw [hL 38 (by decide) (by decide) (by decide) (by decide)]; exact cfg.h38
  · rw [hPres bytesBd cfg.hneOB.symm]; exact cfg.hmemD
  · rw [hPres rawBd cfg.hneOR.symm]; exact cfg.hmemRaw
  · rw [hro']; exact cfg.hro


theorem pdr_ExS_seq_cont {p : Prog} {s : State} {a b : Stmt} {s1 : State}
    (ha : ExS p s a .cont s1) : ExS p s (.seq a b) .cont s1 := by
  obtain ⟨K, hK⟩ := ha
  refine ExS.of_eq (K + 1) (fun n => ?_)
  change execStmt p (n + K + 1) s (.seq a b) = .ok (.cont, s1)
  simp only [execStmt, hK (n + K) (by omega), Res.bind_eq, Res.bind_ok]
  rfl

theorem pdr_ExS_cont {p : Prog} {s : State} : ExS p s .cont .cont s := by
  refine ExS.of_eq 1 (fun n => ?_)
  change execStmt p (n + 1) s .cont = .ok (.cont, s)
  simp [execStmt]

theorem pdr_loop0_set40_exs
    (s : State) (h : PngInfo) {bc : Nat} (d curRow rawBlk : List UInt8)
    (bytesBd rawBd outBd curOff xs xst pw dstY rowbytes x : Nat)
    (cfg : PdrColCfg s h bc d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes)
    (h39 : s.locals 39 = some (.int u32 x)) (hxlt : x < pw) :
    ∃ s40, ExS Gen.prog s pdrLoop0Step40 .normal s40 ∧
      s40.locals 40 = some (.int u32 (xs + x * xst)) ∧
      (∀ k, k ≠ 40 → s40.locals k = s.locals k) ∧
      s40.mem = s.mem ∧ s40.ro = s.ro := by
  have hsum := cfg.hdstxall x hxlt
  have hmul : x * xst < 4294967296 := by omega
  have hx40 : xs + x * xst < 4294967296 := hsum
  have hxsEv : EvE Gen.prog s (.var 25) (.int u32 xs) := EvE.var cfg.h25
  have hxEv : EvE Gen.prog s (.var 39) (.int u32 x) := EvE.var h39
  have hxstEv : EvE Gen.prog s (.var 27) (.int u32 xst) := EvE.var cfg.h27
  have hmulEv := pdr_ev_u32_mul_exact hxEv hxstEv hmul
  have haddEv := pdr_ev_u32_add_exact hxsEv hmulEv hx40
  let v40 : Val := .int u32 (xs + x * xst)
  let s40 : State := { s with locals := s.locals.upd 40 v40 }
  refine ⟨s40, ?_, ?_, ?_, rfl, rfl⟩
  · unfold pdrLoop0Step40
    exact ExS.set (i := 40) haddEv
  · change (if 40 = 40 then some v40 else s.locals 40) = some (.int u32 (xs + x * xst))
    simp [v40]
  · intro k hk
    change (if k = 40 then some v40 else s.locals k) = s.locals k
    rw [if_neg hk]

theorem pdr_loop0_set41_exs
    (s : State) (h : PngInfo) {bc : Nat} (d curRow rawBlk : List UInt8)
    (bytesBd rawBd outBd curOff xs xst pw dstY rowbytes x dstX : Nat)
    (cfg : PdrColCfg s h bc d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes)
    (h40 : s.locals 40 = some (.int u32 dstX))
    (hdx : dstX < h.width) (hdy : dstY < h.height) :
    let stride := h.outChannels * h.outSampleBytes
    let o := (dstY * h.width) * stride + dstX * stride
    ∃ s41, ExS Gen.prog s pdrLoop0Set41 .normal s41 ∧
      s41.locals 41 = some (.int u64 o) ∧
      (∀ k, k ≠ 41 → s41.locals k = s.locals k) ∧
      s41.mem = s.mem ∧ s41.ro = s.ro := by
  intro stride o
  have hoff := pdr_offset_arith h cfg.hv dstX dstY hdx hdy
  obtain ⟨_, hdyw, hdywS, hdxS, holt, _⟩ := hoff
  have hdy32 : dstY < 4294967296 := by have := cfg.hv.height32; omega
  have hdx32 : dstX < 4294967296 := by have := cfg.hv.width32; omega
  have h38Ev : EvE Gen.prog s (.var 38) (.int u32 dstY) := EvE.var cfg.h38
  have h6Ev : EvE Gen.prog s (.var 6) (.int u32 h.width) := EvE.var cfg.h6
  have h40Ev : EvE Gen.prog s (.var 40) (.int u32 dstX) := EvE.var h40
  have h21Ev : EvE Gen.prog s (.var 21) (.int u64 stride) := EvE.var cfg.h21
  have cY := pdr_ev_u64_cast_u32 h38Ev hdy32
  have cW := pdr_ev_u64_cast_u32 h6Ev cfg.hv.width32
  have cX := pdr_ev_u64_cast_u32 h40Ev hdx32
  have m1 := pdr_ev_u64_mul_exact cY cW hdyw
  have m2 := pdr_ev_u64_mul_exact m1 h21Ev hdywS
  have m3 := pdr_ev_u64_mul_exact cX h21Ev hdxS
  have addEv := pdr_ev_u64_add_exact m2 m3 holt
  let v41 : Val := .int u64 o
  let s41 : State := { s with locals := s.locals.upd 41 v41 }
  refine ⟨s41, ?_, ?_, ?_, rfl, rfl⟩
  · unfold pdrLoop0Set41
    exact ExS.set (i := 41) addEv
  · change (if 41 = 41 then some v41 else s.locals 41) = some (.int u64 o)
    simp [v41]
  · intro k hk
    change (if k = 41 then some v41 else s.locals k) = s.locals k
    rw [if_neg hk]


theorem pdr_loop0_body_exs
    (s : State) (h : PngInfo) {bc : Nat} (d curRow rawBlk outBlk : List UInt8)
    (bytesBd rawBd outBd curOff xs xst pw dstY rowbytes x : Nat)
    (cfg : PdrColCfg s h bc d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes)
    (h39 : s.locals 39 = some (.int u32 x))
    (hmemOut : s.mem outBd = some outBlk)
    (hout64 : outBlk.length < 18446744073709551616)
    (houtLen : outBlk.length = h.outputSize)
    (hxlt : x < pw) :
    let dstX := xs + x * xst
    let stride := h.outChannels * h.outSampleBytes
    let o := (dstY * h.width) * stride + dstX * stride
    ((dstX ≥ h.width ∨ dstY ≥ h.height) ∧
      ∃ s40, ExS Gen.prog s pdrLoop0Body .cont s40 ∧
        s40.mem outBd = some outBlk ∧ s40.mem rawBd = some rawBlk ∧
        (∀ b, b ≠ outBd → s40.mem b = s.mem b) ∧
        (∀ k, k < 42 → k ≠ 40 → s40.locals k = s.locals k) ∧
        s40.ro = s.ro) ∨
    (¬ (dstX ≥ h.width ∨ dstY ≥ h.height) ∧
      ((pngSample d h curRow x = none ∧
        ∃ s', ExS Gen.prog s pdrLoop0Body (.ret (some (.int ⟨32, true⟩ 29))) s') ∨
       (∃ smp s', pngSample d h curRow x = some smp ∧
        ExS Gen.prog s pdrLoop0Body .normal s' ∧
        s'.mem outBd = some (pngSetBytes outBlk o smp) ∧
        s'.mem rawBd = some rawBlk ∧
        (∀ b, b ≠ outBd → s'.mem b = s.mem b) ∧
        (∀ k, k < 42 → k ≠ 40 → k ≠ 41 → s'.locals k = s.locals k) ∧
        s'.ro = s.ro))) := by
  intro dstX stride o
  have hcondLoop : EvE Gen.prog s
      (.bin .lt (some u32) (.var 39) (.var 29)) (boolVal true) :=
    pdr_ev_u32_lt_var_true h39 cfg.h29 hxlt
  obtain ⟨s40, hset40, h40loc, hpres40, hmem40, hro40⟩ :=
    pdr_loop0_set40_exs s h d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes x
      cfg h39 hxlt
  have cfg40 : PdrColCfg s40 h bc d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes :=
    cfg.transport (fun k hk hk39 hk40' hk41 => by rw [hpres40 k (by omega)])
      (by intro b _; rw [hmem40]) (by rw [hro40])
  have h6_40 : s40.locals 6 = some (.int u32 h.width) := cfg40.h6
  have h7_40 : s40.locals 7 = some (.int u32 h.height) := cfg40.h7
  have h38_40 : s40.locals 38 = some (.int u32 dstY) := cfg40.h38
  have h40_40 : s40.locals 40 = some (.int u32 dstX) := h40loc
  have hgeX : EvE Gen.prog s40
      (.bin .ge (some u32) (.var 40) (.var 6))
      (boolVal (decide (dstX ≥ h.width))) := by
    refine EvE.bin (EvE.var h40_40) (EvE.var h6_40) ?_
    rw [pdr_bin_u32_ge]
  have hgeY : EvE Gen.prog s40
      (.bin .ge (some u32) (.var 38) (.var 7))
      (boolVal (decide (dstY ≥ h.height))) := by
    refine EvE.bin (EvE.var h38_40) (EvE.var h7_40) ?_
    rw [pdr_bin_u32_ge]
  let guardCond : Expr :=
    .lor (.bin .ge (some u32) (.var 40) (.var 6))
      (.bin .ge (some u32) (.var 38) (.var 7))
  have hbody_of_guard : ∀ (hguard : ExS Gen.prog s40
      pdrLoop0Guard (.cont) s40),
      ExS Gen.prog s pdrLoop0Body .cont s40 := by
    intro hguard
    have hgseq : ExS Gen.prog s40
        (.seq pdrLoop0Guard (.seq pdrLoop0Set41 pdrCtDispatch)) .cont s40 :=
      pdr_ExS_seq_cont hguard
    have hseq : ExS Gen.prog s
        (.seq pdrLoop0Step40 (.seq pdrLoop0Guard (.seq pdrLoop0Set41 pdrCtDispatch)))
        .cont s40 := ExS.seq hset40 hgseq
    have hbody := ExS.ite (a := _) (b := .brk) hcondLoop (truthy_boolVal true) hseq
    simpa [pdrLoop0Body, pdrLoop0Step40, pdrLoop0Guard, pdrLoop0Set41] using hbody
  by_cases hrange : dstX ≥ h.width ∨ dstY ≥ h.height
  · -- out of range: continue
    have hguardEv : EvE Gen.prog s40 guardCond (boolVal true) := by
      rcases hrange with hx | hy
      · have hxTrue : EvE Gen.prog s40
            (.bin .ge (some u32) (.var 40) (.var 6)) (boolVal true) := by
          simpa [decide_eq_true hx] using hgeX
        exact EvE.lor_true hxTrue (truthy_boolVal true)
      · by_cases hx : dstX ≥ h.width
        · have hxTrue : EvE Gen.prog s40
              (.bin .ge (some u32) (.var 40) (.var 6)) (boolVal true) := by
            simpa [decide_eq_true hx] using hgeX
          exact EvE.lor_true hxTrue (truthy_boolVal true)
        · have hxFalse : EvE Gen.prog s40
              (.bin .ge (some u32) (.var 40) (.var 6)) (boolVal false) := by
            simpa [decide_eq_false hx] using hgeX
          have hyTrue : EvE Gen.prog s40
              (.bin .ge (some u32) (.var 38) (.var 7)) (boolVal true) := by
            simpa [decide_eq_true hy] using hgeY
          exact EvE.lor_false hxFalse (truthy_boolVal false) hyTrue (truthy_boolVal true)
    have hguard : ExS Gen.prog s40 pdrLoop0Guard .cont s40 := by
      unfold pdrLoop0Guard
      have hbodyIte : ExS Gen.prog s40
          (.ite guardCond .cont .skip) .cont s40 :=
        ExS.ite hguardEv (truthy_boolVal true) pdr_ExS_cont
      simpa [guardCond] using hbodyIte
    left
    refine ⟨hrange, s40, hbody_of_guard hguard, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmem40]; exact hmemOut
    · rw [hmem40]; exact cfg.hmemRaw
    · intro b hb; rw [hmem40]
    · intro k hk hk40; exact hpres40 k hk40
    · exact hro40
  · -- in range
    have hdx : dstX < h.width := by
      by_contra hge; exact hrange (Or.inl (by omega))
    have hdy : dstY < h.height := by
      by_contra hge; exact hrange (Or.inr (by omega))
    have hxFalse : EvE Gen.prog s40
        (.bin .ge (some u32) (.var 40) (.var 6)) (boolVal false) := by
      simpa [decide_eq_false (by omega : ¬ dstX ≥ h.width)] using hgeX
    have hyFalse : EvE Gen.prog s40
        (.bin .ge (some u32) (.var 38) (.var 7)) (boolVal false) := by
      simpa [decide_eq_false (by omega : ¬ dstY ≥ h.height)] using hgeY
    have hguardEvF : EvE Gen.prog s40 guardCond (boolVal false) :=
      EvE.lor_false hxFalse (truthy_boolVal false) hyFalse (truthy_boolVal false)
    have hguardSkip : ExS Gen.prog s40 pdrLoop0Guard .normal s40 := by
      unfold pdrLoop0Guard
      have hite : ExS Gen.prog s40
          (.ite guardCond .cont .skip) .normal s40 :=
        ExS.ite (a := .cont) (b := .skip) hguardEvF (truthy_boolVal false) ExS.skip
      simpa [guardCond] using hite
    obtain ⟨s41, hset41, h41loc, hpres41, hmem41, hro41⟩ :=
      pdr_loop0_set41_exs s40 h d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes
        x dstX cfg40 h40loc hdx hdy
    have cfg41 : PdrColCfg s41 h bc d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes :=
      cfg.transport
        (fun k hk hk39 hk40 hk41 => by
          rw [hpres41 k (by omega)]
          exact hpres40 k (by omega))
        (by intro b _; rw [hmem41, hmem40]) (by rw [hro41, hro40])
    have h39_41 : s41.locals 39 = some (.int u32 x) := by
      rw [hpres41 39 (by decide)]
      rw [hpres40 39 (by decide)]
      exact h39
    have hmemOut41 : s41.mem outBd = some outBlk := by rw [hmem41, hmem40]; exact hmemOut
    have hx32 : x < 4294967296 := by have := cfg.hpw32; omega
    have hoff := pdr_offset_arith h cfg.hv dstX dstY hdx hdy
    dsimp only at hoff
    obtain ⟨_, _, _, _, _, hleRaw⟩ := hoff
    have houtSample : o + stride ≤ outBlk.length := by
      dsimp only [o, stride]
      rw [houtLen]
      exact hleRaw
    have hpre : PdrDispatchPre s41 h d curRow rawBlk outBlk bytesBd rawBd outBd curOff x o rowbytes :=
      pdr_mk_dispatch_pre s41 h d curRow rawBlk outBlk bytesBd rawBd outBd curOff x o rowbytes pw
        cfg.hv cfg41.h0 cfg41.h1 cfg41.h4 h41loc h39_41 cfg41.h34 cfg41.h8 cfg41.h9
        cfg41.h11 cfg41.h12 cfg41.h15 cfg41.h16 cfg41.h17 cfg41.h18
        cfg41.hmemD cfg41.hmemRaw hmemOut41 cfg.hneOR cfg.hneOB cfg41.hro hout64
        cfg.hraw64 cfg.hd64 cfg.hrowEq cfg.hcurBound hx32 cfg.hpal32 cfg.htrns32
        cfg.hpalBound cfg.htrnsBound cfg.hrowbytesEq hxlt houtSample
    have hdisp := pdr_ct_dispatch_exs s41 h d curRow rawBlk outBlk bytesBd rawBd outBd curOff x o rowbytes hpre
    have hbody_of_rest : ∀ (r : Outcome) (sfin : State),
        ExS Gen.prog s41 pdrCtDispatch r sfin →
        ExS Gen.prog s pdrLoop0Body r sfin := by
      intro r sfin hdis
      have hseq1 : ExS Gen.prog s40
          (.seq pdrLoop0Set41 pdrCtDispatch) r sfin := ExS.seq hset41 hdis
      have hseq2 : ExS Gen.prog s40
          (.seq pdrLoop0Guard (.seq pdrLoop0Set41 pdrCtDispatch)) r sfin :=
        ExS.seq hguardSkip hseq1
      have hseq3 : ExS Gen.prog s
          (.seq pdrLoop0Step40 (.seq pdrLoop0Guard (.seq pdrLoop0Set41 pdrCtDispatch)))
          r sfin := ExS.seq hset40 hseq2
      have hite := ExS.ite (a := .seq pdrLoop0Step40 (.seq pdrLoop0Guard
        (.seq pdrLoop0Set41 pdrCtDispatch))) (b := .brk) hcondLoop (truthy_boolVal true) hseq3
      simpa [pdrLoop0Body, pdrLoop0Step40, pdrLoop0Guard, pdrLoop0Set41] using hite
    right
    refine ⟨hrange, ?_⟩
    rcases hdisp with hok | herr
    · rcases hok with ⟨smp, s', hsample, hdispEx, hdisOut, hdisRaw, hdisPres, hdisLoc, hdisRo⟩
      refine Or.inr ⟨smp, s', hsample, hbody_of_rest .normal s' hdispEx, ?_, ?_, ?_, ?_, ?_⟩
      · exact hdisOut
      · exact hdisRaw
      · intro b hb
        rw [hdisPres b hb]
        show s41.mem b = s.mem b
        rw [hmem41, hmem40]
      · intro k hk hk40 hk41
        rw [hdisLoc k hk]
        rw [hpres41 k (by omega)]
        exact hpres40 k (by omega)
      · rw [hdisRo, hro41, hro40]
    · rcases herr with ⟨hsampleNone, s', hdispEx⟩
      refine Or.inl ⟨hsampleNone, s', hbody_of_rest _ s' hdispEx⟩


theorem pdr_loop0_step_exs
    (s : State) (h : PngInfo) {bc : Nat} (d curRow rawBlk : List UInt8)
    (bytesBd rawBd outBd curOff xs xst pw dstY rowbytes x : Nat)
    (cfg : PdrColCfg s h bc d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes)
    (h39 : s.locals 39 = some (.int u32 x)) (hxlt : x < pw) :
    ∃ sNext, ExS Gen.prog s pdrLoop0Step .normal sNext ∧
      sNext.locals 39 = some (.int u32 (x + 1)) ∧
      (∀ k, k ≠ 39 → sNext.locals k = s.locals k) ∧
      sNext.mem = s.mem ∧ sNext.ro = s.ro := by
  have hx32 : x < 2 ^ 32 := by have := cfg.hpw32; omega
  have hx1 : x + 1 < 2 ^ 32 := by have := cfg.hpw32; omega
  have hxEv : EvE Gen.prog s (.var 39) (.int u32 x) := EvE.var h39
  have hcast1 : EvE Gen.prog s (.cast u32 (.var 39)) (.int u32 x) :=
    EvE.cast hxEv (pdr_cast_u32_self x hx32)
  have hadd : EvE Gen.prog s
      (.bin .add (some u32) (.cast u32 (.var 39)) (.const (.int u32 1)))
      (.int u32 (x + 1)) :=
    pdr_ev_u32_add_exact hcast1 (EvE.const _) hx1
  have hcast2 : EvE Gen.prog s
      (.cast u32 (.bin .add (some u32) (.cast u32 (.var 39)) (.const (.int u32 1))))
      (.int u32 (x + 1)) :=
    EvE.cast hadd (pdr_cast_u32_self (x + 1) hx1)
  let v : Val := .int u32 (x + 1)
  let sNext : State := { s with locals := s.locals.upd 39 v }
  refine ⟨sNext, ?_, ?_, ?_, rfl, rfl⟩
  · unfold pdrLoop0Step
    exact ExS.set (i := 39) hcast2
  · change (if 39 = 39 then some v else s.locals 39) = some (.int u32 (x + 1))
    simp [v]
  · intro k hk
    change (if k = 39 then some v else s.locals k) = s.locals k
    rw [if_neg hk]


theorem pdr_loop0_gen_eq :
    Gen.ni_png_decode_raw_into_loop0 = .loop pdrLoop0Body pdrLoop0Step := by
  simp only [Gen.ni_png_decode_raw_into_loop0, pdrLoop0Body, pdrLoop0Step,
    pdrLoop0Step40, pdrLoop0Guard, pdrLoop0Set41, pdrCtDispatch,
    pdrCt0Stmt, pdrCt2Stmt, pdrCt3Stmt, pdrCt4Stmt, pdrCtOtherStmt,
    pdrCt3IdxExpr, pdrCt3AlphaExpr]


theorem pdr_col_loop_exs
    (h : PngInfo) {bc : Nat} (d curRow rawBlk : List UInt8)
    (bytesBd rawBd outBd curOff xs xst pw dstY rowbytes : Nat) :
    ∀ (n x : Nat) (s : State) (outBlk : List UInt8),
      x + n = pw →
      (cfg : PdrColCfg s h bc d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes) →
      s.locals 39 = some (.int u32 x) →
      s.mem outBd = some outBlk →
      outBlk.length < 18446744073709551616 →
      outBlk.length = h.outputSize →
      (∃ ob', pngDecodeRaw.colLoop d h (h.outChannels * h.outSampleBytes) h.width h.height
          (n + 1) pw x xs xst dstY curRow outBlk = .ok ob' ∧
        ∃ s', ExS Gen.prog s Gen.ni_png_decode_raw_into_loop0 .normal s' ∧
          s'.mem outBd = some ob' ∧ s'.mem rawBd = some rawBlk ∧
          (∀ b, b ≠ outBd → s'.mem b = s.mem b) ∧
          (∀ k, k < 42 → k ≠ 39 → k ≠ 40 → k ≠ 41 → s'.locals k = s.locals k) ∧
          s'.ro = s.ro ∧ s'.locals 39 = some (.int u32 pw)) ∨
      (pngDecodeRaw.colLoop d h (h.outChannels * h.outSampleBytes) h.width h.height
          (n + 1) pw x xs xst dstY curRow outBlk = .error 29 ∧
        ∃ s', ExS Gen.prog s Gen.ni_png_decode_raw_into_loop0
          (.ret (some (.int ⟨32, true⟩ 29))) s') := by
  intro n
  induction n with
  | zero =>
    intro x s outBlk hxsum cfg h39 hmemOut hout64 houtLen
    have hxpw : x = pw := by omega
    have hcol : pngDecodeRaw.colLoop d h (h.outChannels * h.outSampleBytes) h.width h.height
        (0 + 1) pw x xs xst dstY curRow outBlk = .ok outBlk := by
      change pngDecodeRaw.colLoop d h (h.outChannels * h.outSampleBytes) h.width h.height
        (0 + 1) pw x xs xst dstY curRow outBlk = .ok outBlk
      rw [pdr_colLoop_succ]
      simp [show x ≥ pw by omega]
    have hcondF : EvE Gen.prog s
        (.bin .lt (some u32) (.var 39) (.var 29)) (boolVal false) :=
      pdr_ev_u32_lt_var_false h39 cfg.h29 (by omega)
    have hbodyBrk : ExS Gen.prog s pdrLoop0Body .brk s := by
      unfold pdrLoop0Body
      exact ExS.ite hcondF (truthy_boolVal false) ExS.brk
    have hloop : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop0 .normal s := by
      rw [pdr_loop0_gen_eq]
      exact ExS.loop_brk hbodyBrk
    left
    refine ⟨outBlk, hcol, s, hloop, hmemOut, cfg.hmemRaw, ?_, ?_, rfl, ?_⟩
    · intro b hb; rfl
    · intro k hk _ _ _; rfl
    · simpa [hxpw] using h39
  | succ n ih =>
    intro x s outBlk hxsum cfg h39 hmemOut hout64 houtLen
    have hxlt : x < pw := by omega
    have hxsum' : x + (n + 1) = pw := hxsum
    let stride := h.outChannels * h.outSampleBytes
    let dstX := xs + x * xst
    let oC := (dstY * h.width) * stride + dstX * stride
    let oS := dstY * (h.width * stride) + dstX * stride
    have hbody := pdr_loop0_body_exs s h d curRow rawBlk outBlk bytesBd rawBd outBd curOff
      xs xst pw dstY rowbytes x cfg h39 hmemOut hout64 houtLen hxlt
    have hxnotge : ¬ x ≥ pw := by omega
    have hcolStep : pngDecodeRaw.colLoop d h stride h.width h.height (n + 1 + 1) pw x xs xst dstY
        curRow outBlk =
        if dstX ≥ h.width ∨ dstY ≥ h.height then
          pngDecodeRaw.colLoop d h stride h.width h.height (n + 1) pw (x + 1) xs xst dstY curRow outBlk
        else
          match pngSample d h curRow x with
          | none => .error 29
          | some smp =>
            pngDecodeRaw.colLoop d h stride h.width h.height (n + 1) pw (x + 1) xs xst dstY curRow
              (pngSetBytes outBlk oS smp) := by
      rw [show n + 1 + 1 = (n + 1) + 1 by omega, pdr_colLoop_succ]
      rw [if_neg hxnotge]
    rcases hbody with hcont | hin
    · -- out of range
      rcases hcont with ⟨hrange, s40, hbodyCont, hmOut40, hmRaw40, hPres40, hLoc40, hRo40⟩
      have cfg40 : PdrColCfg s40 h bc d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes :=
        cfg.transport
          (fun k hk hk39 hk40 hk41 => by rw [hLoc40 k hk (by omega)])
          (by intro b hb; exact hPres40 b hb) hRo40
      have h39_40 : s40.locals 39 = some (.int u32 x) := by
        rw [hLoc40 39 (by decide) (by decide)]
        exact h39
      obtain ⟨sNext, hstep, h39Next, hpresStep, hmemStep, hroStep⟩ :=
        pdr_loop0_step_exs s40 h d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes x
          cfg40 h39_40 hxlt
      have cfgNext : PdrColCfg sNext h bc d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes :=
        cfg.transport
          (fun k hk hk39 hk40 hk41 => by
            rw [hpresStep k (by omega)]
            exact hLoc40 k hk (by omega))
          (by intro b hb; rw [hmemStep]; exact hPres40 b hb)
          (by rw [hroStep, hRo40])
      have hmemOutNext : sNext.mem outBd = some outBlk := by
        rw [hmemStep]; exact hmOut40
      have hxsumNext : (x + 1) + n = pw := by omega
      have hrec := ih (x + 1) sNext outBlk hxsumNext cfgNext h39Next hmemOutNext hout64 houtLen
      -- rewrite spec result for this iteration
      have hcolEq : pngDecodeRaw.colLoop d h (h.outChannels * h.outSampleBytes) h.width h.height
          (n + 1 + 1) pw x xs xst dstY curRow outBlk =
          pngDecodeRaw.colLoop d h stride h.width h.height (n + 1) pw (x + 1) xs xst dstY curRow outBlk := by
        have hcs := hcolStep
        dsimp only [stride] at hcs ⊢
        rw [hcs, if_pos hrange]
      rcases hrec with hok | herr
      · rcases hok with ⟨ob', hcolRec, sRec, hloopRec, hOutRec, hRawRec, hPresRec, hLocRec, hRoRec, h39Rec⟩
        have hcolThis : pngDecodeRaw.colLoop d h (h.outChannels * h.outSampleBytes) h.width h.height
            (n + 1 + 1) pw x xs xst dstY curRow outBlk = .ok ob' := by
          rw [hcolEq]; exact hcolRec
        have hloop : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop0 .normal sRec := by
          rw [pdr_loop0_gen_eq]
          exact ExS.loop_next hbodyCont (Or.inr rfl) hstep hloopRec
        left
        refine ⟨ob', hcolThis, sRec, hloop, hOutRec, hRawRec, ?_, ?_, ?_, h39Rec⟩
        · intro b hb
          rw [hPresRec b hb, hmemStep]
          exact hPres40 b hb
        · intro k hk hk39 hk40 hk41
          rw [hLocRec k hk hk39 hk40 hk41, hpresStep k hk39]
          exact hLoc40 k hk hk40
        · rw [hRoRec, hroStep, hRo40]
      · rcases herr with ⟨hcolRecErr, sRec, hloopRec⟩
        have hcolThis : pngDecodeRaw.colLoop d h (h.outChannels * h.outSampleBytes) h.width h.height
            (n + 1 + 1) pw x xs xst dstY curRow outBlk = .error 29 := by
          rw [hcolEq]; exact hcolRecErr
        have hloop : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop0
            (.ret (some (.int ⟨32, true⟩ 29))) sRec := by
          rw [pdr_loop0_gen_eq]
          exact ExS.loop_next hbodyCont (Or.inr rfl) hstep hloopRec
        right
        exact ⟨hcolThis, sRec, hloop⟩
    · -- in range
      rcases hin with ⟨hrange, hdisj⟩
      rcases hdisj with hnone | hsome
      · rcases hnone with ⟨hsampleNone, sBody, hbodyRet⟩
        have hcolThis : pngDecodeRaw.colLoop d h (h.outChannels * h.outSampleBytes) h.width h.height
            (n + 1 + 1) pw x xs xst dstY curRow outBlk = .error 29 := by
          have hcs := hcolStep
          dsimp only [stride, dstX, oS] at hcs ⊢
          rw [hcs, if_neg hrange, hsampleNone]
        have hloop : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop0
            (.ret (some (.int ⟨32, true⟩ 29))) sBody := by
          rw [pdr_loop0_gen_eq]
          exact ExS.loop_ret hbodyRet
        right
        exact ⟨hcolThis, sBody, hloop⟩
      · rcases hsome with ⟨smp, sBody, hsample, hbodyNorm, hOutBody, hRawBody, hPresBody, hLocBody, hRoBody⟩
        have hdx : dstX < h.width := by
          by_contra hge; exact hrange (Or.inl (by omega))
        have hdy : dstY < h.height := by
          by_contra hge; exact hrange (Or.inr (by omega))
        have hoff := pdr_offset_arith h cfg.hv dstX dstY hdx hdy
        have hoEq : oC = oS := by
          dsimp only [oC, oS, stride]
          dsimp only at hoff
          exact hoff.1
        have hOutBodyS : sBody.mem outBd = some (pngSetBytes outBlk oS smp) := by
          rw [← hoEq]
          exact hOutBody
        let outBlk' := pngSetBytes outBlk oS smp
        have cfgBody : PdrColCfg sBody h bc d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes :=
          cfg.transport
            (fun k hk hk39 hk40 hk41 => hLocBody k hk (by omega) (by omega))
            (by intro b hb; exact hPresBody b hb) hRoBody
        have h39Body : sBody.locals 39 = some (.int u32 x) := by
          rw [hLocBody 39 (by decide) (by decide) (by decide)]
          exact h39
        obtain ⟨sNext, hstep, h39Next, hpresStep, hmemStep, hroStep⟩ :=
          pdr_loop0_step_exs sBody h d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY
            rowbytes x cfgBody h39Body hxlt
        have hmemOutNext : sNext.mem outBd = some outBlk' := by
          rw [hmemStep]; exact hOutBodyS
        have hlenOut' : outBlk'.length = outBlk.length := pdr_pngSetBytes_length outBlk oS smp
        have hout64' : outBlk'.length < 18446744073709551616 := by rw [hlenOut']; exact hout64
        have houtLen' : outBlk'.length = h.outputSize := by rw [hlenOut']; exact houtLen
        have cfgNext : PdrColCfg sNext h bc d curRow rawBlk bytesBd rawBd outBd curOff xs xst pw dstY rowbytes :=
          cfg.transport
            (fun k hk hk39 hk40 hk41 => by
              rw [hpresStep k (by omega)]
              exact hLocBody k hk (by omega) (by omega))
            (by intro b hb; rw [hmemStep]; exact hPresBody b hb)
            (by rw [hroStep, hRoBody])
        have hxsumNext : (x + 1) + n = pw := by omega
        have hrec := ih (x + 1) sNext outBlk' hxsumNext cfgNext h39Next hmemOutNext hout64' houtLen'
        have hcolEq : pngDecodeRaw.colLoop d h (h.outChannels * h.outSampleBytes) h.width h.height
            (n + 1 + 1) pw x xs xst dstY curRow outBlk =
            pngDecodeRaw.colLoop d h stride h.width h.height (n + 1) pw (x + 1) xs xst dstY curRow outBlk' := by
          have hcs := hcolStep
          dsimp only [stride, dstX, oS, outBlk'] at hcs ⊢
          rw [hcs, if_neg hrange, hsample]
        rcases hrec with hok | herr
        · rcases hok with ⟨ob', hcolRec, sRec, hloopRec, hOutRec, hRawRec, hPresRec, hLocRec, hRoRec, h39Rec⟩
          have hcolThis : pngDecodeRaw.colLoop d h (h.outChannels * h.outSampleBytes) h.width h.height
              (n + 1 + 1) pw x xs xst dstY curRow outBlk = .ok ob' := by
            rw [hcolEq]; exact hcolRec
          have hloop : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop0 .normal sRec := by
            rw [pdr_loop0_gen_eq]
            exact ExS.loop_next hbodyNorm (Or.inl rfl) hstep hloopRec
          left
          refine ⟨ob', hcolThis, sRec, hloop, hOutRec, hRawRec, ?_, ?_, ?_, h39Rec⟩
          · intro b hb
            rw [hPresRec b hb, hmemStep]
            exact hPresBody b hb
          · intro k hk hk39 hk40 hk41
            rw [hLocRec k hk hk39 hk40 hk41, hpresStep k hk39]
            exact hLocBody k hk (by omega) (by omega)
          · rw [hRoRec, hroStep, hRoBody]
        · rcases herr with ⟨hcolRecErr, sRec, hloopRec⟩
          have hcolThis : pngDecodeRaw.colLoop d h (h.outChannels * h.outSampleBytes) h.width h.height
              (n + 1 + 1) pw x xs xst dstY curRow outBlk = .error 29 := by
            rw [hcolEq]; exact hcolRecErr
          have hloop : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop0
              (.ret (some (.int ⟨32, true⟩ 29))) sRec := by
            rw [pdr_loop0_gen_eq]
            exact ExS.loop_next hbodyNorm (Or.inl rfl) hstep hloopRec
          right
          exact ⟨hcolThis, sRec, hloop⟩

end NANO.C.Proofs
