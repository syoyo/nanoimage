/-
  Arithmetic/geometry facts about a validated `PngInfo` used to instantiate
  the raw-decode branch preconditions.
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

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 12000000

namespace NANO.C.Proofs
open NANO NANO.C

structure PdrValid (h : PngInfo) (bc : Nat) : Prop where
  width32 : h.width < 4294967296
  height32 : h.height < 4294967296
  baseOk : pngBaseChannels h.colorType h.bitDepth h.paletteEntries = .ok bc
  outChannelsEq : h.outChannels =
    pngOutChannels h.colorType bc (if h.trnsEntries > 0 then 1 else 0)
  outSampleBytesEq : h.outSampleBytes = pngOutSampleBytes h.bitDepth
  bytesPerPixelEq : h.bytesPerPixel = pngBytesPerFilter (pngBitsPerPixel bc h.bitDepth)
  rowBytesEq : h.rowBytes = pngRowBytes h.width (pngBitsPerPixel bc h.bitDepth)
  outputSizeEq : h.outputSize =
    pngOutputSize h.width h.height h.outChannels h.outSampleBytes
  rawSizeEq : h.rawSize = pngRawSize h.width h.height (pngBitsPerPixel bc h.bitDepth) h.interlace
  output64 : h.outputSize < 18446744073709551616
  raw64 : h.rawSize < 18446744073709551616
  cgbi01 : h.cgbi = 0 ∨ h.cgbi = 1

theorem pdr_base_cases {ct bd pe bc : Nat}
    (h : pngBaseChannels ct bd pe = .ok bc) :
    (ct = 0 ∧ bc = 1 ∧ (bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8 ∨ bd = 16)) ∨
    (ct = 2 ∧ bc = 3 ∧ (bd = 8 ∨ bd = 16)) ∨
    (ct = 3 ∧ bc = 1 ∧ (bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8)) ∨
    (ct = 4 ∧ bc = 2 ∧ (bd = 8 ∨ bd = 16)) ∨
    (ct = 6 ∧ bc = 4 ∧ (bd = 8 ∨ bd = 16)) := by
  unfold pngBaseChannels at h
  by_cases h0 : ct = 0
  · rw [if_pos h0] at h
    by_cases hv : bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8 ∨ bd = 16
    · rw [if_pos hv] at h
      have hbc : bc = 1 := by have h' := h; simp at h'; exact h'.symm
      exact Or.inl ⟨h0, hbc, hv⟩
    · rw [if_neg hv] at h; simp at h
  · rw [if_neg h0] at h
    by_cases h2 : ct = 2
    · rw [if_pos h2] at h
      by_cases hv : bd = 8 ∨ bd = 16
      · rw [if_pos hv] at h
        have hbc : bc = 3 := by have h' := h; simp at h'; exact h'.symm
        exact Or.inr (Or.inl ⟨h2, hbc, hv⟩)
      · rw [if_neg hv] at h; simp at h
    · rw [if_neg h2] at h
      by_cases h3 : ct = 3
      · rw [if_pos h3] at h
        by_cases hv : bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8
        · rw [if_pos hv] at h
          by_cases hp0 : pe = 0
          · rw [if_pos hp0] at h; simp at h
          · rw [if_neg hp0] at h
            by_cases hgt : pe > 2 ^ bd
            · rw [if_pos hgt] at h; simp at h
            · rw [if_neg hgt] at h
              have hbc : bc = 1 := by have h' := h; simp at h'; exact h'.symm
              exact Or.inr (Or.inr (Or.inl ⟨h3, hbc, hv⟩))
        · rw [if_neg hv] at h; simp at h
      · rw [if_neg h3] at h
        by_cases h4 : ct = 4
        · rw [if_pos h4] at h
          by_cases hv : bd = 8 ∨ bd = 16
          · rw [if_pos hv] at h
            have hbc : bc = 2 := by have h' := h; simp at h'; exact h'.symm
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hbc, hv⟩)))
          · rw [if_neg hv] at h; simp at h
        · rw [if_neg h4] at h
          by_cases h6 : ct = 6
          · rw [if_pos h6] at h
            by_cases hv : bd = 8 ∨ bd = 16
            · rw [if_pos hv] at h
              have hbc : bc = 4 := by have h' := h; simp at h'; exact h'.symm
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h6, hbc, hv⟩)))
            · rw [if_neg hv] at h; simp at h
          · rw [if_neg h6] at h; simp at h

structure PdrRowBounds (h : PngInfo) (x rowbytes : Nat) : Prop where
  hpk0 : h.colorType = 0 → h.bitDepth < 8 → x * h.bitDepth / 8 < rowbytes
  hraw8_0 : h.colorType = 0 → h.bitDepth = 8 → x < rowbytes
  hraw16_0 : h.colorType = 0 → h.bitDepth = 16 → x * 2 + 2 ≤ rowbytes
  hraw8_2 : h.colorType = 2 → h.bitDepth = 8 → x * 3 + 3 ≤ rowbytes
  hraw16_2 : h.colorType = 2 → h.bitDepth = 16 → x * 6 + 6 ≤ rowbytes
  hpk3 : h.colorType = 3 → h.bitDepth < 8 → x * h.bitDepth / 8 < rowbytes
  hraw8_3 : h.colorType = 3 → h.bitDepth = 8 → x < rowbytes
  hraw8_4 : h.colorType = 4 → h.bitDepth = 8 → x * 2 + 2 ≤ rowbytes
  hraw16_4 : h.colorType = 4 → h.bitDepth = 16 → x * 4 + 4 ≤ rowbytes
  hraw8_6 : h.colorType = 6 → h.bitDepth = 8 → x * 4 + 4 ≤ rowbytes
  hraw16_6 : h.colorType = 6 → h.bitDepth = 16 → x * 8 + 8 ≤ rowbytes

private theorem pdr_packed_div_lt (x pw bd : Nat) (hx : x < pw) (hbd : 1 ≤ bd)
    (h8 : bd ≤ 8) : x * bd / 8 < (pw * bd + 7) / 8 := by
  have hx1 : x + 1 ≤ pw := by omega
  have hle : x * bd + bd ≤ pw * bd := by
    calc x * bd + bd = (x + 1) * bd := by ring
      _ ≤ pw * bd := Nat.mul_le_mul_right bd hx1
  have hlt : x * bd < pw * bd + 7 := by omega
  have hlt2 : (pw * bd + 7) / 8 = (pw * bd - 1) / 8 + 1 := by omega
  have hxle : x * bd ≤ pw * bd - 1 := by omega
  have hdivle : x * bd / 8 ≤ (pw * bd - 1) / 8 := Nat.div_le_div_right hxle
  omega

theorem pdr_row_bounds (h : PngInfo) {bc : Nat} (hv : PdrValid h bc)
    (pw rowbytes x : Nat)
    (hrowbytes : rowbytes = pngRowBytes pw (pngBitsPerPixel bc h.bitDepth))
    (hx : x < pw) : PdrRowBounds h x rowbytes := by
  have hrb : rowbytes = (pw * (bc * h.bitDepth) + 7) / 8 := by
    rw [hrowbytes]; rfl
  rcases pdr_base_cases hv.baseOk with ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ |
    ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩
  · subst hbc
    rcases hbd with hb | hb | hb | hb | hb
    · rw [hb] at hrb
      have hpk := pdr_packed_div_lt x pw 1 hx (by decide) (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals simpa using hpk
    · rw [hb] at hrb
      have hpk := pdr_packed_div_lt x pw 2 hx (by decide) (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals simpa using hpk
    · rw [hb] at hrb
      have hpk := pdr_packed_div_lt x pw 4 hx (by decide) (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals simpa using hpk
    · rw [hb] at hrb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals omega
    · rw [hb] at hrb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals omega
  · subst hbc
    rcases hbd with hb | hb
    · rw [hb] at hrb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals omega
    · rw [hb] at hrb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals omega
  · subst hbc
    rcases hbd with hb | hb | hb | hb
    · rw [hb] at hrb
      have hpk := pdr_packed_div_lt x pw 1 hx (by decide) (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals simpa using hpk
    · rw [hb] at hrb
      have hpk := pdr_packed_div_lt x pw 2 hx (by decide) (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals simpa using hpk
    · rw [hb] at hrb
      have hpk := pdr_packed_div_lt x pw 4 hx (by decide) (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals simpa using hpk
    · rw [hb] at hrb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals omega
  · subst hbc
    rcases hbd with hb | hb
    · rw [hb] at hrb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals omega
    · rw [hb] at hrb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals omega
  · subst hbc
    rcases hbd with hb | hb
    · rw [hb] at hrb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals omega
    · rw [hb] at hrb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hrb]
      all_goals omega

structure PdrOutBounds (h : PngInfo) (o outLen : Nat) : Prop where
  houtlt0 : h.colorType = 0 → h.bitDepth < 8 → o + 1 ≤ outLen
  hout1_0 : h.colorType = 0 → h.bitDepth = 8 → o + 1 ≤ outLen
  hout2_0 : h.colorType = 0 → h.bitDepth = 16 → o + 2 ≤ outLen
  hout3_2 : h.colorType = 2 → h.bitDepth = 8 → o + 3 ≤ outLen
  hout6_2 : h.colorType = 2 → h.bitDepth = 16 → o + 6 ≤ outLen
  hout3_3 : h.colorType = 3 → o + 3 ≤ outLen
  hout4_3 : h.colorType = 3 → h.outChannels = 4 → o + 4 ≤ outLen
  hout2_4 : h.colorType = 4 → h.bitDepth = 8 → o + 2 ≤ outLen
  hout4_4 : h.colorType = 4 → h.bitDepth = 16 → o + 4 ≤ outLen
  hout4_6 : h.colorType = 6 → h.bitDepth = 8 → o + 4 ≤ outLen
  hout8_6 : h.colorType = 6 → h.bitDepth = 16 → o + 8 ≤ outLen

theorem pdr_out_bounds (h : PngInfo) {bc : Nat} (hv : PdrValid h bc)
    (o outLen : Nat)
    (houtSample : o + h.outChannels * h.outSampleBytes ≤ outLen) :
    PdrOutBounds h o outLen := by
  have hch := hv.outChannelsEq
  have hosb := hv.outSampleBytesEq
  have htr : h.trnsEntries > 0 ∨ ¬ h.trnsEntries > 0 := by omega
  rcases pdr_base_cases hv.baseOk with ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ |
    ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩
  · subst hbc; rw [hct] at hch
    rcases hbd with hb | hb | hb | hb | hb
    · rw [hb] at hosb
      simp [pngOutChannels, pngOutSampleBytes] at hch hosb
      rw [hch, hosb] at houtSample
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hch, houtSample]
    · rw [hb] at hosb
      simp [pngOutChannels, pngOutSampleBytes] at hch hosb
      rw [hch, hosb] at houtSample
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hch, houtSample]
    · rw [hb] at hosb
      simp [pngOutChannels, pngOutSampleBytes] at hch hosb
      rw [hch, hosb] at houtSample
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hch, houtSample]
    · rw [hb] at hosb
      simp [pngOutChannels, pngOutSampleBytes] at hch hosb
      rw [hch, hosb] at houtSample
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hch, houtSample]
    · rw [hb] at hosb
      simp [pngOutChannels, pngOutSampleBytes] at hch hosb
      rw [hch, hosb] at houtSample
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hch, houtSample]
  · subst hbc; rw [hct] at hch
    rcases hbd with hb | hb
    · rw [hb] at hosb
      simp [pngOutChannels, pngOutSampleBytes] at hch hosb
      rw [hch, hosb] at houtSample
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hch, houtSample]
    · rw [hb] at hosb
      simp [pngOutChannels, pngOutSampleBytes] at hch hosb
      rw [hch, hosb] at houtSample
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hch, houtSample]
  · subst hbc; rw [hct] at hch
    rcases hbd with hb | hb | hb | hb
    all_goals
      rw [hb] at hosb
      simp [pngOutChannels, pngOutSampleBytes] at hch hosb
      rcases htr with ht | ht
      · have htne : h.trnsEntries ≠ 0 := by omega
        simp [htne] at hch
        rw [hch, hosb] at houtSample
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals simp [hct, hb, hch, houtSample]
        all_goals omega
      · have ht0 : h.trnsEntries = 0 := by omega
        simp [ht0] at hch
        rw [hch, hosb] at houtSample
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals simp [hct, hb, hch, houtSample]
        all_goals omega
  · subst hbc; rw [hct] at hch
    rcases hbd with hb | hb
    · rw [hb] at hosb
      simp [pngOutChannels, pngOutSampleBytes] at hch hosb
      rw [hch, hosb] at houtSample
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hch, houtSample]
    · rw [hb] at hosb
      simp [pngOutChannels, pngOutSampleBytes] at hch hosb
      rw [hch, hosb] at houtSample
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hch, houtSample]
  · subst hbc; rw [hct] at hch
    rcases hbd with hb | hb
    · rw [hb] at hosb
      simp [pngOutChannels, pngOutSampleBytes] at hch hosb
      rw [hch, hosb] at houtSample
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hch, houtSample]
    · rw [hb] at hosb
      simp [pngOutChannels, pngOutSampleBytes] at hch hosb
      rw [hch, hosb] at houtSample
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [hct, hb, hch, houtSample]

theorem pdr_valid_ctCase (h : PngInfo) {bc : Nat} (hv : PdrValid h bc) :
    h.colorType = 0 ∨ h.colorType = 2 ∨ h.colorType = 3 ∨
      h.colorType = 4 ∨ h.colorType = 6 := by
  rcases pdr_base_cases hv.baseOk with h | h | h | h | h <;>
    first | exact Or.inl h.1 | exact Or.inr (Or.inl h.1) |
      exact Or.inr (Or.inr (Or.inl h.1)) |
      exact Or.inr (Or.inr (Or.inr (Or.inl h.1))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr h.1)))

theorem pdr_valid_hbd0 (h : PngInfo) {bc : Nat} (hv : PdrValid h bc)
    (hc : h.colorType = 0) :
    h.bitDepth = 1 ∨ h.bitDepth = 2 ∨ h.bitDepth = 4 ∨ h.bitDepth = 8 ∨ h.bitDepth = 16 := by
  rcases pdr_base_cases hv.baseOk with h | h | h | h | h
  · exact h.2.2
  · omega
  · omega
  · omega
  · omega

theorem pdr_valid_hbd2 (h : PngInfo) {bc : Nat} (hv : PdrValid h bc)
    (hc : h.colorType = 2) : h.bitDepth = 8 ∨ h.bitDepth = 16 := by
  rcases pdr_base_cases hv.baseOk with h | h | h | h | h
  · omega
  · exact h.2.2
  · omega
  · omega
  · omega

theorem pdr_valid_hbd3 (h : PngInfo) {bc : Nat} (hv : PdrValid h bc)
    (hc : h.colorType = 3) :
    h.bitDepth = 1 ∨ h.bitDepth = 2 ∨ h.bitDepth = 4 ∨ h.bitDepth = 8 := by
  rcases pdr_base_cases hv.baseOk with h | h | h | h | h
  · omega
  · omega
  · exact h.2.2
  · omega
  · omega

theorem pdr_valid_hbd4 (h : PngInfo) {bc : Nat} (hv : PdrValid h bc)
    (hc : h.colorType = 4) : h.bitDepth = 8 ∨ h.bitDepth = 16 := by
  rcases pdr_base_cases hv.baseOk with h | h | h | h | h
  · omega
  · omega
  · omega
  · exact h.2.2
  · omega

theorem pdr_valid_hbd6 (h : PngInfo) {bc : Nat} (hv : PdrValid h bc)
    (hc : h.colorType = 6) : h.bitDepth = 8 ∨ h.bitDepth = 16 := by
  rcases pdr_base_cases hv.baseOk with h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · exact h.2.2

-- placeholder output bounds to fill next


theorem pdr_mk_dispatch_pre
    (s : State) (h : PngInfo) (d curRow rawBlk outBlk : List UInt8)
    (bytesBd rawBd outBd curOff x o rowbytes pw : Nat) {bc : Nat}
    (hv : PdrValid h bc)
    (h0 : s.locals 0 = some (.ptr bytesBd 0))
    (h1 : s.locals 1 = some (.ptr rawBd 0))
    (h4 : s.locals 4 = some (.ptr outBd 0))
    (h41 : s.locals 41 = some (.int u64 o))
    (h39 : s.locals 39 = some (.int u32 x))
    (h34 : s.locals 34 = some (.int u64 curOff))
    (h8 : s.locals 8 = some (.int u32 h.colorType))
    (h9 : s.locals 9 = some (.int u32 h.bitDepth))
    (h11 : s.locals 11 = some (.int u32 h.cgbi))
    (h12 : s.locals 12 = some (.int u32 h.outChannels))
    (h15 : s.locals 15 = some (.int u64 h.paletteOffset))
    (h16 : s.locals 16 = some (.int u32 h.paletteEntries))
    (h17 : s.locals 17 = some (.int u64 h.trnsOffset))
    (h18 : s.locals 18 = some (.int u32 h.trnsEntries))
    (hmemD : s.mem bytesBd = some d)
    (hmemRaw : s.mem rawBd = some rawBlk)
    (hmemOut : s.mem outBd = some outBlk)
    (hneOR : outBd ≠ rawBd) (hneOB : outBd ≠ bytesBd)
    (hro : s.ro = false)
    (hout64 : outBlk.length < 18446744073709551616)
    (hraw64 : rawBlk.length < 18446744073709551616)
    (hd64 : d.length < 18446744073709551616)
    (hrowEq : (rawBlk.drop curOff).take rowbytes = curRow)
    (hcurBound : curOff + rowbytes ≤ rawBlk.length)
    (hx32 : x < 4294967296)
    (hpal32 : h.paletteEntries < 4294967296)
    (htrns32 : h.trnsEntries < 4294967296)
    (hpalBound : h.paletteOffset + h.paletteEntries * 3 ≤ d.length)
    (htrnsBound : h.trnsOffset + h.trnsEntries ≤ d.length)
    (hrowbytes : rowbytes = pngRowBytes pw (pngBitsPerPixel bc h.bitDepth))
    (hx : x < pw)
    (houtSample : o + h.outChannels * h.outSampleBytes ≤ outBlk.length) :
    PdrDispatchPre s h d curRow rawBlk outBlk bytesBd rawBd outBd curOff x o rowbytes := by
  have hrb := pdr_row_bounds h hv pw rowbytes x hrowbytes hx
  have hob := pdr_out_bounds h hv o outBlk.length houtSample
  exact {
    h0 := h0, h1 := h1, h4 := h4, h41 := h41, h39 := h39, h34 := h34,
    h8 := h8, h9 := h9, h11 := h11, h12 := h12,
    h15 := h15, h16 := h16, h17 := h17, h18 := h18,
    hmemD := hmemD, hmemRaw := hmemRaw, hmemOut := hmemOut,
    hneOR := hneOR, hneOB := hneOB, hro := hro,
    hout64 := hout64, hraw64 := hraw64, hd64 := hd64,
    hrowEq := hrowEq, hcurBound := hcurBound, hx32 := hx32,
    hctCase := pdr_valid_ctCase h hv, hcgbi01 := hv.cgbi01,
    hpal32 := hpal32, htrns32 := htrns32,
    hpalBound := hpalBound, htrnsBound := htrnsBound,
    hbd0 := pdr_valid_hbd0 h hv, hbd2 := pdr_valid_hbd2 h hv,
    hbd3 := pdr_valid_hbd3 h hv, hbd4 := pdr_valid_hbd4 h hv,
    hbd6 := pdr_valid_hbd6 h hv,
    hpk0 := hrb.hpk0, hraw8_0 := hrb.hraw8_0, hraw16_0 := hrb.hraw16_0,
    houtlt0 := hob.houtlt0, hout1_0 := hob.hout1_0, hout2_0 := hob.hout2_0,
    hraw8_2 := hrb.hraw8_2, hraw16_2 := hrb.hraw16_2,
    hout3_2 := hob.hout3_2, hout6_2 := hob.hout6_2,
    hpk3 := hrb.hpk3, hraw8_3 := hrb.hraw8_3,
    hout3_3 := hob.hout3_3, hout4_3 := hob.hout4_3,
    hraw8_4 := hrb.hraw8_4, hraw16_4 := hrb.hraw16_4,
    hout2_4 := hob.hout2_4, hout4_4 := hob.hout4_4,
    hraw8_6 := hrb.hraw8_6, hraw16_6 := hrb.hraw16_6,
    hout4_6 := hob.hout4_6, hout8_6 := hob.hout8_6 }

end NANO.C.Proofs
