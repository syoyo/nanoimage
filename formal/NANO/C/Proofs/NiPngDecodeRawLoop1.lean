/-
  Refinement of the middle PNG row loop (`ni_png_decode_raw_into_loop1`)
  against `NANO.pngDecodeRaw.rowLoop`.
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
import NANO.C.Proofs.NiPngDecodeRawLoop0

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 16000000

namespace NANO.C.Proofs
open NANO NANO.C

structure PdrRowCfg
    (s : State) (h : PngInfo) (bc : Nat) (d : List UInt8)
    (bytesBd rawBd outBd xs ys xst yst pw ph rowbytes : Nat) : Prop where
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
  h14 : s.locals 14 = some (.int u64 (pngBytesPerFilter (pngBitsPerPixel bc h.bitDepth)))
  h15 : s.locals 15 = some (.int u64 h.paletteOffset)
  h16 : s.locals 16 = some (.int u32 h.paletteEntries)
  h17 : s.locals 17 = some (.int u64 h.trnsOffset)
  h18 : s.locals 18 = some (.int u32 h.trnsEntries)
  h21 : s.locals 21 = some (.int u64 (h.outChannels * h.outSampleBytes))
  h23 : s.locals 23 = some (.int u32 (if h.interlace = 0 then 1 else 7))
  h25 : s.locals 25 = some (.int u32 xs)
  h26 : s.locals 26 = some (.int u32 ys)
  h27 : s.locals 27 = some (.int u32 xst)
  h28 : s.locals 28 = some (.int u32 yst)
  h29 : s.locals 29 = some (.int u32 pw)
  h30 : s.locals 30 = some (.int u32 ph)
  h31 : s.locals 31 = some (.int u64 rowbytes)
  hmemD : s.mem bytesBd = some d
  hneOR : outBd ≠ rawBd
  hneOB : outBd ≠ bytesBd
  hneBR : bytesBd ≠ rawBd
  hro : s.ro = false
  hraw64 : h.rawSize < 18446744073709551616
  hd64 : d.length < 18446744073709551616
  hpal32 : h.paletteEntries < 4294967296
  htrns32 : h.trnsEntries < 4294967296
  hpalBound : h.paletteOffset + h.paletteEntries * 3 ≤ d.length
  htrnsBound : h.trnsOffset + h.trnsEntries ≤ d.length
  hrowbytesEq : rowbytes = pngRowBytes pw (pngBitsPerPixel bc h.bitDepth)
  hbpp1 : 1 ≤ pngBytesPerFilter (pngBitsPerPixel bc h.bitDepth)
  hbppRB : pngBytesPerFilter (pngBitsPerPixel bc h.bitDepth) ≤ rowbytes
  hxs32 : xs < 4294967296
  hxst32 : xst < 4294967296
  hys32 : ys < 4294967296
  hyst32 : yst < 4294967296
  hpw32 : pw < 4294967296
  hph32 : ph < 4294967296
  hdstxall : ∀ k, k < pw → xs + k * xst < 4294967296
  hdstYall : ∀ k, k < ph → ys + k * yst < 4294967296

theorem PdrRowCfg.transport
    {s s' : State} {h : PngInfo} {bc : Nat} {d : List UInt8}
    {bytesBd rawBd outBd xs ys xst yst pw ph rowbytes : Nat}
    (cfg : PdrRowCfg s h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes)
    (hL : ∀ k, k < 42 → k ≠ 22 → k ≠ 32 → k ≠ 33 → k ≠ 34 → k ≠ 35 → k ≠ 36 →
      k ≠ 37 → k ≠ 38 → k ≠ 39 → k ≠ 40 → k ≠ 41 → s'.locals k = s.locals k)
    (hPres : ∀ b, b ≠ outBd → b ≠ rawBd → s'.mem b = s.mem b)
    (hro' : s'.ro = s.ro) :
    PdrRowCfg s' h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes := by
  refine {
    hv := cfg.hv,
    h0 := ?_, h1 := ?_, h4 := ?_, h6 := ?_, h7 := ?_, h8 := ?_, h9 := ?_,
    h11 := ?_, h12 := ?_, h14 := ?_, h15 := ?_, h16 := ?_, h17 := ?_, h18 := ?_,
    h21 := ?_, h23 := ?_, h25 := ?_, h26 := ?_, h27 := ?_, h28 := ?_,
    h29 := ?_, h30 := ?_, h31 := ?_,
    hmemD := ?_, hneOR := cfg.hneOR, hneOB := cfg.hneOB, hneBR := cfg.hneBR,
    hro := ?_, hraw64 := cfg.hraw64, hd64 := cfg.hd64,
    hpal32 := cfg.hpal32, htrns32 := cfg.htrns32,
    hpalBound := cfg.hpalBound, htrnsBound := cfg.htrnsBound,
    hrowbytesEq := cfg.hrowbytesEq, hbpp1 := cfg.hbpp1, hbppRB := cfg.hbppRB,
    hxs32 := cfg.hxs32, hxst32 := cfg.hxst32, hys32 := cfg.hys32, hyst32 := cfg.hyst32,
    hpw32 := cfg.hpw32, hph32 := cfg.hph32,
    hdstxall := cfg.hdstxall, hdstYall := cfg.hdstYall }
  all_goals try (rw [hro']; exact cfg.hro)
  · rw [hL 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h0
  · rw [hL 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h1
  · rw [hL 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h4
  · rw [hL 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h6
  · rw [hL 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h7
  · rw [hL 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h8
  · rw [hL 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h9
  · rw [hL 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h11
  · rw [hL 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h12
  · rw [hL 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h14
  · rw [hL 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h15
  · rw [hL 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h16
  · rw [hL 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h17
  · rw [hL 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h18
  · rw [hL 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h21
  · rw [hL 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h23
  · rw [hL 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h25
  · rw [hL 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h26
  · rw [hL 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h27
  · rw [hL 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h28
  · rw [hL 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h29
  · rw [hL 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h30
  · rw [hL 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact cfg.h31
  · rw [hPres bytesBd cfg.hneOB.symm cfg.hneBR]; exact cfg.hmemD

theorem PdrRowCfg.transport_lt33
    {s s' : State} {h : PngInfo} {bc : Nat} {d : List UInt8}
    {bytesBd rawBd outBd xs ys xst yst pw ph rowbytes : Nat}
    (cfg : PdrRowCfg s h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes)
    (hL : ∀ k, k < 33 → k ≠ 22 → k ≠ 32 → s'.locals k = s.locals k)
    (hPres : ∀ b, b ≠ outBd → b ≠ rawBd → s'.mem b = s.mem b)
    (hro' : s'.ro = s.ro) :
    PdrRowCfg s' h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes := by
  refine cfg.transport ?_ hPres hro'
  intro k hk h22 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41
  exact hL k (by omega) h22 h32

-- Definitions mirroring the generated loop1 body.
def pdrLoop1Set33 : Stmt :=
  .set 33 (.load (.int u8) (.index (.var 1) (.var 22) 1))
def pdrLoop1Set34 : Stmt :=
  .set 34 (.bin .add (some u64) (.var 22)
    (.cast u64 (.const (.int u32 1))))
def pdrLoop1Set35 : Stmt :=
  .set 35 (.cond (.bin .eq (some u32) (.var 32) (.const (.int u32 0)))
    (.cast u64 (.const (.int u32 0)))
    (.bin .sub (some u64) (.var 22) (.var 31)))
def pdrLoop1Set36 : Stmt :=
  .set 36 (.cond (.bin .eq (some u32) (.var 32) (.const (.int u32 0)))
    (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨32, true⟩ 1)))
def pdrLoop1Set38 : Stmt :=
  .set 38 (.bin .add (some u32) (.var 26)
    (.bin .mul (some u32) (.var 32) (.var 28)))
def pdrLoop1Call : Stmt :=
  .call (some 37) 32 [.var 1, .var 34, .var 35, .var 36, .var 31, .var 14, .var 33]
def pdrLoop1Check : Stmt :=
  .ite (.bin .eq (some i32) (.var 37) (.const (.int ⟨32, true⟩ 0)))
    (.ret (some (.const (.int ⟨32, true⟩ 28)))) .skip
def pdrLoop1Set22 : Stmt :=
  .set 22 (.cast u64 (.bin .add (some u64) (.cast u64 (.var 22))
    (.cast u64 (.bin .add (some u64) (.cast u64 (.const (.int u32 1))) (.var 31)))))
def pdrLoop1Set39 : Stmt :=
  .set 39 (.const (.int u32 0))
def pdrLoop1Body : Stmt :=
  .ite (.bin .lt (some u32) (.var 32) (.var 30))
    (.seq pdrLoop1Set33 (.seq pdrLoop1Set34 (.seq pdrLoop1Set35
      (.seq pdrLoop1Set36 (.seq pdrLoop1Set38 (.seq pdrLoop1Call
        (.seq pdrLoop1Check (.seq pdrLoop1Set22
          (.seq pdrLoop1Set39 Gen.ni_png_decode_raw_into_loop0)))))))))
    .brk
def pdrLoop1Step : Stmt :=
  .set 32 (.cast u32 (.bin .add (some u32) (.cast u32 (.var 32)) (.const (.int u32 1))))

theorem pdr_loop1_gen_eq :
    Gen.ni_png_decode_raw_into_loop1 = .loop pdrLoop1Body pdrLoop1Step := by
  simp only [Gen.ni_png_decode_raw_into_loop1, pdrLoop1Body, pdrLoop1Step,
    pdrLoop1Set33, pdrLoop1Set34, pdrLoop1Set35, pdrLoop1Set36, pdrLoop1Set38,
    pdrLoop1Call, pdrLoop1Check, pdrLoop1Set22, pdrLoop1Set39]

/-- Slice of a patched list. -/
theorem pdr_patch_slice (d : List UInt8) (base : Nat) (acc : List UInt8)
    (hbd : base + acc.length ≤ d.length) :
    ((patch d base acc).drop base).take acc.length = acc := by
  have hlen : (patch d base acc).length = d.length := patch_length d base acc
  apply List.ext_getElem
  · simp [List.length_take, hlen]; omega
  · intro i hiL hiR
    have hgetD : (((patch d base acc).drop base).take acc.length).getD i 0 = acc.getD i 0 := by
      rw [getD_drop_take (patch d base acc) base acc.length i (by simpa using hiR)]
      exact patch_getD_mem d base i acc hbd (by simpa using hiR)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL,
      List.getElem?_eq_getElem hiR] using hgetD

/-! ### Specification unfolding and unfilter bridge -/

theorem pdr_rowLoop_zero (d : List UInt8) (h : PngInfo)
    (bpp rowStride lw lh ph y rawOff rowbytes pw xStart yStart xStep yStep : Nat)
    (rb ob : List UInt8) :
    pngDecodeRaw.rowLoop d h bpp rowStride lw lh 0 ph y rawOff rowbytes pw
      xStart yStart xStep yStep rb ob = .ok (ob, rawOff, rb) := by
  rw [pngDecodeRaw.rowLoop.eq_1]
  rfl

theorem pdr_rowLoop_succ (d : List UInt8) (h : PngInfo)
    (bpp rowStride lw lh fuel ph y rawOff rowbytes pw xStart yStart xStep yStep : Nat)
    (rb ob : List UInt8) :
    pngDecodeRaw.rowLoop d h bpp rowStride lw lh (fuel + 1) ph y rawOff rowbytes pw
      xStart yStart xStep yStep rb ob =
      if y ≥ ph then .ok (ob, rawOff, rb)
      else
        let filter := (rb.getD rawOff 0).toNat
        let filtered := (rb.drop (rawOff + 1)).take rowbytes
        let prev := if y = 0 then [] else (rb.drop (rawOff - rowbytes)).take rowbytes
        match pngUnfilterRow filtered prev rowbytes bpp filter with
        | none => .error 28
        | some recon =>
          let rb' := pngSetBytes rb (rawOff + 1) recon
          match pngDecodeRaw.colLoop d h rowStride lw lh (pw + 1) pw 0 xStart xStep
              (yStart + y * yStep) recon ob with
          | .error e => .error e
          | .ok ob' =>
            pngDecodeRaw.rowLoop d h bpp rowStride lw lh fuel ph (y + 1)
              (rawOff + 1 + rowbytes) rowbytes pw xStart yStart xStep yStep rb' ob' := by
  rw [pngDecodeRaw.rowLoop.eq_1]
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  rfl

theorem pdr_colLoop_ok_length (d : List UInt8) (h : PngInfo)
    (rs lw lh : Nat) :
    ∀ (fuel pw x xs xst dy : Nat) (row ob ob' : List UInt8),
      pngDecodeRaw.colLoop d h rs lw lh fuel pw x xs xst dy row ob = .ok ob' →
      ob'.length = ob.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro pw x xs xst dy row ob ob' hcol
    rw [pdr_colLoop_zero] at hcol
    injection hcol with hEq
    rw [← hEq]
  | succ fuel ih =>
    intro pw x xs xst dy row ob ob' hcol
    rw [pdr_colLoop_succ] at hcol
    by_cases hx : x ≥ pw
    · simp [hx] at hcol
      rw [← hcol]
    · simp only [hx, if_false] at hcol
      by_cases hrange : xs + x * xst ≥ lw ∨ dy ≥ lh
      · simp only [hrange, if_true] at hcol
        exact ih pw (x + 1) xs xst dy row ob ob' hcol
      · simp only [hrange, if_false] at hcol
        cases hsample : pngSample d h row x with
        | none => simp [hsample] at hcol
        | some smp =>
          simp only [hsample] at hcol
          have hlen := ih pw (x + 1) xs xst dy row
            (pngSetBytes ob (dy * (lw * rs) + (xs + x * xst) * rs) smp) ob' hcol
          rw [hlen, pdr_pngSetBytes_length]

-- No unfilter output means the filter byte was outside 0..4. -/
theorem pdr_pngUnfilterRow_none (row prev : List UInt8) (rowbytes bpp filter : Nat) :
    pngUnfilterRow row prev rowbytes bpp filter = none ↔ filter > 4 := by
  unfold pngUnfilterRow
  by_cases h4 : filter > 4
  · simp [h4]
  · simp only [h4, if_false]
    by_cases h0 : filter = 0
    · simp [h0]
    · simp [h0]

/-- For filter bytes 0..4, `pngUnfilterRow` returns exactly the `getD []` value. -/
theorem pdr_pngUnfilterRow_some_getD (row prev : List UInt8) (rowbytes bpp filter : Nat)
    (hle : filter ≤ 4) :
    pngUnfilterRow row prev rowbytes bpp filter =
      some ((pngUnfilterRow row prev rowbytes bpp filter).getD []) := by
  have h4 : ¬ filter > 4 := by omega
  by_cases h0 : filter = 0
  · subst filter
    unfold pngUnfilterRow
    simp
  · rw [pngUnfilterRow_eq_outPrefix row prev rowbytes bpp filter h4 h0]
    simp

/-- Length of an unfiltered row. -/
theorem pdr_pngUnfilterRow_length (row prev : List UInt8) (rowbytes bpp filter : Nat)
    (h4 : filter ≤ 4) (hrow : row.length = rowbytes) :
    ∀ out, pngUnfilterRow row prev rowbytes bpp filter = some out → out.length = rowbytes := by
  intro out hout
  by_cases h0 : filter = 0
  · subst filter
    unfold pngUnfilterRow at hout
    simp at hout
    subst out
    exact hrow
  · have hgt : ¬ filter > 4 := by omega
    rw [pngUnfilterRow_eq_outPrefix row prev rowbytes bpp filter hgt h0] at hout
    injection hout with hout
    subst out
    exact outPrefix_length row prev bpp filter rowbytes

/-- The C `prev_off`/`has_prev` pair denotes the spec previous-row slice. -/
theorem pdr_prevList_eq (rb : List UInt8) (rawOff rowbytes y : Nat) :
    pngPrevList rb (if y = 0 then 0 else rawOff - rowbytes) rowbytes
      (if y = 0 then 0 else 1) =
      if y = 0 then [] else (rb.drop (rawOff - rowbytes)).take rowbytes := by
  by_cases hy : y = 0
  · simp [pngPrevList, hy]
  · simp [pngPrevList, hy]

/-! ### Evaluation of the loop1 setup assignments -/

theorem pdr_loop1_set33_exs
    (s : State) (h : PngInfo) {bc : Nat} (d rb : List UInt8)
    (bytesBd rawBd outBd xs ys xst yst pw ph rowbytes rawOff : Nat)
    (cfg : PdrRowCfg s h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes)
    (h22 : s.locals 22 = some (.int u64 rawOff))
    (hmemRaw : s.mem rawBd = some rb)
    (hoff : rawOff < rb.length) :
    let v := byteAt rb rawOff
    ∃ s33, ExS Gen.prog s pdrLoop1Set33 .normal s33 ∧
      s33.locals 33 = some (.int u8 v) ∧
      (∀ k, k ≠ 33 → s33.locals k = s.locals k) ∧
      s33.mem = s.mem ∧ s33.ro = s.ro := by
  intro v
  have hidx := pdr_ev_index_u64 (elem := 1) (s := s) (b := rawBd) (o := 0)
    hmemRaw (EvE.var cfg.h1) (EvE.var h22) (by simp; omega)
  have hidx' : EvE Gen.prog s (.index (.var 1) (.var 22) 1) (.ptr rawBd rawOff) := by
    simpa using hidx
  have hload := pdr_ev_load_u8_at hmemRaw hidx' hoff
  let s33 : State := { s with locals := s.locals.upd 33 (.int u8 v) }
  refine ⟨s33, ?_, ?_, ?_, rfl, rfl⟩
  · unfold pdrLoop1Set33
    exact ExS.set (i := 33) hload
  · simp [s33, Locals.upd, v]
  · intro k hk
    simp [s33, Locals.upd, hk]

theorem pdr_loop1_set34_exs
    (s : State) (h : PngInfo) {bc : Nat} (d : List UInt8)
    (bytesBd rawBd outBd xs ys xst yst pw ph rowbytes rawOff : Nat)
    (cfg : PdrRowCfg s h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes)
    (h22 : s.locals 22 = some (.int u64 rawOff))
    (h64 : rawOff + 1 < 18446744073709551616) :
    ∃ s34, ExS Gen.prog s pdrLoop1Set34 .normal s34 ∧
      s34.locals 34 = some (.int u64 (rawOff + 1)) ∧
      (∀ k, k ≠ 34 → s34.locals k = s.locals k) ∧
      s34.mem = s.mem ∧ s34.ro = s.ro := by
  have hc : EvE Gen.prog s (.cast u64 (.const (.int u32 1))) (.int u64 1) :=
    EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide))
  have hadd := pdr_ev_u64_add_exact (EvE.var h22) hc h64
  let v : Val := .int u64 (rawOff + 1)
  let s34 : State := { s with locals := s.locals.upd 34 v }
  refine ⟨s34, ?_, ?_, ?_, rfl, rfl⟩
  · unfold pdrLoop1Set34
    exact ExS.set (i := 34) hadd
  · simp [s34, Locals.upd, v]
  · intro k hk
    simp [s34, Locals.upd, hk]

theorem pdr_loop1_set35_exs
    (s : State) (h : PngInfo) {bc : Nat} (d : List UInt8)
    (bytesBd rawBd outBd xs ys xst yst pw ph rowbytes rawOff y : Nat)
    (cfg : PdrRowCfg s h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes)
    (h22 : s.locals 22 = some (.int u64 rawOff))
    (h32 : s.locals 32 = some (.int u32 y))
    (hsub : y ≠ 0 → rowbytes ≤ rawOff) :
    let prevOff := if y = 0 then 0 else rawOff - rowbytes
    ∃ s35, ExS Gen.prog s pdrLoop1Set35 .normal s35 ∧
      s35.locals 35 = some (.int u64 prevOff) ∧
      (∀ k, k ≠ 35 → s35.locals k = s.locals k) ∧
      s35.mem = s.mem ∧ s35.ro = s.ro := by
  intro prevOff
  have hcond : EvE Gen.prog s
      (.bin .eq (some u32) (.var 32) (.const (.int u32 0)))
      (boolVal (decide (y = 0))) := by
    refine EvE.bin (EvE.var h32) (EvE.const _) ?_
    rw [pdr_bin_u32_eq]
  by_cases hy : y = 0
  · have hbranch : EvE Gen.prog s (.cast u64 (.const (.int u32 0))) (.int u64 0) :=
      EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide))
    have hcondv : EvE Gen.prog s
        (.cond (.bin .eq (some u32) (.var 32) (.const (.int u32 0)))
          (.cast u64 (.const (.int u32 0)))
          (.bin .sub (some u64) (.var 22) (.var 31)))
        (.int u64 0) := by
      have hbc' : truthy (boolVal (decide (y = 0))) = .ok true := by
        simpa [hy] using (truthy_boolVal true)
      exact EvE.cond hcond hbc' hbranch
    have hprev : prevOff = 0 := by simp [prevOff, hy]
    let v : Val := .int u64 0
    let s35 : State := { s with locals := s.locals.upd 35 v }
    refine ⟨s35, ?_, ?_, ?_, rfl, rfl⟩
    · unfold pdrLoop1Set35
      exact ExS.set (i := 35) hcondv
    · simp [s35, Locals.upd, v, hprev]
    · intro k hk; simp [s35, Locals.upd, hk]
  · have hsubev : EvE Gen.prog s (.bin .sub (some u64) (.var 22) (.var 31))
        (.int u64 (rawOff - rowbytes)) :=
      pdr_ev_u64_sub_exact (EvE.var h22) (EvE.var cfg.h31) (hsub hy)
    have hcondv : EvE Gen.prog s
        (.cond (.bin .eq (some u32) (.var 32) (.const (.int u32 0)))
          (.cast u64 (.const (.int u32 0)))
          (.bin .sub (some u64) (.var 22) (.var 31)))
        (.int u64 (rawOff - rowbytes)) := by
      have hbc' : truthy (boolVal (decide (y = 0))) = .ok false := by
        simpa [show decide (y = 0) = false by simp [hy]] using (truthy_boolVal false)
      exact EvE.cond hcond hbc' hsubev
    have hprev : prevOff = rawOff - rowbytes := by simp [prevOff, hy]
    let v : Val := .int u64 (rawOff - rowbytes)
    let s35 : State := { s with locals := s.locals.upd 35 v }
    refine ⟨s35, ?_, ?_, ?_, rfl, rfl⟩
    · unfold pdrLoop1Set35
      exact ExS.set (i := 35) hcondv
    · simp [s35, Locals.upd, v, hprev]
    · intro k hk; simp [s35, Locals.upd, hk]

theorem pdr_loop1_set36_exs
    (s : State) (h : PngInfo) {bc : Nat} (d : List UInt8)
    (bytesBd rawBd outBd xs ys xst yst pw ph rowbytes y : Nat)
    (cfg : PdrRowCfg s h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes)
    (h32 : s.locals 32 = some (.int u32 y)) :
    let hasPrev := if y = 0 then (0 : Nat) else 1
    ∃ s36, ExS Gen.prog s pdrLoop1Set36 .normal s36 ∧
      s36.locals 36 = some (.int i32 hasPrev) ∧
      (∀ k, k ≠ 36 → s36.locals k = s.locals k) ∧
      s36.mem = s.mem ∧ s36.ro = s.ro := by
  intro hasPrev
  have hcond : EvE Gen.prog s
      (.bin .eq (some u32) (.var 32) (.const (.int u32 0)))
      (boolVal (decide (y = 0))) := by
    refine EvE.bin (EvE.var h32) (EvE.const _) ?_
    rw [pdr_bin_u32_eq]
  by_cases hy : y = 0
  · have hbc' : truthy (boolVal (decide (y = 0))) = .ok true := by
      simpa [hy] using (truthy_boolVal true)
    have hbranch : EvE Gen.prog s (.const (.int i32 0)) (.int i32 0) := EvE.const _
    have hcondv : EvE Gen.prog s
        (.cond (.bin .eq (some u32) (.var 32) (.const (.int u32 0)))
          (.const (.int i32 0)) (.const (.int i32 1)))
        (.int i32 0) := EvE.cond hcond hbc' hbranch
    have hprev : hasPrev = 0 := by simp [hasPrev, hy]
    let v : Val := .int i32 0
    let s36 : State := { s with locals := s.locals.upd 36 v }
    refine ⟨s36, ?_, ?_, ?_, rfl, rfl⟩
    · unfold pdrLoop1Set36
      exact ExS.set (i := 36) hcondv
    · simp [s36, Locals.upd, v, hprev]
    · intro k hk; simp [s36, Locals.upd, hk]
  · have hbc' : truthy (boolVal (decide (y = 0))) = .ok false := by
      simpa [show decide (y = 0) = false by simp [hy]] using (truthy_boolVal false)
    have hbranch : EvE Gen.prog s (.const (.int i32 1)) (.int i32 1) := EvE.const _
    have hcondv : EvE Gen.prog s
        (.cond (.bin .eq (some u32) (.var 32) (.const (.int u32 0)))
          (.const (.int i32 0)) (.const (.int i32 1)))
        (.int i32 1) := EvE.cond hcond hbc' hbranch
    have hprev : hasPrev = 1 := by simp [hasPrev, hy]
    let v : Val := .int i32 1
    let s36 : State := { s with locals := s.locals.upd 36 v }
    refine ⟨s36, ?_, ?_, ?_, rfl, rfl⟩
    · unfold pdrLoop1Set36
      exact ExS.set (i := 36) hcondv
    · simp [s36, Locals.upd, v, hprev]
    · intro k hk; simp [s36, Locals.upd, hk]

theorem pdr_loop1_set38_exs
    (s : State) (h : PngInfo) {bc : Nat} (d : List UInt8)
    (bytesBd rawBd outBd xs ys xst yst pw ph rowbytes y : Nat)
    (cfg : PdrRowCfg s h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes)
    (h32 : s.locals 32 = some (.int u32 y))
    (hy : y < ph) :
    ∃ s38, ExS Gen.prog s pdrLoop1Set38 .normal s38 ∧
      s38.locals 38 = some (.int u32 (ys + y * yst)) ∧
      (∀ k, k ≠ 38 → s38.locals k = s.locals k) ∧
      s38.mem = s.mem ∧ s38.ro = s.ro := by
  have hlt := cfg.hdstYall y hy
  have hmul : y * yst < 4294967296 := by omega
  have hmulEv := pdr_ev_u32_mul_exact (EvE.var h32) (EvE.var cfg.h28) hmul
  have haddEv := pdr_ev_u32_add_exact (EvE.var cfg.h26) hmulEv hlt
  let v : Val := .int u32 (ys + y * yst)
  let s38 : State := { s with locals := s.locals.upd 38 v }
  refine ⟨s38, ?_, ?_, ?_, rfl, rfl⟩
  · unfold pdrLoop1Set38
    exact ExS.set (i := 38) haddEv
  · simp [s38, Locals.upd, v]
  · intro k hk
    simp [s38, Locals.upd, hk]

/-! ### Unfilter call and the remaining loop1 assignments -/

theorem pdr_loop1_call_exs
    (s : State) (h : PngInfo) (rb : List UInt8)
    (rawBd rowbytes bpp filter curOff prevOff hasPrev : Nat)
    (h1 : s.locals 1 = some (.ptr rawBd 0))
    (h34 : s.locals 34 = some (.int u64 curOff))
    (h35 : s.locals 35 = some (.int u64 prevOff))
    (h36 : s.locals 36 = some (.int i32 hasPrev))
    (h31 : s.locals 31 = some (.int u64 rowbytes))
    (h14 : s.locals 14 = some (.int u64 bpp))
    (h33 : s.locals 33 = some (.int u8 filter))
    (hmemRaw : s.mem rawBd = some rb)
    (hro : s.ro = false)
    (hlen : rb.length < 2 ^ 64)
    (hrb : curOff + rowbytes ≤ rb.length)
    (hpb : hasPrev = 1 → prevOff + rowbytes ≤ rb.length)
    (hdisj : hasPrev = 1 → prevOff + rowbytes ≤ curOff ∨ curOff + rowbytes ≤ prevOff)
    (hbpp1 : 1 ≤ bpp) (hbppRB : bpp ≤ rowbytes)
    (hfilter : filter < 256)
    (hhas : hasPrev = 0 ∨ hasPrev = 1) :
    let finalBlk := if filter > 4 then rb
      else patch rb curOff ((pngUnfilterRow ((rb.drop curOff).take rowbytes)
        (pngPrevList rb prevOff rowbytes hasPrev) rowbytes bpp filter).getD [])
    let ret := if filter > 4 then 0 else 1
    ∃ sU, ExS Gen.prog s pdrLoop1Call .normal sU ∧
      sU.locals 37 = some (.int i32 ret) ∧
      sU.mem = s.mem.upd rawBd finalBlk ∧
      (∀ k, k ≠ 37 → sU.locals k = s.locals k) ∧
      (∀ b, b ≠ rawBd → sU.mem b = s.mem b) ∧
      sU.ro = s.ro := by
  intro finalBlk ret
  have hargs : EvArgs Gen.prog s
      [.var 1, .var 34, .var 35, .var 36, .var 31, .var 14, .var 33]
      [.ptr rawBd 0, .int u64 curOff, .int u64 prevOff, .int i32 hasPrev,
       .int u64 rowbytes, .int u64 bpp, .int u8 filter] :=
    EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h34) (EvArgs.cons (EvE.var h35)
      (EvArgs.cons (EvE.var h36) (EvArgs.cons (EvE.var h31)
        (EvArgs.cons (EvE.var h14) (EvArgs.cons (EvE.var h33) EvArgs.nil))))))
  obtain ⟨sBody, hbody, hmemBody, hpresBody, hroBody⟩ :=
    ni_png_unfilter_row_exs (m := s.mem) (bd := rawBd) (d := rb)
      hmemRaw curOff prevOff rowbytes bpp filter hasPrev
      hlen hrb hpb hdisj hbpp1 hbppRB hfilter hhas
  have hbodyR : ExS Gen.prog
      ⟨frameLocals Gen.ni_png_unfilter_row.params
        [.ptr rawBd 0, .int u64 curOff, .int u64 prevOff, .int i32 hasPrev,
         .int u64 rowbytes, .int u64 bpp, .int u8 filter], s.mem, s.ro⟩
      Gen.ni_png_unfilter_row.body (.ret (some (.int i32 ret))) sBody := by
    simpa [finalBlk, ret, hro, Gen.ni_png_unfilter_row] using hbody
  have hcall := ExS.call_dst (f := 32) (d := 37) hargs rfl rfl hbodyR
  let sU : State :=
    { locals := s.locals.upd 37 (.int i32 ret),
      mem := s.mem.upd rawBd finalBlk, ro := s.ro }
  refine ⟨sU, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [pdrLoop1Call, sU, hmemBody, finalBlk, ret] using hcall
  · simp [sU, Locals.upd]
  · rfl
  · intro k hk
    simp [sU, Locals.upd, hk]
  · intro b hb
    simp [sU, Mem.upd, hb]
  · rfl

theorem pdr_loop1_check_zero_exs (s : State)
    (h37 : s.locals 37 = some (.int i32 0)) :
    ExS Gen.prog s pdrLoop1Check (.ret (some (.int i32 28))) s := by
  have hb : evalBin .eq (some i32) (.int i32 0) (.int i32 0) = .ok (boolVal true) := by
    rw [pdr_bin_i32_eq 0 0 (by decide) (by decide)]
    rfl
  have heq : EvE Gen.prog s
      (.bin .eq (some i32) (.var 37) (.const (.int i32 0))) (boolVal true) :=
    EvE.bin (EvE.var h37) (EvE.const _) hb
  unfold pdrLoop1Check
  exact ExS.ite heq (truthy_boolVal true) (ExS.ret (EvE.const _))

theorem pdr_loop1_check_one_exs (s : State)
    (h37 : s.locals 37 = some (.int i32 1)) :
    ExS Gen.prog s pdrLoop1Check .normal s := by
  have hb : evalBin .eq (some i32) (.int i32 1) (.int i32 0) = .ok (boolVal false) := by
    rw [pdr_bin_i32_eq 1 0 (by decide) (by decide)]
    rfl
  have heq : EvE Gen.prog s
      (.bin .eq (some i32) (.var 37) (.const (.int i32 0))) (boolVal false) :=
    EvE.bin (EvE.var h37) (EvE.const _) hb
  unfold pdrLoop1Check
  exact ExS.ite heq (truthy_boolVal false) ExS.skip

theorem pdr_loop1_set22_exs
    (s : State) (h : PngInfo) {bc : Nat} (d : List UInt8)
    (bytesBd rawBd outBd xs ys xst yst pw ph rowbytes rawOff : Nat)
    (cfg : PdrRowCfg s h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes)
    (h22 : s.locals 22 = some (.int u64 rawOff))
    (h64 : rawOff + 1 + rowbytes < 18446744073709551616) :
    ∃ s22, ExS Gen.prog s pdrLoop1Set22 .normal s22 ∧
      s22.locals 22 = some (.int u64 (rawOff + 1 + rowbytes)) ∧
      (∀ k, k ≠ 22 → s22.locals k = s.locals k) ∧
      s22.mem = s.mem ∧ s22.ro = s.ro := by
  have hraw64 : rawOff < 18446744073709551616 := by omega
  have hrb64 : rowbytes < 18446744073709551616 := by omega
  have hc1 : EvE Gen.prog s (.cast u64 (.const (.int u32 1))) (.int u64 1) :=
    EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide))
  have hsum1 : EvE Gen.prog s
      (.bin .add (some u64) (.cast u64 (.const (.int u32 1))) (.var 31))
      (.int u64 (1 + rowbytes)) :=
    pdr_ev_u64_add_exact hc1 (EvE.var cfg.h31) (by omega)
  have hsum1c : EvE Gen.prog s
      (.cast u64 (.bin .add (some u64) (.cast u64 (.const (.int u32 1))) (.var 31)))
      (.int u64 (1 + rowbytes)) :=
    EvE.cast hsum1 (pdr_cast_u64_self (1 + rowbytes) (by omega))
  have hc22 : EvE Gen.prog s (.cast u64 (.var 22)) (.int u64 rawOff) :=
    EvE.cast (EvE.var h22) (pdr_cast_u64_self rawOff hraw64)
  have hsum2 : EvE Gen.prog s
      (.bin .add (some u64) (.cast u64 (.var 22))
        (.cast u64 (.bin .add (some u64) (.cast u64 (.const (.int u32 1))) (.var 31))))
      (.int u64 (rawOff + (1 + rowbytes))) :=
    pdr_ev_u64_add_exact hc22 hsum1c (by omega)
  have hfin : EvE Gen.prog s
      (.cast u64 (.bin .add (some u64) (.cast u64 (.var 22))
        (.cast u64 (.bin .add (some u64) (.cast u64 (.const (.int u32 1))) (.var 31)))))
      (.int u64 (rawOff + 1 + rowbytes)) := by
    have hsum' : rawOff + (1 + rowbytes) = rawOff + 1 + rowbytes := by omega
    rw [hsum'] at hsum2
    exact EvE.cast hsum2 (pdr_cast_u64_self (rawOff + 1 + rowbytes) h64)
  let v : Val := .int u64 (rawOff + 1 + rowbytes)
  let s22 : State := { s with locals := s.locals.upd 22 v }
  refine ⟨s22, ?_, ?_, ?_, rfl, rfl⟩
  · unfold pdrLoop1Set22
    exact ExS.set (i := 22) hfin
  · simp [s22, Locals.upd, v]
  · intro k hk; simp [s22, Locals.upd, hk]

theorem pdr_loop1_set39_exs (s : State) :
    ∃ s39, ExS Gen.prog s pdrLoop1Set39 .normal s39 ∧
      s39.locals 39 = some (.int u32 0) ∧
      (∀ k, k ≠ 39 → s39.locals k = s.locals k) ∧
      s39.mem = s.mem ∧ s39.ro = s.ro := by
  let v : Val := .int u32 0
  let s39 : State := { s with locals := s.locals.upd 39 v }
  refine ⟨s39, ?_, ?_, ?_, rfl, rfl⟩
  · unfold pdrLoop1Set39
    exact ExS.set (i := 39) (EvE.const _)
  · simp [s39, Locals.upd, v]
  · intro k hk; simp [s39, Locals.upd, hk]

theorem pdr_loop1_body_exs
    (s : State) (h : PngInfo) {bc : Nat} (d rb ob : List UInt8)
    (bytesBd rawBd outBd xs ys xst yst pw ph rowbytes rawOff y : Nat)
    (cfg : PdrRowCfg s h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes)
    (h22 : s.locals 22 = some (.int u64 rawOff))
    (h32 : s.locals 32 = some (.int u32 y))
    (hmemRaw : s.mem rawBd = some rb)
    (hmemOut : s.mem outBd = some ob)
    (hrb64 : rb.length < 18446744073709551616)
    (hobLen : ob.length = h.outputSize)
    (hbound : rawOff + 1 + rowbytes ≤ rb.length)
    (hsub : y ≠ 0 → rowbytes ≤ rawOff)
    (hy : y < ph) :
    let filtered := (rb.drop (rawOff + 1)).take rowbytes
    let prev := if y = 0 then [] else (rb.drop (rawOff - rowbytes)).take rowbytes
    let filter := (rb.getD rawOff 0).toNat
    let dstY := ys + y * yst
    let bpp := pngBytesPerFilter (pngBitsPerPixel bc h.bitDepth)
    let stride := h.outChannels * h.outSampleBytes
    ((filter > 4 ∧
        ∃ s', ExS Gen.prog s pdrLoop1Body (.ret (some (.int i32 28))) s') ∨
      (filter ≤ 4 ∧
        ∃ recon, pngUnfilterRow filtered prev rowbytes bpp filter = some recon ∧
          ((pngDecodeRaw.colLoop d h stride h.width h.height (pw + 1) pw 0 xs xst dstY recon ob =
              .error 29 ∧
            ∃ s', ExS Gen.prog s pdrLoop1Body (.ret (some (.int i32 29))) s') ∨
           (∃ ob' rb' s',
              pngDecodeRaw.colLoop d h stride h.width h.height (pw + 1) pw 0 xs xst dstY recon ob =
                .ok ob' ∧
              rb' = pngSetBytes rb (rawOff + 1) recon ∧
              ExS Gen.prog s pdrLoop1Body .normal s' ∧
              s'.mem outBd = some ob' ∧ s'.mem rawBd = some rb' ∧
              (∀ b, b ≠ outBd → b ≠ rawBd → s'.mem b = s.mem b) ∧
              s'.locals 22 = some (.int u64 (rawOff + 1 + rowbytes)) ∧
              (∀ k, k < 33 → k ≠ 22 → s'.locals k = s.locals k) ∧
              s'.ro = s.ro)))) := by
  intro filtered prev filter dstY bpp stride
  let curOff := rawOff + 1
  let prevOff := if y = 0 then 0 else rawOff - rowbytes
  let hasPrev := if y = 0 then 0 else 1
  have hoffRaw : rawOff < rb.length := by omega
  have hcurLen : curOff + rowbytes ≤ rb.length := by dsimp [curOff]; omega
  have hrawOff64 : rawOff < 18446744073709551616 := by omega
  have hcur64 : rawOff + 1 < 18446744073709551616 := by omega
  -- set 33
  obtain ⟨s33, hE33, h33loc, h33pres, h33mem, h33ro⟩ :=
    pdr_loop1_set33_exs s h d rb bytesBd rawBd outBd xs ys xst yst pw ph rowbytes rawOff
      cfg h22 hmemRaw hoffRaw
  have h33loc' : s33.locals 33 = some (.int u8 filter) := h33loc
  have pres33 : ∀ k, k < 33 → s33.locals k = s.locals k :=
    fun k hk => h33pres k (by omega)
  have mem33 : s33.mem = s.mem := h33mem
  have ro33 : s33.ro = s.ro := h33ro
  have cfg33 : PdrRowCfg s33 h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes :=
    cfg.transport_lt33 (fun k hk _ _ => pres33 k hk) (fun b _ _ => by rw [mem33])
      (by rw [ro33])
  have h22_33 : s33.locals 22 = some (.int u64 rawOff) := by
    rw [pres33 22 (by decide)]; exact h22
  -- set 34
  obtain ⟨s34, hE34, h34loc, h34pres, h34mem, h34ro⟩ :=
    pdr_loop1_set34_exs s33 h d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes rawOff
      cfg33 h22_33 hcur64
  have h34loc' : s34.locals 34 = some (.int u64 curOff) := h34loc
  have pres34 : ∀ k, k < 33 → s34.locals k = s.locals k := fun k hk => by
    rw [h34pres k (by omega)]
    exact pres33 k hk
  have mem34 : s34.mem = s.mem := by rw [h34mem, mem33]
  have ro34 : s34.ro = s.ro := by rw [h34ro, ro33]
  have cfg34 : PdrRowCfg s34 h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes :=
    cfg.transport_lt33 (fun k hk _ _ => pres34 k hk) (fun b _ _ => by rw [mem34])
      (by rw [ro34])
  have h22_34 : s34.locals 22 = some (.int u64 rawOff) := by
    rw [pres34 22 (by decide)]; exact h22
  have h32_34 : s34.locals 32 = some (.int u32 y) := by
    rw [pres34 32 (by decide)]; exact h32
  -- set 35
  obtain ⟨s35, hE35, h35loc, h35pres, h35mem, h35ro⟩ :=
    pdr_loop1_set35_exs s34 h d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes rawOff y
      cfg34 h22_34 h32_34 hsub
  have h35loc' : s35.locals 35 = some (.int u64 prevOff) := h35loc
  have pres35 : ∀ k, k < 33 → s35.locals k = s.locals k := fun k hk => by
    rw [h35pres k (by omega)]
    exact pres34 k hk
  have mem35 : s35.mem = s.mem := by rw [h35mem, mem34]
  have ro35 : s35.ro = s.ro := by rw [h35ro, ro34]
  have cfg35 : PdrRowCfg s35 h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes :=
    cfg.transport_lt33 (fun k hk _ _ => pres35 k hk) (fun b _ _ => by rw [mem35])
      (by rw [ro35])
  have h32_35 : s35.locals 32 = some (.int u32 y) := by
    rw [pres35 32 (by decide)]; exact h32
  -- set 36
  obtain ⟨s36, hE36, h36loc, h36pres, h36mem, h36ro⟩ :=
    pdr_loop1_set36_exs s35 h d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes y
      cfg35 h32_35
  have h36loc' : s36.locals 36 = some (.int i32 hasPrev) := h36loc
  have pres36 : ∀ k, k < 33 → s36.locals k = s.locals k := fun k hk => by
    rw [h36pres k (by omega)]
    exact pres35 k hk
  have mem36 : s36.mem = s.mem := by rw [h36mem, mem35]
  have ro36 : s36.ro = s.ro := by rw [h36ro, ro35]
  have cfg36 : PdrRowCfg s36 h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes :=
    cfg.transport_lt33 (fun k hk _ _ => pres36 k hk) (fun b _ _ => by rw [mem36])
      (by rw [ro36])
  have h32_36 : s36.locals 32 = some (.int u32 y) := by
    rw [pres36 32 (by decide)]; exact h32
  -- set 38
  obtain ⟨s38, hE38, h38loc, h38pres, h38mem, h38ro⟩ :=
    pdr_loop1_set38_exs s36 h d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes y
      cfg36 h32_36 hy
  have h38loc' : s38.locals 38 = some (.int u32 dstY) := h38loc
  have pres38 : ∀ k, k < 33 → s38.locals k = s.locals k := fun k hk => by
    rw [h38pres k (by omega)]
    exact pres36 k hk
  have mem38 : s38.mem = s.mem := by rw [h38mem, mem36]
  have ro38 : s38.ro = s.ro := by rw [h38ro, ro36]
  have cfg38 : PdrRowCfg s38 h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes :=
    cfg.transport_lt33 (fun k hk _ _ => pres38 k hk) (fun b _ _ => by rw [mem38])
      (by rw [ro38])
  have h22_38 : s38.locals 22 = some (.int u64 rawOff) := by
    rw [pres38 22 (by decide)]; exact h22
  -- call arguments
  have h33_38 : s38.locals 33 = some (.int u8 filter) := by
    rw [h38pres 33 (by decide), h36pres 33 (by decide), h35pres 33 (by decide),
      h34pres 33 (by decide)]
    exact h33loc'
  have h34_38 : s38.locals 34 = some (.int u64 curOff) := by
    rw [h38pres 34 (by decide), h36pres 34 (by decide), h35pres 34 (by decide)]
    exact h34loc'
  have h35_38 : s38.locals 35 = some (.int u64 prevOff) := by
    rw [h38pres 35 (by decide), h36pres 35 (by decide)]
    exact h35loc'
  have h36_38 : s38.locals 36 = some (.int i32 hasPrev) := by
    rw [h38pres 36 (by decide)]
    exact h36loc'
  have hmemRaw38 : s38.mem rawBd = some rb := by rw [mem38]; exact hmemRaw
  have hro38 : s38.ro = false := by rw [ro38]; exact cfg.hro
  have hpb : hasPrev = 1 → prevOff + rowbytes ≤ rb.length := by
    intro hh
    have hy0 : y ≠ 0 := by
      intro hy0; simp [hasPrev, hy0] at hh
    simp [prevOff, hy0]
    omega
  have hdisj : hasPrev = 1 → prevOff + rowbytes ≤ curOff ∨ curOff + rowbytes ≤ prevOff := by
    intro hh
    have hy0 : y ≠ 0 := by
      intro hy0; simp [hasPrev, hy0] at hh
    left
    simp [prevOff, hy0]
    dsimp [curOff]
    omega
  have hhas : hasPrev = 0 ∨ hasPrev = 1 := by
    by_cases hy0 : y = 0 <;> simp [hasPrev, hy0]
  have hfiltlt : filter < 256 := by
    dsimp [filter]
    exact UInt8.toNat_lt (rb.getD rawOff 0)
  obtain ⟨sU, hEU, h37U, hmemU, hpresU, hpresMemU, hroU⟩ :=
    pdr_loop1_call_exs s38 h rb rawBd rowbytes bpp filter curOff prevOff hasPrev
      cfg38.h1 h34_38 h35_38 h36_38 cfg38.h31 cfg38.h14 h33_38 hmemRaw38 hro38
      hrb64 hcurLen hpb hdisj cfg.hbpp1 cfg.hbppRB hfiltlt hhas
  have presU : ∀ k, k < 33 → sU.locals k = s.locals k := fun k hk => by
    rw [hpresU k (by omega)]
    exact pres38 k hk
  have h22_U : sU.locals 22 = some (.int u64 rawOff) := by
    rw [presU 22 (by decide)]; exact h22
  have hprevEq : pngPrevList rb prevOff rowbytes hasPrev = prev := by
    dsimp [prevOff, hasPrev, prev]
    exact pdr_prevList_eq rb rawOff rowbytes y
  have hcond : EvE Gen.prog s
      (.bin .lt (some u32) (.var 32) (.var 30)) (boolVal true) :=
    pdr_ev_u32_lt_var_true h32 cfg.h30 hy
  by_cases hgt : filter > 4
  · -- filter out of range: unfilter returns 0, check returns 28
    have h37U0 : sU.locals 37 = some (.int i32 0) := by simpa [hgt] using h37U
    have hcheck : ExS Gen.prog sU pdrLoop1Check (.ret (some (.int i32 28))) sU :=
      pdr_loop1_check_zero_exs sU h37U0
    have hcheckRest : ExS Gen.prog sU
        (.seq pdrLoop1Check (.seq pdrLoop1Set22 (.seq pdrLoop1Set39
          Gen.ni_png_decode_raw_into_loop0)))
        (.ret (some (.int i32 28))) sU := ExS.seq_ret hcheck
    have hcallRest : ExS Gen.prog s38
        (.seq pdrLoop1Call (.seq pdrLoop1Check (.seq pdrLoop1Set22
          (.seq pdrLoop1Set39 Gen.ni_png_decode_raw_into_loop0))))
        (.ret (some (.int i32 28))) sU := ExS.seq hEU hcheckRest
    have hchain : ExS Gen.prog s
        (.seq pdrLoop1Set33 (.seq pdrLoop1Set34 (.seq pdrLoop1Set35
          (.seq pdrLoop1Set36 (.seq pdrLoop1Set38
            (.seq pdrLoop1Call (.seq pdrLoop1Check (.seq pdrLoop1Set22
              (.seq pdrLoop1Set39 Gen.ni_png_decode_raw_into_loop0)))))))))
        (.ret (some (.int i32 28))) sU :=
      ExS.seq hE33 (ExS.seq hE34 (ExS.seq hE35 (ExS.seq hE36 (ExS.seq hE38 hcallRest))))
    have hbody : ExS Gen.prog s pdrLoop1Body (.ret (some (.int i32 28))) sU := by
      unfold pdrLoop1Body
      exact ExS.ite (a := _) (b := .brk) hcond (truthy_boolVal true) hchain
    left
    refine ⟨hgt, sU, hbody⟩
  · -- valid filter: continue after unfilter
    have hle : filter ≤ 4 := by omega
    let out : List UInt8 := (pngUnfilterRow filtered prev rowbytes bpp filter).getD []
    have hsome : pngUnfilterRow filtered prev rowbytes bpp filter = some out :=
      pdr_pngUnfilterRow_some_getD filtered prev rowbytes bpp filter hle
    have houtLenRow : out.length = rowbytes := by
      have hrowlen : filtered.length = rowbytes := by
        dsimp [filtered]
        simp [List.length_take, List.length_drop]
        omega
      exact pdr_pngUnfilterRow_length filtered prev rowbytes bpp filter hle hrowlen out hsome
    have h37U1 : sU.locals 37 = some (.int i32 1) := by simpa [hgt] using h37U
    have hcheck : ExS Gen.prog sU pdrLoop1Check .normal sU :=
      pdr_loop1_check_one_exs sU h37U1
    have hmemU0 : sU.mem = s38.mem.upd rawBd (patch rb curOff out) := by
      simpa [curOff, filtered, hprevEq, out, hgt] using hmemU
    have hmemU_s : sU.mem = s.mem.upd rawBd (patch rb curOff out) := by
      rw [hmemU0, mem38]
    have hroU_s : sU.ro = s.ro := by rw [hroU, ro38]
    have cfgU : PdrRowCfg sU h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes :=
      cfg.transport_lt33 (fun k hk _ _ => presU k hk)
        (fun b hbo hbr => by rw [hmemU_s]; simp [Mem.upd, hbr])
        (by rw [hroU_s])
    have h64 : rawOff + 1 + rowbytes < 18446744073709551616 := by omega
    obtain ⟨s22, hE22, h22loc, h22pres, h22mem, h22ro⟩ :=
      pdr_loop1_set22_exs sU h d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes rawOff
        cfgU h22_U h64
    obtain ⟨s39, hE39, h39loc, h39pres, h39mem, h39ro⟩ :=
      pdr_loop1_set39_exs s22
    have mem39U : s39.mem = sU.mem := by rw [h39mem, h22mem]
    have ro39U : s39.ro = sU.ro := by rw [h39ro, h22ro]
    have cfg39 : PdrRowCfg s39 h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes :=
      cfgU.transport_lt33
        (fun k hk hk22 _ => by rw [h39pres k (by omega), h22pres k hk22])
        (fun b _ _ => by rw [mem39U]) (ro39U)
    have h34_U : sU.locals 34 = some (.int u64 curOff) := by
      rw [hpresU 34 (by decide)]; exact h34_38
    have h34_39 : s39.locals 34 = some (.int u64 curOff) := by
      rw [h39pres 34 (by decide), h22pres 34 (by decide)]; exact h34_U
    have h38_U : sU.locals 38 = some (.int u32 dstY) := by
      rw [hpresU 38 (by decide)]; exact h38loc'
    have h38_39 : s39.locals 38 = some (.int u32 dstY) := by
      rw [h39pres 38 (by decide), h22pres 38 (by decide)]; exact h38_U
    have hmemRawU_s : sU.mem rawBd = some (patch rb curOff out) := by
      rw [hmemU_s]; simp [Mem.upd]
    have hmemOutU_s : sU.mem outBd = some ob := by
      rw [hmemU_s]
      simp [Mem.upd, cfg.hneOR, mem38, hmemOut]
    have hmemRaw39 : s39.mem rawBd = some (patch rb curOff out) := by
      rw [mem39U]; exact hmemRawU_s
    have hmemOut39 : s39.mem outBd = some ob := by
      rw [mem39U]; exact hmemOutU_s
    have hpatchLen : (patch rb curOff out).length = rb.length := patch_length rb curOff out
    have hpatchSlice : ((patch rb curOff out).drop curOff).take rowbytes = out := by
      have hbd : curOff + out.length ≤ rb.length := by rw [houtLenRow]; exact hcurLen
      have := pdr_patch_slice rb curOff out hbd
      simpa [houtLenRow] using this
    have hbdRaw : rawOff + 1 + out.length ≤ rb.length := by
      rw [houtLenRow]; exact hbound
    have hrawBLen : (patch rb curOff out).length < 2 ^ 64 := by
      rw [hpatchLen]
      have hp : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      omega
    have hrowbytesEq : rowbytes = pngRowBytes pw (pngBitsPerPixel bc h.bitDepth) :=
      cfg.hrowbytesEq
    have hcolCfg : PdrColCfg s39 h bc d out (patch rb curOff out)
        bytesBd rawBd outBd curOff xs xst pw dstY rowbytes := {
      hv := cfg.hv,
      h0 := cfg39.h0, h1 := cfg39.h1, h4 := cfg39.h4,
      h6 := cfg39.h6, h7 := cfg39.h7, h8 := cfg39.h8, h9 := cfg39.h9,
      h11 := cfg39.h11, h12 := cfg39.h12, h15 := cfg39.h15,
      h16 := cfg39.h16, h17 := cfg39.h17, h18 := cfg39.h18,
      h21 := cfg39.h21, h25 := cfg39.h25, h27 := cfg39.h27, h29 := cfg39.h29,
      h34 := h34_39, h38 := h38_39,
      hmemD := cfg39.hmemD, hmemRaw := hmemRaw39,
      hneOR := cfg.hneOR, hneOB := cfg.hneOB, hro := cfg39.hro,
      hraw64 := hrawBLen, hd64 := cfg.hd64,
      hrowEq := hpatchSlice, hcurBound := by rw [hpatchLen]; exact hcurLen,
      hpal32 := cfg.hpal32, htrns32 := cfg.htrns32,
      hpalBound := cfg.hpalBound, htrnsBound := cfg.htrnsBound,
      hrowbytesEq := hrowbytesEq,
      hxs32 := cfg.hxs32, hxst32 := cfg.hxst32, hpw32 := cfg.hpw32,
      hdstxall := cfg.hdstxall }
    have hout64 : ob.length < 18446744073709551616 := by
      rw [hobLen]; exact cfg.hv.output64
    have hcolres := pdr_col_loop_exs h d out (patch rb curOff out)
      bytesBd rawBd outBd curOff xs xst pw dstY rowbytes pw 0 s39 ob
      (by omega) hcolCfg h39loc hmemOut39 hout64 hobLen
    right
    refine ⟨hle, out, hsome, ?_⟩
    rcases hcolres with hok | herr
    · rcases hok with ⟨ob', hcolOK, sCol, hloopNorm, hcolOut, hcolRaw,
        hcolPres, hcolLocPres, hcolRo, hcol39⟩
      let rb' : List UInt8 := pngSetBytes rb (rawOff + 1) out
      have hrbEq : rb' = patch rb curOff out := by
        dsimp [rb', curOff]
        exact pdr_pngSetBytes_eq_patch rb (rawOff + 1) out hbdRaw
      have hrest : ExS Gen.prog sU
          (.seq pdrLoop1Set22 (.seq pdrLoop1Set39 Gen.ni_png_decode_raw_into_loop0))
          .normal sCol := ExS.seq hE22 (ExS.seq hE39 hloopNorm)
      have hcheckSeq : ExS Gen.prog sU
          (.seq pdrLoop1Check (.seq pdrLoop1Set22
            (.seq pdrLoop1Set39 Gen.ni_png_decode_raw_into_loop0)))
          .normal sCol := ExS.seq hcheck hrest
      have hcallSeq : ExS Gen.prog s38
          (.seq pdrLoop1Call (.seq pdrLoop1Check (.seq pdrLoop1Set22
            (.seq pdrLoop1Set39 Gen.ni_png_decode_raw_into_loop0))))
          .normal sCol := ExS.seq hEU hcheckSeq
      have hchain : ExS Gen.prog s
          (.seq pdrLoop1Set33 (.seq pdrLoop1Set34 (.seq pdrLoop1Set35
            (.seq pdrLoop1Set36 (.seq pdrLoop1Set38
              (.seq pdrLoop1Call (.seq pdrLoop1Check (.seq pdrLoop1Set22
                (.seq pdrLoop1Set39 Gen.ni_png_decode_raw_into_loop0)))))))))
          .normal sCol :=
        ExS.seq hE33 (ExS.seq hE34 (ExS.seq hE35 (ExS.seq hE36 (ExS.seq hE38 hcallSeq))))
      have hbody : ExS Gen.prog s pdrLoop1Body .normal sCol := by
        unfold pdrLoop1Body
        exact ExS.ite (a := _) (b := .brk) hcond (truthy_boolVal true) hchain
      have hmemRawCol : sCol.mem rawBd = some rb' := by
        rw [hrbEq]; exact hcolRaw
      have hpresCol : ∀ b, b ≠ outBd → b ≠ rawBd → sCol.mem b = s.mem b := by
        intro b hbo hbr
        rw [hcolPres b hbo, mem39U, hmemU_s]
        simp [Mem.upd, hbr]
      have h22Col : sCol.locals 22 = some (.int u64 (rawOff + 1 + rowbytes)) := by
        rw [hcolLocPres 22 (by decide) (by decide) (by decide) (by decide)]
        rw [h39pres 22 (by decide)]
        exact h22loc
      have hpresLocCol : ∀ k, k < 33 → k ≠ 22 → sCol.locals k = s.locals k := by
        intro k hk hk22
        rw [hcolLocPres k (by omega) (by omega) (by omega) (by omega)]
        rw [h39pres k (by omega), h22pres k hk22, hpresU k (by omega)]
        exact pres38 k hk
      have hroCol : sCol.ro = s.ro := by
        rw [hcolRo, ro39U, hroU_s]
      right
      refine ⟨ob', rb', sCol, hcolOK, (by rfl), hbody, hcolOut, hmemRawCol,
        hpresCol, h22Col, hpresLocCol, hroCol⟩
    · rcases herr with ⟨hcolErr, sCol, hloopRet⟩
      have hrest : ExS Gen.prog sU
          (.seq pdrLoop1Set22 (.seq pdrLoop1Set39 Gen.ni_png_decode_raw_into_loop0))
          (.ret (some (.int i32 29))) sCol := ExS.seq hE22 (ExS.seq hE39 hloopRet)
      have hcheckSeq : ExS Gen.prog sU
          (.seq pdrLoop1Check (.seq pdrLoop1Set22
            (.seq pdrLoop1Set39 Gen.ni_png_decode_raw_into_loop0)))
          (.ret (some (.int i32 29))) sCol := ExS.seq hcheck hrest
      have hcallSeq : ExS Gen.prog s38
          (.seq pdrLoop1Call (.seq pdrLoop1Check (.seq pdrLoop1Set22
            (.seq pdrLoop1Set39 Gen.ni_png_decode_raw_into_loop0))))
          (.ret (some (.int i32 29))) sCol := ExS.seq hEU hcheckSeq
      have hchain : ExS Gen.prog s
          (.seq pdrLoop1Set33 (.seq pdrLoop1Set34 (.seq pdrLoop1Set35
            (.seq pdrLoop1Set36 (.seq pdrLoop1Set38
              (.seq pdrLoop1Call (.seq pdrLoop1Check (.seq pdrLoop1Set22
                (.seq pdrLoop1Set39 Gen.ni_png_decode_raw_into_loop0)))))))))
          (.ret (some (.int i32 29))) sCol :=
        ExS.seq hE33 (ExS.seq hE34 (ExS.seq hE35 (ExS.seq hE36 (ExS.seq hE38 hcallSeq))))
      have hbody : ExS Gen.prog s pdrLoop1Body (.ret (some (.int i32 29))) sCol := by
        unfold pdrLoop1Body
        exact ExS.ite (a := _) (b := .brk) hcond (truthy_boolVal true) hchain
      left
      exact ⟨hcolErr, sCol, hbody⟩

theorem pdr_rowLoop_ok_step (d : List UInt8) (h : PngInfo)
    (bpp rowStride lw lh n ph y rawOff rowbytes pw xs ys xst yst : Nat)
    (rb ob : List UInt8) (recon ob' : List UInt8)
    (hy : y < ph)
    (hsome : pngUnfilterRow ((rb.drop (rawOff + 1)).take rowbytes)
      (if y = 0 then [] else (rb.drop (rawOff - rowbytes)).take rowbytes)
      rowbytes bpp ((rb.getD rawOff 0).toNat) = some recon)
    (hcol : pngDecodeRaw.colLoop d h rowStride lw lh (pw + 1) pw 0 xs xst
      (ys + y * yst) recon ob = .ok ob') :
    pngDecodeRaw.rowLoop d h bpp rowStride lw lh (n + 1) ph y rawOff rowbytes pw
      xs ys xst yst rb ob =
    pngDecodeRaw.rowLoop d h bpp rowStride lw lh n ph (y + 1)
      (rawOff + 1 + rowbytes) rowbytes pw xs ys xst yst
      (pngSetBytes rb (rawOff + 1) recon) ob' := by
  rw [List.getD_eq_getElem?_getD] at hsome
  rw [pdr_rowLoop_succ]
  simp only [show ¬ y ≥ ph by omega, if_false]
  simp [hsome, hcol]

theorem pdr_rowLoop_error28_step (d : List UInt8) (h : PngInfo)
    (bpp rowStride lw lh n ph y rawOff rowbytes pw xs ys xst yst : Nat)
    (rb ob : List UInt8)
    (hy : y < ph)
    (hnone : pngUnfilterRow ((rb.drop (rawOff + 1)).take rowbytes)
      (if y = 0 then [] else (rb.drop (rawOff - rowbytes)).take rowbytes)
      rowbytes bpp ((rb.getD rawOff 0).toNat) = none) :
    pngDecodeRaw.rowLoop d h bpp rowStride lw lh (n + 1) ph y rawOff rowbytes pw
      xs ys xst yst rb ob = .error 28 := by
  rw [List.getD_eq_getElem?_getD] at hnone
  rw [pdr_rowLoop_succ]
  simp only [show ¬ y ≥ ph by omega, if_false]
  simp [hnone]

theorem pdr_rowLoop_error29_step (d : List UInt8) (h : PngInfo)
    (bpp rowStride lw lh n ph y rawOff rowbytes pw xs ys xst yst : Nat)
    (rb ob : List UInt8) (recon : List UInt8)
    (hy : y < ph)
    (hsome : pngUnfilterRow ((rb.drop (rawOff + 1)).take rowbytes)
      (if y = 0 then [] else (rb.drop (rawOff - rowbytes)).take rowbytes)
      rowbytes bpp ((rb.getD rawOff 0).toNat) = some recon)
    (hcol : pngDecodeRaw.colLoop d h rowStride lw lh (pw + 1) pw 0 xs xst
      (ys + y * yst) recon ob = .error 29) :
    pngDecodeRaw.rowLoop d h bpp rowStride lw lh (n + 1) ph y rawOff rowbytes pw
      xs ys xst yst rb ob = .error 29 := by
  rw [List.getD_eq_getElem?_getD] at hsome
  rw [pdr_rowLoop_succ]
  simp only [show ¬ y ≥ ph by omega, if_false]
  simp [hsome, hcol]

theorem pdr_loop1_step_exs
    (s : State) (h : PngInfo) {bc : Nat} (d : List UInt8)
    (bytesBd rawBd outBd xs ys xst yst pw ph rowbytes y : Nat)
    (cfg : PdrRowCfg s h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes)
    (h32 : s.locals 32 = some (.int u32 y)) (hy : y < ph) :
    ∃ sNext, ExS Gen.prog s pdrLoop1Step .normal sNext ∧
      sNext.locals 32 = some (.int u32 (y + 1)) ∧
      (∀ k, k ≠ 32 → sNext.locals k = s.locals k) ∧
      sNext.mem = s.mem ∧ sNext.ro = s.ro := by
  have hy32 : y + 1 < 4294967296 := by have := cfg.hph32; omega
  have hcast1 : EvE Gen.prog s (.cast u32 (.var 32)) (.int u32 y) :=
    EvE.cast (EvE.var h32) (pdr_cast_u32_self y (by omega))
  have hadd : EvE Gen.prog s
      (.bin .add (some u32) (.cast u32 (.var 32)) (.const (.int u32 1)))
      (.int u32 (y + 1)) :=
    pdr_ev_u32_add_exact hcast1 (EvE.const _) hy32
  have hcast2 : EvE Gen.prog s
      (.cast u32 (.bin .add (some u32) (.cast u32 (.var 32)) (.const (.int u32 1))))
      (.int u32 (y + 1)) :=
    EvE.cast hadd (pdr_cast_u32_self (y + 1) hy32)
  let v : Val := .int u32 (y + 1)
  let sNext : State := { s with locals := s.locals.upd 32 v }
  refine ⟨sNext, ?_, ?_, ?_, rfl, rfl⟩
  · unfold pdrLoop1Step
    exact ExS.set (i := 32) hcast2
  · simp [sNext, Locals.upd, v]
  · intro k hk
    simp [sNext, Locals.upd, hk]

abbrev pdrRowSpec (d : List UInt8) (h : PngInfo)
    (xs ys xst yst pw ph rowbytes rawOff y n : Nat)
    (rb ob : List UInt8) : Except Nat (List UInt8 × Nat × List UInt8) :=
  pngDecodeRaw.rowLoop d h h.bytesPerPixel (h.outChannels * h.outSampleBytes)
    h.width h.height (n + 1) ph y rawOff rowbytes pw xs ys xst yst rb ob

theorem pdr_row_loop_exs
    (h : PngInfo) {bc : Nat} (d : List UInt8)
    (bytesBd rawBd outBd xs ys xst yst pw ph rowbytes : Nat) :
    ∀ (n y rawOff : Nat) (s : State) (rb ob : List UInt8),
      y + n = ph →
      PdrRowCfg s h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes →
      s.locals 22 = some (.int u64 rawOff) →
      s.locals 32 = some (.int u32 y) →
      s.mem rawBd = some rb →
      s.mem outBd = some ob →
      rb.length < 18446744073709551616 →
      rb.length = h.rawSize →
      ob.length = h.outputSize →
      rawOff + n * (1 + rowbytes) ≤ rb.length →
      (y = 0 ∨ rowbytes ≤ rawOff) →
      (∃ ob' rb',
          pdrRowSpec d h xs ys xst yst pw ph rowbytes rawOff y n rb ob =
            .ok (ob', rawOff + n * (1 + rowbytes), rb') ∧
        ∃ s', ExS Gen.prog s Gen.ni_png_decode_raw_into_loop1 .normal s' ∧
          s'.mem outBd = some ob' ∧ s'.mem rawBd = some rb' ∧
          (∀ b, b ≠ outBd → b ≠ rawBd → s'.mem b = s.mem b) ∧
          s'.locals 22 = some (.int u64 (rawOff + n * (1 + rowbytes))) ∧
          (∀ k, k < 33 → k ≠ 22 → k ≠ 32 → s'.locals k = s.locals k) ∧
          s'.ro = s.ro) ∨
      (pdrRowSpec d h xs ys xst yst pw ph rowbytes rawOff y n rb ob = .error 28 ∧
        ∃ s', ExS Gen.prog s Gen.ni_png_decode_raw_into_loop1
          (.ret (some (.int i32 28))) s') ∨
      (pdrRowSpec d h xs ys xst yst pw ph rowbytes rawOff y n rb ob = .error 29 ∧
        ∃ s', ExS Gen.prog s Gen.ni_png_decode_raw_into_loop1
          (.ret (some (.int i32 29))) s') := by
  intro n
  induction n with
  | zero =>
    intro y rawOff s rb ob hy cfg h22 h32 hmemRaw hmemOut hrb64 hrbLen hobLen hbound hprev
    have hypw : y = ph := by omega
    have hspec : pdrRowSpec d h xs ys xst yst pw ph rowbytes rawOff y 0 rb ob =
        .ok (ob, rawOff + 0 * (1 + rowbytes), rb) := by
      unfold pdrRowSpec
      rw [pdr_rowLoop_succ]
      simp [show y ≥ ph by omega]
    have hcondF : EvE Gen.prog s
        (.bin .lt (some u32) (.var 32) (.var 30)) (boolVal false) :=
      pdr_ev_u32_lt_var_false h32 cfg.h30 (by omega)
    have hbodyBrk : ExS Gen.prog s pdrLoop1Body .brk s := by
      unfold pdrLoop1Body
      exact ExS.ite (a := _) (b := .brk) hcondF (truthy_boolVal false) ExS.brk
    have hloop : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop1 .normal s := by
      rw [pdr_loop1_gen_eq]
      exact ExS.loop_brk hbodyBrk
    left
    refine ⟨ob, rb, hspec, s, hloop, hmemOut, hmemRaw, ?_, ?_, ?_, rfl⟩
    · intro b _ _; rfl
    · show s.locals 22 = some (.int u64 (rawOff + 0 * (1 + rowbytes)))
      simp [h22]
    · intro k _ _ _; rfl
  | succ n ih =>
    intro y rawOff s rb ob hy cfg h22 h32 hmemRaw hmemOut hrb64 hrbLen hobLen hbound hprev
    have hy_lt : y < ph := by omega
    have hrowpos : 1 ≤ rowbytes := le_trans cfg.hbpp1 cfg.hbppRB
    have hbound1 : rawOff + 1 + rowbytes ≤ rb.length := by
      rw [Nat.succ_mul] at hbound
      omega
    have hsub : y ≠ 0 → rowbytes ≤ rawOff := by
      intro hy0
      rcases hprev with h0 | hle
      · omega
      · exact hle
    have hbody := pdr_loop1_body_exs s h d rb ob bytesBd rawBd outBd xs ys xst yst
      pw ph rowbytes rawOff y cfg h22 h32 hmemRaw hmemOut hrb64 hobLen hbound1 hsub hy_lt
    dsimp only at hbody
    rcases hbody with ⟨hgt, s28, hbody28⟩ | ⟨hle, recon, hsome, hrest⟩
    · -- filter > 4: error 28
      have hnoneSpec : pngUnfilterRow
          ((rb.drop (rawOff + 1)).take rowbytes)
          (if y = 0 then [] else (rb.drop (rawOff - rowbytes)).take rowbytes)
          rowbytes h.bytesPerPixel ((rb.getD rawOff 0).toNat) = none := by
        rw [cfg.hv.bytesPerPixelEq]
        exact (pdr_pngUnfilterRow_none
          ((rb.drop (rawOff + 1)).take rowbytes)
          (if y = 0 then [] else (rb.drop (rawOff - rowbytes)).take rowbytes)
          rowbytes (pngBytesPerFilter (pngBitsPerPixel bc h.bitDepth)) _).2 hgt
      have hspec : pdrRowSpec d h xs ys xst yst pw ph rowbytes rawOff y (n + 1) rb ob =
          .error 28 := by
        unfold pdrRowSpec
        exact pdr_rowLoop_error28_step d h h.bytesPerPixel
          (h.outChannels * h.outSampleBytes) h.width h.height (n + 1) ph y rawOff
          rowbytes pw xs ys xst yst rb ob hy_lt hnoneSpec
      have hloop : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop1
          (.ret (some (.int i32 28))) s28 := by
        rw [pdr_loop1_gen_eq]
        exact ExS.loop_ret hbody28
      right; left
      exact ⟨hspec, s28, hloop⟩
    · -- filter <= 4
      have hsomeSpec : pngUnfilterRow
          ((rb.drop (rawOff + 1)).take rowbytes)
          (if y = 0 then [] else (rb.drop (rawOff - rowbytes)).take rowbytes)
          rowbytes h.bytesPerPixel ((rb.getD rawOff 0).toNat) = some recon := by
        rw [cfg.hv.bytesPerPixelEq]
        exact hsome
      rcases hrest with ⟨hcolErr, s29, hbody29⟩ | ⟨ob', rb', sCol, hcolOK, hrbEq, hbodyNorm,
        hmemOutCol, hmemRawCol, hpresMemCol, h22Col, hpresLocCol, hroCol⟩
      · -- error 29
        have hspec : pdrRowSpec d h xs ys xst yst pw ph rowbytes rawOff y (n + 1) rb ob =
            .error 29 := by
          unfold pdrRowSpec
          exact pdr_rowLoop_error29_step d h h.bytesPerPixel
            (h.outChannels * h.outSampleBytes) h.width h.height (n + 1) ph y rawOff
            rowbytes pw xs ys xst yst rb ob recon hy_lt hsomeSpec hcolErr
        have hloop : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop1
            (.ret (some (.int i32 29))) s29 := by
          rw [pdr_loop1_gen_eq]
          exact ExS.loop_ret hbody29
        right; right
        exact ⟨hspec, s29, hloop⟩
      · -- successful row
        have hrowStepSpec : pngDecodeRaw.rowLoop d h h.bytesPerPixel
            (h.outChannels * h.outSampleBytes) h.width h.height (n + 1 + 1) ph y rawOff
            rowbytes pw xs ys xst yst rb ob =
            pngDecodeRaw.rowLoop d h h.bytesPerPixel
              (h.outChannels * h.outSampleBytes) h.width h.height (n + 1) ph (y + 1)
              (rawOff + 1 + rowbytes) rowbytes pw xs ys xst yst
              (pngSetBytes rb (rawOff + 1) recon) ob' :=
          pdr_rowLoop_ok_step d h h.bytesPerPixel
            (h.outChannels * h.outSampleBytes) h.width h.height (n + 1) ph y rawOff
            rowbytes pw xs ys xst yst rb ob recon ob' hy_lt hsomeSpec hcolOK
        have hrowStepSpec' : pngDecodeRaw.rowLoop d h h.bytesPerPixel
            (h.outChannels * h.outSampleBytes) h.width h.height (n + 1 + 1) ph y rawOff
            rowbytes pw xs ys xst yst rb ob =
            pngDecodeRaw.rowLoop d h h.bytesPerPixel
              (h.outChannels * h.outSampleBytes) h.width h.height (n + 1) ph (y + 1)
              (rawOff + 1 + rowbytes) rowbytes pw xs ys xst yst rb' ob' := by
          rw [hrowStepSpec, hrbEq]
        have hrbLen' : rb'.length = rb.length := by
          rw [hrbEq]
          exact pdr_pngSetBytes_length rb (rawOff + 1) recon
        have hrb64' : rb'.length < 18446744073709551616 := by
          rw [hrbLen']; exact hrb64
        have hrbSize' : rb'.length = h.rawSize := by
          rw [hrbLen']; exact hrbLen
        have hobLen' : ob'.length = h.outputSize := by
          rw [pdr_colLoop_ok_length d h (h.outChannels * h.outSampleBytes) h.width h.height
            (pw + 1) pw 0 xs xst (ys + y * yst) recon ob ob' hcolOK]
          exact hobLen
        have cfgCol : PdrRowCfg sCol h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes :=
          cfg.transport_lt33 (fun k hk hk22 _ => hpresLocCol k hk hk22)
            hpresMemCol hroCol
        have h32Col : sCol.locals 32 = some (.int u32 y) := by
          rw [hpresLocCol 32 (by decide) (by decide)]
          exact h32
        obtain ⟨sStep, hEstep, h32Step, hpresStep, hmemStep, hroStep⟩ :=
          pdr_loop1_step_exs sCol h d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes y
            cfgCol h32Col hy_lt
        have cfgStep : PdrRowCfg sStep h bc d bytesBd rawBd outBd xs ys xst yst pw ph rowbytes :=
          cfgCol.transport_lt33
            (fun k hk hk22 hk32 => hpresStep k hk32)
            (fun b hbo hbr => by rw [hmemStep])
            hroStep
        have h22Step : sStep.locals 22 = some (.int u64 (rawOff + 1 + rowbytes)) := by
          rw [hpresStep 22 (by decide)]
          exact h22Col
        have hmemOutStep : sStep.mem outBd = some ob' := by rw [hmemStep]; exact hmemOutCol
        have hmemRawStep : sStep.mem rawBd = some rb' := by rw [hmemStep]; exact hmemRawCol
        have hboundNext : rawOff + 1 + rowbytes + n * (1 + rowbytes) ≤ rb'.length := by
          rw [hrbLen']
          rw [Nat.succ_mul] at hbound
          omega
        have hprevNext : y + 1 = 0 ∨ rowbytes ≤ rawOff + 1 + rowbytes := Or.inr (by omega)
        have hIH := ih (y + 1) (rawOff + 1 + rowbytes) sStep rb' ob'
          (by omega) cfgStep h22Step h32Step hmemRawStep hmemOutStep hrb64' hrbSize'
          hobLen' hboundNext hprevNext
        have harith : (rawOff + 1 + rowbytes) + n * (1 + rowbytes) =
            rawOff + (n + 1) * (1 + rowbytes) := by
          rw [Nat.succ_mul]
          omega
        rcases hIH with hok | herr28 | herr29
        · rcases hok with ⟨ob'', rb'', hspecNext, sFinal, hloopNext, hmemOutF,
            hmemRawF, hpresMemF, h22F, hpresLocF, hroF⟩
          have hspecCur : pdrRowSpec d h xs ys xst yst pw ph rowbytes rawOff y (n + 1) rb ob =
              .ok (ob'', rawOff + (n + 1) * (1 + rowbytes), rb'') := by
            unfold pdrRowSpec
            rw [hrowStepSpec']
            unfold pdrRowSpec at hspecNext
            rw [hspecNext, harith]
          have hloopLoop : ExS Gen.prog s (.loop pdrLoop1Body pdrLoop1Step) .normal sFinal := by
            have hnextLoop : ExS Gen.prog sStep (.loop pdrLoop1Body pdrLoop1Step) .normal sFinal := by
              simpa [pdr_loop1_gen_eq] using hloopNext
            exact ExS.loop_next hbodyNorm (Or.inl rfl) hEstep hnextLoop
          have hloopFinal : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop1 .normal sFinal := by
            simpa [pdr_loop1_gen_eq] using hloopLoop
          left
          refine ⟨ob'', rb'', hspecCur, sFinal, hloopFinal, hmemOutF, hmemRawF, ?_, ?_, ?_, ?_⟩
          · intro b hbo hbr
            rw [hpresMemF b hbo hbr, hmemStep]
            exact hpresMemCol b hbo hbr
          · rw [h22F, harith]
          · intro k hk hk22 hk32
            rw [hpresLocF k hk hk22 hk32, hpresStep k hk32]
            exact hpresLocCol k hk hk22
          · rw [hroF, hroStep, hroCol]
        · rcases herr28 with ⟨hspecNext, sFinal, hloopNext⟩
          have hspecCur : pdrRowSpec d h xs ys xst yst pw ph rowbytes rawOff y (n + 1) rb ob =
              .error 28 := by
            unfold pdrRowSpec
            rw [hrowStepSpec']
            unfold pdrRowSpec at hspecNext
            exact hspecNext
          have hloopLoop : ExS Gen.prog s (.loop pdrLoop1Body pdrLoop1Step)
              (.ret (some (.int i32 28))) sFinal := by
            have hnextLoop : ExS Gen.prog sStep (.loop pdrLoop1Body pdrLoop1Step)
                (.ret (some (.int i32 28))) sFinal := by
              simpa [pdr_loop1_gen_eq] using hloopNext
            exact ExS.loop_next hbodyNorm (Or.inl rfl) hEstep hnextLoop
          have hloopFinal : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop1
              (.ret (some (.int i32 28))) sFinal := by
            simpa [pdr_loop1_gen_eq] using hloopLoop
          right; left
          exact ⟨hspecCur, sFinal, hloopFinal⟩
        · rcases herr29 with ⟨hspecNext, sFinal, hloopNext⟩
          have hspecCur : pdrRowSpec d h xs ys xst yst pw ph rowbytes rawOff y (n + 1) rb ob =
              .error 29 := by
            unfold pdrRowSpec
            rw [hrowStepSpec']
            unfold pdrRowSpec at hspecNext
            exact hspecNext
          have hloopLoop : ExS Gen.prog s (.loop pdrLoop1Body pdrLoop1Step)
              (.ret (some (.int i32 29))) sFinal := by
            have hnextLoop : ExS Gen.prog sStep (.loop pdrLoop1Body pdrLoop1Step)
                (.ret (some (.int i32 29))) sFinal := by
              simpa [pdr_loop1_gen_eq] using hloopNext
            exact ExS.loop_next hbodyNorm (Or.inl rfl) hEstep hnextLoop
          have hloopFinal : ExS Gen.prog s Gen.ni_png_decode_raw_into_loop1
              (.ret (some (.int i32 29))) sFinal := by
            simpa [pdr_loop1_gen_eq] using hloopLoop
          right; right
          exact ⟨hspecCur, sFinal, hloopFinal⟩

end NANO.C.Proofs
