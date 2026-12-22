/-
  Top-level PNG raw-decode refinement (`ni_png_decode_raw_into`) and the
  hand-written PNG load shell (M5).
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.NiPngPassSize
import NANO.C.Proofs.NiPngDecodeRawLoop2
import NANO.C.Proofs.NiPngInfoBlock
import NANO.C.Proofs.NiPngHeaderOk
import NANO.C.Proofs.NiZlib

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 16000000

namespace NANO.C.Proofs
open NANO NANO.C

theorem pngInfoAgrees_pngInfoBlock (h : PngInfo) :
    PngInfoAgrees (pngInfoBlock h) h := by
  intro p hp
  simp only [pngInfoFields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with he | he | he | he | he | he | he | he |
    he | he | he | he | he | he | he | he
  all_goals
    try rw [he] at *
    try rw [← he] at *
    simp [pngInfoBlock, pngInfoBytes, pngInfoFields, encodeLE_length,
      List.drop_append, List.take_append, List.drop_eq_nil_of_le,
      List.take_of_length_le]

theorem pdr_colorType_lt256 {h : PngInfo} {bc : Nat} (hv : PdrValid h bc) :
    h.colorType < 256 := by
  rcases pdr_base_cases hv.baseOk with ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ |
    ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ <;> omega

theorem pdr_bitDepth_lt256 {h : PngInfo} {bc : Nat} (hv : PdrValid h bc) :
    h.bitDepth < 256 := by
  have hle : h.bitDepth ≤ 16 := by
    rcases pdr_base_cases hv.baseOk with ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ |
      ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩
    · rcases hbd with h | h | h | h | h <;> omega
    · rcases hbd with h | h <;> omega
    · rcases hbd with h | h | h | h <;> omega
    · rcases hbd with h | h <;> omega
    · rcases hbd with h | h <;> omega
  omega

theorem pdr_outChannels_lt256 {h : PngInfo} {bc : Nat} (hv : PdrValid h bc) :
    h.outChannels < 256 := by
  have hout := hv.outChannelsEq
  rcases pdr_base_cases hv.baseOk with ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ |
    ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩ | ⟨hct, hbc, hbd⟩
  · subst hbc; rw [hct] at hout; simp [pngOutChannels] at hout; omega
  · subst hbc; rw [hct] at hout; simp [pngOutChannels] at hout; omega
  · subst hbc; rw [hct] at hout
    by_cases ha : h.trnsEntries > 0 <;> simp [pngOutChannels, ha] at hout <;> omega
  · subst hbc; rw [hct] at hout; simp [pngOutChannels] at hout; omega
  · subst hbc; rw [hct] at hout; simp [pngOutChannels] at hout; omega

theorem pdr_outSampleBytes_lt256 {h : PngInfo} {bc : Nat} (hv : PdrValid h bc) :
    h.outSampleBytes < 256 := by
  rw [hv.outSampleBytesEq]
  unfold pngOutSampleBytes
  split <;> omega

theorem pdr_bytesPerPixel_lt256 {h : PngInfo} {bc : Nat} (hv : PdrValid h bc) :
    h.bytesPerPixel < 256 := by
  rw [hv.bytesPerPixelEq]
  have hbpp := pdr_bitsPerPixel_le64 hv
  by_cases hb : ((pngBitsPerPixel bc h.bitDepth + 7) / 8) = 0
  · simp [pngBytesPerFilter, hb]
  · have hpos : 0 < (pngBitsPerPixel bc h.bitDepth + 7) / 8 := by omega
    have hle : (pngBitsPerPixel bc h.bitDepth + 7) / 8 ≤ 8 := by omega
    simp [pngBytesPerFilter, hb]
    omega

theorem pdr_byteAt_of_slice1 (blk : List UInt8) (off v : Nat)
    (hslice : (blk.drop off).take 1 = encodeLE 1 v) (hv : v < 256) :
    byteAt blk off = v := by
  have hval := congrArg (fun l => l.getD 0 0) hslice
  rw [getD_drop_take blk off 1 0 (by decide)] at hval
  have hval' := congrArg UInt8.toNat hval
  simpa [byteAt, encodeLE, Nat.mod_eq_of_lt hv, Nat.toUInt8_eq, UInt8.toNat_ofNat] using hval'

theorem pdr_info_slice (h : PngInfo) (infoBlk : List UInt8)
    (hAgree : PngInfoAgrees infoBlk h) (off n v : Nat)
    (hp : (off, encodeLE n v) ∈ pngInfoFields h) :
    (infoBlk.drop off).take n = encodeLE n v := by
  have := hAgree (off, encodeLE n v) hp
  simpa using this

theorem pdr_ev_info_u64 (s : State) (h : PngInfo) (infoBd off v : Nat)
    (infoBlk : List UInt8)
    (h3 : s.locals 3 = some (.ptr infoBd 0))
    (hmem : s.mem infoBd = some infoBlk)
    (hoff : off + 8 ≤ infoBlk.length)
    (hslice : (infoBlk.drop off).take 8 = encodeLE 8 v)
    (hv : v < 18446744073709551616) :
    EvE Gen.prog s (.load (.int u64) (.field (.var 3) off)) (.int u64 v) := by
  have hidx : EvE Gen.prog s (.field (.var 3) off) (.ptr infoBd off) := by
    simpa using pdr_ev_field (o := 0) (off := off) hmem (EvE.var h3) (by omega)
  exact pdr_ev_load_u64_at hmem hidx hslice hoff hv

theorem pdr_ev_info_u32 (s : State) (h : PngInfo) (infoBd off v : Nat)
    (infoBlk : List UInt8)
    (h3 : s.locals 3 = some (.ptr infoBd 0))
    (hmem : s.mem infoBd = some infoBlk)
    (hoff : off + 4 ≤ infoBlk.length)
    (hslice : (infoBlk.drop off).take 4 = encodeLE 4 v)
    (hv : v < 4294967296) :
    EvE Gen.prog s (.load (.int u32) (.field (.var 3) off)) (.int u32 v) := by
  have hidx : EvE Gen.prog s (.field (.var 3) off) (.ptr infoBd off) := by
    simpa using pdr_ev_field (o := 0) (off := off) hmem (EvE.var h3) (by omega)
  exact pdr_ev_load_u32_at hmem hidx hslice hoff hv

theorem pdr_ev_info_u8_u32 (s : State) (h : PngInfo) (infoBd off v : Nat)
    (infoBlk : List UInt8)
    (h3 : s.locals 3 = some (.ptr infoBd 0))
    (hmem : s.mem infoBd = some infoBlk)
    (hoff : off + 1 ≤ infoBlk.length)
    (hslice : (infoBlk.drop off).take 1 = encodeLE 1 v)
    (hv : v < 256) :
    EvE Gen.prog s
      (.cast u32 (.load (.int u8) (.field (.var 3) off))) (.int u32 v) := by
  have hidx : EvE Gen.prog s (.field (.var 3) off) (.ptr infoBd off) := by
    simpa using pdr_ev_field (o := 0) (off := off) hmem (EvE.var h3) (by omega)
  have hl := pdr_ev_load_u8_at hmem hidx (by omega)
  have hbyte : byteAt infoBlk off = v := pdr_byteAt_of_slice1 infoBlk off v hslice hv
  have hl' : EvE Gen.prog s (.load (.int u8) (.field (.var 3) off)) (.int u8 v) := by
    simpa [hbyte] using hl
  exact EvE.cast hl' (pdr_cast_u8_u32 v hv)

theorem pdr_ev_info_u8_u64 (s : State) (h : PngInfo) (infoBd off v : Nat)
    (infoBlk : List UInt8)
    (h3 : s.locals 3 = some (.ptr infoBd 0))
    (hmem : s.mem infoBd = some infoBlk)
    (hoff : off + 1 ≤ infoBlk.length)
    (hslice : (infoBlk.drop off).take 1 = encodeLE 1 v)
    (hv : v < 256) :
    EvE Gen.prog s
      (.cast u64 (.load (.int u8) (.field (.var 3) off))) (.int u64 v) := by
  have hidx : EvE Gen.prog s (.field (.var 3) off) (.ptr infoBd off) := by
    simpa using pdr_ev_field (o := 0) (off := off) hmem (EvE.var h3) (by omega)
  have hl := pdr_ev_load_u8_at hmem hidx (by omega)
  have hbyte : byteAt infoBlk off = v := pdr_byteAt_of_slice1 infoBlk off v hslice hv
  have hl' : EvE Gen.prog s (.load (.int u8) (.field (.var 3) off)) (.int u8 v) := by
    simpa [hbyte] using hl
  exact EvE.cast hl' (pdr_cast_u8_u64 v hv)

def pdrNullGate : Expr :=
  .lor (.lor (.lor (.bin .eq none (.var 0) (.const .null))
                    (.bin .eq none (.var 1) (.const .null)))
              (.bin .eq none (.var 3) (.const .null)))
        (.bin .eq none (.var 4) (.const .null))

def pdrCapGate : Expr :=
  .bin .lt (some u64) (.var 5) (.load (.int u64) (.field (.var 3) 0))

def pdrPrologueLocals (l : Locals) (h : PngInfo) : Locals :=
  let base := if h.colorType = 3 then 1 else h.outChannels
  let bits := base * h.bitDepth
  let stride := h.outChannels * h.outSampleBytes
  let l := l.upd 22 (.int u64 0)
  let l := l.upd 6 (.int u32 h.width)
  let l := l.upd 7 (.int u32 h.height)
  let l := l.upd 8 (.int u32 h.colorType)
  let l := l.upd 9 (.int u32 h.bitDepth)
  let l := l.upd 10 (.int u32 h.interlace)
  let l := l.upd 11 (.int u32 h.cgbi)
  let l := l.upd 12 (.int u32 h.outChannels)
  let l := l.upd 13 (.int u32 h.outSampleBytes)
  let l := l.upd 14 (.int u64 h.bytesPerPixel)
  let l := l.upd 15 (.int u64 h.paletteOffset)
  let l := l.upd 16 (.int u32 h.paletteEntries)
  let l := l.upd 17 (.int u64 h.trnsOffset)
  let l := l.upd 18 (.int u32 h.trnsEntries)
  let l := l.upd 19 (.int u32 base)
  let l := l.upd 20 (.int u32 bits)
  let l := l.upd 21 (.int u64 stride)
  let l := l.upd 23 (.int u32 (if h.interlace = 0 then 1 else 7))
  l

def pdrPrologueState (s : State) (h : PngInfo) : State :=
  { s with locals := pdrPrologueLocals s.locals h }

def pdrDecodePrologue (rest : Stmt) : Stmt :=
  .seq (.set 22 (.cast u64 (.const (.int u32 0))))
    (.seq (.ite pdrNullGate (.ret (some (.const (.int i32 30)))) .skip)
      (.seq (.ite pdrCapGate (.ret (some (.const (.int i32 30)))) .skip)
        (.seq (.set 6 (.load (.int u32) (.field (.var 3) 40)))
          (.seq (.set 7 (.load (.int u32) (.field (.var 3) 44)))
            (.seq (.set 8 (.cast u32 (.load (.int u8) (.field (.var 3) 57))))
              (.seq (.set 9 (.cast u32 (.load (.int u8) (.field (.var 3) 56))))
                (.seq (.set 10 (.cast u32 (.load (.int u8) (.field (.var 3) 58))))
                  (.seq (.set 11 (.cast u32 (.load (.int u8) (.field (.var 3) 59))))
                    (.seq (.set 12 (.cast u32 (.load (.int u8) (.field (.var 3) 60))))
                      (.seq (.set 13 (.cast u32 (.load (.int u8) (.field (.var 3) 61))))
                        (.seq (.set 14 (.cast u64 (.load (.int u8) (.field (.var 3) 62))))
                          (.seq (.set 15 (.load (.int u64) (.field (.var 3) 24)))
                            (.seq (.set 16 (.load (.int u32) (.field (.var 3) 48)))
                              (.seq (.set 17 (.load (.int u64) (.field (.var 3) 32)))
                                (.seq (.set 18 (.load (.int u32) (.field (.var 3) 52)))
                                  (.seq (.set 19 (.cond (.bin .eq (some u32) (.var 8) (.const (.int u32 3)))
                                                      (.const (.int u32 1)) (.var 12)))
                                    (.seq (.set 20 (.bin .mul (some u32) (.var 19) (.var 9)))
                                      (.seq (.set 21 (.bin .mul (some u64) (.cast u64 (.var 12))
                                                                           (.cast u64 (.var 13))))
                                        (.seq (.set 23 (.cond (.bin .eq (some u32) (.var 10) (.const (.int u32 0)))
                                                            (.const (.int u32 1)) (.const (.int u32 7))))
                                          rest)))))))))))))))))))

def pdrDecodeBody : Stmt :=
  pdrDecodePrologue (.seq (.seq (.set 24 (.const (.int u32 0))) Gen.ni_png_decode_raw_into_loop2)
    (.ret (some (.const (.int i32 0)))))

theorem pdr_decode_body_eq :
    Gen.ni_png_decode_raw_into.body = pdrDecodeBody := by
  simp only [Gen.ni_png_decode_raw_into, pdrDecodeBody, pdrDecodePrologue,
    pdrNullGate, pdrCapGate]

def pdrDecodeEntryState (size bytesBd rawBd rlen infoBd outBd cap : Nat)
    (m : Mem) (ro : Bool) : State :=
  ⟨frameLocals [0, 1, 2, 3, 4, 5, 50]
    [.ptr bytesBd 0, .ptr rawBd 0, .int u64 rlen, .ptr infoBd 0,
     .ptr outBd 0, .int u64 cap, .int u64 size], m, ro⟩

theorem pdr_decode_prologue_exs (size : Nat)
    (m : Mem) (h : PngInfo) {bc : Nat}
    (bytesBd rawBd infoBd outBd cap : Nat) (d infoBlk : List UInt8)
    (rlen : Nat) (ro : Bool)
    (hv : PdrValid h bc)
    (hinter : h.interlace = 0 ∨ h.interlace = 1)
    (hAgree : PngInfoAgrees infoBlk h) (hinfoLen : 64 ≤ infoBlk.length)
    (hd64 : d.length < 18446744073709551616)
    (hpal32 : h.paletteEntries < 4294967296)
    (htrns32 : h.trnsEntries < 4294967296)
    (hpalBound : h.paletteOffset + h.paletteEntries * 3 ≤ d.length)
    (htrnsBound : h.trnsOffset + h.trnsEntries ≤ d.length)
    (hcap : ¬ cap < h.outputSize)
    (hro : ro = false)
    (hmemD : m bytesBd = some d)
    (hmemInfo : m infoBd = some infoBlk)
    (hneOR : outBd ≠ rawBd) (hneOB : outBd ≠ bytesBd) (hneBR : bytesBd ≠ rawBd)
    (hwidthSafe : h.width + 8 < 4294967296)
    (hheightSafe : h.height + 8 < 4294967296)
    (hposw : 0 < h.width) (hposh : 0 < h.height)
    (rest : Stmt) (o : Outcome) (sf : State)
    (hRest : ExS Gen.prog
      (pdrPrologueState
        (pdrDecodeEntryState size bytesBd rawBd rlen infoBd outBd cap m ro) h)
      rest o sf) :
    ExS Gen.prog (pdrDecodeEntryState size bytesBd rawBd rlen infoBd outBd cap m ro)
        (pdrDecodePrologue rest) o sf ∧
      PdrPassCfg
        (pdrPrologueState
          (pdrDecodeEntryState size bytesBd rawBd rlen infoBd outBd cap m ro) h)
        h bc d bytesBd rawBd outBd := by
  let s0 : State := pdrDecodeEntryState size bytesBd rawBd rlen infoBd outBd cap m ro
  have l0 : s0.locals 0 = some (.ptr bytesBd 0) := rfl
  have l1 : s0.locals 1 = some (.ptr rawBd 0) := rfl
  have l3 : s0.locals 3 = some (.ptr infoBd 0) := rfl
  have l4 : s0.locals 4 = some (.ptr outBd 0) := rfl
  have l5 : s0.locals 5 = some (.int u64 cap) := rfl
  have hro0 : s0.ro = false := by change ro = false; exact hro
  -- set 22 = 0
  let s22 : State := { s0 with locals := s0.locals.upd 22 (.int u64 0) }
  have hS22 : ExS Gen.prog s0
      (.set 22 (.cast u64 (.const (.int u32 0)))) .normal s22 :=
    ExS.set (i := 22) (EvE.cast (EvE.const _) (u32_u64_cast 0 (by decide)))
  have l0_22 : s22.locals 0 = some (.ptr bytesBd 0) := by simpa [s22, Locals.upd] using l0
  have l1_22 : s22.locals 1 = some (.ptr rawBd 0) := by simpa [s22, Locals.upd] using l1
  have l3_22 : s22.locals 3 = some (.ptr infoBd 0) := by simpa [s22, Locals.upd] using l3
  have l4_22 : s22.locals 4 = some (.ptr outBd 0) := by simpa [s22, Locals.upd] using l4
  have l5_22 : s22.locals 5 = some (.int u64 cap) := by simpa [s22, Locals.upd] using l5
  -- null gate
  have n0 : EvE Gen.prog s22 (.bin .eq none (.var 0) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var l0_22) (EvE.const .null) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  have n1 : EvE Gen.prog s22 (.bin .eq none (.var 1) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var l1_22) (EvE.const .null) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  have n3 : EvE Gen.prog s22 (.bin .eq none (.var 3) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var l3_22) (EvE.const .null) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  have n4 : EvE Gen.prog s22 (.bin .eq none (.var 4) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var l4_22) (EvE.const .null) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  have hNullF : EvE Gen.prog s22 pdrNullGate (boolVal false) := by
    unfold pdrNullGate
    exact EvE.lor_false
      (EvE.lor_false (EvE.lor_false n0 (truthy_boolVal false) n1 (truthy_boolVal false))
        (truthy_boolVal false) n3 (truthy_boolVal false))
      (truthy_boolVal false) n4 (truthy_boolVal false)
  have hNullSkip : ExS Gen.prog s22
      (.ite pdrNullGate (.ret (some (.const (.int i32 30)))) .skip) .normal s22 :=
    ExS.ite hNullF (truthy_boolVal false) ExS.skip
  -- output capacity gate
  have hslotOut : (infoBlk.drop 0).take 8 = encodeLE 8 h.outputSize :=
    pdr_info_slice h infoBlk hAgree 0 8 h.outputSize (by simp [pngInfoFields])
  have hloadOut := pdr_ev_info_u64 s22 h infoBd 0 h.outputSize infoBlk l3_22 hmemInfo
    (by omega) hslotOut hv.output64
  have hcapGate : EvE Gen.prog s22 pdrCapGate (boolVal false) := by
    unfold pdrCapGate
    have hlt : EvE Gen.prog s22
        (.bin .lt (some u64) (.var 5)
          (.load (.int u64) (.field (.var 3) 0))) (boolVal false) := by
      refine EvE.bin (EvE.var l5_22) hloadOut ?_
      rw [pdr_bin_u64_lt]
      simp [hcap]
    exact hlt
  have hCapSkip : ExS Gen.prog s22
      (.ite pdrCapGate (.ret (some (.const (.int i32 30)))) .skip) .normal s22 :=
    ExS.ite hcapGate (truthy_boolVal false) ExS.skip
  -- helpers for field loads
  have mkU32 : ∀ (s : State) (off v : Nat),
      s.locals 3 = some (.ptr infoBd 0) → s.mem infoBd = some infoBlk →
      v < 4294967296 → off + 4 ≤ infoBlk.length →
      (infoBlk.drop off).take 4 = encodeLE 4 v →
      EvE Gen.prog s (.load (.int u32) (.field (.var 3) off)) (.int u32 v) := by
    intro s off v h3 hmemS hv4 hoff hslice
    exact pdr_ev_info_u32 s h infoBd off v infoBlk h3 hmemS hoff hslice hv4
  have mkU64 : ∀ (s : State) (off v : Nat),
      s.locals 3 = some (.ptr infoBd 0) → s.mem infoBd = some infoBlk →
      v < 18446744073709551616 → off + 8 ≤ infoBlk.length →
      (infoBlk.drop off).take 8 = encodeLE 8 v →
      EvE Gen.prog s (.load (.int u64) (.field (.var 3) off)) (.int u64 v) := by
    intro s off v h3 hmemS hv8 hoff hslice
    exact pdr_ev_info_u64 s h infoBd off v infoBlk h3 hmemS hoff hslice hv8
  have mkU8U32 : ∀ (s : State) (off v : Nat),
      s.locals 3 = some (.ptr infoBd 0) → s.mem infoBd = some infoBlk →
      v < 256 → off + 1 ≤ infoBlk.length →
      (infoBlk.drop off).take 1 = encodeLE 1 v →
      EvE Gen.prog s (.cast u32 (.load (.int u8) (.field (.var 3) off))) (.int u32 v) := by
    intro s off v h3 hmemS hv1 hoff hslice
    exact pdr_ev_info_u8_u32 s h infoBd off v infoBlk h3 hmemS hoff hslice hv1
  have mkU8U64 : ∀ (s : State) (off v : Nat),
      s.locals 3 = some (.ptr infoBd 0) → s.mem infoBd = some infoBlk →
      v < 256 → off + 1 ≤ infoBlk.length →
      (infoBlk.drop off).take 1 = encodeLE 1 v →
      EvE Gen.prog s (.cast u64 (.load (.int u8) (.field (.var 3) off))) (.int u64 v) := by
    intro s off v h3 hmemS hv1 hoff hslice
    exact pdr_ev_info_u8_u64 s h infoBd off v infoBlk h3 hmemS hoff hslice hv1
  -- set 6
  have hslice6 := pdr_info_slice h infoBlk hAgree 40 4 h.width (by simp [pngInfoFields])
  have hEv6 := mkU32 s22 40 h.width l3_22 hmemInfo hv.width32 (by omega) hslice6
  let s6 : State := { s22 with locals := s22.locals.upd 6 (.int u32 h.width) }
  have hE6 : ExS Gen.prog s22 (.set 6 (.load (.int u32) (.field (.var 3) 40))) .normal s6 :=
    ExS.set (i := 6) hEv6
  have l3_6 : s6.locals 3 = some (.ptr infoBd 0) := by simpa [s6, Locals.upd] using l3_22
  -- set 7
  have hslice7 := pdr_info_slice h infoBlk hAgree 44 4 h.height (by simp [pngInfoFields])
  have hEv7 := mkU32 s6 44 h.height l3_6 hmemInfo hv.height32 (by omega) hslice7
  let s7 : State := { s6 with locals := s6.locals.upd 7 (.int u32 h.height) }
  have hE7 : ExS Gen.prog s6 (.set 7 (.load (.int u32) (.field (.var 3) 44))) .normal s7 :=
    ExS.set (i := 7) hEv7
  have l3_7 : s7.locals 3 = some (.ptr infoBd 0) := by simpa [s7, Locals.upd] using l3_6
  -- set 8 color type
  have hslice8 := pdr_info_slice h infoBlk hAgree 57 1 h.colorType (by simp [pngInfoFields])
  have hEv8 := mkU8U32 s7 57 h.colorType l3_7 hmemInfo (pdr_colorType_lt256 hv) (by omega) hslice8
  let s8 : State := { s7 with locals := s7.locals.upd 8 (.int u32 h.colorType) }
  have hE8 : ExS Gen.prog s7
      (.set 8 (.cast u32 (.load (.int u8) (.field (.var 3) 57)))) .normal s8 :=
    ExS.set (i := 8) hEv8
  have l3_8 : s8.locals 3 = some (.ptr infoBd 0) := by simpa [s8, Locals.upd] using l3_7
  -- set 9 bit depth
  have hslice9 := pdr_info_slice h infoBlk hAgree 56 1 h.bitDepth (by simp [pngInfoFields])
  have hEv9 := mkU8U32 s8 56 h.bitDepth l3_8 hmemInfo (pdr_bitDepth_lt256 hv) (by omega) hslice9
  let s9 : State := { s8 with locals := s8.locals.upd 9 (.int u32 h.bitDepth) }
  have hE9 : ExS Gen.prog s8
      (.set 9 (.cast u32 (.load (.int u8) (.field (.var 3) 56)))) .normal s9 :=
    ExS.set (i := 9) hEv9
  have l3_9 : s9.locals 3 = some (.ptr infoBd 0) := by simpa [s9, Locals.upd] using l3_8
  -- set 10 interlace
  have hinter_lt : h.interlace < 256 := by rcases hinter with hh | hh <;> omega
  have hslice10 := pdr_info_slice h infoBlk hAgree 58 1 h.interlace (by simp [pngInfoFields])
  have hEv10 := mkU8U32 s9 58 h.interlace l3_9 hmemInfo hinter_lt (by omega) hslice10
  let s10 : State := { s9 with locals := s9.locals.upd 10 (.int u32 h.interlace) }
  have hE10 : ExS Gen.prog s9
      (.set 10 (.cast u32 (.load (.int u8) (.field (.var 3) 58)))) .normal s10 :=
    ExS.set (i := 10) hEv10
  have l3_10 : s10.locals 3 = some (.ptr infoBd 0) := by simpa [s10, Locals.upd] using l3_9
  -- set 11 cgbi
  have hcgbi_lt : h.cgbi < 256 := by rcases hv.cgbi01 with hh | hh <;> omega
  have hslice11 := pdr_info_slice h infoBlk hAgree 59 1 h.cgbi (by simp [pngInfoFields])
  have hEv11 := mkU8U32 s10 59 h.cgbi l3_10 hmemInfo hcgbi_lt (by omega) hslice11
  let s11 : State := { s10 with locals := s10.locals.upd 11 (.int u32 h.cgbi) }
  have hE11 : ExS Gen.prog s10
      (.set 11 (.cast u32 (.load (.int u8) (.field (.var 3) 59)))) .normal s11 :=
    ExS.set (i := 11) hEv11
  have l3_11 : s11.locals 3 = some (.ptr infoBd 0) := by simpa [s11, Locals.upd] using l3_10
  -- set 12 out channels
  have hslice12 := pdr_info_slice h infoBlk hAgree 60 1 h.outChannels (by simp [pngInfoFields])
  have hEv12 := mkU8U32 s11 60 h.outChannels l3_11 hmemInfo (pdr_outChannels_lt256 hv) (by omega) hslice12
  let s12 : State := { s11 with locals := s11.locals.upd 12 (.int u32 h.outChannels) }
  have hE12 : ExS Gen.prog s11
      (.set 12 (.cast u32 (.load (.int u8) (.field (.var 3) 60)))) .normal s12 :=
    ExS.set (i := 12) hEv12
  have l3_12 : s12.locals 3 = some (.ptr infoBd 0) := by simpa [s12, Locals.upd] using l3_11
  -- set 13 out sample bytes
  have hslice13 := pdr_info_slice h infoBlk hAgree 61 1 h.outSampleBytes (by simp [pngInfoFields])
  have hEv13 := mkU8U32 s12 61 h.outSampleBytes l3_12 hmemInfo (pdr_outSampleBytes_lt256 hv) (by omega) hslice13
  let s13 : State := { s12 with locals := s12.locals.upd 13 (.int u32 h.outSampleBytes) }
  have hE13 : ExS Gen.prog s12
      (.set 13 (.cast u32 (.load (.int u8) (.field (.var 3) 61)))) .normal s13 :=
    ExS.set (i := 13) hEv13
  have l3_13 : s13.locals 3 = some (.ptr infoBd 0) := by simpa [s13, Locals.upd] using l3_12
  -- set 14 bytes per pixel
  have hslice14 := pdr_info_slice h infoBlk hAgree 62 1 h.bytesPerPixel (by simp [pngInfoFields])
  have hEv14 := mkU8U64 s13 62 h.bytesPerPixel l3_13 hmemInfo (pdr_bytesPerPixel_lt256 hv) (by omega) hslice14
  let s14 : State := { s13 with locals := s13.locals.upd 14 (.int u64 h.bytesPerPixel) }
  have hE14 : ExS Gen.prog s13
      (.set 14 (.cast u64 (.load (.int u8) (.field (.var 3) 62)))) .normal s14 :=
    ExS.set (i := 14) hEv14
  have l3_14 : s14.locals 3 = some (.ptr infoBd 0) := by simpa [s14, Locals.upd] using l3_13
  -- set 15 palette offset
  have hpoff64 : h.paletteOffset < 18446744073709551616 := by omega
  have hslice15 := pdr_info_slice h infoBlk hAgree 24 8 h.paletteOffset (by simp [pngInfoFields])
  have hEv15 := mkU64 s14 24 h.paletteOffset l3_14 hmemInfo hpoff64 (by omega) hslice15
  let s15 : State := { s14 with locals := s14.locals.upd 15 (.int u64 h.paletteOffset) }
  have hE15 : ExS Gen.prog s14 (.set 15 (.load (.int u64) (.field (.var 3) 24))) .normal s15 :=
    ExS.set (i := 15) hEv15
  have l3_15 : s15.locals 3 = some (.ptr infoBd 0) := by simpa [s15, Locals.upd] using l3_14
  -- set 16 palette entries
  have hslice16 := pdr_info_slice h infoBlk hAgree 48 4 h.paletteEntries (by simp [pngInfoFields])
  have hEv16 := mkU32 s15 48 h.paletteEntries l3_15 hmemInfo hpal32 (by omega) hslice16
  let s16 : State := { s15 with locals := s15.locals.upd 16 (.int u32 h.paletteEntries) }
  have hE16 : ExS Gen.prog s15 (.set 16 (.load (.int u32) (.field (.var 3) 48))) .normal s16 :=
    ExS.set (i := 16) hEv16
  have l3_16 : s16.locals 3 = some (.ptr infoBd 0) := by simpa [s16, Locals.upd] using l3_15
  -- set 17 trns offset
  have htroff64 : h.trnsOffset < 18446744073709551616 := by omega
  have hslice17 := pdr_info_slice h infoBlk hAgree 32 8 h.trnsOffset (by simp [pngInfoFields])
  have hEv17 := mkU64 s16 32 h.trnsOffset l3_16 hmemInfo htroff64 (by omega) hslice17
  let s17 : State := { s16 with locals := s16.locals.upd 17 (.int u64 h.trnsOffset) }
  have hE17 : ExS Gen.prog s16 (.set 17 (.load (.int u64) (.field (.var 3) 32))) .normal s17 :=
    ExS.set (i := 17) hEv17
  have l3_17 : s17.locals 3 = some (.ptr infoBd 0) := by simpa [s17, Locals.upd] using l3_16
  -- set 18 trns entries
  have hslice18 := pdr_info_slice h infoBlk hAgree 52 4 h.trnsEntries (by simp [pngInfoFields])
  have hEv18 := mkU32 s17 52 h.trnsEntries l3_17 hmemInfo htrns32 (by omega) hslice18
  let s18 : State := { s17 with locals := s17.locals.upd 18 (.int u32 h.trnsEntries) }
  have hE18 : ExS Gen.prog s17 (.set 18 (.load (.int u32) (.field (.var 3) 52))) .normal s18 :=
    ExS.set (i := 18) hEv18
  -- set 19 base channels
  have h8_18 : s18.locals 8 = some (.int u32 h.colorType) := by
    simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, Locals.upd]
  have h12_18 : s18.locals 12 = some (.int u32 h.outChannels) := by
    simp [s18, s17, s16, s15, s14, s13, s12, Locals.upd]
  have hcond19 : EvE Gen.prog s18
      (.bin .eq (some u32) (.var 8) (.const (.int u32 3)))
      (boolVal (decide (h.colorType = 3))) := by
    refine EvE.bin (EvE.var h8_18) (EvE.const _) ?_
    rw [pdr_bin_u32_eq]
  have hEv19 : EvE Gen.prog s18
      (.cond (.bin .eq (some u32) (.var 8) (.const (.int u32 3)))
        (.const (.int u32 1)) (.var 12))
      (.int u32 (if h.colorType = 3 then 1 else h.outChannels)) := by
    by_cases hc3 : h.colorType = 3
    · have hbc : truthy (boolVal (decide (h.colorType = 3))) = .ok true := by
        simpa [hc3] using (truthy_boolVal true)
      have hbr : EvE Gen.prog s18 (.const (.int u32 1)) (.int u32 1) := EvE.const _
      simpa [hc3] using (EvE.cond (b := .var 12) hcond19 hbc hbr)
    · have hbc : truthy (boolVal (decide (h.colorType = 3))) = .ok false := by
        simpa [show decide (h.colorType = 3) = false by simp [hc3]] using (truthy_boolVal false)
      simpa [hc3] using (EvE.cond (a := .const (.int u32 1)) hcond19 hbc (EvE.var h12_18))
  let s19 : State := { s18 with locals := s18.locals.upd 19 (.int u32 (if h.colorType = 3 then 1 else h.outChannels)) }
  have hE19 : ExS Gen.prog s18
      (.set 19 (.cond (.bin .eq (some u32) (.var 8) (.const (.int u32 3)))
        (.const (.int u32 1)) (.var 12))) .normal s19 :=
    ExS.set (i := 19) hEv19
  -- set 20 bits per pixel
  have h19_s19 : s19.locals 19 = some (.int u32 (if h.colorType = 3 then 1 else h.outChannels)) := by
    simp [s19, Locals.upd]
  have h9_s19 : s19.locals 9 = some (.int u32 h.bitDepth) := by
    have h9_18 : s18.locals 9 = some (.int u32 h.bitDepth) := by
      simp [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, Locals.upd]
    exact by simpa [s19, Locals.upd] using h9_18
  have hbase_eq : (if h.colorType = 3 then 1 else h.outChannels) * h.bitDepth =
      pngBitsPerPixel bc h.bitDepth := pdr_spec_bitsPerPixel_eq hv
  have hbits32 : (if h.colorType = 3 then 1 else h.outChannels) * h.bitDepth < 4294967296 := by
    rw [hbase_eq]
    have := pdr_bitsPerPixel_le64 hv
    omega
  have hEv20' := pdr_ev_u32_mul_exact (EvE.var h19_s19) (EvE.var h9_s19) hbits32
  have hEv20 : EvE Gen.prog s19
      (.bin .mul (some u32) (.var 19) (.var 9))
      (.int u32 ((if h.colorType = 3 then 1 else h.outChannels) * h.bitDepth)) := hEv20'
  let s20 : State := { s19 with locals := s19.locals.upd 20 (.int u32 ((if h.colorType = 3 then 1 else h.outChannels) * h.bitDepth)) }
  have hE20 : ExS Gen.prog s19
      (.set 20 (.bin .mul (some u32) (.var 19) (.var 9))) .normal s20 :=
    ExS.set (i := 20) hEv20
  -- set 21 stride
  have h12_20 : s20.locals 12 = some (.int u32 h.outChannels) := by
    have h12_19 : s19.locals 12 = some (.int u32 h.outChannels) :=
      by simpa [s19, Locals.upd] using h12_18
    exact by simpa [s20, Locals.upd] using h12_19
  have h13_20 : s20.locals 13 = some (.int u32 h.outSampleBytes) := by
    have h13_18 : s18.locals 13 = some (.int u32 h.outSampleBytes) := by
      simp [s18, s17, s16, s15, s14, s13, Locals.upd]
    have h13_19 : s19.locals 13 = some (.int u32 h.outSampleBytes) :=
      by simpa [s19, Locals.upd] using h13_18
    exact by simpa [s20, Locals.upd] using h13_19
  have hout32 := pdr_outChannels_lt256 hv
  have hosb32 := pdr_outSampleBytes_lt256 hv
  have hstride64 : h.outChannels * h.outSampleBytes < 18446744073709551616 := by
    have hle : h.outChannels * h.outSampleBytes ≤ 255 * 255 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hc12 := pdr_ev_u64_cast_u32 (EvE.var h12_20) (by omega)
  have hc13 := pdr_ev_u64_cast_u32 (EvE.var h13_20) (by omega)
  have hEv21 := pdr_ev_u64_mul_exact hc12 hc13 hstride64
  let s21 : State := { s20 with locals := s20.locals.upd 21 (.int u64 (h.outChannels * h.outSampleBytes)) }
  have hE21 : ExS Gen.prog s20
      (.set 21 (.bin .mul (some u64) (.cast u64 (.var 12)) (.cast u64 (.var 13)))) .normal s21 :=
    ExS.set (i := 21) hEv21
  -- set 23 pass count
  have h10_21 : s21.locals 10 = some (.int u32 h.interlace) := by
    simp [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, Locals.upd]
  have hcond23 : EvE Gen.prog s21
      (.bin .eq (some u32) (.var 10) (.const (.int u32 0)))
      (boolVal (decide (h.interlace = 0))) := by
    refine EvE.bin (EvE.var h10_21) (EvE.const _) ?_
    rw [pdr_bin_u32_eq]
  have hEv23 : EvE Gen.prog s21
      (.cond (.bin .eq (some u32) (.var 10) (.const (.int u32 0)))
        (.const (.int u32 1)) (.const (.int u32 7)))
      (.int u32 (if h.interlace = 0 then 1 else 7)) := by
    by_cases hi : h.interlace = 0
    · have hbc : truthy (boolVal (decide (h.interlace = 0))) = .ok true := by
        simpa [hi] using (truthy_boolVal true)
      have hbr : EvE Gen.prog s21 (.const (.int u32 1)) (.int u32 1) := EvE.const _
      simpa [hi] using (EvE.cond (b := .const (.int u32 7)) hcond23 hbc hbr)
    · have hbc : truthy (boolVal (decide (h.interlace = 0))) = .ok false := by
        simpa [show decide (h.interlace = 0) = false by simp [hi]] using (truthy_boolVal false)
      have hbr : EvE Gen.prog s21 (.const (.int u32 7)) (.int u32 7) := EvE.const _
      simpa [hi] using (EvE.cond (a := .const (.int u32 1)) hcond23 hbc hbr)
  let s23 : State := { s21 with locals := s21.locals.upd 23 (.int u32 (if h.interlace = 0 then 1 else 7)) }
  have hE23 : ExS Gen.prog s21
      (.set 23 (.cond (.bin .eq (some u32) (.var 10) (.const (.int u32 0)))
        (.const (.int u32 1)) (.const (.int u32 7)))) .normal s23 :=
    ExS.set (i := 23) hEv23
  -- assemble the prologue chain
  have hs23 : s23 = pdrPrologueState s0 h := by
    dsimp only [s23, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10,
      s9, s8, s7, s6, s22, pdrPrologueState, pdrPrologueLocals]
  have hRest' : ExS Gen.prog s23 rest o sf := by
    rw [hs23]; exact hRest
  have hChain : ExS Gen.prog s0 (pdrDecodePrologue rest) o sf := by
    unfold pdrDecodePrologue
    exact ExS.seq hS22 (ExS.seq hNullSkip (ExS.seq hCapSkip (ExS.seq hE6 (ExS.seq hE7 (ExS.seq hE8 (ExS.seq
        hE9 (ExS.seq hE10 (ExS.seq hE11 (ExS.seq hE12 (ExS.seq hE13 (ExS.seq hE14 (ExS.seq hE15
        (ExS.seq hE16 (ExS.seq hE17 (ExS.seq hE18 (ExS.seq hE19 (ExS.seq hE20 (ExS.seq hE21 (ExS.seq
        hE23 (hRest'))))))))))))))))))))
  -- construct the pass configuration
  have hs0_0 : s0.locals 0 = some (.ptr bytesBd 0) := l0
  have hs0_1 : s0.locals 1 = some (.ptr rawBd 0) := l1
  have hs0_4 : s0.locals 4 = some (.ptr outBd 0) := l4
  have hs0_memD : s0.mem bytesBd = some d := hmemD
  have cfgP : PdrPassCfg (pdrPrologueState s0 h) h bc d bytesBd rawBd outBd := {
    hv := hv,
    h0 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd, hs0_0],
    h1 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd, hs0_1],
    h4 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd, hs0_4],
    h6 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd],
    h7 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd],
    h8 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd],
    h9 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd],
    h10 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd],
    h11 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd],
    h12 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd],
    h14 := by
      simp [pdrPrologueState, pdrPrologueLocals, Locals.upd, hv.bytesPerPixelEq]
    h15 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd],
    h16 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd],
    h17 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd],
    h18 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd],
    h20 := by
      simp [pdrPrologueState, pdrPrologueLocals, Locals.upd, hbase_eq],
    h21 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd],
    h23 := by simp [pdrPrologueState, pdrPrologueLocals, Locals.upd],
    hmemD := by simpa [pdrPrologueState, s0, pdrDecodeEntryState] using hmemD,
    hneOR := hneOR, hneOB := hneOB, hneBR := hneBR,
    hro := by simpa [pdrPrologueState, s0, pdrDecodeEntryState, hro],
    hd64 := hd64, hpal32 := hpal32, htrns32 := htrns32,
    hpalBound := hpalBound, htrnsBound := htrnsBound,
    hwidthSafe := hwidthSafe, hheightSafe := hheightSafe,
    hposw := hposw, hposh := hposh }
  exact ⟨hChain, cfgP⟩

theorem pngDecodeRaw_eq_passSpec {h : PngInfo} {bc : Nat} (hv : PdrValid h bc)
    (d raw ob : List UInt8) (hob : ob = List.replicate h.outputSize 0) :
    pngDecodeRaw d h raw =
      pdrPassSpec d h bc ((if h.interlace = 0 then 1 else 7) + 1) 0 0 raw ob := by
  rw [hob]
  unfold pngDecodeRaw pdrPassSpec
  simp only [pdr_spec_bitsPerPixel_eq hv]

theorem ni_png_decode_raw_into_exs
    (m : Mem) (h : PngInfo) {bc : Nat}
    (bytesBd rawBd infoBd outBd cap rlen : Nat) (d rb infoBlk ob : List UInt8)
    (ro : Bool)
    (hv : PdrValid h bc)
    (hinter : h.interlace = 0 ∨ h.interlace = 1)
    (hAgree : PngInfoAgrees infoBlk h) (hinfoLen : 64 ≤ infoBlk.length)
    (hd64 : d.length < 18446744073709551616)
    (hpal32 : h.paletteEntries < 4294967296)
    (htrns32 : h.trnsEntries < 4294967296)
    (hpalBound : h.paletteOffset + h.paletteEntries * 3 ≤ d.length)
    (htrnsBound : h.trnsOffset + h.trnsEntries ≤ d.length)
    (hcap : ¬ cap < h.outputSize)
    (hro : ro = false)
    (hmemD : m bytesBd = some d)
    (hmemRaw : m rawBd = some rb)
    (hmemOut : m outBd = some ob)
    (hmemInfo : m infoBd = some infoBlk)
    (hrbLen : rb.length = h.rawSize)
    (hobLen : ob.length = h.outputSize)
    (hobZero : ob = List.replicate h.outputSize 0)
    (hneOR : outBd ≠ rawBd) (hneOB : outBd ≠ bytesBd) (hneBR : bytesBd ≠ rawBd)
    {size : Nat} (hspecHeader : pngHeader size d = .ok h)
    (hposw : 0 < h.width) (hposh : 0 < h.height) :
    (∃ px, pngDecodeRaw d h rb = .ok px ∧
      ∃ s', ExS Gen.prog (pdrDecodeEntryState size bytesBd rawBd rlen infoBd outBd cap m ro)
          Gen.ni_png_decode_raw_into.body (.ret (some (.int i32 0))) s' ∧
        s'.mem outBd = some px) ∨
    (pngDecodeRaw d h rb = .error 28 ∧
      ∃ s', ExS Gen.prog (pdrDecodeEntryState size bytesBd rawBd rlen infoBd outBd cap m ro)
        Gen.ni_png_decode_raw_into.body (.ret (some (.int i32 28))) s') ∨
    (pngDecodeRaw d h rb = .error 29 ∧
      ∃ s', ExS Gen.prog (pdrDecodeEntryState size bytesBd rawBd rlen infoBd outBd cap m ro)
        Gen.ni_png_decode_raw_into.body (.ret (some (.int i32 29))) s') := by
  obtain ⟨hw31, hh31, _⟩ := pngHeader_dims hspecHeader
  have hwidthSafe : h.width + 8 < 4294967296 := by omega
  have hheightSafe : h.height + 8 < 4294967296 := by omega
  let s0 : State := pdrDecodeEntryState size bytesBd rawBd rlen infoBd outBd cap m ro
  let pP : State := pdrPrologueState s0 h
  -- obtain the configuration via a trivial continuation
  have hpro0 := pdr_decode_prologue_exs size m h bytesBd rawBd infoBd outBd cap d infoBlk
    rlen ro hv hinter hAgree hinfoLen hd64 hpal32 htrns32 hpalBound htrnsBound hcap hro
    hmemD hmemInfo hneOR hneOB hneBR hwidthSafe hheightSafe hposw hposh
    .skip .normal pP (ExS.skip (p := Gen.prog) (s := pP))
  have cfgP : PdrPassCfg pP h bc d bytesBd rawBd outBd := by simpa [pP, s0] using hpro0.2
  -- set 24 = 0
  let s24 : State := { pP with locals := pP.locals.upd 24 (.int u32 0) }
  have hE24 : ExS Gen.prog pP (.set 24 (.const (.int u32 0))) .normal s24 :=
    ExS.set (i := 24) (EvE.const _)
  have cfg24 : PdrPassCfg s24 h bc d bytesBd rawBd outBd :=
    cfgP.transport
      (fun k hk hk22 => by simp [s24, Locals.upd, show k ≠ 24 by omega])
      (fun b hbo hbr => rfl) rfl
  have h22_24 : s24.locals 22 = some (.int u64 0) := by
    show (pP.locals.upd 24 (.int u32 0)) 22 = some (.int u64 0)
    rw [show (pP.locals.upd 24 (.int u32 0)) 22 = pP.locals 22 from by simp [Locals.upd]]
    simp [pP, pdrPrologueState, pdrPrologueLocals, Locals.upd]
  have h24_24 : s24.locals 24 = some (.int u32 0) := by
    simp [s24, Locals.upd]
  have hmemRaw24 : s24.mem rawBd = some rb := by
    show pP.mem rawBd = some rb
    simp [pP, pdrPrologueState, s0, pdrDecodeEntryState]
    exact hmemRaw
  have hmemOut24 : s24.mem outBd = some ob := by
    show pP.mem outBd = some ob
    simp [pP, pdrPrologueState, s0, pdrDecodeEntryState]
    exact hmemOut
  have hbound0 : 0 + pdrRawRem h.width h.height (pngBitsPerPixel bc h.bitDepth)
      h.interlace 0 ≤ rb.length := by
    rw [pdrRawRem_zero_eq_rawSize hv hposw hposh, Nat.zero_add, hrbLen]
  have hspecEq : pngDecodeRaw d h rb =
      pdrPassSpec d h bc ((if h.interlace = 0 then 1 else 7) + 1) 0 0 rb ob :=
    pngDecodeRaw_eq_passSpec hv d rb ob hobZero
  have hpass := pdr_pass_loop_exs h (bc := bc) d bytesBd rawBd outBd
    (if h.interlace = 0 then 1 else 7) 0 0 s24 rb ob (by omega) cfg24 h22_24 h24_24
    hmemRaw24 hmemOut24 hrbLen hobLen hbound0
  rcases hpass with hok | herr28 | herr29
  · rcases hok with ⟨px, hspecPass, sFin, hLoop, hmemOutF⟩
    have hRestFull : ExS Gen.prog pP
        (.seq (.seq (.set 24 (.const (.int u32 0))) Gen.ni_png_decode_raw_into_loop2)
          (.ret (some (.const (.int i32 0))))) (.ret (some (.int i32 0))) sFin := by
      exact ExS.seq (ExS.seq hE24 hLoop) (ExS.ret (EvE.const _))
    have hpro := pdr_decode_prologue_exs size m h bytesBd rawBd infoBd outBd cap d infoBlk
      rlen ro hv hinter hAgree hinfoLen hd64 hpal32 htrns32 hpalBound htrnsBound hcap hro
      hmemD hmemInfo hneOR hneOB hneBR hwidthSafe hheightSafe hposw hposh
      (.seq (.seq (.set 24 (.const (.int u32 0))) Gen.ni_png_decode_raw_into_loop2)
        (.ret (some (.const (.int i32 0))))) (.ret (some (.int i32 0))) sFin hRestFull
    have hbody : ExS Gen.prog s0 Gen.ni_png_decode_raw_into.body
        (.ret (some (.int i32 0))) sFin := by
      have := hpro.1
      change ExS Gen.prog s0 (pdrDecodePrologue (.seq (.seq (.set 24 (.const (.int u32 0)))
        Gen.ni_png_decode_raw_into_loop2) (.ret (some (.const (.int i32 0)))))) _ sFin at this
      rw [pdr_decode_body_eq]
      simpa [pdrDecodeBody] using this
    left
    refine ⟨px, ?_, sFin, hbody, hmemOutF⟩
    rw [hspecEq]; exact hspecPass
  · rcases herr28 with ⟨hspecPass, sFin, hLoop⟩
    have hRestFull : ExS Gen.prog pP
        (.seq (.seq (.set 24 (.const (.int u32 0))) Gen.ni_png_decode_raw_into_loop2)
          (.ret (some (.const (.int i32 0))))) (.ret (some (.int i32 28))) sFin :=
      ExS.seq_ret (ExS.seq hE24 hLoop)
    have hpro := pdr_decode_prologue_exs size m h bytesBd rawBd infoBd outBd cap d infoBlk
      rlen ro hv hinter hAgree hinfoLen hd64 hpal32 htrns32 hpalBound htrnsBound hcap hro
      hmemD hmemInfo hneOR hneOB hneBR hwidthSafe hheightSafe hposw hposh
      (.seq (.seq (.set 24 (.const (.int u32 0))) Gen.ni_png_decode_raw_into_loop2)
        (.ret (some (.const (.int i32 0))))) (.ret (some (.int i32 28))) sFin hRestFull
    have hbody : ExS Gen.prog s0 Gen.ni_png_decode_raw_into.body
        (.ret (some (.int i32 28))) sFin := by
      have := hpro.1
      change ExS Gen.prog s0 (pdrDecodePrologue (.seq (.seq (.set 24 (.const (.int u32 0)))
        Gen.ni_png_decode_raw_into_loop2) (.ret (some (.const (.int i32 0)))))) _ sFin at this
      rw [pdr_decode_body_eq]
      simpa [pdrDecodeBody] using this
    right; left
    refine ⟨?_, sFin, hbody⟩
    rw [hspecEq]; exact hspecPass
  · rcases herr29 with ⟨hspecPass, sFin, hLoop⟩
    have hRestFull : ExS Gen.prog pP
        (.seq (.seq (.set 24 (.const (.int u32 0))) Gen.ni_png_decode_raw_into_loop2)
          (.ret (some (.const (.int i32 0))))) (.ret (some (.int i32 29))) sFin :=
      ExS.seq_ret (ExS.seq hE24 hLoop)
    have hpro := pdr_decode_prologue_exs size m h bytesBd rawBd infoBd outBd cap d infoBlk
      rlen ro hv hinter hAgree hinfoLen hd64 hpal32 htrns32 hpalBound htrnsBound hcap hro
      hmemD hmemInfo hneOR hneOB hneBR hwidthSafe hheightSafe hposw hposh
      (.seq (.seq (.set 24 (.const (.int u32 0))) Gen.ni_png_decode_raw_into_loop2)
        (.ret (some (.const (.int i32 0))))) (.ret (some (.int i32 29))) sFin hRestFull
    have hbody : ExS Gen.prog s0 Gen.ni_png_decode_raw_into.body
        (.ret (some (.int i32 29))) sFin := by
      have := hpro.1
      change ExS Gen.prog s0 (pdrDecodePrologue (.seq (.seq (.set 24 (.const (.int u32 0)))
        Gen.ni_png_decode_raw_into_loop2) (.ret (some (.const (.int i32 0)))))) _ sFin at this
      rw [pdr_decode_body_eq]
      simpa [pdrDecodeBody] using this
    right; right
    refine ⟨?_, sFin, hbody⟩
    rw [hspecEq]; exact hspecPass

/-! ### Hand-written PNG load shell (zlib inflate as declared oracle) -/

/-- Declared inflate oracle: the IDAT spans inflate (raw DEFLATE for CgBI,
    zlib framing otherwise) to exactly the raw buffer of length `h.rawSize`. -/
def PngInflateOk (h : PngInfo) (spans : List (List UInt8)) (raw : List UInt8) : Prop :=
  (if h.cgbi ≠ 0 then NiZlib.niZlibInflateRawSpans spans h.rawSize
   else NiZlib.niZlibInflateStoredSpans spans h.rawSize) = .ok raw ∧
  raw.length = h.rawSize

def PngHeaderOkExs (m : Mem) (bd ip size : Nat) (d infoBlk : List UInt8)
    (h : PngInfo) : Prop :=
  ∃ sH, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_png_header.body (.ret (some (.int i32 0))) sH ∧
    sH.mem ip = some infoBlk ∧ sH.mem bd = some d ∧
    sH.mem = m.upd ip infoBlk ∧ sH.ro = false ∧
    PngInfoAgrees infoBlk h

def PngDecodeOkExs (size : Nat) (m : Mem) (h : PngInfo) (bytesBd rawBd infoBd outBd rlen cap : Nat)
    (d rb infoBlk ob : List UInt8) (spans : List (List UInt8)) (ro : Bool) : Prop :=
  PngInflateOk h spans rb ∧
  ∃ px, pngDecodeRaw d h rb = .ok px ∧
    ∃ sD, ExS Gen.prog
        (pdrDecodeEntryState size bytesBd rawBd rlen infoBd outBd cap m ro)
        Gen.ni_png_decode_raw_into.body (.ret (some (.int i32 0))) sD ∧
      sD.mem outBd = some px

def pngLoadState (bd ip rp op : Nat) (size rawLen outCap : Nat)
    (m : Mem) (ro : Bool) : State :=
  ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8]
    [.ptr bd 0, .int u64 size, .ptr ip 0, .int i32 0,
     .ptr rp 0, .ptr op 0, .int u64 rawLen, .int u64 outCap, .int i32 0], m, ro⟩

def pngLoadStmt : Stmt :=
  .seq (.call (some 3) 31 [(.var 0), (.var 1), (.var 2)])
    (.seq (.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
            (.ret (some (.var 3))) .skip)
      (.seq (.call (some 8) 33
              [(.var 0), (.var 4), (.var 6), (.var 2), (.var 5), (.var 7), (.var 1)])
        (.seq (.ite (.bin .ne (some i32) (.var 8) (.const (.int i32 0)))
                (.ret (some (.var 8))) .skip)
          (.ret (some (.const (.int i32 0)))))))

theorem ni_png_load_exs
    (m : Mem) (h : PngInfo)
    (bytesBd infoBd rawBd outBd : Nat) (d infoBlk rb ob : List UInt8)
    (spans : List (List UInt8)) (size rawLen outCap : Nat) (ro : Bool)
    (hro : ro = false)
    (hHeader : PngHeaderOkExs m bytesBd infoBd size d infoBlk h)
    (hDecode : PngDecodeOkExs size (m.upd infoBd infoBlk) h
      bytesBd rawBd infoBd outBd rawLen outCap d rb infoBlk ob spans ro) :
    ∃ px, pngDecodeRaw d h rb = .ok px ∧
      ∃ s', ExS Gen.prog
          (pngLoadState bytesBd infoBd rawBd outBd size rawLen outCap m ro)
          pngLoadStmt (.ret (some (.int i32 0))) s' ∧
        s'.mem outBd = some px := by
  let s0 : State := pngLoadState bytesBd infoBd rawBd outBd size rawLen outCap m ro
  have l0 : s0.locals 0 = some (.ptr bytesBd 0) := rfl
  have l1 : s0.locals 1 = some (.int u64 size) := rfl
  have l2 : s0.locals 2 = some (.ptr infoBd 0) := rfl
  have l4 : s0.locals 4 = some (.ptr rawBd 0) := rfl
  have l5 : s0.locals 5 = some (.ptr outBd 0) := rfl
  have l6 : s0.locals 6 = some (.int u64 rawLen) := rfl
  have l7 : s0.locals 7 = some (.int u64 outCap) := rfl
  obtain ⟨sH, hHdrBody, hHmemIp, hHmemBd, hHmemFull, hHro, hHAgree⟩ := hHeader
  have hHdrArgs : EvArgs Gen.prog s0 [(.var 0), (.var 1), (.var 2)]
      [.ptr bytesBd 0, .int u64 size, .ptr infoBd 0] :=
    EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.var l1) (EvArgs.cons (EvE.var l2) EvArgs.nil))
  have hHdrArgList : Gen.ni_png_header.params = [0, 1, 2] := rfl
  have hHdrBody' : ExS Gen.prog
      ⟨frameLocals Gen.ni_png_header.params
        [.ptr bytesBd 0, .int u64 size, .ptr infoBd 0], s0.mem, s0.ro⟩
      Gen.ni_png_header.body (.ret (some (.int i32 0))) sH := by
    have hparams : Gen.ni_png_header.params = [0, 1, 2] := rfl
    simpa [hparams, s0, pngLoadState, hro] using hHdrBody
  have hHdrCall : ExS Gen.prog s0
      (.call (some 3) 31 [(.var 0), (.var 1), (.var 2)]) .normal
      { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 0) } :=
    ExS.call_dst (f := 31) (d := 3) hHdrArgs
      (show Gen.prog 31 = some Gen.ni_png_header from rfl)
      (show Gen.ni_png_header.params.length = 3 from rfl) hHdrBody'
  let s1 : State := { s0 with mem := sH.mem, locals := s0.locals.upd 3 (.int i32 0) }
  have l3_1 : s1.locals 3 = some (.int i32 0) := by simp [s1, Locals.upd]
  have h3False : EvE Gen.prog s1
      (.bin .ne (some i32) (.var 3) (.const (.int i32 0))) (boolVal false) := by
    have hb := pdr_bin_i32_ne 0 0 (by decide) (by decide)
    have hb' : evalBin .ne (some i32) (.int i32 0) (.int i32 0) = .ok (boolVal false) := by
      simpa using hb
    exact EvE.bin (EvE.var l3_1) (EvE.const _) hb'
  have hHdrIte : ExS Gen.prog s1
      (.ite (.bin .ne (some i32) (.var 3) (.const (.int i32 0)))
        (.ret (some (.var 3))) .skip) .normal s1 :=
    ExS.ite h3False (truthy_boolVal false) ExS.skip
  have s1mem : s1.mem = m.upd infoBd infoBlk := by
    simp [s1, s0, pngLoadState, hHmemFull]
  have s1ro : s1.ro = false := by
    simp [s1, s0, pngLoadState, hro]
  have l0_1 : s1.locals 0 = some (.ptr bytesBd 0) := by
    simp only [s1, Locals.upd]
    exact locals_upd_of_ne (j := 0) (i := 3) (by decide) l0
  have l1_1 : s1.locals 1 = some (.int u64 size) := by
    simp only [s1, Locals.upd]
    exact locals_upd_of_ne (j := 1) (i := 3) (by decide) l1
  have l4_1 : s1.locals 4 = some (.ptr rawBd 0) := by
    simp only [s1, Locals.upd]
    exact locals_upd_of_ne (j := 4) (i := 3) (by decide) l4
  have l6_1 : s1.locals 6 = some (.int u64 rawLen) := by
    simp only [s1, Locals.upd]
    exact locals_upd_of_ne (j := 6) (i := 3) (by decide) l6
  have l2_1 : s1.locals 2 = some (.ptr infoBd 0) := by
    simp only [s1, Locals.upd]
    exact locals_upd_of_ne (j := 2) (i := 3) (by decide) l2
  have l5_1 : s1.locals 5 = some (.ptr outBd 0) := by
    simp only [s1, Locals.upd]
    exact locals_upd_of_ne (j := 5) (i := 3) (by decide) l5
  have l7_1 : s1.locals 7 = some (.int u64 outCap) := by
    simp only [s1, Locals.upd]
    exact locals_upd_of_ne (j := 7) (i := 3) (by decide) l7
  obtain ⟨hInf, px, hDecSpec, sD, hDecBody, hDecMem⟩ := hDecode
  have hDecArgs : EvArgs Gen.prog s1
      [(.var 0), (.var 4), (.var 6), (.var 2), (.var 5), (.var 7), (.var 1)]
      [.ptr bytesBd 0, .ptr rawBd 0, .int u64 rawLen, .ptr infoBd 0,
       .ptr outBd 0, .int u64 outCap, .int u64 size] :=
    EvArgs.cons (EvE.var l0_1) (EvArgs.cons (EvE.var l4_1) (EvArgs.cons (EvE.var l6_1)
      (EvArgs.cons (EvE.var l2_1) (EvArgs.cons (EvE.var l5_1)
        (EvArgs.cons (EvE.var l7_1) (EvArgs.cons (EvE.var l1_1) EvArgs.nil))))))
  have hDecBody' : ExS Gen.prog
      ⟨frameLocals Gen.ni_png_decode_raw_into.params
        [.ptr bytesBd 0, .ptr rawBd 0, .int u64 rawLen, .ptr infoBd 0,
         .ptr outBd 0, .int u64 outCap, .int u64 size], s1.mem, s1.ro⟩
      Gen.ni_png_decode_raw_into.body (.ret (some (.int i32 0))) sD := by
    have hmemEq : s1.mem = m.upd infoBd infoBlk := s1mem
    have hroEq : s1.ro = ro := by rw [s1ro, hro]
    -- cast via equality of states
    have hparams : Gen.ni_png_decode_raw_into.params = [0,1,2,3,4,5,50] := rfl
    simpa [hparams, hmemEq, hroEq, pdrDecodeEntryState] using hDecBody
  have hDecCall : ExS Gen.prog s1
      (.call (some 8) 33
        [(.var 0), (.var 4), (.var 6), (.var 2), (.var 5), (.var 7), (.var 1)])
      .normal { s1 with mem := sD.mem, locals := s1.locals.upd 8 (.int i32 0) } :=
    ExS.call_dst (f := 33) (d := 8) hDecArgs
      (show Gen.prog 33 = some Gen.ni_png_decode_raw_into from rfl)
      (show Gen.ni_png_decode_raw_into.params.length = 7 from rfl) hDecBody'
  let s2 : State := { s1 with mem := sD.mem, locals := s1.locals.upd 8 (.int i32 0) }
  have l8_2 : s2.locals 8 = some (.int i32 0) := by simp [s2, Locals.upd]
  have h8False : EvE Gen.prog s2
      (.bin .ne (some i32) (.var 8) (.const (.int i32 0))) (boolVal false) := by
    have hb := pdr_bin_i32_ne 0 0 (by decide) (by decide)
    have hb' : evalBin .ne (some i32) (.int i32 0) (.int i32 0) = .ok (boolVal false) := by
      simpa using hb
    exact EvE.bin (EvE.var l8_2) (EvE.const _) hb'
  have hDecIte : ExS Gen.prog s2
      (.ite (.bin .ne (some i32) (.var 8) (.const (.int i32 0)))
        (.ret (some (.var 8))) .skip) .normal s2 :=
    ExS.ite h8False (truthy_boolVal false) ExS.skip
  have hRet : ExS Gen.prog s2 (.ret (some (.const (.int i32 0))))
      (.ret (some (.int i32 0))) s2 :=
    ExS.ret (EvE.const _)
  have hBody : ExS Gen.prog s0 pngLoadStmt (.ret (some (.int i32 0))) s2 := by
    unfold pngLoadStmt
    exact ExS.seq hHdrCall (ExS.seq hHdrIte (ExS.seq hDecCall
      (ExS.seq hDecIte hRet)))
  have hMemOut : s2.mem outBd = some px := by
    show sD.mem outBd = some px
    exact hDecMem
  exact ⟨px, hDecSpec, s2, hBody, hMemOut⟩

theorem pngHeaderOkExs_of_header (m : Mem) (bd ip size : Nat)
    (d infoInit : List UInt8) (h : PngInfo)
    (hmemBd : m bd = some d) (hmemIp : m ip = some infoInit)
    (hne : bd ≠ ip)
    (hinfoLen : infoInit.length = 64) (hinfoPad : infoInit.drop 63 = [0])
    (hsz : size ≤ d.length) (hsz64 : size < 18446744073709551616)
    (hszb : size + 4294967308 < 18446744073709551616)
    (hlen : d.length < 18446744073709551616)
    (hspec : pngHeader size d = .ok h) :
    PngHeaderOkExs m bd ip size d (pngInfoBlock h) h := by
  obtain ⟨sH, hbody, hmemIp', hmemBd', hro', hmemFull'⟩ :=
    ni_png_header_ok_exs m bd ip size d infoInit h hmemBd hmemIp hne
      hinfoLen hinfoPad hsz hsz64 hszb hlen hspec
  exact ⟨sH, hbody, hmemIp', hmemBd', hmemFull', hro', pngInfoAgrees_pngInfoBlock h⟩

theorem pngDecodeOkExs_of_top
    (m : Mem) (h : PngInfo) {bc : Nat}
    (bytesBd rawBd infoBd outBd cap rlen : Nat)
    (d rb infoBlk ob : List UInt8) (spans : List (List UInt8)) (ro : Bool)
    (hv : PdrValid h bc)
    (hinter : h.interlace = 0 ∨ h.interlace = 1)
    (hAgree : PngInfoAgrees infoBlk h) (hinfoLen : 64 ≤ infoBlk.length)
    (hd64 : d.length < 18446744073709551616)
    (hpal32 : h.paletteEntries < 4294967296)
    (htrns32 : h.trnsEntries < 4294967296)
    (hpalBound : h.paletteOffset + h.paletteEntries * 3 ≤ d.length)
    (htrnsBound : h.trnsOffset + h.trnsEntries ≤ d.length)
    (hcap : ¬ cap < h.outputSize)
    (hro : ro = false)
    (hmemD : m bytesBd = some d)
    (hmemRaw : m rawBd = some rb)
    (hmemOut : m outBd = some ob)
    (hmemInfo : m infoBd = some infoBlk)
    (hrbLen : rb.length = h.rawSize)
    (hobLen : ob.length = h.outputSize)
    (hobZero : ob = List.replicate h.outputSize 0)
    (hneOR : outBd ≠ rawBd) (hneOB : outBd ≠ bytesBd) (hneBR : bytesBd ≠ rawBd)
    {size : Nat} (hspecHeader : pngHeader size d = .ok h)
    (hposw : 0 < h.width) (hposh : 0 < h.height)
    (hInf : PngInflateOk h spans rb)
    (px : List UInt8) (hdec : pngDecodeRaw d h rb = .ok px) :
    PngDecodeOkExs size m h bytesBd rawBd infoBd outBd rlen cap
      d rb infoBlk ob spans ro := by
  have htop := ni_png_decode_raw_into_exs m h bytesBd rawBd infoBd outBd cap rlen
    d rb infoBlk ob ro hv hinter hAgree hinfoLen hd64 hpal32 htrns32 hpalBound htrnsBound
    hcap hro hmemD hmemRaw hmemOut hmemInfo hrbLen hobLen hobZero hneOR hneOB hneBR
    hspecHeader hposw hposh
  rcases htop with hok | herr28 | herr29
  · rcases hok with ⟨px', hspec, sD, hbody, hmem⟩
    rw [hdec] at hspec
    injection hspec with hpx
    subst px'
    exact ⟨hInf, px, hdec, sD, hbody, hmem⟩
  · rcases herr28 with ⟨hspec, _⟩
    rw [hdec] at hspec
    simp at hspec
  · rcases herr29 with ⟨hspec, _⟩
    rw [hdec] at hspec
    simp at hspec

theorem ni_png_load_concrete_exs
    (m : Mem) (h : PngInfo) {bc : Nat}
    (bytesBd infoBd rawBd outBd : Nat)
    (d infoInit rb ob : List UInt8) (spans : List (List UInt8))
    (size rawLen outCap : Nat) (ro : Bool)
    (hv : PdrValid h bc)
    (hinter : h.interlace = 0 ∨ h.interlace = 1)
    (hd64 : d.length < 18446744073709551616)
    (hpal32 : h.paletteEntries < 4294967296)
    (htrns32 : h.trnsEntries < 4294967296)
    (hpalBound : h.paletteOffset + h.paletteEntries * 3 ≤ d.length)
    (htrnsBound : h.trnsOffset + h.trnsEntries ≤ d.length)
    (hposw : 0 < h.width) (hposh : 0 < h.height)
    (hro : ro = false)
    (hmemD : m bytesBd = some d) (hmemRaw : m rawBd = some rb)
    (hmemOut : m outBd = some ob) (hmemInfo : m infoBd = some infoInit)
    (hrbLen : rb.length = h.rawSize)
    (hobLen : ob.length = h.outputSize)
    (hobZero : ob = List.replicate h.outputSize 0)
    (hneBI : bytesBd ≠ infoBd) (hneRI : rawBd ≠ infoBd)
    (hneOI : outBd ≠ infoBd)
    (hneOR : outBd ≠ rawBd) (hneOB : outBd ≠ bytesBd) (hneBR : bytesBd ≠ rawBd)
    (hrawLenEq : rawLen = h.rawSize)
    (houtCapEq : outCap = h.outputSize)
    (hinfoLen : infoInit.length = 64) (hinfoPad : infoInit.drop 63 = [0])
    (hsz : size ≤ d.length) (hsz64 : size < 18446744073709551616)
    (hszb : size + 4294967308 < 18446744073709551616)
    (hspec : pngHeader size d = .ok h)
    (hInf : PngInflateOk h spans rb)
    (px : List UInt8) (hdec : pngDecodeRaw d h rb = .ok px) :
    ∃ s', ExS Gen.prog
        (pngLoadState bytesBd infoBd rawBd outBd size rawLen outCap m ro)
        pngLoadStmt (.ret (some (.int i32 0))) s' ∧
      s'.mem outBd = some px := by
  have hHeader : PngHeaderOkExs m bytesBd infoBd size d (pngInfoBlock h) h :=
    pngHeaderOkExs_of_header m bytesBd infoBd size d infoInit h hmemD hmemInfo hneBI
      hinfoLen hinfoPad hsz hsz64 hszb hd64 hspec
  let m1 : Mem := m.upd infoBd (pngInfoBlock h)
  have hmemD1 : m1 bytesBd = some d := by
    simp [m1, Mem.upd, hneBI, hmemD]
  have hmemRaw1 : m1 rawBd = some rb := by
    simp [m1, Mem.upd, hneRI, hmemRaw]
  have hmemOut1 : m1 outBd = some ob := by
    simp [m1, Mem.upd, hneOI, hmemOut]
  have hmemInfo1 : m1 infoBd = some (pngInfoBlock h) := by
    simp [m1, Mem.upd]
  have hcap : ¬ outCap < h.outputSize := by rw [houtCapEq]; omega
  have hDecode : PngDecodeOkExs size (m.upd infoBd (pngInfoBlock h)) h
      bytesBd rawBd infoBd outBd rawLen outCap d rb (pngInfoBlock h) ob spans ro :=
    pngDecodeOkExs_of_top m1 h bytesBd rawBd infoBd outBd outCap rawLen d rb
      (pngInfoBlock h) ob spans ro hv hinter (pngInfoAgrees_pngInfoBlock h)
      (by simp) hd64 hpal32 htrns32 hpalBound htrnsBound hcap hro
      hmemD1 hmemRaw1 hmemOut1 hmemInfo1 hrbLen hobLen hobZero
      hneOR hneOB hneBR hspec hposw hposh hInf px hdec
  obtain ⟨px', hpx', s', hbody, hmem'⟩ :=
    ni_png_load_exs m h bytesBd infoBd rawBd outBd d (pngInfoBlock h) rb ob
      spans size rawLen outCap ro hro hHeader hDecode
  rw [hdec] at hpx'
  injection hpx' with hpxEq
  subst px'
  exact ⟨s', hbody, hmem'⟩

end NANO.C.Proofs
