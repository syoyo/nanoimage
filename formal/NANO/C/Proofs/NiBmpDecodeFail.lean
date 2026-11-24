/-
  Phase 2.5 (BMP gap closure): failure-path refinements for
  `ni_bmp_decode_into`.

  `ni_bmp_decode_into_ok_exs` proves the all-pixels-OK case. This file starts
  the failure-path coverage: the up-front rejections that occur before any
  pixel is written. The first is the output-capacity check, which is the very
  first statement of the generated body:

    if (out_cap < info->output_size) return NI_BMP_ERR_OUT_CAPACITY;   // 12

  Because it is a straight-line early return, the result is simply `.ret 12`
  with memory untouched.
-/
import NANO.C.Proofs.NiBmpDecodeInto

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NANO.C.Proofs
open NANO NANO.C

theorem ni_bmp_decode_into_out_cap_exs (m : Mem) (d obl info : List UInt8)
    (bd ob : Nat) (hm : m bd = some d) (hob : m ob = some obl)
    (hinfo : m 3 = some info) (h48 : info.length = 48)
    (h : BmpInfo)
    (howsz : (info.drop 8).take 8 = encodeLE 8 h.outSize) (houtsz64 : h.outSize < 2 ^ 64)
    (hcap : obl.length < h.outSize)
    (ro : Bool) (hro : ro = false) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3, 4]
        ([.ptr bd 0, .int ⟨64, false⟩ d.length, .ptr 3 0, .ptr ob 0,
          .int ⟨64, false⟩ obl.length] : List Val), m, ro⟩
      Gen.ni_bmp_decode_into.body
      (.ret (some (.int ⟨32, true⟩ 12))) s' := by
  let s : State :=
    ⟨frameLocals [0, 1, 2, 3, 4]
      ([.ptr bd 0, .int ⟨64, false⟩ d.length, .ptr 3 0, .ptr ob 0,
        .int ⟨64, false⟩ obl.length] : List Val), m, ro⟩
  have hl2 : s.locals 2 = some (.ptr 3 0) := rfl
  have hl4 : s.locals 4 = some (.int ⟨64, false⟩ obl.length) := rfl
  have hField8 : EvE Gen.prog s (.field (.var 2) 8) (.ptr 3 8) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hLoad8 : EvE Gen.prog s
      (.load (.int ⟨64, false⟩) (.field (.var 2) 8)) (.int ⟨64, false⟩ h.outSize) :=
    EvE.load hField8 (load_u64_field s.mem 3 info hinfo h48 8 (by omega) h.outSize howsz houtsz64)
  have hCmp : EvE Gen.prog s
      (.bin .lt (some ⟨64, false⟩) (.var 4) (.load (.int ⟨64, false⟩) (.field (.var 2) 8)))
      (boolVal true) := by
    have hdec : decide (obl.length < h.outSize) = true := decide_eq_true hcap
    exact EvE.bin (EvE.var hl4) hLoad8 (by rw [bin_u64_lt, hdec])
  have hIte : ExS Gen.prog s
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 4)
                (.load (.int ⟨64, false⟩) (.field (.var 2) 8)))
        (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 12))) s :=
    ExS.ite hCmp (truthy_boolVal true) (ExS.ret (EvE.const _))
  exact ⟨s, ExS.seq_ret hIte⟩

/--
When the early fits check `ni_bmp_mul_fits(row_stride, height)` fails (row_stride
non-zero and `height > SIZE_MAX / row_stride`), `ni_bmp_decode_into` returns
`NI_BMP_ERR_TRUNCATED` (9) after the straight-line field loads, before any pixel
is written. `out_cap` must already be big enough so the earlier capacity gate is
skipped.
-/
theorem ni_bmp_decode_into_trunc_mulfits_exs (m : Mem) (d obl info : List UInt8)
    (bd ob : Nat) (hm : m bd = some d) (hob : m ob = some obl)
    (hinfo : m 3 = some info) (h48 : info.length = 48)
    (h : BmpInfo)
    (hrows : (info.drop 0).take 8 = encodeLE 8 h.rowStride) (hrow64 : h.rowStride < 2 ^ 64)
    (howsz : (info.drop 8).take 8 = encodeLE 8 h.outSize) (houtsz64 : h.outSize < 2 ^ 64)
    (hw : (info.drop 24).take 4 = encodeLE 4 h.width) (hwv : h.width < 4294967296)
    (hht : (info.drop 28).take 4 = encodeLE 4 h.height) (hhtwv : h.height < 4294967296)
    (hch : (info.drop 42).take 1 = encodeLE 1 h.channels)
    (hchc : h.channels = 3 ∨ h.channels = 4)
    (hpIc : (info.drop 32).take 4 = encodeLE 4 h.pixelOffset) (hpicv : h.pixelOffset < 4294967296)
    (hpo : (info.drop 16).take 8 = encodeLE 8 h.paletteOffset) (hpal64 : h.paletteOffset < 2 ^ 64)
    (hpentr : (info.drop 36).take 4 = encodeLE 4 h.paletteEntries) (hpentrv : h.paletteEntries < 4294967296)
    (hcapok : h.outSize ≤ obl.length)
    (hnfits : ¬ (h.rowStride = 0 ∨ h.height ≤ 18446744073709551615 / h.rowStride))
    (ro : Bool) (hro : ro = false) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3, 4]
        ([.ptr bd 0, .int ⟨64, false⟩ d.length, .ptr 3 0, .ptr ob 0,
          .int ⟨64, false⟩ obl.length] : List Val), m, ro⟩
      Gen.ni_bmp_decode_into.body
      (.ret (some (.int ⟨32, true⟩ 9))) s' := by
  let s : State :=
    ⟨frameLocals [0, 1, 2, 3, 4]
      ([.ptr bd 0, .int ⟨64, false⟩ d.length, .ptr 3 0, .ptr ob 0,
        .int ⟨64, false⟩ obl.length] : List Val), m, ro⟩
  have hl2 : s.locals 2 = some (.ptr 3 0) := rfl
  have hl4 : s.locals 4 = some (.int ⟨64, false⟩ obl.length) := rfl
  -- out-capacity gate is skipped (outSize <= out_cap)
  have hField8 : EvE Gen.prog s (.field (.var 2) 8) (.ptr 3 8) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hLoad8 : EvE Gen.prog s
      (.load (.int ⟨64, false⟩) (.field (.var 2) 8)) (.int ⟨64, false⟩ h.outSize) :=
    EvE.load hField8 (load_u64_field s.mem 3 info hinfo h48 8 (by omega) h.outSize howsz houtsz64)
  have hCmp8 : EvE Gen.prog s
      (.bin .lt (some ⟨64, false⟩) (.var 4) (.load (.int ⟨64, false⟩) (.field (.var 2) 8)))
      (boolVal false) := by
    have hdec : decide (obl.length < h.outSize) = false := decide_eq_false (by omega)
    exact EvE.bin (EvE.var hl4) hLoad8 (by rw [bin_u64_lt, hdec])
  have hSkipCap : ExS Gen.prog s
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 4)
                (.load (.int ⟨64, false⟩) (.field (.var 2) 8)))
        (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip) .normal s :=
    ExS.ite hCmp8 (truthy_boolVal false) ExS.skip
  -- set 7: width
  have hField24 : EvE Gen.prog s (.field (.var 2) 24) (.ptr 3 24) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hLoad24 : EvE Gen.prog s
      (.load (.int ⟨32, false⟩) (.field (.var 2) 24)) (.int ⟨32, false⟩ h.width) :=
    EvE.load hField24 (load_u32_field s.mem 3 info hinfo h48 24 (by omega) h.width hw hwv)
  have hCast7 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ h.width) = .ok (.int ⟨64, false⟩ h.width) :=
    u32_u64_cast h.width hwv
  have hSet7 : ExS Gen.prog s
      (.set 7 (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 2) 24))))
      .normal { s with locals := s.locals.upd 7 (.int ⟨64, false⟩ h.width) } :=
    ExS.set (EvE.cast hLoad24 hCast7)
  let s1 : State := { s with locals := s.locals.upd 7 (.int ⟨64, false⟩ h.width) }
  have hl2_1 : s1.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 7 (.int ⟨64, false⟩ h.width) 2 (by decide : ¬ (2 : Nat) = 7) hl2
  -- set 8: height
  have hField28 : EvE Gen.prog s1 (.field (.var 2) 28) (.ptr 3 28) :=
    EvE.field (EvE.var hl2_1) (ptrAddN_ok hinfo (by omega))
  have hLoad28 : EvE Gen.prog s1
      (.load (.int ⟨32, false⟩) (.field (.var 2) 28)) (.int ⟨32, false⟩ h.height) :=
    EvE.load hField28 (load_u32_field s1.mem 3 info (by rw [show s1.mem = m from rfl]; exact hinfo) h48 28 (by omega) h.height hht hhtwv)
  have hCast8 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ h.height) = .ok (.int ⟨64, false⟩ h.height) :=
    u32_u64_cast h.height hhtwv
  have hSet8 : ExS Gen.prog s1
      (.set 8 (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 2) 28))))
      .normal { s1 with locals := s1.locals.upd 8 (.int ⟨64, false⟩ h.height) } :=
    ExS.set (EvE.cast hLoad28 hCast8)
  let s2 : State := { s1 with locals := s1.locals.upd 8 (.int ⟨64, false⟩ h.height) }
  have hl2_2 : s2.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 8 (.int ⟨64, false⟩ h.height) 2 (by decide : ¬ (2 : Nat) = 8) hl2_1
  -- set 9: channels
  have hField42 : EvE Gen.prog s2 (.field (.var 2) 42) (.ptr 3 42) :=
    EvE.field (EvE.var hl2_2)
      (ptrAddN_ok (show s2.mem 3 = some info from by rw [show s2.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad42 : EvE Gen.prog s2
      (.load (.int ⟨8, false⟩) (.field (.var 2) 42)) (.int ⟨8, false⟩ h.channels) :=
    EvE.load hField42 (load_u8_field s2.mem 3 info (by rw [show s2.mem = m from rfl]; exact hinfo) h48 42 (by omega) h.channels hch (by
      cases hchc with
      | inl h3 => rw [h3]; omega
      | inr h4 => rw [h4]; omega))
  have hCast9 : evalCast ⟨64, false⟩ (.int ⟨8, false⟩ h.channels) = .ok (.int ⟨64, false⟩ h.channels) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, Int.ofNat_lt, show h.channels < 18446744073709551616 from by
      cases hchc with
      | inl h3 => rw [h3]; omega
      | inr h4 => rw [h4]; omega]
  have hSet9 : ExS Gen.prog s2
      (.set 9 (.cast ⟨64, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 42))))
      .normal { s2 with locals := s2.locals.upd 9 (.int ⟨64, false⟩ h.channels) } :=
    ExS.set (EvE.cast hLoad42 hCast9)
  let s3 : State := { s2 with locals := s2.locals.upd 9 (.int ⟨64, false⟩ h.channels) }
  have hl2_3 : s3.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 9 (.int ⟨64, false⟩ h.channels) 2 (by decide : ¬ (2 : Nat) = 9) hl2_2
  -- set 10: row_stride
  have hField0 : EvE Gen.prog s3 (.field (.var 2) 0) (.ptr 3 0) :=
    EvE.field (EvE.var hl2_3)
      (ptrAddN_ok (show s3.mem 3 = some info from by rw [show s3.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad0 : EvE Gen.prog s3
      (.load (.int ⟨64, false⟩) (.field (.var 2) 0)) (.int ⟨64, false⟩ h.rowStride) :=
    EvE.load hField0 (load_u64_field s3.mem 3 info (by rw [show s3.mem = m from rfl]; exact hinfo) h48 0 (by omega) h.rowStride hrows hrow64)
  have hSet10 : ExS Gen.prog s3
      (.set 10 (.load (.int ⟨64, false⟩) (.field (.var 2) 0)))
      .normal { s3 with locals := s3.locals.upd 10 (.int ⟨64, false⟩ h.rowStride) } :=
    ExS.set hLoad0
  let s4 : State := { s3 with locals := s3.locals.upd 10 (.int ⟨64, false⟩ h.rowStride) }
  have hl2_4 : s4.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 10 (.int ⟨64, false⟩ h.rowStride) 2 (by decide : ¬ (2 : Nat) = 10) hl2_3
  -- set 11: pixel_offset
  have hField32 : EvE Gen.prog s4 (.field (.var 2) 32) (.ptr 3 32) :=
    EvE.field (EvE.var hl2_4)
      (ptrAddN_ok (show s4.mem 3 = some info from by rw [show s4.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad32 : EvE Gen.prog s4
      (.load (.int ⟨32, false⟩) (.field (.var 2) 32)) (.int ⟨32, false⟩ h.pixelOffset) :=
    EvE.load hField32 (load_u32_field s4.mem 3 info (by rw [show s4.mem = m from rfl]; exact hinfo) h48 32 (by omega) h.pixelOffset hpIc hpicv)
  have hCast11 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ h.pixelOffset) = .ok (.int ⟨64, false⟩ h.pixelOffset) :=
    u32_u64_cast h.pixelOffset hpicv
  have hSet11 : ExS Gen.prog s4
      (.set 11 (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 2) 32))))
      .normal { s4 with locals := s4.locals.upd 11 (.int ⟨64, false⟩ h.pixelOffset) } :=
    ExS.set (EvE.cast hLoad32 hCast11)
  let s5 : State := { s4 with locals := s4.locals.upd 11 (.int ⟨64, false⟩ h.pixelOffset) }
  have hl2_5 : s5.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 11 (.int ⟨64, false⟩ h.pixelOffset) 2 (by decide : ¬ (2 : Nat) = 11) hl2_4
  -- set 12: palette_offset
  have hField16 : EvE Gen.prog s5 (.field (.var 2) 16) (.ptr 3 16) :=
    EvE.field (EvE.var hl2_5)
      (ptrAddN_ok (show s5.mem 3 = some info from by rw [show s5.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad16 : EvE Gen.prog s5
      (.load (.int ⟨64, false⟩) (.field (.var 2) 16)) (.int ⟨64, false⟩ h.paletteOffset) :=
    EvE.load hField16 (load_u64_field s5.mem 3 info (by rw [show s5.mem = m from rfl]; exact hinfo) h48 16 (by omega) h.paletteOffset hpo hpal64)
  have hSet12 : ExS Gen.prog s5
      (.set 12 (.load (.int ⟨64, false⟩) (.field (.var 2) 16)))
      .normal { s5 with locals := s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) } :=
    ExS.set hLoad16
  let s6 : State := { s5 with locals := s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) }
  have hl2_6 : s6.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 12 (.int ⟨64, false⟩ h.paletteOffset) 2 (by decide : ¬ (2 : Nat) = 12) hl2_5
  -- set 13: palette_entries
  have hField36 : EvE Gen.prog s6 (.field (.var 2) 36) (.ptr 3 36) :=
    EvE.field (EvE.var hl2_6)
      (ptrAddN_ok (show s6.mem 3 = some info from by rw [show s6.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad36 : EvE Gen.prog s6
      (.load (.int ⟨32, false⟩) (.field (.var 2) 36)) (.int ⟨32, false⟩ h.paletteEntries) :=
    EvE.load hField36 (load_u32_field s6.mem 3 info (by rw [show s6.mem = m from rfl]; exact hinfo) h48 36 (by omega) h.paletteEntries hpentr hpentrv)
  have hCast13 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ h.paletteEntries) = .ok (.int ⟨64, false⟩ h.paletteEntries) :=
    u32_u64_cast h.paletteEntries hpentrv
  have hSet13 : ExS Gen.prog s6
      (.set 13 (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 2) 36))))
      .normal { s6 with locals := s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) } :=
    ExS.set (EvE.cast hLoad36 hCast13)
  let s7 : State := { s6 with locals := s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) }
  have hl2_7 : s7.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 13 (.int ⟨64, false⟩ h.paletteEntries) 2 (by decide : ¬ (2 : Nat) = 13) hl2_6
  -- recover row_stride (10) and height (8) at s7
  have h8_7 : s7.locals 8 = some (.int ⟨64, false⟩ h.height) := by
    rw [show s7.locals = s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) from rfl,
        show s6.locals = s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) from rfl,
        show s5.locals = s4.locals.upd 11 (.int ⟨64, false⟩ h.pixelOffset) from rfl,
        show s4.locals = s3.locals.upd 10 (.int ⟨64, false⟩ h.rowStride) from rfl,
        show s3.locals = s2.locals.upd 9 (.int ⟨64, false⟩ h.channels) from rfl,
        show s2.locals = s1.locals.upd 8 (.int ⟨64, false⟩ h.height) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 13), Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 12), Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 11), Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 10), Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 9), Locals.upd_same]
  have h10_7 : s7.locals 10 = some (.int ⟨64, false⟩ h.rowStride) := by
    rw [show s7.locals = s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) from rfl,
        show s6.locals = s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) from rfl,
        show s5.locals = s4.locals.upd 11 (.int ⟨64, false⟩ h.pixelOffset) from rfl,
        show s4.locals = s3.locals.upd 10 (.int ⟨64, false⟩ h.rowStride) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (10 : Nat) = 13), Locals.upd_ne _ _ (by decide : ¬ (10 : Nat) = 12), Locals.upd_ne _ _ (by decide : ¬ (10 : Nat) = 11), Locals.upd_same]
  -- fits fails => gate takes the truncation return
  obtain ⟨sMF, exMF⟩ := ni_bmp_mul_fits_exs s7.mem h.rowStride h.height hrow64 (by omega) true
  have exCall : EvE Gen.prog s7
      (.call 11 [(.var 10), (.var 8)])
      (.int ⟨32, true⟩ (if h.rowStride = 0 ∨ h.height ≤ 18446744073709551615 / h.rowStride then 1 else 0)) :=
    EvE.call (EvArgs.cons (EvE.var h10_7) (EvArgs.cons (EvE.var h8_7) EvArgs.nil))
      (show Gen.prog 11 = some Gen.ni_bmp_mul_fits from rfl)
      (show Gen.ni_bmp_mul_fits.params.length = 2 from rfl)
      exMF
  rw [if_neg hnfits] at exCall
  have he : evalUn .lnot ⟨32, true⟩ (.int ⟨32, true⟩ 0) = .ok (boolVal true) := by
    simp [evalUn, truthy]
  have hcond : EvE Gen.prog s7
      (.un .lnot ⟨32, true⟩ (.call 11 [(.var 10), (.var 8)]))
      (boolVal true) :=
    EvE.un exCall he
  have hTrunc9 : ExS Gen.prog s7
      (.ite (.un .lnot ⟨32, true⟩ (.call 11 [(.var 10), (.var 8)]))
        (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 9))) s7 :=
    ExS.ite hcond (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine ⟨s7, ?_⟩
  exact ExS.seq hSkipCap
    (ExS.seq hSet7
      (ExS.seq hSet8
        (ExS.seq hSet9
          (ExS.seq hSet10
            (ExS.seq hSet11
              (ExS.seq hSet12
                (ExS.seq hSet13 (ExS.seq_ret hTrunc9))))))))

/--
When the fits check passes but `pixel_offset > size`, `ni_bmp_decode_into`
returns `NI_BMP_ERR_TRUNCATED` (9) at the pixel-offset gate, before any loop.
-/
theorem ni_bmp_decode_into_trunc_pixels_exs (m : Mem) (d obl info : List UInt8)
    (bd ob : Nat) (hm : m bd = some d) (hob : m ob = some obl)
    (hinfo : m 3 = some info) (h48 : info.length = 48)
    (h : BmpInfo)
    (hrows : (info.drop 0).take 8 = encodeLE 8 h.rowStride) (hrow64 : h.rowStride < 2 ^ 64)
    (howsz : (info.drop 8).take 8 = encodeLE 8 h.outSize) (houtsz64 : h.outSize < 2 ^ 64)
    (hw : (info.drop 24).take 4 = encodeLE 4 h.width) (hwv : h.width < 4294967296)
    (hht : (info.drop 28).take 4 = encodeLE 4 h.height) (hhtwv : h.height < 4294967296)
    (hch : (info.drop 42).take 1 = encodeLE 1 h.channels)
    (hchc : h.channels = 3 ∨ h.channels = 4)
    (hpIc : (info.drop 32).take 4 = encodeLE 4 h.pixelOffset) (hpicv : h.pixelOffset < 4294967296)
    (hpo : (info.drop 16).take 8 = encodeLE 8 h.paletteOffset) (hpal64 : h.paletteOffset < 2 ^ 64)
    (hpentr : (info.drop 36).take 4 = encodeLE 4 h.paletteEntries) (hpentrv : h.paletteEntries < 4294967296)
    (hcapok : h.outSize ≤ obl.length)
    (hfits : h.rowStride = 0 ∨ h.height ≤ 18446744073709551615 / h.rowStride)
    (hpxfail : h.pixelOffset > d.length)
    (ro : Bool) (hro : ro = false) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3, 4]
        ([.ptr bd 0, .int ⟨64, false⟩ d.length, .ptr 3 0, .ptr ob 0,
          .int ⟨64, false⟩ obl.length] : List Val), m, ro⟩
      Gen.ni_bmp_decode_into.body
      (.ret (some (.int ⟨32, true⟩ 9))) s' := by
  let s : State :=
    ⟨frameLocals [0, 1, 2, 3, 4]
      ([.ptr bd 0, .int ⟨64, false⟩ d.length, .ptr 3 0, .ptr ob 0,
        .int ⟨64, false⟩ obl.length] : List Val), m, ro⟩
  have hl2 : s.locals 2 = some (.ptr 3 0) := rfl
  have hl4 : s.locals 4 = some (.int ⟨64, false⟩ obl.length) := rfl
  have hField8 : EvE Gen.prog s (.field (.var 2) 8) (.ptr 3 8) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hLoad8 : EvE Gen.prog s
      (.load (.int ⟨64, false⟩) (.field (.var 2) 8)) (.int ⟨64, false⟩ h.outSize) :=
    EvE.load hField8 (load_u64_field s.mem 3 info hinfo h48 8 (by omega) h.outSize howsz houtsz64)
  have hCmp8 : EvE Gen.prog s
      (.bin .lt (some ⟨64, false⟩) (.var 4) (.load (.int ⟨64, false⟩) (.field (.var 2) 8)))
      (boolVal false) := by
    have hdec : decide (obl.length < h.outSize) = false := decide_eq_false (by omega)
    exact EvE.bin (EvE.var hl4) hLoad8 (by rw [bin_u64_lt, hdec])
  have hSkipCap : ExS Gen.prog s
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 4)
                (.load (.int ⟨64, false⟩) (.field (.var 2) 8)))
        (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip) .normal s :=
    ExS.ite hCmp8 (truthy_boolVal false) ExS.skip
  have hField24 : EvE Gen.prog s (.field (.var 2) 24) (.ptr 3 24) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hLoad24 : EvE Gen.prog s
      (.load (.int ⟨32, false⟩) (.field (.var 2) 24)) (.int ⟨32, false⟩ h.width) :=
    EvE.load hField24 (load_u32_field s.mem 3 info hinfo h48 24 (by omega) h.width hw hwv)
  have hCast7 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ h.width) = .ok (.int ⟨64, false⟩ h.width) :=
    u32_u64_cast h.width hwv
  have hSet7 : ExS Gen.prog s
      (.set 7 (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 2) 24))))
      .normal { s with locals := s.locals.upd 7 (.int ⟨64, false⟩ h.width) } :=
    ExS.set (EvE.cast hLoad24 hCast7)
  let s1 : State := { s with locals := s.locals.upd 7 (.int ⟨64, false⟩ h.width) }
  have hl2_1 : s1.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 7 (.int ⟨64, false⟩ h.width) 2 (by decide : ¬ (2 : Nat) = 7) hl2
  have hField28 : EvE Gen.prog s1 (.field (.var 2) 28) (.ptr 3 28) :=
    EvE.field (EvE.var hl2_1) (ptrAddN_ok hinfo (by omega))
  have hLoad28 : EvE Gen.prog s1
      (.load (.int ⟨32, false⟩) (.field (.var 2) 28)) (.int ⟨32, false⟩ h.height) :=
    EvE.load hField28 (load_u32_field s1.mem 3 info (by rw [show s1.mem = m from rfl]; exact hinfo) h48 28 (by omega) h.height hht hhtwv)
  have hCast8 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ h.height) = .ok (.int ⟨64, false⟩ h.height) :=
    u32_u64_cast h.height hhtwv
  have hSet8 : ExS Gen.prog s1
      (.set 8 (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 2) 28))))
      .normal { s1 with locals := s1.locals.upd 8 (.int ⟨64, false⟩ h.height) } :=
    ExS.set (EvE.cast hLoad28 hCast8)
  let s2 : State := { s1 with locals := s1.locals.upd 8 (.int ⟨64, false⟩ h.height) }
  have hl2_2 : s2.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 8 (.int ⟨64, false⟩ h.height) 2 (by decide : ¬ (2 : Nat) = 8) hl2_1
  have hField42 : EvE Gen.prog s2 (.field (.var 2) 42) (.ptr 3 42) :=
    EvE.field (EvE.var hl2_2)
      (ptrAddN_ok (show s2.mem 3 = some info from by rw [show s2.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad42 : EvE Gen.prog s2
      (.load (.int ⟨8, false⟩) (.field (.var 2) 42)) (.int ⟨8, false⟩ h.channels) :=
    EvE.load hField42 (load_u8_field s2.mem 3 info (by rw [show s2.mem = m from rfl]; exact hinfo) h48 42 (by omega) h.channels hch (by
      cases hchc with
      | inl h3 => rw [h3]; omega
      | inr h4 => rw [h4]; omega))
  have hCast9 : evalCast ⟨64, false⟩ (.int ⟨8, false⟩ h.channels) = .ok (.int ⟨64, false⟩ h.channels) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, Int.ofNat_lt, show h.channels < 18446744073709551616 from by
      cases hchc with
      | inl h3 => rw [h3]; omega
      | inr h4 => rw [h4]; omega]
  have hSet9 : ExS Gen.prog s2
      (.set 9 (.cast ⟨64, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 42))))
      .normal { s2 with locals := s2.locals.upd 9 (.int ⟨64, false⟩ h.channels) } :=
    ExS.set (EvE.cast hLoad42 hCast9)
  let s3 : State := { s2 with locals := s2.locals.upd 9 (.int ⟨64, false⟩ h.channels) }
  have hl2_3 : s3.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 9 (.int ⟨64, false⟩ h.channels) 2 (by decide : ¬ (2 : Nat) = 9) hl2_2
  have hField0 : EvE Gen.prog s3 (.field (.var 2) 0) (.ptr 3 0) :=
    EvE.field (EvE.var hl2_3)
      (ptrAddN_ok (show s3.mem 3 = some info from by rw [show s3.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad0 : EvE Gen.prog s3
      (.load (.int ⟨64, false⟩) (.field (.var 2) 0)) (.int ⟨64, false⟩ h.rowStride) :=
    EvE.load hField0 (load_u64_field s3.mem 3 info (by rw [show s3.mem = m from rfl]; exact hinfo) h48 0 (by omega) h.rowStride hrows hrow64)
  have hSet10 : ExS Gen.prog s3
      (.set 10 (.load (.int ⟨64, false⟩) (.field (.var 2) 0)))
      .normal { s3 with locals := s3.locals.upd 10 (.int ⟨64, false⟩ h.rowStride) } :=
    ExS.set hLoad0
  let s4 : State := { s3 with locals := s3.locals.upd 10 (.int ⟨64, false⟩ h.rowStride) }
  have hl2_4 : s4.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 10 (.int ⟨64, false⟩ h.rowStride) 2 (by decide : ¬ (2 : Nat) = 10) hl2_3
  have hField32 : EvE Gen.prog s4 (.field (.var 2) 32) (.ptr 3 32) :=
    EvE.field (EvE.var hl2_4)
      (ptrAddN_ok (show s4.mem 3 = some info from by rw [show s4.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad32 : EvE Gen.prog s4
      (.load (.int ⟨32, false⟩) (.field (.var 2) 32)) (.int ⟨32, false⟩ h.pixelOffset) :=
    EvE.load hField32 (load_u32_field s4.mem 3 info (by rw [show s4.mem = m from rfl]; exact hinfo) h48 32 (by omega) h.pixelOffset hpIc hpicv)
  have hCast11 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ h.pixelOffset) = .ok (.int ⟨64, false⟩ h.pixelOffset) :=
    u32_u64_cast h.pixelOffset hpicv
  have hSet11 : ExS Gen.prog s4
      (.set 11 (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 2) 32))))
      .normal { s4 with locals := s4.locals.upd 11 (.int ⟨64, false⟩ h.pixelOffset) } :=
    ExS.set (EvE.cast hLoad32 hCast11)
  let s5 : State := { s4 with locals := s4.locals.upd 11 (.int ⟨64, false⟩ h.pixelOffset) }
  have hl2_5 : s5.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 11 (.int ⟨64, false⟩ h.pixelOffset) 2 (by decide : ¬ (2 : Nat) = 11) hl2_4
  have hField16 : EvE Gen.prog s5 (.field (.var 2) 16) (.ptr 3 16) :=
    EvE.field (EvE.var hl2_5)
      (ptrAddN_ok (show s5.mem 3 = some info from by rw [show s5.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad16 : EvE Gen.prog s5
      (.load (.int ⟨64, false⟩) (.field (.var 2) 16)) (.int ⟨64, false⟩ h.paletteOffset) :=
    EvE.load hField16 (load_u64_field s5.mem 3 info (by rw [show s5.mem = m from rfl]; exact hinfo) h48 16 (by omega) h.paletteOffset hpo hpal64)
  have hSet12 : ExS Gen.prog s5
      (.set 12 (.load (.int ⟨64, false⟩) (.field (.var 2) 16)))
      .normal { s5 with locals := s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) } :=
    ExS.set hLoad16
  let s6 : State := { s5 with locals := s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) }
  have hl2_6 : s6.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 12 (.int ⟨64, false⟩ h.paletteOffset) 2 (by decide : ¬ (2 : Nat) = 12) hl2_5
  have hField36 : EvE Gen.prog s6 (.field (.var 2) 36) (.ptr 3 36) :=
    EvE.field (EvE.var hl2_6)
      (ptrAddN_ok (show s6.mem 3 = some info from by rw [show s6.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad36 : EvE Gen.prog s6
      (.load (.int ⟨32, false⟩) (.field (.var 2) 36)) (.int ⟨32, false⟩ h.paletteEntries) :=
    EvE.load hField36 (load_u32_field s6.mem 3 info (by rw [show s6.mem = m from rfl]; exact hinfo) h48 36 (by omega) h.paletteEntries hpentr hpentrv)
  have hCast13 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ h.paletteEntries) = .ok (.int ⟨64, false⟩ h.paletteEntries) :=
    u32_u64_cast h.paletteEntries hpentrv
  have hSet13 : ExS Gen.prog s6
      (.set 13 (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 2) 36))))
      .normal { s6 with locals := s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) } :=
    ExS.set (EvE.cast hLoad36 hCast13)
  let s7 : State := { s6 with locals := s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) }
  have hl2_7 : s7.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 13 (.int ⟨64, false⟩ h.paletteEntries) 2 (by decide : ¬ (2 : Nat) = 13) hl2_6
  -- skip the mul-fits gate (fits holds)
  have h8_7 : s7.locals 8 = some (.int ⟨64, false⟩ h.height) := by
    rw [show s7.locals = s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) from rfl,
        show s6.locals = s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) from rfl,
        show s5.locals = s4.locals.upd 11 (.int ⟨64, false⟩ h.pixelOffset) from rfl,
        show s4.locals = s3.locals.upd 10 (.int ⟨64, false⟩ h.rowStride) from rfl,
        show s3.locals = s2.locals.upd 9 (.int ⟨64, false⟩ h.channels) from rfl,
        show s2.locals = s1.locals.upd 8 (.int ⟨64, false⟩ h.height) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 13), Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 12), Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 11), Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 10), Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 9), Locals.upd_same]
  have h10_7 : s7.locals 10 = some (.int ⟨64, false⟩ h.rowStride) := by
    rw [show s7.locals = s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) from rfl,
        show s6.locals = s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) from rfl,
        show s5.locals = s4.locals.upd 11 (.int ⟨64, false⟩ h.pixelOffset) from rfl,
        show s4.locals = s3.locals.upd 10 (.int ⟨64, false⟩ h.rowStride) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (10 : Nat) = 13), Locals.upd_ne _ _ (by decide : ¬ (10 : Nat) = 12), Locals.upd_ne _ _ (by decide : ¬ (10 : Nat) = 11), Locals.upd_same]
  obtain ⟨sMF, exMF⟩ := ni_bmp_mul_fits_exs s7.mem h.rowStride h.height hrow64 (by omega) true
  have exCall : EvE Gen.prog s7
      (.call 11 [(.var 10), (.var 8)])
      (.int ⟨32, true⟩ (if h.rowStride = 0 ∨ h.height ≤ 18446744073709551615 / h.rowStride then 1 else 0)) :=
    EvE.call (EvArgs.cons (EvE.var h10_7) (EvArgs.cons (EvE.var h8_7) EvArgs.nil))
      (show Gen.prog 11 = some Gen.ni_bmp_mul_fits from rfl)
      (show Gen.ni_bmp_mul_fits.params.length = 2 from rfl)
      exMF
  rw [if_pos hfits] at exCall
  have he1 : evalUn .lnot ⟨32, true⟩ (.int ⟨32, true⟩ 1) = .ok (boolVal false) := by
    simp [evalUn, truthy]
  have hfalse : EvE Gen.prog s7
      (.un .lnot ⟨32, true⟩ (.call 11 [(.var 10), (.var 8)])) (boolVal false) :=
    EvE.un exCall he1
  have hTruncSkip : ExS Gen.prog s7
      (.ite (.un .lnot ⟨32, true⟩ (.call 11 [(.var 10), (.var 8)]))
        (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip) .normal s7 :=
    ExS.ite hfalse (truthy_boolVal false) ExS.skip
  -- the pixel-offset gate: pixel_offset > size is true, so the `||` is true
  have h1_7 : s7.locals 1 = some (.int ⟨64, false⟩ d.length) := locals_upd_extract 13 (.int ⟨64, false⟩ h.paletteEntries) 1 (by decide : ¬ (1 : Nat) = 13)
    (locals_upd_extract 12 (.int ⟨64, false⟩ h.paletteOffset) 1 (by decide : ¬ (1 : Nat) = 12)
      (locals_upd_extract 11 (.int ⟨64, false⟩ h.pixelOffset) 1 (by decide : ¬ (1 : Nat) = 11)
        (locals_upd_extract 10 (.int ⟨64, false⟩ h.rowStride) 1 (by decide : ¬ (1 : Nat) = 10)
          (locals_upd_extract 9 (.int ⟨64, false⟩ h.channels) 1 (by decide : ¬ (1 : Nat) = 9)
            (locals_upd_extract 8 (.int ⟨64, false⟩ h.height) 1 (by decide : ¬ (1 : Nat) = 8)
              (locals_upd_extract 7 (.int ⟨64, false⟩ h.width) 1 (by decide : ¬ (1 : Nat) = 7) rfl))))))
  have h11_7 : s7.locals 11 = some (.int ⟨64, false⟩ h.pixelOffset) := by
    rw [show s7.locals = s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) from rfl,
        show s6.locals = s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) from rfl,
        show s5.locals = s4.locals.upd 11 (.int ⟨64, false⟩ h.pixelOffset) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (11 : Nat) = 13), Locals.upd_ne _ _ (by decide : ¬ (11 : Nat) = 12), Locals.upd_same]
  have hGt1 : EvE Gen.prog s7 (.bin .gt (some ⟨64, false⟩) (.var 11) (.var 1)) (boolVal true) := by
    have hdec : decide (h.pixelOffset > d.length) = true := decide_eq_true hpxfail
    exact EvE.bin (EvE.var h11_7) (EvE.var h1_7) (by rw [bin_u64_gt, hdec])
  have hlor : EvE Gen.prog s7
      (.lor (.bin .gt (some ⟨64, false⟩) (.var 11) (.var 1))
        (.bin .gt (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 10) (.var 8))
          (.bin .sub (some ⟨64, false⟩) (.var 1) (.var 11)))) (boolVal true) :=
    EvE.lor_true hGt1 (truthy_boolVal true)
  have hTrunc9 : ExS Gen.prog s7
      (.ite (.lor (.bin .gt (some ⟨64, false⟩) (.var 11) (.var 1))
          (.bin .gt (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 10) (.var 8))
            (.bin .sub (some ⟨64, false⟩) (.var 1) (.var 11))))
        (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 9))) s7 :=
    ExS.ite hlor (truthy_boolVal true) (ExS.ret (EvE.const _))
  refine ⟨s7, ?_⟩
  exact ExS.seq hSkipCap
    (ExS.seq hSet7
      (ExS.seq hSet8
        (ExS.seq hSet9
          (ExS.seq hSet10
            (ExS.seq hSet11
              (ExS.seq hSet12
                (ExS.seq hSet13 (ExS.seq hTruncSkip (ExS.seq_ret hTrunc9)))))))))

/--
8-bit BMP path: with the fits and pixel-offset gates passing and `bitCount = 8`
true, a palette table that runs past `size` (`palette_offset > size`) makes the
palette gate return `NI_BMP_ERR_TRUNCATED` (9) before the decode loop.
-/
theorem ni_bmp_decode_into_trunc_palette_exs (m : Mem) (d obl info : List UInt8)
    (bd ob : Nat) (hm : m bd = some d) (hob : m ob = some obl)
    (hinfo : m 3 = some info) (h48 : info.length = 48)
    (h : BmpInfo)
    (hrows : (info.drop 0).take 8 = encodeLE 8 h.rowStride) (hrow64 : h.rowStride < 2 ^ 64)
    (howsz : (info.drop 8).take 8 = encodeLE 8 h.outSize) (houtsz64 : h.outSize < 2 ^ 64)
    (hw : (info.drop 24).take 4 = encodeLE 4 h.width) (hwv : h.width < 4294967296)
    (hht : (info.drop 28).take 4 = encodeLE 4 h.height) (hhtwv : h.height < 4294967296)
    (hch : (info.drop 42).take 1 = encodeLE 1 h.channels)
    (hchc : h.channels = 3 ∨ h.channels = 4)
    (hpIc : (info.drop 32).take 4 = encodeLE 4 h.pixelOffset) (hpicv : h.pixelOffset < 4294967296)
    (hpo : (info.drop 16).take 8 = encodeLE 8 h.paletteOffset) (hpal64 : h.paletteOffset < 2 ^ 64)
    (hpentr : (info.drop 36).take 4 = encodeLE 4 h.paletteEntries) (hpentrv : h.paletteEntries < 4294967296)
    (hbc8 : (info.drop 40).take 2 = encodeLE 2 h.bitCount) (hbcv : h.bitCount < 65536)
    (hbc8eq : h.bitCount = 8)
    (hcapok : h.outSize ≤ obl.length)
    (hfits : h.rowStride = 0 ∨ h.height ≤ 18446744073709551615 / h.rowStride)
    (hpx1 : ¬ h.pixelOffset > d.length)
    (hpx2 : ¬ h.rowStride * h.height > d.length - h.pixelOffset)
    (hpfail : h.paletteOffset > d.length)
    (ro : Bool) (hro : ro = false) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3, 4]
        ([.ptr bd 0, .int ⟨64, false⟩ d.length, .ptr 3 0, .ptr ob 0,
          .int ⟨64, false⟩ obl.length] : List Val), m, ro⟩
      Gen.ni_bmp_decode_into.body
      (.ret (some (.int ⟨32, true⟩ 9))) s' := by
  let s : State :=
    ⟨frameLocals [0, 1, 2, 3, 4]
      ([.ptr bd 0, .int ⟨64, false⟩ d.length, .ptr 3 0, .ptr ob 0,
        .int ⟨64, false⟩ obl.length] : List Val), m, ro⟩
  have hl2 : s.locals 2 = some (.ptr 3 0) := rfl
  have hl4 : s.locals 4 = some (.int ⟨64, false⟩ obl.length) := rfl
  have hField8 : EvE Gen.prog s (.field (.var 2) 8) (.ptr 3 8) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hLoad8 : EvE Gen.prog s
      (.load (.int ⟨64, false⟩) (.field (.var 2) 8)) (.int ⟨64, false⟩ h.outSize) :=
    EvE.load hField8 (load_u64_field s.mem 3 info hinfo h48 8 (by omega) h.outSize howsz houtsz64)
  have hCmp8 : EvE Gen.prog s
      (.bin .lt (some ⟨64, false⟩) (.var 4) (.load (.int ⟨64, false⟩) (.field (.var 2) 8)))
      (boolVal false) := by
    have hdec : decide (obl.length < h.outSize) = false := decide_eq_false (by omega)
    exact EvE.bin (EvE.var hl4) hLoad8 (by rw [bin_u64_lt, hdec])
  have hSkipCap : ExS Gen.prog s
      (.ite (.bin .lt (some ⟨64, false⟩) (.var 4)
                (.load (.int ⟨64, false⟩) (.field (.var 2) 8)))
        (.ret (some (.const (.int ⟨32, true⟩ 12)))) .skip) .normal s :=
    ExS.ite hCmp8 (truthy_boolVal false) ExS.skip
  have hField24 : EvE Gen.prog s (.field (.var 2) 24) (.ptr 3 24) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hLoad24 : EvE Gen.prog s
      (.load (.int ⟨32, false⟩) (.field (.var 2) 24)) (.int ⟨32, false⟩ h.width) :=
    EvE.load hField24 (load_u32_field s.mem 3 info hinfo h48 24 (by omega) h.width hw hwv)
  have hCast7 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ h.width) = .ok (.int ⟨64, false⟩ h.width) :=
    u32_u64_cast h.width hwv
  have hSet7 : ExS Gen.prog s
      (.set 7 (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 2) 24))))
      .normal { s with locals := s.locals.upd 7 (.int ⟨64, false⟩ h.width) } :=
    ExS.set (EvE.cast hLoad24 hCast7)
  let s1 : State := { s with locals := s.locals.upd 7 (.int ⟨64, false⟩ h.width) }
  have hl2_1 : s1.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 7 (.int ⟨64, false⟩ h.width) 2 (by decide : ¬ (2 : Nat) = 7) hl2
  have hField28 : EvE Gen.prog s1 (.field (.var 2) 28) (.ptr 3 28) :=
    EvE.field (EvE.var hl2_1) (ptrAddN_ok hinfo (by omega))
  have hLoad28 : EvE Gen.prog s1
      (.load (.int ⟨32, false⟩) (.field (.var 2) 28)) (.int ⟨32, false⟩ h.height) :=
    EvE.load hField28 (load_u32_field s1.mem 3 info (by rw [show s1.mem = m from rfl]; exact hinfo) h48 28 (by omega) h.height hht hhtwv)
  have hCast8 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ h.height) = .ok (.int ⟨64, false⟩ h.height) :=
    u32_u64_cast h.height hhtwv
  have hSet8 : ExS Gen.prog s1
      (.set 8 (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 2) 28))))
      .normal { s1 with locals := s1.locals.upd 8 (.int ⟨64, false⟩ h.height) } :=
    ExS.set (EvE.cast hLoad28 hCast8)
  let s2 : State := { s1 with locals := s1.locals.upd 8 (.int ⟨64, false⟩ h.height) }
  have hl2_2 : s2.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 8 (.int ⟨64, false⟩ h.height) 2 (by decide : ¬ (2 : Nat) = 8) hl2_1
  have hField42 : EvE Gen.prog s2 (.field (.var 2) 42) (.ptr 3 42) :=
    EvE.field (EvE.var hl2_2)
      (ptrAddN_ok (show s2.mem 3 = some info from by rw [show s2.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad42 : EvE Gen.prog s2
      (.load (.int ⟨8, false⟩) (.field (.var 2) 42)) (.int ⟨8, false⟩ h.channels) :=
    EvE.load hField42 (load_u8_field s2.mem 3 info (by rw [show s2.mem = m from rfl]; exact hinfo) h48 42 (by omega) h.channels hch (by
      cases hchc with
      | inl h3 => rw [h3]; omega
      | inr h4 => rw [h4]; omega))
  have hCast9 : evalCast ⟨64, false⟩ (.int ⟨8, false⟩ h.channels) = .ok (.int ⟨64, false⟩ h.channels) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, Int.ofNat_lt, show h.channels < 18446744073709551616 from by
      cases hchc with
      | inl h3 => rw [h3]; omega
      | inr h4 => rw [h4]; omega]
  have hSet9 : ExS Gen.prog s2
      (.set 9 (.cast ⟨64, false⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 42))))
      .normal { s2 with locals := s2.locals.upd 9 (.int ⟨64, false⟩ h.channels) } :=
    ExS.set (EvE.cast hLoad42 hCast9)
  let s3 : State := { s2 with locals := s2.locals.upd 9 (.int ⟨64, false⟩ h.channels) }
  have hl2_3 : s3.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 9 (.int ⟨64, false⟩ h.channels) 2 (by decide : ¬ (2 : Nat) = 9) hl2_2
  have hField0 : EvE Gen.prog s3 (.field (.var 2) 0) (.ptr 3 0) :=
    EvE.field (EvE.var hl2_3)
      (ptrAddN_ok (show s3.mem 3 = some info from by rw [show s3.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad0 : EvE Gen.prog s3
      (.load (.int ⟨64, false⟩) (.field (.var 2) 0)) (.int ⟨64, false⟩ h.rowStride) :=
    EvE.load hField0 (load_u64_field s3.mem 3 info (by rw [show s3.mem = m from rfl]; exact hinfo) h48 0 (by omega) h.rowStride hrows hrow64)
  have hSet10 : ExS Gen.prog s3
      (.set 10 (.load (.int ⟨64, false⟩) (.field (.var 2) 0)))
      .normal { s3 with locals := s3.locals.upd 10 (.int ⟨64, false⟩ h.rowStride) } :=
    ExS.set hLoad0
  let s4 : State := { s3 with locals := s3.locals.upd 10 (.int ⟨64, false⟩ h.rowStride) }
  have hl2_4 : s4.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 10 (.int ⟨64, false⟩ h.rowStride) 2 (by decide : ¬ (2 : Nat) = 10) hl2_3
  have hField32 : EvE Gen.prog s4 (.field (.var 2) 32) (.ptr 3 32) :=
    EvE.field (EvE.var hl2_4)
      (ptrAddN_ok (show s4.mem 3 = some info from by rw [show s4.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad32 : EvE Gen.prog s4
      (.load (.int ⟨32, false⟩) (.field (.var 2) 32)) (.int ⟨32, false⟩ h.pixelOffset) :=
    EvE.load hField32 (load_u32_field s4.mem 3 info (by rw [show s4.mem = m from rfl]; exact hinfo) h48 32 (by omega) h.pixelOffset hpIc hpicv)
  have hCast11 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ h.pixelOffset) = .ok (.int ⟨64, false⟩ h.pixelOffset) :=
    u32_u64_cast h.pixelOffset hpicv
  have hSet11 : ExS Gen.prog s4
      (.set 11 (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 2) 32))))
      .normal { s4 with locals := s4.locals.upd 11 (.int ⟨64, false⟩ h.pixelOffset) } :=
    ExS.set (EvE.cast hLoad32 hCast11)
  let s5 : State := { s4 with locals := s4.locals.upd 11 (.int ⟨64, false⟩ h.pixelOffset) }
  have hl2_5 : s5.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 11 (.int ⟨64, false⟩ h.pixelOffset) 2 (by decide : ¬ (2 : Nat) = 11) hl2_4
  have hField16 : EvE Gen.prog s5 (.field (.var 2) 16) (.ptr 3 16) :=
    EvE.field (EvE.var hl2_5)
      (ptrAddN_ok (show s5.mem 3 = some info from by rw [show s5.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad16 : EvE Gen.prog s5
      (.load (.int ⟨64, false⟩) (.field (.var 2) 16)) (.int ⟨64, false⟩ h.paletteOffset) :=
    EvE.load hField16 (load_u64_field s5.mem 3 info (by rw [show s5.mem = m from rfl]; exact hinfo) h48 16 (by omega) h.paletteOffset hpo hpal64)
  have hSet12 : ExS Gen.prog s5
      (.set 12 (.load (.int ⟨64, false⟩) (.field (.var 2) 16)))
      .normal { s5 with locals := s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) } :=
    ExS.set hLoad16
  let s6 : State := { s5 with locals := s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) }
  have hl2_6 : s6.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 12 (.int ⟨64, false⟩ h.paletteOffset) 2 (by decide : ¬ (2 : Nat) = 12) hl2_5
  have hField36 : EvE Gen.prog s6 (.field (.var 2) 36) (.ptr 3 36) :=
    EvE.field (EvE.var hl2_6)
      (ptrAddN_ok (show s6.mem 3 = some info from by rw [show s6.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad36 : EvE Gen.prog s6
      (.load (.int ⟨32, false⟩) (.field (.var 2) 36)) (.int ⟨32, false⟩ h.paletteEntries) :=
    EvE.load hField36 (load_u32_field s6.mem 3 info (by rw [show s6.mem = m from rfl]; exact hinfo) h48 36 (by omega) h.paletteEntries hpentr hpentrv)
  have hCast13 : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ h.paletteEntries) = .ok (.int ⟨64, false⟩ h.paletteEntries) :=
    u32_u64_cast h.paletteEntries hpentrv
  have hSet13 : ExS Gen.prog s6
      (.set 13 (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.field (.var 2) 36))))
      .normal { s6 with locals := s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) } :=
    ExS.set (EvE.cast hLoad36 hCast13)
  let s7 : State := { s6 with locals := s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) }
  have hl2_7 : s7.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 13 (.int ⟨64, false⟩ h.paletteEntries) 2 (by decide : ¬ (2 : Nat) = 13) hl2_6
  -- locals needed at s7
  have h1_7 : s7.locals 1 = some (.int ⟨64, false⟩ d.length) := locals_upd_extract 13 (.int ⟨64, false⟩ h.paletteEntries) 1 (by decide : ¬ (1 : Nat) = 13)
    (locals_upd_extract 12 (.int ⟨64, false⟩ h.paletteOffset) 1 (by decide : ¬ (1 : Nat) = 12)
      (locals_upd_extract 11 (.int ⟨64, false⟩ h.pixelOffset) 1 (by decide : ¬ (1 : Nat) = 11)
        (locals_upd_extract 10 (.int ⟨64, false⟩ h.rowStride) 1 (by decide : ¬ (1 : Nat) = 10)
          (locals_upd_extract 9 (.int ⟨64, false⟩ h.channels) 1 (by decide : ¬ (1 : Nat) = 9)
            (locals_upd_extract 8 (.int ⟨64, false⟩ h.height) 1 (by decide : ¬ (1 : Nat) = 8)
              (locals_upd_extract 7 (.int ⟨64, false⟩ h.width) 1 (by decide : ¬ (1 : Nat) = 7) rfl))))))
  have h8_7 : s7.locals 8 = some (.int ⟨64, false⟩ h.height) := by
    rw [show s7.locals = s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) from rfl,
        show s6.locals = s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) from rfl,
        show s5.locals = s4.locals.upd 11 (.int ⟨64, false⟩ h.pixelOffset) from rfl,
        show s4.locals = s3.locals.upd 10 (.int ⟨64, false⟩ h.rowStride) from rfl,
        show s3.locals = s2.locals.upd 9 (.int ⟨64, false⟩ h.channels) from rfl,
        show s2.locals = s1.locals.upd 8 (.int ⟨64, false⟩ h.height) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 13), Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 12), Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 11), Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 10), Locals.upd_ne _ _ (by decide : ¬ (8 : Nat) = 9), Locals.upd_same]
  have h10_7 : s7.locals 10 = some (.int ⟨64, false⟩ h.rowStride) := by
    rw [show s7.locals = s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) from rfl,
        show s6.locals = s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) from rfl,
        show s5.locals = s4.locals.upd 11 (.int ⟨64, false⟩ h.pixelOffset) from rfl,
        show s4.locals = s3.locals.upd 10 (.int ⟨64, false⟩ h.rowStride) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (10 : Nat) = 13), Locals.upd_ne _ _ (by decide : ¬ (10 : Nat) = 12), Locals.upd_ne _ _ (by decide : ¬ (10 : Nat) = 11), Locals.upd_same]
  have h11_7 : s7.locals 11 = some (.int ⟨64, false⟩ h.pixelOffset) := by
    rw [show s7.locals = s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) from rfl,
        show s6.locals = s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) from rfl,
        show s5.locals = s4.locals.upd 11 (.int ⟨64, false⟩ h.pixelOffset) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (11 : Nat) = 13), Locals.upd_ne _ _ (by decide : ¬ (11 : Nat) = 12), Locals.upd_same]
  have h12_7 : s7.locals 12 = some (.int ⟨64, false⟩ h.paletteOffset) := by
    rw [show s7.locals = s6.locals.upd 13 (.int ⟨64, false⟩ h.paletteEntries) from rfl,
        show s6.locals = s5.locals.upd 12 (.int ⟨64, false⟩ h.paletteOffset) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (12 : Nat) = 13), Locals.upd_same]
  -- mul-fits gate skipped
  obtain ⟨sMF, exMF⟩ := ni_bmp_mul_fits_exs s7.mem h.rowStride h.height hrow64 (by omega) true
  have exCall : EvE Gen.prog s7
      (.call 11 [(.var 10), (.var 8)])
      (.int ⟨32, true⟩ (if h.rowStride = 0 ∨ h.height ≤ 18446744073709551615 / h.rowStride then 1 else 0)) :=
    EvE.call (EvArgs.cons (EvE.var h10_7) (EvArgs.cons (EvE.var h8_7) EvArgs.nil))
      (show Gen.prog 11 = some Gen.ni_bmp_mul_fits from rfl)
      (show Gen.ni_bmp_mul_fits.params.length = 2 from rfl)
      exMF
  rw [if_pos hfits] at exCall
  have he1 : evalUn .lnot ⟨32, true⟩ (.int ⟨32, true⟩ 1) = .ok (boolVal false) := by
    simp [evalUn, truthy]
  have hfalse : EvE Gen.prog s7
      (.un .lnot ⟨32, true⟩ (.call 11 [(.var 10), (.var 8)])) (boolVal false) :=
    EvE.un exCall he1
  have hTruncSkip : ExS Gen.prog s7
      (.ite (.un .lnot ⟨32, true⟩ (.call 11 [(.var 10), (.var 8)]))
        (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip) .normal s7 :=
    ExS.ite hfalse (truthy_boolVal false) ExS.skip
  -- pixel-offset gate skipped (both operands false)
  have hMulRS : EvE Gen.prog s7 (.bin .mul (some ⟨64, false⟩) (.var 10) (.var 8)) (.int ⟨64, false⟩ (h.rowStride * h.height)) :=
    EvE.bin (EvE.var h10_7) (EvE.var h8_7) (bin_u64_mul h.rowStride h.height (by omega))
  have hSubLen : EvE Gen.prog s7 (.bin .sub (some ⟨64, false⟩) (.var 1) (.var 11)) (.int ⟨64, false⟩ (d.length - h.pixelOffset)) :=
    EvE.bin (EvE.var h1_7) (EvE.var h11_7) (bin_u64_sub d.length h.pixelOffset (by omega))
  have hGt1f : EvE Gen.prog s7 (.bin .gt (some ⟨64, false⟩) (.var 11) (.var 1)) (boolVal false) := by
    have hdec : decide (h.pixelOffset > d.length) = false := decide_eq_false hpx1
    exact EvE.bin (EvE.var h11_7) (EvE.var h1_7) (by rw [bin_u64_gt, hdec])
  have hGt2f : EvE Gen.prog s7 (.bin .gt (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 10) (.var 8)) (.bin .sub (some ⟨64, false⟩) (.var 1) (.var 11))) (boolVal false) := by
    have hdec : decide (h.rowStride * h.height > d.length - h.pixelOffset) = false := decide_eq_false hpx2
    exact EvE.bin hMulRS hSubLen (by rw [bin_u64_gt, hdec])
  have hTruncSkip2 : ExS Gen.prog s7
      (.ite (.lor (.bin .gt (some ⟨64, false⟩) (.var 11) (.var 1))
          (.bin .gt (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 10) (.var 8))
            (.bin .sub (some ⟨64, false⟩) (.var 1) (.var 11))))
        (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip) .normal s7 :=
    ExS.ite (EvE.lor_false hGt1f (truthy_boolVal false) hGt2f (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  -- bit_count == 8 is true
  have hField40 : EvE Gen.prog s7 (.field (.var 2) 40) (.ptr 3 40) :=
    EvE.field (EvE.var hl2_7) (ptrAddN_ok (show s7.mem 3 = some info from by rw [show s7.mem = m from rfl]; exact hinfo) (by omega))
  have hLoad40 : EvE Gen.prog s7
      (.load (.int ⟨16, false⟩) (.field (.var 2) 40)) (.int ⟨16, false⟩ h.bitCount) :=
    EvE.load hField40 (load_u16_field s7.mem 3 info (by rw [show s7.mem = m from rfl]; exact hinfo) h48 40 (by omega) h.bitCount hbc8 hbcv)
  have hCast40 : evalCast ⟨32, false⟩ (.int ⟨16, false⟩ h.bitCount) = .ok (.int ⟨32, false⟩ h.bitCount) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, Int.ofNat_lt, show h.bitCount < 4294967296 from by omega]
  have hBcEq : EvE Gen.prog s7
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨16, false⟩) (.field (.var 2) 40)))
        (.const (.int ⟨32, false⟩ 8))) (boolVal true) := by
    have hdec : decide (h.bitCount = 8) = true := decide_eq_true hbc8eq
    exact EvE.bin (EvE.cast hLoad40 hCast40) (EvE.const _) (by rw [bin_u32_eq, hdec])
  -- palette gate: palette_offset > size is true, so the `||` is true
  have hGtPal : EvE Gen.prog s7 (.bin .gt (some ⟨64, false⟩) (.var 12) (.var 1)) (boolVal true) := by
    have hdec : decide (h.paletteOffset > d.length) = true := decide_eq_true hpfail
    exact EvE.bin (EvE.var h12_7) (EvE.var h1_7) (by rw [bin_u64_gt, hdec])
  have hPalLor : EvE Gen.prog s7
      (.lor (.bin .gt (some ⟨64, false⟩) (.var 12) (.var 1))
        (.bin .gt (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 13) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
          (.bin .sub (some ⟨64, false⟩) (.var 1) (.var 12)))) (boolVal true) :=
    EvE.lor_true hGtPal (truthy_boolVal true)
  have hPal9 : ExS Gen.prog s7
      (.ite (.lor (.bin .gt (some ⟨64, false⟩) (.var 12) (.var 1))
          (.bin .gt (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 13) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
            (.bin .sub (some ⟨64, false⟩) (.var 1) (.var 12))))
        (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip)
      (.ret (some (.int ⟨32, true⟩ 9))) s7 :=
    ExS.ite hPalLor (truthy_boolVal true) (ExS.ret (EvE.const _))
  have hBcTrue : ExS Gen.prog s7
      (.seq (.ite (.lor (.bin .gt (some ⟨64, false⟩) (.var 12) (.var 1))
            (.bin .gt (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 13) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
              (.bin .sub (some ⟨64, false⟩) (.var 1) (.var 12))))
          (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip)
        (.seq (.set 5 (.const (.int ⟨32, false⟩ 0))) Gen.ni_bmp_decode_into_loop1))
      (.ret (some (.int ⟨32, true⟩ 9))) s7 :=
    ExS.seq_ret hPal9
  have hBcIte : ExS Gen.prog s7
      (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨16, false⟩) (.field (.var 2) 40)))
          (.const (.int ⟨32, false⟩ 8)))
        (.seq (.ite (.lor (.bin .gt (some ⟨64, false⟩) (.var 12) (.var 1))
              (.bin .gt (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 13) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
                (.bin .sub (some ⟨64, false⟩) (.var 1) (.var 12))))
            (.ret (some (.const (.int ⟨32, true⟩ 9)))) .skip)
          (.seq (.set 5 (.const (.int ⟨32, false⟩ 0))) Gen.ni_bmp_decode_into_loop1))
        (.seq (.set 19 (.cast ⟨64, false⟩ (.cond (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨16, false⟩) (.field (.var 2) 40))) (.const (.int ⟨32, false⟩ 32))) (.const (.int ⟨32, false⟩ 4)) (.const (.int ⟨32, false⟩ 3)))))
          (.seq (.set 5 (.const (.int ⟨32, false⟩ 0))) Gen.ni_bmp_decode_into_loop3)))
      (.ret (some (.int ⟨32, true⟩ 9))) s7 :=
    ExS.ite hBcEq (truthy_boolVal true) hBcTrue
  refine ⟨s7, ?_⟩
  exact ExS.seq hSkipCap
    (ExS.seq hSet7
      (ExS.seq hSet8
        (ExS.seq hSet9
          (ExS.seq hSet10
            (ExS.seq hSet11
              (ExS.seq hSet12
                (ExS.seq hSet13
                  (ExS.seq hTruncSkip
                    (ExS.seq hTruncSkip2 (ExS.seq_ret hBcIte))))))))))

end NANO.C.Proofs
