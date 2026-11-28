/-
  One successful 8-bit row iteration (loop1).
-/
import NANO.C.Proofs.NiBmpLoop1Prologue

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

theorem ni_bmp_loop1_step_ok_exs
    (m : Mem) (d obl : List UInt8) (bd ob : Nat)
    (hm : m bd = some d) (hd : d.length < 2 ^ 64)
    (hob : m ob = some obl) (hd0 : bd ≠ ob) (ho2 : 3 ≠ ob) (bd2 : 3 ≠ bd)
    (info : List UInt8) (hinfo : m 3 = some info) (h48 : info.length = 48)
    (h : BmpInfo) (hbc : h.bitCount = 8)
    (hw : (info.drop 24).take 4 = encodeLE 4 h.width) (hwv : h.width < 4294967296)
    (hht : (info.drop 28).take 4 = encodeLE 4 h.height) (hhtwv : h.height < 4294967296)
    (htop : (info.drop 43).take 1 = encodeLE 1 h.topDown) (htopd : h.topDown = 0 ∨ h.topDown = 1)
    (hout : h.height * (h.width * 3) ≤ obl.length)
    (hlen : obl.length < 2 ^ 64)
    (y : Nat) (hy : y < h.height)
    (hsrc : ∀ yy i, yy < h.height → i < h.width → h.pixelOffset + (if h.topDown = 1 then yy else h.height - 1 - yy) * h.rowStride + i < d.length)
    (hpal : ∀ yy i, yy < h.height → i < h.width → h.paletteOffset + byteAt d (h.pixelOffset + (if h.topDown = 1 then yy else h.height - 1 - yy) * h.rowStride + i) * 4 + 3 ≤ d.length)
    (hidx : ∀ yy i, yy < h.height → i < h.width → byteAt d (h.pixelOffset + (if h.topDown = 1 then yy else h.height - 1 - yy) * h.rowStride + i) < h.paletteEntries)
    (hok_rows : ∀ yy i, yy < y → i < h.width → ∃ bs, bmpPixel d h yy i = .ok bs)
    (hwidth : 1 ≤ h.width)
    (hok_row : ∀ i, i < h.width → ∃ bs, bmpPixel d h y i = .ok bs)
    (ro : Bool) (hro : ro = false) (s : State)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl2 : s.locals 2 = some (.ptr 3 0))
    (hl3 : s.locals 3 = some (.ptr ob 0))
    (hl5 : s.locals 5 = some (.int ⟨32, false⟩ y))
    (hl7 : s.locals 7 = some (.int ⟨64, false⟩ h.width))
    (hl8 : s.locals 8 = some (.int ⟨64, false⟩ h.height))
    (hl9 : s.locals 9 = some (.int ⟨64, false⟩ h.channels))
    (hl10 : s.locals 10 = some (.int ⟨64, false⟩ h.rowStride))
    (hl11 : s.locals 11 = some (.int ⟨64, false⟩ h.pixelOffset))
    (hl12 : s.locals 12 = some (.int ⟨64, false⟩ h.paletteOffset))
    (hl13 : s.locals 13 = some (.int ⟨64, false⟩ h.paletteEntries))
    (hros : s.ro = false)
    (smem : s.mem ob = some (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))))
    (hmem2 : s.mem bd = some d) (smem2 : s.mem 3 = some info) :
    ∃ sI s5, ExS Gen.prog s
        (.ite (.bin .lt (some ⟨32, false⟩) (.var 5) (.load (.int ⟨32, false⟩) (.field (.var 2) 28)))
          (.seq (.set 14 (.cond (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 43)))
              (.cast ⟨64, false⟩ (.var 5))
              (.bin .sub (some ⟨64, false⟩) (.bin .sub (some ⟨64, false⟩) (.var 8)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.cast ⟨64, false⟩ (.var 5)))))
            (.seq (.set 15 (.bin .add (some ⟨64, false⟩) (.var 11)
                (.bin .mul (some ⟨64, false⟩) (.var 14) (.var 10))))
              (.seq (.set 16 (.bin .mul (some ⟨64, false⟩)
                  (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5)) (.var 7))
                  (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
                (.seq (.set 6 (.const (.int ⟨32, false⟩ 0))) Gen.ni_bmp_decode_into_loop0))))
          .brk) .normal sI ∧
      ExS Gen.prog sI
        (.set 5 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.var 5)) (.const (.int ⟨32, false⟩ 1))))) .normal s5 ∧
      s5.locals 0 = some (.ptr bd 0) ∧
      s5.locals 2 = some (.ptr 3 0) ∧
      s5.locals 3 = some (.ptr ob 0) ∧
      s5.locals 5 = some (.int ⟨32, false⟩ (y + 1)) ∧
      s5.locals 7 = some (.int ⟨64, false⟩ h.width) ∧
      s5.locals 8 = some (.int ⟨64, false⟩ h.height) ∧
      s5.locals 9 = some (.int ⟨64, false⟩ h.channels) ∧
      s5.locals 10 = some (.int ⟨64, false⟩ h.rowStride) ∧
      s5.locals 11 = some (.int ⟨64, false⟩ h.pixelOffset) ∧
      s5.locals 12 = some (.int ⟨64, false⟩ h.paletteOffset) ∧
      s5.locals 13 = some (.int ⟨64, false⟩ h.paletteEntries) ∧
      s5.mem ob = some (bmpRowsBytes d h (y + 1) ++ obl.drop ((y + 1) * (h.width * 3))) ∧
      s5.mem bd = some d ∧ s5.mem 3 = some info ∧ s5.ro = false := by
  obtain ⟨s4, hFrame, h0_4, h2_4, h3_4, h5_4, h6_4, h7_4, h8_4, h9_4, h10_4, h11_4,
    h12_4, h13_4, h15_4, h16_4, hmem4, hmem4bd, hmem4_2, hro4⟩ :=
    ni_bmp_loop1_prologue_exs m d obl bd ob hm hd hob hd0 ho2 bd2 info hinfo h48 h hbc
      hw hwv hht hhtwv htop htopd hout hlen y hy
      (fun yy i _ hi => hsrc y i hy hi)
      (fun yy i _ hi => hpal y i hy hi)
      (fun yy i _ hi => hidx y i hy hi)
      hok_rows hwidth ro hro s
      hl0 hl2 hl3 hl5 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hros smem hmem2 smem2
  have hlen_px : ∀ x bs, bmpPixel d h y x = .ok bs → bs.length = bmpPixelSize h :=
    fun x bs hbs => bmpPixel_8bit_length d h y x hbc bs hbs
  have hlen_px2 : ∀ yy x bs, bmpPixel d h yy x = .ok bs → bs.length = bmpPixelSize h :=
    fun yy x bs hbs => bmpPixel_8bit_length d h yy x hbc bs hbs
  have hArows : (bmpRowsBytes d h y).length = y * bmpRowSize h :=
    bmpRowsBytes_length d h y (by omega) (fun yy x' hyy hx' => hok_rows yy x' hyy hx')
      (fun yy x' bs hbs => hlen_px2 yy x' bs hbs)
  have hAblen : (bmpRowsBytes d h y).length = y * (h.width * 3) := by
    simp only [hArows, bmpRowSize, bmpPixelSize, hbc, ite_true, Nat.mul_assoc]
  have hmem4' : s4.mem ob = some (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))) := by
    rw [hmem4]
    simp [rowOut]
    rw [show y * h.width * 3 = (bmpRowsBytes d h y).length from by rw [hAblen, Nat.mul_assoc]]
    exact drop_append_length _ _ 0
  have hmem4'' : s4.mem ob = some (bmpRowsBytes d h y ++ rowOut d h y 0 ++
      (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))).drop ((y * h.width + 0) * 3)) := by
    rw [hmem4]
    simp [Nat.add_mul, Nat.zero_mul, Nat.add_zero]
  have houtP : (y + 1) * h.width * 3 ≤
      (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))).length := by
    rw [List.length_append, List.length_drop, hAblen]
    have h1 : (y + 1) * (h.width * 3) = y * (h.width * 3) + h.width * 3 := by
      rw [Nat.add_mul, Nat.one_mul]
    have h2 : (y + 1) * h.width * 3 = (y + 1) * (h.width * 3) := Nat.mul_assoc (y + 1) h.width 3
    have hle : (y + 1) * (h.width * 3) ≤ h.height * (h.width * 3) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [h2, h1]
    omega
  have hlenP : (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))).length < 2 ^ 64 := by
    rw [List.length_append, List.length_drop, hAblen]
    have hyw : y * (h.width * 3) ≤ h.height * (h.width * 3) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hsrcP : ∀ i, 0 ≤ i → i < h.width →
      h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + i < d.length :=
    fun i _ hi => hsrc y i hy hi
  have hpalP : ∀ i, 0 ≤ i → i < h.width →
      h.paletteOffset + byteAt d (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + i) * 4 + 3 ≤ d.length :=
    fun i _ hi => hpal y i hy hi
  have hidxP : ∀ i, 0 ≤ i → i < h.width →
      byteAt d (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + i) < h.paletteEntries :=
    fun i _ hi => hidx y i hy hi
  obtain ⟨sI, hInner, hMemI, hLocI, hPresI, hMemI_bd, hMemI_2, hRO'⟩ :=
    loop0_iter s4.mem d (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3)))
      bd ob hmem4bd hd hmem4' hd0 ho2 bd2 info hmem4_2 h48 h hbc hw hwv y houtP hlenP hy hok_row
      hok_rows ro hro (h.width - 0) 0 s4 hsrcP hpalP hidxP (by omega) (by omega)
      h0_4 h2_4 h3_4 h5_4 h6_4 h12_4 h13_4 h15_4 h16_4 hro4
      hmem4'' hmem4bd hmem4_2
  have hCastY' : evalCast ⟨32, false⟩ (.int ⟨32, false⟩ y) = .ok (.int ⟨32, false⟩ y) :=
    u32_u32_cast y (by omega)
  have hAdd5 : EvE Gen.prog sI (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 5)) (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (y + 1)) :=
    EvE.bin (EvE.cast (EvE.var hLocI) hCastY') (EvE.const _) (bin_u32_add y 1 (by omega))
  have hCastY2 : evalCast ⟨32, false⟩ (.int ⟨32, false⟩ (y + 1)) = .ok (.int ⟨32, false⟩ (y + 1)) :=
    u32_u32_cast (y + 1) (by omega)
  have hSet5 : ExS Gen.prog sI
      (.set 5 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 5)) (.const (.int ⟨32, false⟩ 1)))))
      .normal { sI with locals := sI.locals.upd 5 (.int ⟨32, false⟩ (y + 1)) } :=
    ExS.set (EvE.cast hAdd5 hCastY2)
  let s5 : State := { sI with locals := sI.locals.upd 5 (.int ⟨32, false⟩ (y + 1)) }
  have hdropB : List.drop ((y + 1) * (h.width * 3))
      (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))) =
      obl.drop ((y + 1) * (h.width * 3)) := by
    have hlenA : (bmpRowsBytes d h y).length = y * (h.width * 3) := hAblen
    have e : (y + 1) * (h.width * 3) = (bmpRowsBytes d h y).length + h.width * 3 := by
      rw [Nat.add_mul, Nat.one_mul, hlenA]
    rw [e, drop_append_length _ _ (h.width * 3), List.drop_drop,
      show (y * (h.width * 3)) + h.width * 3 = (bmpRowsBytes d h y).length + h.width * 3 from by rw [hlenA]]
  have hMem5 : s5.mem ob = some (bmpRowsBytes d h (y + 1) ++ obl.drop ((y + 1) * (h.width * 3))) := by
    show sI.mem ob = some _
    rw [hMemI, hdropB]
  have hloc5 : ∀ j, j ≠ 5 → j ≠ 6 → j ≠ 17 → j ≠ 18 → s5.locals j = sI.locals j := by
    intro j h5 h6 h17 h18
    rw [show s5.locals = sI.locals.upd 5 (.int ⟨32, false⟩ (y + 1)) from rfl]
    rw [Locals.upd_ne _ _ h5]
  have h5_5 : s5.locals 5 = some (.int ⟨32, false⟩ (y + 1)) := by
    rw [show s5.locals = sI.locals.upd 5 (.int ⟨32, false⟩ (y + 1)) from rfl]
    rw [Locals.upd_same]
  have hloc (j : Nat) (h5 : j ≠ 5) (h6 : j ≠ 6) (h17 : j ≠ 17) (h18 : j ≠ 18) :
      s5.locals j = sI.locals j := hloc5 j h5 h6 h17 h18
  have h0_5 : s5.locals 0 = some (.ptr bd 0) := by
    rw [hloc 0 (by decide) (by decide) (by decide) (by decide)]
    exact hPresI 0 (by decide) (by decide) (by decide) |>.trans h0_4
  have h2_5 : s5.locals 2 = some (.ptr 3 0) := by
    rw [hloc 2 (by decide) (by decide) (by decide) (by decide)]
    exact hPresI 2 (by decide) (by decide) (by decide) |>.trans h2_4
  have h3_5 : s5.locals 3 = some (.ptr ob 0) := by
    rw [hloc 3 (by decide) (by decide) (by decide) (by decide)]
    exact hPresI 3 (by decide) (by decide) (by decide) |>.trans h3_4
  have h7_5 : s5.locals 7 = some (.int ⟨64, false⟩ h.width) := by
    rw [hloc 7 (by decide) (by decide) (by decide) (by decide)]
    exact hPresI 7 (by decide) (by decide) (by decide) |>.trans h7_4
  have h8_5 : s5.locals 8 = some (.int ⟨64, false⟩ h.height) := by
    rw [hloc 8 (by decide) (by decide) (by decide) (by decide)]
    exact hPresI 8 (by decide) (by decide) (by decide) |>.trans h8_4
  have h9_5 : s5.locals 9 = some (.int ⟨64, false⟩ h.channels) := by
    rw [hloc 9 (by decide) (by decide) (by decide) (by decide)]
    exact hPresI 9 (by decide) (by decide) (by decide) |>.trans h9_4
  have h10_5 : s5.locals 10 = some (.int ⟨64, false⟩ h.rowStride) := by
    rw [hloc 10 (by decide) (by decide) (by decide) (by decide)]
    exact hPresI 10 (by decide) (by decide) (by decide) |>.trans h10_4
  have h11_5 : s5.locals 11 = some (.int ⟨64, false⟩ h.pixelOffset) := by
    rw [hloc 11 (by decide) (by decide) (by decide) (by decide)]
    exact hPresI 11 (by decide) (by decide) (by decide) |>.trans h11_4
  have h12_5 : s5.locals 12 = some (.int ⟨64, false⟩ h.paletteOffset) := by
    rw [hloc 12 (by decide) (by decide) (by decide) (by decide)]
    exact hPresI 12 (by decide) (by decide) (by decide) |>.trans h12_4
  have h13_5 : s5.locals 13 = some (.int ⟨64, false⟩ h.paletteEntries) := by
    rw [hloc 13 (by decide) (by decide) (by decide) (by decide)]
    exact hPresI 13 (by decide) (by decide) (by decide) |>.trans h13_4
  have hro5 : s5.ro = false := by
    rw [show s5.ro = sI.ro from rfl, hRO']; exact hro4
  have hBody : ExS Gen.prog s
      (.ite (.bin .lt (some ⟨32, false⟩) (.var 5) (.load (.int ⟨32, false⟩) (.field (.var 2) 28)))
        (.seq (.set 14 (.cond (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 43)))
            (.cast ⟨64, false⟩ (.var 5))
            (.bin .sub (some ⟨64, false⟩) (.bin .sub (some ⟨64, false⟩) (.var 8)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.cast ⟨64, false⟩ (.var 5)))))
          (.seq (.set 15 (.bin .add (some ⟨64, false⟩) (.var 11)
              (.bin .mul (some ⟨64, false⟩) (.var 14) (.var 10))))
            (.seq (.set 16 (.bin .mul (some ⟨64, false⟩)
                (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5)) (.var 7))
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
              (.seq (.set 6 (.const (.int ⟨32, false⟩ 0))) Gen.ni_bmp_decode_into_loop0))))
        .brk) .normal sI := by
    have hField : EvE Gen.prog s (.field (.var 2) 28) (.ptr 3 28) :=
      EvE.field (EvE.var hl2) (ptrAddN_ok smem2 (by omega))
    have hLoad : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 2) 28))
        (.int ⟨32, false⟩ h.height) :=
      EvE.load hField (load_u32_field s.mem 3 info smem2 h48 28 (by omega) h.height hht hhtwv)
    have hCond : EvE Gen.prog s
        (.bin .lt (some ⟨32, false⟩) (.var 5) (.load (.int ⟨32, false⟩) (.field (.var 2) 28)))
        (boolVal true) :=
      EvE.bin (EvE.var hl5) hLoad (by rw [bin_u32_lt, decide_eq_true hy])
    exact ExS.ite hCond (truthy_boolVal true)
      (hFrame Gen.ni_bmp_decode_into_loop0 sI .normal hInner)
  refine ⟨sI, s5, hBody, hSet5, h0_5, h2_5, h3_5, h5_5, h7_5, h8_5, h9_5,
    h10_5, h11_5, h12_5, h13_5, hMem5, ?_, ?_, ?_⟩
  · rw [show s5.mem bd = sI.mem bd from rfl, hMemI_bd]; exact hmem4bd
  · rw [show s5.mem 3 = sI.mem 3 from rfl, hMemI_2]; exact hmem4_2
  · exact hro5

end NANO.C.Proofs
