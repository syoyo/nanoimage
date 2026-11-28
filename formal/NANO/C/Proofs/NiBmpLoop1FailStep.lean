/-
  First-failure propagation through the BMP 8-bit outer row loop (loop1).
-/
import NANO.C.Proofs.NiBmpLoop1Step

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- One row iteration that hits the first bad pixel: the row loop body returns 11. -/
theorem ni_bmp_loop1_step_fail_exs (m : Mem) (d obl : List UInt8) (bd ob : Nat)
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
    (x0 : Nat) (hx0 : x0 < h.width)
    (hpreRow : ∀ i, i < x0 → ∃ bs, bmpPixel d h y i = .ok bs)
    (hbad : bmpPixel d h y x0 = .error 11)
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
    ∃ s', ExS Gen.prog s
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
          .brk) (.ret (some (.int ⟨32, true⟩ 11))) s' := by
  obtain ⟨s4, hFrame, h0_4, h2_4, h3_4, h5_4, h6_4, h7_4, h8_4, h9_4, h10_4, h11_4,
    h12_4, h13_4, h15_4, h16_4, hmem4, hmem4bd, hmem4_2, hro4⟩ :=
    ni_bmp_loop1_prologue_exs m d obl bd ob hm hd hob hd0 ho2 bd2 info hinfo h48 h hbc
      hw hwv hht hhtwv htop htopd hout hlen y hy
      (fun yy i _ hi => hsrc y i hy hi)
      (fun yy i _ hi => hpal y i hy hi)
      (fun yy i _ hi => hidx y i hy hi)
      hok_rows hwidth ro hro s
      hl0 hl2 hl3 hl5 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hros smem hmem2 smem2
  have hmem4'' : s4.mem ob = some (bmpRowsBytes d h y ++ rowOut d h y 0 ++
      (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))).drop ((y * h.width + 0) * 3)) := by
    rw [hmem4]
    simp [Nat.add_mul, Nat.zero_mul, Nat.add_zero]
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
  have houtP : (y + 1) * h.width * 3 ≤
      (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))).length := by
    rw [List.length_append, List.length_drop, hAblen]
    have h1 : (y + 1) * (h.width * 3) = y * (h.width * 3) + h.width * 3 := by
      rw [Nat.add_mul, Nat.one_mul]
    have h2 : (y + 1) * h.width * 3 = (y + 1) * (h.width * 3) := Nat.mul_assoc (y + 1) h.width 3
    have hle : (y + 1) * (h.width * 3) ≤ h.height * (h.width * 3) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [h2, h1]; omega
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
  have hx1 : x0 + 1 ≤ h.width := by omega
  have hmul : (x0 + 1) * 3 ≤ h.width * 3 := Nat.mul_le_mul_right 3 hx1
  have hsum : y * h.width * 3 + x0 * 3 + 3 = y * h.width * 3 + (x0 + 1) * 3 := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have e1 : (y + 1) * h.width = y * h.width + h.width := by rw [Nat.add_mul, Nat.one_mul]
  have e2 : (y * h.width + h.width) * 3 = y * h.width * 3 + h.width * 3 := Nat.add_mul _ _ _
  have hout' : y * h.width * 3 + (x0 + 1) * 3 ≤ (y + 1) * h.width * 3 := by
    rw [e1, e2]; exact Nat.add_le_add_left hmul _
  have hleY : (y + 1) * h.width * 3 ≤ h.height * (h.width * 3) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hbound : y * h.width * 3 + x0 * 3 + 3 < 2 ^ 64 := by
    rw [hsum]
    exact Nat.lt_of_le_of_lt (Nat.le_trans hout' (Nat.le_trans hleY hout)) hlen
  obtain ⟨sI, hInner⟩ :=
    ni_bmp_loop0_iter_fail s4.mem d (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3)))
      bd ob hmem4bd hd hmem4' hd0 ho2 bd2 info hmem4_2 h48 h hbc hw hwv y houtP hlenP hy
      hok_rows x0 hx0 hpreRow hbad ro hro
      (x0 - 0) 0 s4 (by omega) (by omega) hsrcP hpalP hidxP
      h0_4 h2_4 h3_4 h5_4 h6_4 h12_4 h13_4 h15_4 h16_4 hro4
      hmem4'' hmem4bd hmem4_2
  have hField : EvE Gen.prog s (.field (.var 2) 28) (.ptr 3 28) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok smem2 (by omega))
  have hLoad : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 2) 28))
      (.int ⟨32, false⟩ h.height) :=
    EvE.load hField (load_u32_field s.mem 3 info smem2 h48 28 (by omega) h.height hht hhtwv)
  have hCond : EvE Gen.prog s
      (.bin .lt (some ⟨32, false⟩) (.var 5) (.load (.int ⟨32, false⟩) (.field (.var 2) 28)))
      (boolVal true) :=
    EvE.bin (EvE.var hl5) hLoad (by rw [bin_u32_lt, decide_eq_true hy])
  exact ⟨sI, ExS.ite hCond (truthy_boolVal true)
    (hFrame Gen.ni_bmp_decode_into_loop0 sI (.ret (some (.int ⟨32, true⟩ 11))) hInner)⟩

end NANO.C.Proofs
