/-
  Prologue of one 8-bit BMP row iteration: sets 14/15/16/6 and reaches the
  inner-loop call state `s4`.
-/
import NANO.C.Proofs.NiBmpLoop0Fail

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

theorem ni_bmp_loop1_prologue_exs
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
    (hsrc : ∀ yy i, yy < h.height → i < h.width → h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + i < d.length)
    (hpal : ∀ yy i, yy < h.height → i < h.width → h.paletteOffset + byteAt d (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + i) * 4 + 3 ≤ d.length)
    (hidx : ∀ yy i, yy < h.height → i < h.width → byteAt d (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + i) < h.paletteEntries)
    (hok_rows : ∀ yy i, yy < y → i < h.width → ∃ bs, bmpPixel d h yy i = .ok bs)
    (hwidth : 1 ≤ h.width)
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
    ∃ s4, (∀ (k : Stmt) (sK : State) (o : Outcome),
        ExS Gen.prog s4 k o sK →
        ExS Gen.prog s
          (.seq (.set 14 (.cond (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 43)))
              (.cast ⟨64, false⟩ (.var 5))
              (.bin .sub (some ⟨64, false⟩) (.bin .sub (some ⟨64, false⟩) (.var 8)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.cast ⟨64, false⟩ (.var 5)))))
            (.seq (.set 15 (.bin .add (some ⟨64, false⟩) (.var 11)
                (.bin .mul (some ⟨64, false⟩) (.var 14) (.var 10))))
              (.seq (.set 16 (.bin .mul (some ⟨64, false⟩)
                  (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5)) (.var 7))
                  (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
                (.seq (.set 6 (.const (.int ⟨32, false⟩ 0))) k)))) o sK) ∧
      s4.locals 0 = some (.ptr bd 0) ∧
      s4.locals 2 = some (.ptr 3 0) ∧
      s4.locals 3 = some (.ptr ob 0) ∧
      s4.locals 5 = some (.int ⟨32, false⟩ y) ∧
      s4.locals 6 = some (.int ⟨32, false⟩ 0) ∧
      s4.locals 7 = some (.int ⟨64, false⟩ h.width) ∧
      s4.locals 8 = some (.int ⟨64, false⟩ h.height) ∧
      s4.locals 9 = some (.int ⟨64, false⟩ h.channels) ∧
      s4.locals 10 = some (.int ⟨64, false⟩ h.rowStride) ∧
      s4.locals 11 = some (.int ⟨64, false⟩ h.pixelOffset) ∧
      s4.locals 12 = some (.int ⟨64, false⟩ h.paletteOffset) ∧
      s4.locals 13 = some (.int ⟨64, false⟩ h.paletteEntries) ∧
      s4.locals 15 = some (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) ∧
      s4.locals 16 = some (.int ⟨64, false⟩ (y * h.width * 3)) ∧
      s4.mem ob = some (bmpRowsBytes d h y ++ rowOut d h y 0 ++
        (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))).drop (y * h.width * 3 + 0 * 3)) ∧
      s4.mem bd = some d ∧ s4.mem 3 = some info ∧ s4.ro = false := by
  have hylt : y < h.height := hy
  have truthy_true : truthy (boolVal true) = .ok true := truthy_boolVal true
  have truthy_false : truthy (boolVal false) = .ok false := truthy_boolVal false
  -- load height field and evaluate the guard
  have hField : EvE Gen.prog s (.field (.var 2) 28) (.ptr 3 28) :=
    EvE.field (EvE.var hl2)
      (ptrAddN_ok smem2 (by omega))
  have hLoad : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 2) 28)) (.int ⟨32, false⟩ h.height) :=
    EvE.load hField (load_u32_field s.mem 3 info smem2 h48 28 (by omega) h.height hht hhtwv)
  have hCond : EvE Gen.prog s (.bin .lt (some ⟨32, false⟩) (.var 5) (.load (.int ⟨32, false⟩) (.field (.var 2) 28))) (boolVal true) := by
    have hdec : decide (y < h.height) = true := decide_eq_true (by omega)
    exact EvE.bin (EvE.var hl5) hLoad (by rw [bin_u32_lt, hdec])
  -- ==== set 14: src_y := if topDown then y else height - 1 - y ====
  have hField43 : EvE Gen.prog s (.field (.var 2) 43) (.ptr 3 43) :=
    EvE.field (EvE.var hl2)
      (ptrAddN_ok smem2 (by omega))
  have hLoad43 : EvE Gen.prog s (.load (.int ⟨8, false⟩) (.field (.var 2) 43)) (.int ⟨8, false⟩ h.topDown) :=
    EvE.load hField43 (load_u8_field s.mem 3 info smem2 h48 43 (by omega) h.topDown htop (by omega))
  have hCastTD : EvE Gen.prog s (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 43))) (.int ⟨32, true⟩ h.topDown) := by
    have hE : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ h.topDown) = .ok (.int ⟨32, true⟩ h.topDown) :=
      u8_i32_cast (by omega)
    exact EvE.cast hLoad43 hE
  have hCastYC : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ y) = .ok (.int ⟨64, false⟩ y) :=
    u32_u64_cast y (by omega)
  have hY64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 5)) (.int ⟨64, false⟩ y) :=
    EvE.cast (EvE.var hl5) hCastYC
  have hConst1 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))) (.int ⟨64, false⟩ 1) :=
    EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
  have hSub1 : EvE Gen.prog s (.bin .sub (some ⟨64, false⟩) (.var 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.int ⟨64, false⟩ (h.height - 1)) :=
    EvE.bin (EvE.var hl8) hConst1 (bin_u64_sub h.height 1 (by omega))
  have hSub2 : EvE Gen.prog s (.bin .sub (some ⟨64, false⟩) (.bin .sub (some ⟨64, false⟩) (.var 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.cast ⟨64, false⟩ (.var 5))) (.int ⟨64, false⟩ (h.height - 1 - y)) :=
    EvE.bin hSub1 hY64 (bin_u64_sub (h.height - 1) y (by omega))
  have hCondB : EvE Gen.prog s (.cond (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 43))) (.cast ⟨64, false⟩ (.var 5)) (.bin .sub (some ⟨64, false⟩) (.bin .sub (some ⟨64, false⟩) (.var 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.cast ⟨64, false⟩ (.var 5)))) (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) := by
    by_cases htop1 : h.topDown = 1
    · have hbc : truthy (.int ⟨32, true⟩ h.topDown) = .ok true := by
        rw [htop1]; rfl
      rw [htop1, ite_eq_left rfl]
      exact EvE.cond hCastTD hbc (by rw [ite_eq_left rfl]; exact hY64)
    · have h0 : h.topDown = 0 := by
        cases htopd with
        | inl h0 => exact h0
        | inr h1 => exact absurd h1 htop1
      have hbc : truthy (.int ⟨32, true⟩ h.topDown) = .ok false := by
        rw [h0]; rfl
      rw [h0, ite_eq_right (by decide : ¬ (0 : Nat) = 1)]
      exact EvE.cond hCastTD hbc (by rw [ite_eq_right (by decide : ¬ false = true)]; exact hSub2)
  have hSet14 : ExS Gen.prog s
      (.set 14 (.cond (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 43))) (.cast ⟨64, false⟩ (.var 5)) (.bin .sub (some ⟨64, false⟩) (.bin .sub (some ⟨64, false⟩) (.var 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.cast ⟨64, false⟩ (.var 5)))))
      .normal { s with locals := s.locals.upd 14 (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) } :=
    ExS.set hCondB
  let s1 : State := { s with locals := s.locals.upd 14 (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) }
  -- ==== set 15: src_base := pixel_offset + src_y * row_stride ====
  have h14_1 : s1.locals 14 = some (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) := by
    rw [show s1.locals = s.locals.upd 14 (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) from rfl]
    rw [Locals.upd_same]
  have hsrc0 : h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + 0 < d.length :=
    hsrc y 0 hylt hwidth
  have hMul15 : EvE Gen.prog s1 (.bin .mul (some ⟨64, false⟩) (.var 14) (.var 10)) (.int ⟨64, false⟩ ((if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) :=
    EvE.bin (EvE.var h14_1) (EvE.var (locals_upd_extract 14 (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) 10 (by decide : ¬ (10 : Nat) = 14) hl10))
      (bin_u64_mul (if h.topDown = 1 then y else h.height - 1 - y) h.rowStride (by omega))
  have hAdd15 : EvE Gen.prog s1 (.bin .add (some ⟨64, false⟩) (.var 11) (.bin .mul (some ⟨64, false⟩) (.var 14) (.var 10))) (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) :=
    EvE.bin (EvE.var (locals_upd_extract 14 (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) 11 (by decide : ¬ (11 : Nat) = 14) hl11)) hMul15
      (bin_u64_add h.pixelOffset ((if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride) (by omega))
  have hSet15 : ExS Gen.prog s1
      (.set 15 (.bin .add (some ⟨64, false⟩) (.var 11) (.bin .mul (some ⟨64, false⟩) (.var 14) (.var 10))))
      .normal { s1 with locals := s1.locals.upd 15 (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) } :=
    ExS.set hAdd15
  let s2 : State := { s1 with locals := s1.locals.upd 15 (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) }
  -- ==== set 16: dst_base := y * width * 3 ====
  have hyw : y * h.width * 3 ≤ h.height * (h.width * 3) := by
    have h1 : y * h.width ≤ h.height * h.width := Nat.mul_le_mul_right (k := h.width) (by omega)
    calc (y * h.width) * 3 ≤ (h.height * h.width) * 3 := Nat.mul_le_mul_right (k := 3) h1
      _ = h.height * (h.width * 3) := by rw [Nat.mul_assoc]
  have hyw' : h.height * (h.width * 3) ≤ obl.length := hout
  have h5_1 : s1.locals 5 = some (.int ⟨32, false⟩ y) :=
    locals_upd_extract 14 (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) 5 (by decide : ¬ (5 : Nat) = 14) hl5
  have h5_2 : s2.locals 5 = some (.int ⟨32, false⟩ y) :=
    locals_upd_extract 15 (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) 5 (by decide : ¬ (5 : Nat) = 15) h5_1
  have h7_1 : s1.locals 7 = some (.int ⟨64, false⟩ h.width) :=
    locals_upd_extract 14 (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) 7 (by decide : ¬ (7 : Nat) = 14) hl7
  have h7_2 : s2.locals 7 = some (.int ⟨64, false⟩ h.width) :=
    locals_upd_extract 15 (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) 7 (by decide : ¬ (7 : Nat) = 15) h7_1
  have hMul16a : EvE Gen.prog s2 (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5)) (.var 7)) (.int ⟨64, false⟩ (y * h.width)) :=
    EvE.bin (EvE.cast (EvE.var h5_2) hCastYC) (EvE.var h7_2) (bin_u64_mul y h.width (by omega))
  have hMul16b : EvE Gen.prog s2 (.bin .mul (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5)) (.var 7)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))) (.int ⟨64, false⟩ (y * h.width * 3)) :=
    EvE.bin hMul16a (EvE.cast (EvE.const _) (u32_u64_cast 3 (by omega)))
      (bin_u64_mul (y * h.width) 3 (by omega))
  have hSet16 : ExS Gen.prog s2
      (.set 16 (.bin .mul (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5)) (.var 7)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
      .normal { s2 with locals := s2.locals.upd 16 (.int ⟨64, false⟩ (y * h.width * 3)) } :=
    ExS.set hMul16b
  let s3 : State := { s2 with locals := s2.locals.upd 16 (.int ⟨64, false⟩ (y * h.width * 3)) }
  -- ==== set 6: x := 0 ====
  have hSet6 : ExS Gen.prog s3
      (.set 6 (.const (.int ⟨32, false⟩ 0)))
      .normal { s3 with locals := s3.locals.upd 6 (.int ⟨32, false⟩ 0) } :=
    ExS.set (EvE.const _)
  let s4 : State := { s3 with locals := s3.locals.upd 6 (.int ⟨32, false⟩ 0) }
  -- ==== call the 8-bit inner loop (inline Stmt: ni_bmp_decode_into_loop0) ====
  have hMemS4 : s4.mem = s.mem := rfl
  have hlen_px : ∀ x bs, bmpPixel d h y x = .ok bs → bs.length = bmpPixelSize h :=
    fun x bs hbs => bmpPixel_8bit_length d h y x hbc bs hbs
  have hlen_px2 : ∀ yy x bs, bmpPixel d h yy x = .ok bs → bs.length = bmpPixelSize h :=
    fun yy x bs hbs => bmpPixel_8bit_length d h yy x hbc bs hbs
  have hArows : (bmpRowsBytes d h y).length = y * bmpRowSize h :=
    bmpRowsBytes_length d h y (by omega) hok_rows
      (fun yy x' bs hbs => hlen_px2 yy x' bs hbs)
  have hAblen : (bmpRowsBytes d h y).length = y * (h.width * 3) := by
    simp only [hArows, bmpRowSize, bmpPixelSize, hbc, ite_true, Nat.mul_assoc]
  have hout1 : (y + 1) * h.width * 3 ≤ obl.length := by
    have hsub : (y + 1) * (h.width * 3) ≤ h.height * (h.width * 3) :=
      Nat.mul_le_mul_right (k := (h.width * 3)) (by omega)
    have e : (y + 1) * h.width * 3 = (y + 1) * (h.width * 3) := by
      rw [Nat.mul_assoc]
    rw [e]; omega
  have hobP : s4.mem ob = some (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))) := by
    rw [hMemS4]; exact smem
  have hbdP : s4.mem bd = some d := by
    rw [hMemS4]; exact hmem2
  have hbdP2 : s4.mem 3 = some info := by
    rw [hMemS4]; exact smem2
  have hy_w3_le : y * (h.width * 3) ≤ obl.length := by
    have hsub : y * (h.width * 3) ≤ h.height * (h.width * 3) :=
      Nat.mul_le_mul_right (k := (h.width * 3)) (by omega)
    omega
  have hout1' : (y + 1) * (h.width * 3) ≤ obl.length :=
    Nat.le_trans (Nat.mul_le_mul_right (k := (h.width * 3)) (by omega)) hout
  have houtP : (y + 1) * h.width * 3 ≤ (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))).length := by
    rw [List.length_append, List.length_drop, hAblen]
    have h1 : (y + 1) * (h.width * 3) = y * (h.width * 3) + h.width * 3 := by
      rw [Nat.add_mul, Nat.one_mul]
    have h2 : (y + 1) * h.width * 3 = (y + 1) * (h.width * 3) := Nat.mul_assoc (y + 1) h.width 3
    rw [h2, h1]
    omega
  have hlenP : (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))).length < 2 ^ 64 := by
    rw [List.length_append, List.length_drop, hAblen]
    omega
  have hsrcP : ∀ i, 0 ≤ i → i < h.width → h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + i < d.length :=
    fun i _ hi => hsrc y i hylt hi
  have hpalP : ∀ i, 0 ≤ i → i < h.width → h.paletteOffset + byteAt d (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + i) * 4 + 3 ≤ d.length :=
    fun i _ hi => hpal y i hylt hi
  have hidxP : ∀ i, 0 ≤ i → i < h.width → byteAt d (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + i) < h.paletteEntries :=
    fun i _ hi => hidx y i hylt hi
  -- the inner block's take/drop pieces
  have htakeA : List.take (y * (h.width * 3)) (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))) = bmpRowsBytes d h y := by
    rw [show y * (h.width * 3) = (bmpRowsBytes d h y).length from hAblen.symm]
    exact List.take_append_length
  have dropB : List.drop ((y + 1) * (h.width * 3)) (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3)))
      = obl.drop ((y + 1) * (h.width * 3)) := by
    have hlenA : (bmpRowsBytes d h y).length = y * (h.width * 3) := hAblen
    have e : (y + 1) * (h.width * 3) = (bmpRowsBytes d h y).length + h.width * 3 := by
      rw [Nat.add_mul, Nat.one_mul, hlenA]
    rw [e, drop_append_length _ _ (h.width * 3), List.drop_drop,
      show (y * (h.width * 3)) + h.width * 3 = (bmpRowsBytes d h y).length + h.width * 3 from by rw [hlenA]]
  -- locals facts for the inner frame
  have h0_1 : s4.locals 0 = some (.ptr bd 0) := locals_upd_extract 6 (.int ⟨32, false⟩ 0) 0 (by decide : ¬ (0 : Nat) = 6)
    (locals_upd_extract 16 (.int ⟨64, false⟩ (y * h.width * 3)) 0 (by decide : ¬ (0 : Nat) = 16)
      (locals_upd_extract 15 (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) 0 (by decide : ¬ (0 : Nat) = 15)
        (locals_upd_extract 14 (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) 0 (by decide : ¬ (0 : Nat) = 14) hl0)))
  have h2_1 : s4.locals 2 = some (.ptr 3 0) := locals_upd_extract 6 (.int ⟨32, false⟩ 0) 2 (by decide : ¬ (2 : Nat) = 6)
    (locals_upd_extract 16 (.int ⟨64, false⟩ (y * h.width * 3)) 2 (by decide : ¬ (2 : Nat) = 16)
      (locals_upd_extract 15 (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) 2 (by decide : ¬ (2 : Nat) = 15)
        (locals_upd_extract 14 (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) 2 (by decide : ¬ (2 : Nat) = 14) hl2)))
  have h3_1 : s4.locals 3 = some (.ptr ob 0) := locals_upd_extract 6 (.int ⟨32, false⟩ 0) 3 (by decide : ¬ (3 : Nat) = 6)
    (locals_upd_extract 16 (.int ⟨64, false⟩ (y * h.width * 3)) 3 (by decide : ¬ (3 : Nat) = 16)
      (locals_upd_extract 15 (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) 3 (by decide : ¬ (3 : Nat) = 15)
        (locals_upd_extract 14 (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) 3 (by decide : ¬ (3 : Nat) = 14) hl3)))
  have h6_1 : s4.locals 6 = some (.int ⟨32, false⟩ 0) := by
    rw [show s4.locals = s3.locals.upd 6 (.int ⟨32, false⟩ 0) from rfl]
    rw [Locals.upd_same]
  have h9_1 : s4.locals 9 = some (.int ⟨64, false⟩ h.channels) := locals_upd_extract 6 (.int ⟨32, false⟩ 0) 9 (by decide : ¬ (9 : Nat) = 6)
    (locals_upd_extract 16 (.int ⟨64, false⟩ (y * h.width * 3)) 9 (by decide : ¬ (9 : Nat) = 16)
      (locals_upd_extract 15 (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) 9 (by decide : ¬ (9 : Nat) = 15)
        (locals_upd_extract 14 (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) 9 (by decide : ¬ (9 : Nat) = 14) hl9)))
  have h12_1 : s4.locals 12 = some (.int ⟨64, false⟩ h.paletteOffset) := locals_upd_extract 6 (.int ⟨32, false⟩ 0) 12 (by decide : ¬ (12 : Nat) = 6)
    (locals_upd_extract 16 (.int ⟨64, false⟩ (y * h.width * 3)) 12 (by decide : ¬ (12 : Nat) = 16)
      (locals_upd_extract 15 (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) 12 (by decide : ¬ (12 : Nat) = 15)
        (locals_upd_extract 14 (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) 12 (by decide : ¬ (12 : Nat) = 14) hl12)))
  have h13_1 : s4.locals 13 = some (.int ⟨64, false⟩ h.paletteEntries) := locals_upd_extract 6 (.int ⟨32, false⟩ 0) 13 (by decide : ¬ (13 : Nat) = 6)
    (locals_upd_extract 16 (.int ⟨64, false⟩ (y * h.width * 3)) 13 (by decide : ¬ (13 : Nat) = 16)
      (locals_upd_extract 15 (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) 13 (by decide : ¬ (13 : Nat) = 15)
        (locals_upd_extract 14 (.int ⟨64, false⟩ (if h.topDown = 1 then y else h.height - 1 - y)) 13 (by decide : ¬ (13 : Nat) = 14) hl13)))
  have h15_1 : s4.locals 15 = some (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) := by
    rw [show s4.locals = s3.locals.upd 6 (.int ⟨32, false⟩ 0) from rfl,
        show s3.locals = s2.locals.upd 16 (.int ⟨64, false⟩ (y * h.width * 3)) from rfl,
        show s2.locals = s1.locals.upd 15 (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (15 : Nat) = 6), Locals.upd_ne _ _ (by decide : ¬ (15 : Nat) = 16), Locals.upd_same]
  have h16_1 : s4.locals 16 = some (.int ⟨64, false⟩ (y * h.width * 3)) := by
    rw [show s4.locals = s3.locals.upd 6 (.int ⟨32, false⟩ 0) from rfl,
        show s3.locals = s2.locals.upd 16 (.int ⟨64, false⟩ (y * h.width * 3)) from rfl]
    rw [Locals.upd_ne _ _ (by decide : ¬ (16 : Nat) = 6), Locals.upd_same]
  -- locals 5 for the inner call
  have h5_3 : s4.locals 5 = some (.int ⟨32, false⟩ y) :=
    locals_upd_extract 6 (.int ⟨32, false⟩ 0) 5 (by decide : ¬ (5 : Nat) = 6) h5_2
  have hmem_inner : s4.mem ob = some (bmpRowsBytes d h y ++ rowOut d h y 0 ++ (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))).drop (y * h.width * 3 + 0 * 3)) := by
    have r0 : rowOut d h y 0 = [] := rfl
    have e : y * h.width * 3 + 0 * 3 = y * (h.width * 3) := by
      rw [Nat.zero_mul, Nat.add_zero, Nat.mul_assoc]
    have hlenA : (bmpRowsBytes d h y).length = y * (h.width * 3) := hAblen
    rw [r0, List.append_nil]
    rw [e]
    have dropA : List.drop (y * (h.width * 3)) (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3)))
        = List.drop 0 (obl.drop (y * (h.width * 3))) := by
      rw [show y * (h.width * 3) = (bmpRowsBytes d h y).length from hAblen.symm]
      exact drop_append_length _ _ 0
    show ((s.mem) (ob)) = some _
    rw [show s.mem ob = bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3)) from smem]
    rw [dropA]
    rfl

  have hFrame : ∀ (k : Stmt) (sK : State) (o : Outcome),
      ExS Gen.prog s4 k o sK →
      ExS Gen.prog s
        (.seq (.set 14 (.cond (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 2) 43)))
            (.cast ⟨64, false⟩ (.var 5))
            (.bin .sub (some ⟨64, false⟩) (.bin .sub (some ⟨64, false⟩) (.var 8)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))) (.cast ⟨64, false⟩ (.var 5)))))
          (.seq (.set 15 (.bin .add (some ⟨64, false⟩) (.var 11)
              (.bin .mul (some ⟨64, false⟩) (.var 14) (.var 10))))
            (.seq (.set 16 (.bin .mul (some ⟨64, false⟩)
                (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5)) (.var 7))
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
              (.seq (.set 6 (.const (.int ⟨32, false⟩ 0))) k)))) o sK := by
    intro k sK o hK
    exact ExS.seq hSet14 (ExS.seq hSet15 (ExS.seq hSet16 (ExS.seq hSet6 hK)))
  refine ⟨s4, hFrame, h0_1, h2_1, h3_1, h5_3, h6_1, h7_1, hl8, h9_1, hl10, hl11,
    h12_1, h13_1, h15_1, h16_1, hmem_inner, hbdP, hbdP2, ?_⟩
  show s4.ro = false
  rw [show s4.ro = s.ro from rfl]
  exact hros

end NANO.C.Proofs
