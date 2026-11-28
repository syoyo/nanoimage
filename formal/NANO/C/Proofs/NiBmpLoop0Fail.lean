/-
  First-failure induction for the BMP 8-bit inner row loop.

  Uses the extracted successful step (`ni_bmp_loop0_step_ok_exs`) while the
  scan position is before the first bad pixel, then the failing step
  (`ni_bmp_loop0_fail_step_exs`) at that pixel.
-/
import NANO.C.Proofs.NiBmpLoop0Step

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

theorem ni_bmp_loop0_iter_fail (m : Mem) (d obl : List UInt8) (bd ob : Nat)
    (hm : m bd = some d) (hd : d.length < 2 ^ 64)
    (hob : m ob = some obl) (hd0 : bd ≠ ob) (ho2 : 3 ≠ ob) (bd2 : 3 ≠ bd)
    (info : List UInt8) (hinfo : m 3 = some info) (h48 : info.length = 48)
    (h : BmpInfo) (hbc : h.bitCount = 8)
    (hw : (info.drop 24).take 4 = encodeLE 4 h.width) (hwv : h.width < 4294967296)
    (y : Nat) (hout : (y + 1) * h.width * 3 ≤ obl.length) (hlen : obl.length < 2 ^ 64)
    (hy : y < h.height)
    (hok_rows : ∀ yy i, yy < y → i < h.width → ∃ bs, bmpPixel d h yy i = .ok bs)
    (x0 : Nat) (hx0 : x0 < h.width)
    (hpreRow : ∀ i, i < x0 → ∃ bs, bmpPixel d h y i = .ok bs)
    (hbad : bmpPixel d h y x0 = .error 11)
    (ro : Bool) (hro : ro = false) :
    ∀ (n x : Nat) (s : State), x0 - x = n → x ≤ x0 →
      (hsrc : ∀ i, x ≤ i → i < h.width → h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + i < d.length) →
      (hpal : ∀ i, x ≤ i → i < h.width → h.paletteOffset + byteAt d (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + i) * 4 + 3 ≤ d.length) →
      (hidx : ∀ i, x ≤ i → i < h.width → byteAt d (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + i) < h.paletteEntries) →
      s.locals 0 = some (.ptr bd 0) →
      s.locals 2 = some (.ptr 3 0) →
      s.locals 3 = some (.ptr ob 0) →
      s.locals 5 = some (.int ⟨32, false⟩ y) →
      s.locals 6 = some (.int ⟨32, false⟩ x) →
      s.locals 12 = some (.int ⟨64, false⟩ h.paletteOffset) →
      s.locals 13 = some (.int ⟨64, false⟩ h.paletteEntries) →
      s.locals 15 = some (.int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) →
      s.locals 16 = some (.int ⟨64, false⟩ (y * h.width * 3)) →
      s.ro = false →
      s.mem ob = some (bmpRowsBytes d h y ++ rowOut d h y x ++ obl.drop ((y * h.width + x) * 3)) →
      s.mem bd = some d →
      s.mem 3 = some info →
      ∃ s', ExS Gen.prog s Gen.ni_bmp_decode_into_loop0 (.ret (some (.int ⟨32, true⟩ 11))) s' := by
  intro n
  induction n with
  | zero =>
      intro x s hd0x hxle hsrc hpal hidx hl0 hl2 hl3 hl5 hl6 hl12 hl13 hl15 hl16 hros smem hmem2 smem2
      have hxeq : x = x0 := by omega
      subst x0
      have hge : h.paletteEntries ≤ byteAt d (h.pixelOffset +
          (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + x) :=
        (bmpPixel_8bit_error d h y x hbc).mp hbad
      have hx1 : x + 1 ≤ h.width := by omega
      have hmul : (x + 1) * 3 ≤ h.width * 3 := Nat.mul_le_mul_right 3 hx1
      have hsum : y * h.width * 3 + x * 3 + 3 = y * h.width * 3 + (x + 1) * 3 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have e1 : (y + 1) * h.width = y * h.width + h.width := by
        rw [Nat.add_mul, Nat.one_mul]
      have e2 : (y * h.width + h.width) * 3 = y * h.width * 3 + h.width * 3 :=
        Nat.add_mul _ _ _
      have hout' : y * h.width * 3 + (x + 1) * 3 ≤ (y + 1) * h.width * 3 := by
        rw [e1, e2]
        exact Nat.add_le_add_left hmul _
      have hbound : y * h.width * 3 + x * 3 + 3 < 2 ^ 64 := by
        rw [hsum]
        exact Nat.lt_of_le_of_lt (Nat.le_trans hout' hout) hlen
      obtain ⟨s', hBody⟩ :=
        ni_bmp_loop0_fail_step_exs s.mem d
          (bmpRowsBytes d h y ++ rowOut d h y x ++ obl.drop ((y * h.width + x) * 3))
          info bd ob hmem2 hd smem smem2 h48 h hbc hw hwv y x hx0
          hbound (hsrc x (by omega) hx0) hge hd0 ho2 s
          hl0 hl2 hl3 hl5 hl6 hl12 hl13 hl15 hl16 hros smem hmem2 smem2
      refine ⟨s', ?_⟩
      rw [show Gen.ni_bmp_decode_into_loop0 =
        .loop bmpLoop0Body
          (.set 6 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
            (.cast ⟨32, false⟩ (.var 6)) (.const (.int ⟨32, false⟩ 1))))) from rfl]
      exact ExS.loop_ret hBody
  | succ k ih =>
      intro x s hd0x hxle hsrc hpal hidx hl0 hl2 hl3 hl5 hl6 hl12 hl13 hl15 hl16 hros smem hmem2 smem2
      have hxlt : x < x0 := by omega
      have hxw : x < h.width := by omega
      have hx1 : x + 1 ≤ h.width := by omega
      have hmul : (x + 1) * 3 ≤ h.width * 3 := Nat.mul_le_mul_right 3 hx1
      have hsum : y * h.width * 3 + x * 3 + 3 = y * h.width * 3 + (x + 1) * 3 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have e1 : (y + 1) * h.width = y * h.width + h.width := by
        rw [Nat.add_mul, Nat.one_mul]
      have e2 : (y * h.width + h.width) * 3 = y * h.width * 3 + h.width * 3 :=
        Nat.add_mul _ _ _
      have hout' : y * h.width * 3 + (x + 1) * 3 ≤ (y + 1) * h.width * 3 := by
        rw [e1, e2]
        exact Nat.add_le_add_left hmul _
      have hbound : y * h.width * 3 + x * 3 + 3 < 2 ^ 64 := by
        rw [hsum]
        exact Nat.lt_of_le_of_lt (Nat.le_trans hout' hout) hlen
      obtain ⟨s2, s3, hBody, hSet6, hl0_3, hl2_3, hl3_3, h5_3, hl6_3, hl12_3,
        hl13_3, hl15_3, hl16_3, hMem3, hMem3bd, hMem3_2, hro3⟩ :=
        ni_bmp_loop0_step_ok_exs m d obl bd ob hm hd hob hd0 ho2 bd2 info hinfo h48
          h hbc hw hwv y x hy hxw hout hlen
          (fun i hi => hpreRow i (by omega)) hok_rows ro hro s hsrc hpal hidx
          hl0 hl2 hl3 hl5 hl6 hl12 hl13 hl15 hl16 hros smem hmem2 smem2
      obtain ⟨s', hrec⟩ :=
        ih (x + 1) s3 (by omega) (by omega)
          (fun i hi hlt => hsrc i (by omega) hlt)
          (fun i hi hlt => hpal i (by omega) hlt)
          (fun i hi hlt => hidx i (by omega) hlt)
          hl0_3 hl2_3 hl3_3 h5_3 hl6_3 hl12_3 hl13_3 hl15_3 hl16_3 hro3
          hMem3 hMem3bd hMem3_2
      refine ⟨s', ?_⟩
      rw [show Gen.ni_bmp_decode_into_loop0 =
        .loop bmpLoop0Body
          (.set 6 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
            (.cast ⟨32, false⟩ (.var 6)) (.const (.int ⟨32, false⟩ 1))))) from rfl]
      exact ExS.loop_next hBody (Or.inl rfl) hSet6 hrec

end NANO.C.Proofs
