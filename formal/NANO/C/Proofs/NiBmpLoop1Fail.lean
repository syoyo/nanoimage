/-
  First-failure propagation through the BMP 8-bit outer row loop (loop1).
-/
import NANO.C.Proofs.NiBmpLoop1FailStep

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

theorem ni_bmp_loop1_iter_fail (m : Mem) (d obl : List UInt8) (bd ob : Nat)
    (hm : m bd = some d) (hd : d.length < 2 ^ 64)
    (hob : m ob = some obl) (hd0 : bd ≠ ob) (ho2 : 3 ≠ ob) (bd2 : 3 ≠ bd)
    (info : List UInt8) (hinfo : m 3 = some info) (h48 : info.length = 48)
    (h : BmpInfo) (hbc : h.bitCount = 8)
    (hw : (info.drop 24).take 4 = encodeLE 4 h.width) (hwv : h.width < 4294967296)
    (hht : (info.drop 28).take 4 = encodeLE 4 h.height) (hhtwv : h.height < 4294967296)
    (htop : (info.drop 43).take 1 = encodeLE 1 h.topDown) (htopd : h.topDown = 0 ∨ h.topDown = 1)
    (hout : h.height * (h.width * 3) ≤ obl.length)
    (hlen : obl.length < 2 ^ 64)
    (hsrc : ∀ yy i, yy < h.height → i < h.width → h.pixelOffset + (if h.topDown = 1 then yy else h.height - 1 - yy) * h.rowStride + i < d.length)
    (hpal : ∀ yy i, yy < h.height → i < h.width → h.paletteOffset + byteAt d (h.pixelOffset + (if h.topDown = 1 then yy else h.height - 1 - yy) * h.rowStride + i) * 4 + 3 ≤ d.length)
    (hidx : ∀ yy i, yy < h.height → i < h.width → byteAt d (h.pixelOffset + (if h.topDown = 1 then yy else h.height - 1 - yy) * h.rowStride + i) < h.paletteEntries)
    (hwidth : 1 ≤ h.width)
    (y0 : Nat) (hy0 : y0 < h.height)
    (hpreRows : ∀ yy i, yy < y0 → i < h.width → ∃ bs, bmpPixel d h yy i = .ok bs)
    (x0 : Nat) (hx0 : x0 < h.width)
    (hpreRow : ∀ i, i < x0 → ∃ bs, bmpPixel d h y0 i = .ok bs)
    (hbad : bmpPixel d h y0 x0 = .error 11)
    (ro : Bool) (hro : ro = false) :
    ∀ (n y : Nat) (s : State), y0 - y = n → y ≤ y0 →
      s.locals 0 = some (.ptr bd 0) →
      s.locals 2 = some (.ptr 3 0) →
      s.locals 3 = some (.ptr ob 0) →
      s.locals 5 = some (.int ⟨32, false⟩ y) →
      s.locals 7 = some (.int ⟨64, false⟩ h.width) →
      s.locals 8 = some (.int ⟨64, false⟩ h.height) →
      s.locals 9 = some (.int ⟨64, false⟩ h.channels) →
      s.locals 10 = some (.int ⟨64, false⟩ h.rowStride) →
      s.locals 11 = some (.int ⟨64, false⟩ h.pixelOffset) →
      s.locals 12 = some (.int ⟨64, false⟩ h.paletteOffset) →
      s.locals 13 = some (.int ⟨64, false⟩ h.paletteEntries) →
      s.ro = false →
      s.mem ob = some (bmpRowsBytes d h y ++ obl.drop (y * (h.width * 3))) →
      s.mem bd = some d →
      s.mem 3 = some info →
      ∃ s', ExS Gen.prog s Gen.ni_bmp_decode_into_loop1 (.ret (some (.int ⟨32, true⟩ 11))) s' := by
  intro n
  induction n with
  | zero =>
      intro y s hd0y hyle hl0 hl2 hl3 hl5 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hros smem hmem2 smem2
      have hyeq : y = y0 := by omega
      subst y0
      obtain ⟨s', hBody⟩ :=
        ni_bmp_loop1_step_fail_exs m d obl bd ob hm hd hob hd0 ho2 bd2 info hinfo h48 h hbc
          hw hwv hht hhtwv htop htopd hout hlen y hy0 hsrc hpal hidx hpreRows hwidth
          x0 hx0 hpreRow hbad ro hro s hl0 hl2 hl3 hl5 hl7 hl8 hl9 hl10 hl11 hl12 hl13
          hros smem hmem2 smem2
      refine ⟨s', ?_⟩
      unfold Gen.ni_bmp_decode_into_loop1
      exact ExS.loop_ret hBody
  | succ k ih =>
      intro y s hd0y hyle hl0 hl2 hl3 hl5 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hros smem hmem2 smem2
      have hylt : y < y0 := by omega
      have hyh : y < h.height := by omega
      obtain ⟨sI, s5, hBody, hSet5, h0_5, h2_5, h3_5, h5_5, h7_5, h8_5, h9_5, h10_5,
        h11_5, h12_5, h13_5, hMem5, hMem5bd, hMem5_2, hro5⟩ :=
        ni_bmp_loop1_step_ok_exs m d obl bd ob hm hd hob hd0 ho2 bd2 info hinfo h48 h hbc
          hw hwv hht hhtwv htop htopd hout hlen y hyh hsrc hpal hidx
          (fun yy i hyy hi => hpreRows yy i (by omega) hi) hwidth
          (fun i hi => hpreRows y i (by omega) hi) ro hro s
          hl0 hl2 hl3 hl5 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hros smem hmem2 smem2
      obtain ⟨s', hrec⟩ :=
        ih (y + 1) s5 (by omega) (by omega) h0_5 h2_5 h3_5 h5_5 h7_5 h8_5 h9_5
          h10_5 h11_5 h12_5 h13_5 hro5 hMem5 hMem5bd hMem5_2
      refine ⟨s', ?_⟩
      unfold Gen.ni_bmp_decode_into_loop1
      exact ExS.loop_next hBody (Or.inl rfl) hSet5 hrec

end NANO.C.Proofs
