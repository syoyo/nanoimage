/-
  One failing iteration of the BMP 8-bit inner row loop.

  When the indexed-pixel helper returns 11 (palette index out of range), the
  generated body returns 11 immediately after the call. This is the step lemma
  the first-failure loop induction will consume.
-/
import NANO.C.Proofs.NiBmpLoop

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- The body of `Gen.ni_bmp_decode_into_loop0`. -/
def bmpLoop0Body : Stmt :=
  .ite (.bin .lt (some ⟨32, false⟩) (.var 6) (.load (.int ⟨32, false⟩) (.field (.var 2) 24)))
    (.seq (.set 18 (.bin .add (some ⟨64, false⟩) (.var 16)
        (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 6))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))))
      (.seq (.call (some 17) 19 [(.var 0), (.var 3), (.var 15),
          (.cast ⟨64, false⟩ (.var 6)), (.var 18), (.var 12), (.var 13), (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 15) (.cast ⟨64, false⟩ (.var 6))) (.const (.int ⟨64, false⟩ 1)))])
        (.ite (.bin .ne (some ⟨32, true⟩) (.var 17) (.const (.int ⟨32, true⟩ 0)))
          (.ret (some (.var 17))) .skip)))
    .brk

theorem ni_bmp_loop0_fail_step_exs
    (m : Mem) (d obl info : List UInt8) (bd ob : Nat)
    (hm : m bd = some d) (hd : d.length < 2 ^ 64)
    (hob : m ob = some obl) (hinfo : m 3 = some info) (h48 : info.length = 48)
    (h : BmpInfo) (hbc : h.bitCount = 8)
    (hw : (info.drop 24).take 4 = encodeLE 4 h.width) (hwv : h.width < 4294967296)
    (y x : Nat) (hx : x < h.width)
    (hbound : y * h.width * 3 + x * 3 + 3 < 2 ^ 64)
    (hs : h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + x < d.length)
    (hge : h.paletteEntries ≤ byteAt d (h.pixelOffset +
      (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + x))
    (hd0 : bd ≠ ob) (ho2 : 3 ≠ ob)
    (s : State)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl2 : s.locals 2 = some (.ptr 3 0))
    (hl3 : s.locals 3 = some (.ptr ob 0))
    (hl5 : s.locals 5 = some (.int ⟨32, false⟩ y))
    (hl6 : s.locals 6 = some (.int ⟨32, false⟩ x))
    (hl12 : s.locals 12 = some (.int ⟨64, false⟩ h.paletteOffset))
    (hl13 : s.locals 13 = some (.int ⟨64, false⟩ h.paletteEntries))
    (hl15 : s.locals 15 = some (.int ⟨64, false⟩ (h.pixelOffset +
      (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)))
    (hl16 : s.locals 16 = some (.int ⟨64, false⟩ (y * h.width * 3)))
    (hro : s.ro = false)
    (smem : s.mem ob = some obl) (hmem2 : s.mem bd = some d) (smem2 : s.mem 3 = some info) :
    ∃ s', ExS Gen.prog s bmpLoop0Body (.ret (some (.int ⟨32, true⟩ 11))) s' := by
  have truthy_true : truthy (boolVal true) = .ok true := truthy_boolVal true
  -- guard
  have hField : EvE Gen.prog s (.field (.var 2) 24) (.ptr 3 24) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok smem2 (by omega))
  have hLoad : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 2) 24))
      (.int ⟨32, false⟩ h.width) :=
    EvE.load hField (load_u32_field s.mem 3 info smem2 h48 24 (by omega) h.width hw hwv)
  have hCond : EvE Gen.prog s
      (.bin .lt (some ⟨32, false⟩) (.var 6) (.load (.int ⟨32, false⟩) (.field (.var 2) 24)))
      (boolVal true) := by
    have hdec : decide (x < h.width) = true := decide_eq_true hx
    exact EvE.bin (EvE.var hl6) hLoad (by rw [bin_u32_lt, hdec])
  -- dst := row base + x * 3
  have hCastX : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ x) = .ok (.int ⟨64, false⟩ x) :=
    u32_u64_cast x (by omega)
  have hMul : EvE Gen.prog s
      (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 6))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
      (.int ⟨64, false⟩ (x * 3)) :=
    EvE.bin (EvE.cast (EvE.var hl6) hCastX)
      (EvE.cast (EvE.const _) (u32_u64_cast 3 (by omega))) (bin_u64_mul x 3 (by omega))
  have hAdd : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 16)
        (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 6))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
      (.int ⟨64, false⟩ (y * h.width * 3 + x * 3)) :=
    EvE.bin (EvE.var hl16) hMul (bin_u64_add (y * h.width * 3) (x * 3) (by omega))
  have hSet18 : ExS Gen.prog s
      (.set 18 (.bin .add (some ⟨64, false⟩) (.var 16)
        (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 6))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))))
      .normal { s with locals := s.locals.upd 18 (.int ⟨64, false⟩ (y * h.width * 3 + x * 3)) } :=
    ExS.set hAdd
  let s1 : State := { s with locals := s.locals.upd 18 (.int ⟨64, false⟩ (y * h.width * 3 + x * 3)) }
  -- call the indexed-pixel helper; it returns 11
  have h0_1 : s1.locals 0 = some (.ptr bd 0) :=
    locals_upd_extract 18 (.int ⟨64, false⟩ (y * h.width * 3 + x * 3)) 0 (by decide) hl0
  have h2_1 : s1.locals 2 = some (.ptr 3 0) :=
    locals_upd_extract 18 (.int ⟨64, false⟩ (y * h.width * 3 + x * 3)) 2 (by decide) hl2
  have h3_1 : s1.locals 3 = some (.ptr ob 0) :=
    locals_upd_extract 18 (.int ⟨64, false⟩ (y * h.width * 3 + x * 3)) 3 (by decide) hl3
  have h6_1 : s1.locals 6 = some (.int ⟨32, false⟩ x) :=
    locals_upd_extract 18 (.int ⟨64, false⟩ (y * h.width * 3 + x * 3)) 6 (by decide) hl6
  have h12_1 : s1.locals 12 = some (.int ⟨64, false⟩ h.paletteOffset) :=
    locals_upd_extract 18 (.int ⟨64, false⟩ (y * h.width * 3 + x * 3)) 12 (by decide) hl12
  have h13_1 : s1.locals 13 = some (.int ⟨64, false⟩ h.paletteEntries) :=
    locals_upd_extract 18 (.int ⟨64, false⟩ (y * h.width * 3 + x * 3)) 13 (by decide) hl13
  have h15_1 : s1.locals 15 = some (.int ⟨64, false⟩ (h.pixelOffset +
      (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)) :=
    locals_upd_extract 18 (.int ⟨64, false⟩ (y * h.width * 3 + x * 3)) 15 (by decide) hl15
  have h18_1 : s1.locals 18 = some (.int ⟨64, false⟩ (y * h.width * 3 + x * 3)) := by
    simp [s1]
  have hmemS1 : s1.mem = s.mem := rfl
  have hCallArgs : EvArgs Gen.prog s1
      [(.var 0), (.var 3), (.var 15), (.cast ⟨64, false⟩ (.var 6)), (.var 18), (.var 12), (.var 13), (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 15) (.cast ⟨64, false⟩ (.var 6))) (.const (.int ⟨64, false⟩ 1)))]
      [.ptr bd 0, .ptr ob 0, .int ⟨64, false⟩ (h.pixelOffset +
          (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride),
       .int ⟨64, false⟩ x, .int ⟨64, false⟩ (y * h.width * 3 + x * 3),
       .int ⟨64, false⟩ h.paletteOffset, .int ⟨64, false⟩ h.paletteEntries, .int ⟨64, false⟩ (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride + x + 1)] := by
    refine EvArgs.cons (EvE.var h0_1) (EvArgs.cons (EvE.var h3_1)
      (EvArgs.cons (EvE.var h15_1) (EvArgs.cons (EvE.cast (EvE.var h6_1)
        (u32_u64_cast x (by omega))) (EvArgs.cons (EvE.var h18_1)
        (EvArgs.cons (EvE.var h12_1) (EvArgs.cons (EvE.var h13_1) (EvArgs.cons (EvE.bin (EvE.bin (EvE.var h15_1) (EvE.cast (EvE.var h6_1) (u32_u64_cast x (by omega))) (bin_u64_add _ _ (by omega))) (EvE.const _) (bin_u64_add _ _ (by omega))) EvArgs.nil)))))))
  obtain ⟨sP, hPixBody, hPixMem, hPixOb, hPixBd, hPix3⟩ :=
    ni_bmp_decode_indexed_pixel_err_exs s1.mem d obl bd ob
      (by simpa [hmemS1] using hmem2) hd
      (by simpa [hmemS1] using smem)
      (h.pixelOffset + (if h.topDown = 1 then y else h.height - 1 - y) * h.rowStride)
      x (y * h.width * 3 + x * 3) h.paletteOffset h.paletteEntries
      hd0 ho2 hs hge s1.ro (by simpa [s1] using hro)
  let s2 : State :=
    { s1 with locals := s1.locals.upd 17 (.int ⟨32, true⟩ 11), mem := sP.mem, ro := s1.ro }
  have hCall : ExS Gen.prog s1
      (.call (some 17) 19 [(.var 0), (.var 3), (.var 15),
        (.cast ⟨64, false⟩ (.var 6)), (.var 18), (.var 12), (.var 13), (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 15) (.cast ⟨64, false⟩ (.var 6))) (.const (.int ⟨64, false⟩ 1)))]) .normal s2 := by
    have hc := ExS.call_dst (d := 17) (s' := sP) (v := .int ⟨32, true⟩ 11) hCallArgs
      (show Gen.prog 19 = some Gen.ni_bmp_decode_indexed_pixel from rfl)
      (show Gen.ni_bmp_decode_indexed_pixel.params.length = 8 from rfl)
      (by simpa [Gen.ni_bmp_decode_indexed_pixel] using hPixBody)
    simpa [s2, s1] using hc
  -- the error gate returns 11
  have h17 : s2.locals 17 = some (.int ⟨32, true⟩ 11) := by simp [s2]
  have hne : EvE Gen.prog s2
      (.bin .ne (some ⟨32, true⟩) (.var 17) (.const (.int ⟨32, true⟩ 0))) (boolVal true) := by
    have h : EvE Gen.prog s2
        (.bin .ne (some ⟨32, true⟩) (.var 17) (.const (.int ⟨32, true⟩ 0)))
        (boolVal (decide (IntTy.toInt ⟨32, true⟩ 11 ≠ IntTy.toInt ⟨32, true⟩ 0))) :=
      EvE.bin (p := Gen.prog) (EvE.var h17) (EvE.const (v := .int ⟨32, true⟩ 0)) (bin_i32_ne 11 0)
    have hd : (!decide (IntTy.toInt ⟨32, true⟩ 11 = IntTy.toInt ⟨32, true⟩ 0)) = true := by decide
    simpa [hd] using h
  have hRet : ExS Gen.prog s2
      (.ite (.bin .ne (some ⟨32, true⟩) (.var 17) (.const (.int ⟨32, true⟩ 0)))
        (.ret (some (.var 17))) .skip)
      (.ret (some (.int ⟨32, true⟩ 11))) s2 :=
    ExS.ite hne truthy_true (ExS.ret (EvE.var h17))
  refine ⟨s2, ?_⟩
  dsimp [bmpLoop0Body]
  exact ExS.ite hCond truthy_true (ExS.seq hSet18 (ExS.seq hCall hRet))

end NANO.C.Proofs
