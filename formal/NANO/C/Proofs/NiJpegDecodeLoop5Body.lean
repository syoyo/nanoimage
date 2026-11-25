/-
  Concrete proof of the body of loop 5 (the MCU-column pixel loop) of
  `ni_jpeg_decode_into`.  The pixel sampling loop 4 is still supplied as an
  explicit ExS hypothesis (its own step hypothesis is abstract); everything
  after it -- the channel test, the YCbCr fixed-point arithmetic, the three
  `ni_clamp_u8` stores and the corresponding spec-side output bytes -- is
  proved here using `NiJpegColor.lean`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiJpegColor
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeOutputLoops
import NANO.C.Proofs.NiJpegDecodeLoop4
import NANO.C.Proofs.NiJpegDecodeLoop5

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Small evaluation helpers -/

theorem loop5_ev_const0 (s : State) :
    EvE Gen.prog s (.const (.int i32 0)) (.int i32 0) :=
  EvE.const (p := Gen.prog) (s := s) (v := .int i32 0)

theorem loop5_ev_const1 (s : State) :
    EvE Gen.prog s (.const (.int i32 1)) (.int i32 1) :=
  EvE.const (p := Gen.prog) (s := s) (v := .int i32 1)

theorem loop5_ev_const_u32_zero (s : State) :
    EvE Gen.prog s (.const (.int u32 0)) (.int u32 0) :=
  EvE.const (p := Gen.prog) (s := s) (v := .int u32 0)

theorem loop5_ev_const_u32_one (s : State) :
    EvE Gen.prog s (.const (.int u32 1)) (.int u32 1) :=
  EvE.const (p := Gen.prog) (s := s) (v := .int u32 1)

theorem loop5_cast_u8_u32 {n : Nat} (hn : n < 4294967296) :
    evalCast u32 (.int u8 n) = .ok (.int u32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hn]

theorem loop5_cast_u8_i32 {n : Nat} (hn : n < 4294967296) :
    evalCast i32 (.int u8 n) = .ok (.int i32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hn]

theorem loop5_cast_u32_i32 {n : Nat} (hn : n < 2147483648) :
    evalCast i32 (.int u32 n) = .ok (.int i32 n) := by
  unfold evalCast IntTy.wrap IntTy.toInt IntTy.modulus IntTy.width
  simp [IntTy.signed, show n < 4294967296 by omega,
    Nat.mod_eq_of_lt (by omega : n < 4294967296)]

theorem loop5_wrap_i32_of_nat {n : Nat} (hn : n < 2147483648) :
    IntTy.wrap i32 (n : Int) = n := by
  unfold IntTy.wrap
  rw [show (i32 : IntTy).modulus = 4294967296 from rfl]
  change ((n : Int) % 4294967296).toNat = n
  rw [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ n) (by omega : (n : Int) < 4294967296)]
  rfl

/-! ### Byte patches and the spec-side pixel writes -/

theorem patch_one_eq_set (out : List UInt8) (addr : Nat) (r : UInt8)
    (h0 : addr < out.length) :
    out.take addr ++ [r] ++ out.drop (addr + 1) = out.set addr r := by
  induction out generalizing addr with
  | nil => simp at h0
  | cons x xs ih =>
      cases addr with
      | zero => simp
      | succ a =>
          have h0' : a < xs.length := by simpa using h0
          simpa using ih a h0'

theorem jbrPatch_three_eq_pixel_sets (out : List UInt8) (addr : Nat) (r g b : UInt8)
    (h0 : addr < out.length) (h1 : addr + 1 < out.length) (h2 : addr + 2 < out.length) :
    jbrPatch (jbrPatch (jbrPatch out addr [r]) (addr + 1) [g]) (addr + 2) [b] =
      ((out.set addr r).set (addr + 1) g).set (addr + 2) b := by
  simp only [jbrPatch, List.length_singleton]
  rw [patch_one_eq_set out addr r h0]
  have h1' : addr + 1 < (out.set addr r).length := by simpa using h1
  rw [patch_one_eq_set (out.set addr r) (addr + 1) g h1']
  have h2' : addr + 2 < ((out.set addr r).set (addr + 1) g).length := by simpa using h2
  rw [patch_one_eq_set ((out.set addr r).set (addr + 1) g) (addr + 2) b h2']

theorem jpeg_store_u8_at (m : Mem) (b off v : Nat) (blk : List UInt8) (hv : v < 256)
    (hm : m b = some blk) (ho : off + 1 ≤ blk.length) :
    store m (.int u8) (.ptr b off) (.int u8 v) =
      .ok (m.upd b (jbrPatch blk off [v.toUInt8])) := by
  have hbytes : u8.bytes = 1 := rfl
  have hlen : (encodeLE 1 v).length = 1 := encodeLE_length 1 v
  have henc : encodeLE 1 v = [v.toUInt8] := by
    simp [encodeLE, Nat.mod_eq_of_lt hv]
  simp [store, writeBytes, jbrPatch, hm, hbytes, hlen, henc, ho]

/-! ### Address helpers -/

theorem ev_jpeg_pixel_addr0 {s : State} {pyE strideE pxE : Expr}
    {py stride px : Nat}
    (hpy : EvE Gen.prog s pyE (.int u64 py))
    (hstride : EvE Gen.prog s strideE (.int u64 stride))
    (hpx : EvE Gen.prog s pxE (.int u64 px))
    (hmul1 : py * stride < 2 ^ 64)
    (hmul2 : px * 3 < 2 ^ 64)
    (hadd1 : py * stride + px * 3 < 2 ^ 64) :
    EvE Gen.prog s
      (.bin .add (some u64) (.bin .mul (some u64) pyE strideE)
        (.bin .mul (some u64) pxE (.cast u64 (.const (.int u32 3)))))
      (.int u64 (py * stride + px * 3)) := by
  have hc3 : EvE Gen.prog s (.cast u64 (.const (.int u32 3))) (.int u64 3) :=
    EvE.cast (EvE.const _) (u32_u64_cast 3 (by norm_num))
  have hm1 : EvE Gen.prog s (.bin .mul (some u64) pyE strideE)
      (.int u64 (py * stride)) := EvE.bin hpy hstride (bin_u64_mul py stride hmul1)
  have hm2 : EvE Gen.prog s
      (.bin .mul (some u64) pxE (.cast u64 (.const (.int u32 3)))) (.int u64 (px * 3)) :=
    EvE.bin hpx hc3 (bin_u64_mul px 3 hmul2)
  exact EvE.bin hm1 hm2 (bin_u64_add (py * stride) (px * 3) hadd1)

theorem ev_jpeg_index_out {s : State} {addrE : Expr} {outPtr addr : Nat}
    (hl3 : s.locals 3 = some (.ptr outPtr 0))
    (haddr : EvE Gen.prog s addrE (.int u64 addr))
    (blk : List UInt8) (hm : s.mem outPtr = some blk) (hle : addr ≤ blk.length) :
    EvE Gen.prog s (.index (.var 3) addrE 1) (.ptr outPtr addr) := by
  refine EvE.index (EvE.var hl3) haddr ?_
  simp [ptrAddN, hm, hle]

theorem loop5_output_addrs {s : State} {py stride px outPtr : Nat} {blk : List UInt8}
    (hl3 : s.locals 3 = some (.ptr outPtr 0))
    (hl42 : s.locals 42 = some (.int u64 py))
    (hl12 : s.locals 12 = some (.int u64 stride))
    (hl43 : s.locals 43 = some (.int u64 px))
    (hm : s.mem outPtr = some blk)
    (hle : py * stride + px * 3 + 2 < blk.length)
    (hmulpy : py * stride < 2 ^ 64) (hmulpx : px * 3 < 2 ^ 64)
    (haddbase : py * stride + px * 3 < 2 ^ 64)
    (hadd2 : py * stride + px * 3 + 2 < 2 ^ 64) :
    EvE Gen.prog s
      (.index (.var 3)
        (.bin .add (some u64) (.bin .mul (some u64) (.var 42) (.var 12))
          (.bin .mul (some u64) (.var 43) (.cast u64 (.const (.int u32 3))))) 1)
      (.ptr outPtr (py * stride + px * 3)) ∧
    EvE Gen.prog s
      (.index (.var 3)
        (.bin .add (some u64)
          (.bin .add (some u64) (.bin .mul (some u64) (.var 42) (.var 12))
            (.bin .mul (some u64) (.var 43) (.cast u64 (.const (.int u32 3)))))
          (.cast u64 (.const (.int u32 1)))) 1)
      (.ptr outPtr (py * stride + px * 3 + 1)) ∧
    EvE Gen.prog s
      (.index (.var 3)
        (.bin .add (some u64)
          (.bin .add (some u64) (.bin .mul (some u64) (.var 42) (.var 12))
            (.bin .mul (some u64) (.var 43) (.cast u64 (.const (.int u32 3)))))
          (.cast u64 (.const (.int u32 2)))) 1)
      (.ptr outPtr (py * stride + px * 3 + 2)) := by
  have ha0 : EvE Gen.prog s
      (.bin .add (some u64) (.bin .mul (some u64) (.var 42) (.var 12))
        (.bin .mul (some u64) (.var 43) (.cast u64 (.const (.int u32 3)))))
      (.int u64 (py * stride + px * 3)) :=
    ev_jpeg_pixel_addr0 (EvE.var hl42) (EvE.var hl12) (EvE.var hl43)
      hmulpy hmulpx haddbase
  have ha1 : EvE Gen.prog s
      (.bin .add (some u64)
        (.bin .add (some u64) (.bin .mul (some u64) (.var 42) (.var 12))
          (.bin .mul (some u64) (.var 43) (.cast u64 (.const (.int u32 3)))))
        (.cast u64 (.const (.int u32 1))))
      (.int u64 (py * stride + px * 3 + 1)) :=
    ev_jpeg_pixel_addr (EvE.var hl42) (EvE.var hl12) (EvE.var hl43)
      (by norm_num) hmulpy hmulpx haddbase (by omega)
  have ha2 : EvE Gen.prog s
      (.bin .add (some u64)
        (.bin .add (some u64) (.bin .mul (some u64) (.var 42) (.var 12))
          (.bin .mul (some u64) (.var 43) (.cast u64 (.const (.int u32 3)))))
        (.cast u64 (.const (.int u32 2))))
      (.int u64 (py * stride + px * 3 + 2)) :=
    ev_jpeg_pixel_addr (EvE.var hl42) (EvE.var hl12) (EvE.var hl43)
      (by norm_num) hmulpy hmulpx haddbase hadd2
  exact ⟨ev_jpeg_index_out hl3 ha0 blk hm (by omega),
    ev_jpeg_index_out hl3 ha1 blk hm (by omega),
    ev_jpeg_index_out hl3 ha2 blk hm (by omega)⟩

theorem loop5_clamp_evs {s : State} {rr gg bb : Int}
    (hl59 : s.locals 59 = some (.int i32 (IntTy.wrap i32 rr)))
    (hl60 : s.locals 60 = some (.int i32 (IntTy.wrap i32 gg)))
    (hl61 : s.locals 61 = some (.int i32 (IntTy.wrap i32 bb)))
    (hrr1 : -2147483648 ≤ rr) (hrr2 : rr ≤ 2147483647)
    (hgg1 : -2147483648 ≤ gg) (hgg2 : gg ≤ 2147483647)
    (hbb1 : -2147483648 ≤ bb) (hbb2 : bb ≤ 2147483647) :
    EvE Gen.prog s (.call Gen.fid_ni_clamp_u8 [(.var 59)]) (.int u8 (jpegClamp rr).toNat) ∧
    EvE Gen.prog s (.call Gen.fid_ni_clamp_u8 [(.var 60)]) (.int u8 (jpegClamp gg).toNat) ∧
    EvE Gen.prog s (.call Gen.fid_ni_clamp_u8 [(.var 61)]) (.int u8 (jpegClamp bb).toNat) := by
  exact ⟨by simpa [Gen.fid_ni_clamp_u8] using
      (ev_clamp_i32_u8 (s := s) (a := .var 59) (z := rr) (EvE.var hl59) hrr1 hrr2),
    by simpa [Gen.fid_ni_clamp_u8] using
      (ev_clamp_i32_u8 (s := s) (a := .var 60) (z := gg) (EvE.var hl60) hgg1 hgg2),
    by simpa [Gen.fid_ni_clamp_u8] using
      (ev_clamp_i32_u8 (s := s) (a := .var 61) (z := bb) (EvE.var hl61) hbb1 hbb2)⟩

theorem loop5_cb_cr_evs {s : State} {s1 s2 : Nat} {cb cr : Int}
    (hl45 : s.locals 45 = some (.int u8 s1))
    (hl46 : s.locals 46 = some (.int u8 s2))
    (hs18 : s1 < 256) (hs28 : s2 < 256)
    (hs132 : s1 < 4294967296) (hs232 : s2 < 4294967296)
    (hcbdef : cb = (s1 : Int) - 128) (hcrdef : cr = (s2 : Int) - 128)
    (hcb1 : -2147483648 ≤ cb) (hcb2 : cb ≤ 2147483647)
    (hcr1 : -2147483648 ≤ cr) (hcr2 : cr ≤ 2147483647) :
    EvE Gen.prog s
      (.bin .sub (some i32) (.cast i32 (.var 45)) (.const (.int i32 128)))
      (.int i32 (IntTy.wrap i32 cb)) ∧
    EvE Gen.prog s
      (.bin .sub (some i32) (.cast i32 (.var 46)) (.const (.int i32 128)))
      (.int i32 (IntTy.wrap i32 cr)) := by
  have hconst128 : EvE Gen.prog s (.const (.int i32 128))
      (.int i32 (IntTy.wrap i32 (128 : Int))) := by
    have hw : IntTy.wrap i32 (128 : Int) = 128 := by
      simpa using loop5_wrap_i32_of_nat (by norm_num : 128 < 2147483648)
    simpa [hw] using (EvE.const (p := Gen.prog) (s := s) (v := .int i32 128))
  have he1 : EvE Gen.prog s (.cast i32 (.var 45)) (.int i32 (IntTy.wrap i32 (s1 : Int))) := by
    have hw : IntTy.wrap i32 (s1 : Int) = s1 := by
      simpa using loop5_wrap_i32_of_nat (by omega : s1 < 2147483648)
    simpa [hw] using (EvE.cast (EvE.var hl45) (loop5_cast_u8_i32 hs132))
  have he2 : EvE Gen.prog s (.cast i32 (.var 46)) (.int i32 (IntTy.wrap i32 (s2 : Int))) := by
    have hw : IntTy.wrap i32 (s2 : Int) = s2 := by
      simpa using loop5_wrap_i32_of_nat (by omega : s2 < 2147483648)
    simpa [hw] using (EvE.cast (EvE.var hl46) (loop5_cast_u8_i32 hs232))
  constructor
  · have h := ev_i32_sub_wrap he1 hconst128
      (by omega : -2147483648 ≤ (s1 : Int)) (by omega : (s1 : Int) ≤ 2147483647)
      (by omega : -2147483648 ≤ (128 : Int)) (by omega : (128 : Int) ≤ 2147483647)
      (by simpa [hcbdef] using hcb1) (by simpa [hcbdef] using hcb2)
    simpa [hcbdef] using h
  · have h := ev_i32_sub_wrap he2 hconst128
      (by omega : -2147483648 ≤ (s2 : Int)) (by omega : (s2 : Int) ≤ 2147483647)
      (by omega : -2147483648 ≤ (128 : Int)) (by omega : (128 : Int) ≤ 2147483647)
      (by simpa [hcrdef] using hcr1) (by simpa [hcrdef] using hcr2)
    simpa [hcrdef] using h

/-! ### Pre/post states -/

def loop5InitLocals (s : State) (px : Nat) : Locals :=
  ((((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)).upd 45 (.int u8 0)).upd 46 (.int u8 0))

def loop5PreLoop4 (s : State) (px : Nat) : State :=
  { s with locals := (loop5InitLocals s px).upd 21 (.int u8 0) }

def loop5BrkPost (s : State) (px : Nat) : State :=
  { s with locals := loop5InitLocals s px }

def jpegPixelSetBytes (out : List UInt8) (addr : Nat) (r g b : UInt8) : List UInt8 :=
  ((out.set addr r).set (addr + 1) g).set (addr + 2) b

def loop5ColorFinal (s4 : State) (outPtr addr : Nat) (outBlk : List UInt8)
    (yv cb cr rr gg bb : Int) : State :=
  { locals :=
      Locals.upd
        (Locals.upd
          (Locals.upd
            (Locals.upd
              (Locals.upd
                (Locals.upd s4.locals 56 (.int i32 (IntTy.wrap i32 yv)))
                57 (.int i32 (IntTy.wrap i32 cb)))
                58 (.int i32 (IntTy.wrap i32 cr)))
                59 (.int i32 (IntTy.wrap i32 rr)))
                60 (.int i32 (IntTy.wrap i32 gg)))
                61 (.int i32 (IntTy.wrap i32 bb)),
    mem := s4.mem.upd outPtr
      (jpegPixelSetBytes outBlk addr (jpegClamp rr) (jpegClamp gg) (jpegClamp bb)),
    ro := s4.ro }

def loop5GreyFinal (s4 : State) (outPtr addr : Nat) (outBlk : List UInt8) (v : UInt8) : State :=
  { s4 with mem := s4.mem.upd outPtr (outBlk.set addr v) }

/-! ### The colour (channels <> 1) pixel branch -/

theorem ni_jpeg_decode_loop5_body_color_exs
    (s s4 : State) (xx mcuW bx px width py stride channels outPtr : Nat)
    (s0 s1 s2 : Nat) (outBlk : List UInt8)
    (hl41 : s.locals 41 = some (.int u64 xx))
    (hl15 : s.locals 15 = some (.int u64 mcuW))
    (hl19 : s.locals 19 = some (.int u64 bx))
    (hl9 : s.locals 9 = some (.int u32 width))
    (hpx : px = bx * mcuW + xx)
    (hxxlt : xx < mcuW) (hpxwidth : px < width)
    (hmulbx : bx * mcuW < 2 ^ 64)
    (hwidth32 : width < 4294967296)
    (hch8 : channels < 256) (hchNe : channels ≠ 1)
    (hmulpy : py * stride < 2 ^ 64)
    (hmulpx : px * 3 < 2 ^ 64)
    (haddbase : py * stride + px * 3 < 2 ^ 64)
    (hadd2 : py * stride + px * 3 + 2 < 2 ^ 64)
    (houtlen : py * stride + px * 3 + 2 < outBlk.length)
    (hl44 : s4.locals 44 = some (.int u8 s0))
    (hl45 : s4.locals 45 = some (.int u8 s1))
    (hl46 : s4.locals 46 = some (.int u8 s2))
    (hs08 : s0 < 256) (hs18 : s1 < 256) (hs28 : s2 < 256)
    (hl43_4 : s4.locals 43 = some (.int u64 px))
    (hl42_4 : s4.locals 42 = some (.int u64 py))
    (hl12_4 : s4.locals 12 = some (.int u64 stride))
    (hl3_4 : s4.locals 3 = some (.ptr outPtr 0))
    (hl11_4 : s4.locals 11 = some (.int u8 channels))
    (hm4 : s4.mem outPtr = some outBlk)
    (h4ro : s4.ro = false)
    (hloop4 : ExS Gen.prog (loop5PreLoop4 s px) Gen.ni_jpeg_decode_into_loop4 .normal s4) :
    let yv : Int := (s0 : Int)
    let cb : Int := (s1 : Int) - 128
    let cr : Int := (s2 : Int) - 128
    let rr : Int := yv + jpegAshr (91881 * cr) 16
    let gg : Int := yv - jpegAshr (22554 * cb + 46802 * cr) 16
    let bb : Int := yv + jpegAshr (116130 * cb) 16
    ExS Gen.prog s loop5Body .normal
      (loop5ColorFinal s4 outPtr (py * stride + px * 3) outBlk yv cb cr rr gg bb) := by
  dsimp only
  let yv : Int := (s0 : Int)
  let cb : Int := (s1 : Int) - 128
  let cr : Int := (s2 : Int) - 128
  let shR : Int := jpegAshr (91881 * cr) 16
  let shG : Int := jpegAshr (22554 * cb + 46802 * cr) 16
  let shB : Int := jpegAshr (116130 * cb) 16
  let rr : Int := yv + shR
  let gg : Int := yv - shG
  let bb : Int := yv + shB
  have hs032 : s0 < 4294967296 := by omega
  have hs132 : s1 < 4294967296 := by omega
  have hs232 : s2 < 4294967296 := by omega
  have hw0 : IntTy.wrap i32 yv = s0 := by
    simpa [yv] using loop5_wrap_i32_of_nat (by omega : s0 < 2147483648)
  have hc_s0E : EvE Gen.prog s4 (.cast i32 (.var 44)) (.int i32 (IntTy.wrap i32 yv)) := by
    simpa [hw0, yv] using (EvE.cast (EvE.var hl44) (loop5_cast_u8_i32 hs032))
  have hc_s1E : EvE Gen.prog s4 (.cast i32 (.var 45)) (.int i32 (IntTy.wrap i32 (s1 : Int))) := by
    have hw : IntTy.wrap i32 (s1 : Int) = s1 := by
      simpa using loop5_wrap_i32_of_nat (by omega : s1 < 2147483648)
    simpa [hw] using (EvE.cast (EvE.var hl45) (loop5_cast_u8_i32 hs132))
  have hc_s2E : EvE Gen.prog s4 (.cast i32 (.var 46)) (.int i32 (IntTy.wrap i32 (s2 : Int))) := by
    have hw : IntTy.wrap i32 (s2 : Int) = s2 := by
      simpa using loop5_wrap_i32_of_nat (by omega : s2 < 2147483648)
    simpa [hw] using (EvE.cast (EvE.var hl46) (loop5_cast_u8_i32 hs232))
  have hcb1 : -2147483648 ≤ cb := by dsimp [cb]; omega
  have hcb2 : cb ≤ 2147483647 := by dsimp [cb]; omega
  have hcr1 : -2147483648 ≤ cr := by dsimp [cr]; omega
  have hcr2 : cr ≤ 2147483647 := by dsimp [cr]; omega
  have hmR1 : -2147483648 ≤ (91881 : Int) * cr := by dsimp [cr]; omega
  have hmR2 : (91881 : Int) * cr ≤ 2147483647 := by dsimp [cr]; omega
  have hmG1 : -2147483648 ≤ (22554 : Int) * cb := by dsimp [cb]; omega
  have hmG2 : (22554 : Int) * cb ≤ 2147483647 := by dsimp [cb]; omega
  have hmG'1 : -2147483648 ≤ (46802 : Int) * cr := by dsimp [cr]; omega
  have hmG'2 : (46802 : Int) * cr ≤ 2147483647 := by dsimp [cr]; omega
  have hsG1 : -2147483648 ≤ (22554 : Int) * cb + (46802 : Int) * cr := by
    dsimp [cb, cr]; omega
  have hsG2 : (22554 : Int) * cb + (46802 : Int) * cr ≤ 2147483647 := by
    dsimp [cb, cr]; omega
  have hmB1 : -2147483648 ≤ (116130 : Int) * cb := by dsimp [cb]; omega
  have hmB2 : (116130 : Int) * cb ≤ 2147483647 := by dsimp [cb]; omega
  have hpow31 : (2 : Int) ^ 31 = 2147483648 := by norm_num
  have hshR := jpegAshr16_bounds_of_i32 ((91881 : Int) * cr) hmR1 (by omega)
  have hshG := jpegAshr16_bounds_of_i32 ((22554 : Int) * cb + (46802 : Int) * cr) hsG1 (by omega)
  have hshB := jpegAshr16_bounds_of_i32 ((116130 : Int) * cb) hmB1 (by omega)
  have hshR1 : -2147483648 ≤ shR := by dsimp [shR] at *; omega
  have hshR2 : shR ≤ 2147483647 := by dsimp [shR] at *; omega
  have hshG1 : -2147483648 ≤ shG := by dsimp [shG] at *; omega
  have hshG2 : shG ≤ 2147483647 := by dsimp [shG] at *; omega
  have hshB1 : -2147483648 ≤ shB := by dsimp [shB] at *; omega
  have hshB2 : shB ≤ 2147483647 := by dsimp [shB] at *; omega
  have hrr1 : -2147483648 ≤ rr := by dsimp [rr, yv]; omega
  have hrr2 : rr ≤ 2147483647 := by dsimp [rr, yv]; omega
  have hgg1 : -2147483648 ≤ gg := by dsimp [gg, yv]; omega
  have hgg2 : gg ≤ 2147483647 := by dsimp [gg, yv]; omega
  have hbb1 : -2147483648 ≤ bb := by dsimp [bb, yv]; omega
  have hbb2 : bb ≤ 2147483647 := by dsimp [bb, yv]; omega
  let s56 := { s4 with locals := s4.locals.upd 56 (.int i32 (IntTy.wrap i32 yv)) }
  let s57 := { s56 with locals := s56.locals.upd 57 (.int i32 (IntTy.wrap i32 cb)) }
  let s58 := { s57 with locals := s57.locals.upd 58 (.int i32 (IntTy.wrap i32 cr)) }
  let s59 := { s58 with locals := s58.locals.upd 59 (.int i32 (IntTy.wrap i32 rr)) }
  let s60 := { s59 with locals := s59.locals.upd 60 (.int i32 (IntTy.wrap i32 gg)) }
  let s61 := { s60 with locals := s60.locals.upd 61 (.int i32 (IntTy.wrap i32 bb)) }
  have hl56 : s56.locals 56 = some (.int i32 (IntTy.wrap i32 yv)) := by rfl
  have hl57 : s57.locals 57 = some (.int i32 (IntTy.wrap i32 cb)) := by rfl
  have hl58 : s58.locals 58 = some (.int i32 (IntTy.wrap i32 cr)) := by rfl
  have hl59 : s59.locals 59 = some (.int i32 (IntTy.wrap i32 rr)) := by rfl
  have hl60 : s60.locals 60 = some (.int i32 (IntTy.wrap i32 gg)) := by rfl
  have hl61 : s61.locals 61 = some (.int i32 (IntTy.wrap i32 bb)) := by rfl
  have hl59s61 : s61.locals 59 = some (.int i32 (IntTy.wrap i32 rr)) := by
    simp [s59, s60, s61, hl59]
  have hl60s61 : s61.locals 60 = some (.int i32 (IntTy.wrap i32 gg)) := by
    simp [s60, s61, hl60]
  have hl61s61 : s61.locals 61 = some (.int i32 (IntTy.wrap i32 bb)) := by
    simp [s61, hl61]
  have hro61 : s61.ro = false := by
    simpa [s56, s57, s58, s59, s60, s61] using h4ro
  have hcbs56 := loop5_cb_cr_evs (s := s56)
    (by simpa [s56] using hl45) (by simpa [s56] using hl46) hs18 hs28 hs132 hs232 rfl rfl hcb1 hcb2 hcr1 hcr2
  have hcrs57 := loop5_cb_cr_evs (s := s57)
    (by simpa [s56, s57] using hl45) (by simpa [s56, s57] using hl46) hs18 hs28 hs132 hs232 rfl rfl hcb1 hcb2 hcr1 hcr2
  have hErr : EvE Gen.prog s58
      (.bin .shr (some i32) (.bin .mul (some i32) (.const (.int i32 91881)) (.var 58))
        (.const (.int i32 16)))
      (.int i32 (IntTy.wrap i32 shR)) := by
    simpa [shR] using
      (ev_i32_const_mul_shr16 (s := s58) (a := .var 58) (c := 91881) (n := cr)
        (by norm_num) (EvE.var hl58) hcr1 hcr2 hmR1 hmR2)
  have hErr' : EvE Gen.prog s58 (.var 56) (.int i32 (IntTy.wrap i32 yv)) := by
    exact EvE.var (by rfl : s58.locals 56 = some (.int i32 (IntTy.wrap i32 yv)))
  have hE59 : EvE Gen.prog s58
      (.bin .add (some i32) (.var 56)
        (.bin .shr (some i32) (.bin .mul (some i32) (.const (.int i32 91881)) (.var 58))
          (.const (.int i32 16))))
      (.int i32 (IntTy.wrap i32 rr)) := by
    have h := ev_i32_add_wrap hErr' hErr (by omega : -2147483648 ≤ yv)
      (by omega : yv ≤ 2147483647) hshR1 hshR2 hrr1 hrr2
    simpa [rr, yv] using h
  have hEgSh : EvE Gen.prog s59
      (.bin .shr (some i32)
        (.bin .add (some i32)
          (.bin .mul (some i32) (.const (.int i32 22554)) (.var 57))
          (.bin .mul (some i32) (.const (.int i32 46802)) (.var 58)))
        (.const (.int i32 16)))
      (.int i32 (IntTy.wrap i32 shG)) := by
    simpa [shG] using
      (ev_i32_const_mul_add_const_mul_shr16 (s := s59) (a := .var 57) (b := .var 58)
        (c := 22554) (d := 46802) (x := cb) (y := cr)
        (by norm_num) (by norm_num) (EvE.var hl57) (EvE.var hl58)
        hcb1 hcb2 hcr1 hcr2 hmG1 hmG2 hmG'1 hmG'2 hsG1 hsG2)
  have hE60 : EvE Gen.prog s59
      (.bin .sub (some i32) (.var 56)
        (.bin .shr (some i32)
          (.bin .add (some i32)
            (.bin .mul (some i32) (.const (.int i32 22554)) (.var 57))
            (.bin .mul (some i32) (.const (.int i32 46802)) (.var 58)))
          (.const (.int i32 16))))
      (.int i32 (IntTy.wrap i32 gg)) := by
    have h := ev_i32_sub_wrap (EvE.var (by rfl : s59.locals 56 = some (.int i32 (IntTy.wrap i32 yv))))
      hEgSh (by omega : -2147483648 ≤ yv) (by omega : yv ≤ 2147483647)
      hshG1 hshG2 hgg1 hgg2
    simpa [gg, yv] using h
  have hEbSh : EvE Gen.prog s60
      (.bin .shr (some i32) (.bin .mul (some i32) (.const (.int i32 116130)) (.var 57))
        (.const (.int i32 16)))
      (.int i32 (IntTy.wrap i32 shB)) := by
    simpa [shB] using
      (ev_i32_const_mul_shr16 (s := s60) (a := .var 57) (c := 116130) (n := cb)
        (by norm_num) (EvE.var hl57) hcb1 hcb2 hmB1 hmB2)
  have hE61 : EvE Gen.prog s60
      (.bin .add (some i32) (.var 56)
        (.bin .shr (some i32) (.bin .mul (some i32) (.const (.int i32 116130)) (.var 57))
          (.const (.int i32 16))))
      (.int i32 (IntTy.wrap i32 bb)) := by
    have h := ev_i32_add_wrap
      (EvE.var (by rfl : s60.locals 56 = some (.int i32 (IntTy.wrap i32 yv))))
      hEbSh (by omega : -2147483648 ≤ yv) (by omega : yv ≤ 2147483647)
      hshB1 hshB2 hbb1 hbb2
    simpa [bb, yv] using h

  -- Addresses of the three output bytes.
  have hl43s61 : s61.locals 43 = some (.int u64 px) := by
    simp [s56, s57, s58, s59, s60, s61, hl43_4]
  have hl42s61 : s61.locals 42 = some (.int u64 py) := by
    simp [s56, s57, s58, s59, s60, s61, hl42_4]
  have hl12s61 : s61.locals 12 = some (.int u64 stride) := by
    simp [s56, s57, s58, s59, s60, s61, hl12_4]
  have hl3s61 : s61.locals 3 = some (.ptr outPtr 0) := by
    simp [s56, s57, s58, s59, s60, s61, hl3_4]
  have hptrs61 := loop5_output_addrs (s := s61) hl3s61 hl42s61 hl12s61 hl43s61
    hm4 (by omega) hmulpy hmulpx haddbase hadd2
  have hclamps61 := loop5_clamp_evs (s := s61) hl59s61 hl60s61 hl61s61
    hrr1 hrr2 hgg1 hgg2 hbb1 hbb2

  -- Assemble the statement execution.
  have hc0 : evalCast u8 (.int u32 0) = .ok (.int u8 0) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, IntTy.toInt]
  have hcond1 : EvE Gen.prog s (loopCondOf loop5Body) (boolVal true) := by
    dsimp [loop5Body, loopCondOf]
    refine EvE.bin (EvE.var hl41) (EvE.var hl15) ?_
    simpa [hxxlt] using (bin_u64_lt xx mcuW)
  have hpxrev : bx * mcuW + xx = px := by omega
  have hset43 : ExS Gen.prog s
      (.set 43 (.bin .add (some u64) (.bin .mul (some u64) (.var 19) (.var 15)) (.var 41)))
      .normal ({ s with locals := s.locals.upd 43 (.int u64 px) }) := by
    apply ExS.set
    refine EvE.bin (EvE.bin (EvE.var hl19) (EvE.var hl15)
      (bin_u64_mul bx mcuW hmulbx)) (EvE.var hl41) ?_
    simpa [hpxrev] using (bin_u64_add (bx * mcuW) xx (by omega : bx * mcuW + xx < 2 ^ 64))
  have hset44 : ExS Gen.prog ({ s with locals := s.locals.upd 43 (.int u64 px) })
      (.set 44 (.cast u8 (.const (.int u32 0)))) .normal
      ({ s with locals := ((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)) }) := by
    apply ExS.set
    exact EvE.cast (loop5_ev_const_u32_zero _) hc0
  have hset45 : ExS Gen.prog
      ({ s with locals := ((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)) })
      (.set 45 (.cast u8 (.const (.int u32 0)))) .normal
      ({ s with locals := (((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)).upd 45 (.int u8 0)) }) := by
    apply ExS.set
    exact EvE.cast (loop5_ev_const_u32_zero _) hc0
  have hset46 : ExS Gen.prog
      ({ s with locals := (((s.locals.upd 43 (.int u64 px)).upd 44 (.int u8 0)).upd 45 (.int u8 0)) })
      (.set 46 (.cast u8 (.const (.int u32 0)))) .normal
      ({ s with locals := loop5InitLocals s px }) := by
    apply ExS.set
    exact EvE.cast (loop5_ev_const_u32_zero _) hc0
  have hcond2 : EvE Gen.prog ({ s with locals := loop5InitLocals s px })
      (.bin .ge (some u64) (.var 43) (.cast u64 (.var 9))) (boolVal false) := by
    refine EvE.bin (EvE.var (by rfl : ({ s with locals := loop5InitLocals s px }).locals 43 = some (.int u64 px)))
      (EvE.cast (EvE.var hl9) (u32_u64_cast width hwidth32)) ?_
    simpa [hpxwidth] using (bin_u64_ge_false px width hpxwidth)
  have hset21 : ExS Gen.prog ({ s with locals := loop5InitLocals s px })
      (.set 21 (.cast u8 (.const (.int u32 0)))) .normal (loop5PreLoop4 s px) := by
    apply ExS.set
    exact EvE.cast (loop5_ev_const_u32_zero _) hc0
  have hcondCh : EvE Gen.prog s4
      (.bin .eq (some u32) (.cast u32 (.var 11)) (.const (.int u32 1))) (boolVal false) := by
    refine EvE.bin (EvE.cast (EvE.var hl11_4) (loop5_cast_u8_u32 (by omega : channels < 4294967296)))
      (loop5_ev_const_u32_one s4) ?_
    rw [bin_u32_eq]
    simp [hchNe]

  dsimp [loop5Body]
  apply ExS.ite hcond1 (truthy_boolVal true)
  apply ExS.seq hset43
  apply ExS.seq hset44
  apply ExS.seq hset45
  apply ExS.seq hset46
  apply ExS.seq (ExS.ite hcond2 (truthy_boolVal false) ExS.skip)
  apply ExS.seq (ExS.seq hset21 hloop4)
  apply ExS.ite hcondCh (truthy_boolVal false)
  apply ExS.seq (ExS.set hc_s0E)
  apply ExS.seq (ExS.set hcbs56.1)
  apply ExS.seq (ExS.set hcrs57.2)
  apply ExS.seq (show ExS Gen.prog s58
      (.set 59 (.bin .add (some i32) (.var 56)
        (.bin .shr (some i32) (.bin .mul (some i32) (.const (.int i32 91881)) (.var 58))
          (.const (.int i32 16))))) .normal s59 from ExS.set hE59)
  apply ExS.seq (show ExS Gen.prog s59
      (.set 60 (.bin .sub (some i32) (.var 56)
        (.bin .shr (some i32)
          (.bin .add (some i32)
            (.bin .mul (some i32) (.const (.int i32 22554)) (.var 57))
            (.bin .mul (some i32) (.const (.int i32 46802)) (.var 58)))
          (.const (.int i32 16))))) .normal s60 from ExS.set hE60)
  apply ExS.seq (show ExS Gen.prog s60
      (.set 61 (.bin .add (some i32) (.var 56)
        (.bin .shr (some i32) (.bin .mul (some i32) (.const (.int i32 116130)) (.var 57))
          (.const (.int i32 16))))) .normal s61 from ExS.set hE61)
  let addr : Nat := py * stride + px * 3
  let crB : UInt8 := jpegClamp rr
  let cgB : UInt8 := jpegClamp gg
  let cbB : UInt8 := jpegClamp bb
  let blk1 : List UInt8 := jbrPatch outBlk addr [crB]
  let blk2 : List UInt8 := jbrPatch blk1 (addr + 1) [cgB]
  let m1 : Mem := s61.mem.upd outPtr blk1
  let sA : State := { s61 with mem := m1 }
  let m2 : Mem := sA.mem.upd outPtr blk2
  let sB : State := { sA with mem := m2 }
  have hmem61 : s61.mem outPtr = some outBlk := by
    simpa [s56, s57, s58, s59, s60, s61] using hm4
  have hmemA : sA.mem outPtr = some blk1 := by
    simp [sA, m1]
  have hmemB : sB.mem outPtr = some blk2 := by
    simp [sB, m2, sA, m1]
  have hlen0 : addr + 1 ≤ outBlk.length := by dsimp [addr]; omega
  have hlen1 : addr + 1 + 1 ≤ blk1.length := by
    dsimp [blk1]; simp [jbrPatch, addr]; omega
  have hlen2 : addr + 2 + 1 ≤ blk2.length := by
    dsimp [blk1, blk2]; simp [jbrPatch, addr]; omega
  have hptrsA := loop5_output_addrs (s := sA)
    (by simpa [sA, m1] using hl3s61)
    (by simpa [sA, m1] using hl42s61)
    (by simpa [sA, m1] using hl12s61)
    (by simpa [sA, m1] using hl43s61)
    hmemA (by dsimp [blk1]; simp [jbrPatch]; omega) hmulpy hmulpx haddbase hadd2
  have hclampsA := loop5_clamp_evs (s := sA)
    (by simpa [sA, m1] using hl59s61) (by simpa [sA, m1] using hl60s61)
    (by simpa [sA, m1] using hl61s61) hrr1 hrr2 hgg1 hgg2 hbb1 hbb2
  have hptrsB := loop5_output_addrs (s := sB)
    (by simpa [sB, m2, sA, m1] using hl3s61)
    (by simpa [sB, m2, sA, m1] using hl42s61)
    (by simpa [sB, m2, sA, m1] using hl12s61)
    (by simpa [sB, m2, sA, m1] using hl43s61)
    hmemB (by dsimp [blk1, blk2]; simp [jbrPatch]; omega) hmulpy hmulpx haddbase hadd2
  have hclampsB := loop5_clamp_evs (s := sB)
    (by simpa [sB, m2, sA, m1] using hl59s61) (by simpa [sB, m2, sA, m1] using hl60s61)
    (by simpa [sB, m2, sA, m1] using hl61s61) hrr1 hrr2 hgg1 hgg2 hbb1 hbb2
  have hst1 : ExS Gen.prog s61
      (.store (.int u8)
        (.index (.var 3)
          (.bin .add (some u64) (.bin .mul (some u64) (.var 42) (.var 12))
            (.bin .mul (some u64) (.var 43) (.cast u64 (.const (.int u32 3))))) 1)
        (.call Gen.fid_ni_clamp_u8 [(.var 59)])) .normal sA := by
    apply ExS.store hptrs61.1 hclamps61.1 (by simpa [sA, m1] using hro61)
    simpa [addr, crB, blk1, m1, sA] using
      (jpeg_store_u8_at s61.mem outPtr addr (jpegClamp rr).toNat outBlk
        (UInt8.toNat_lt _) hmem61 hlen0)
  have hst2 : ExS Gen.prog sA
      (.store (.int u8)
        (.index (.var 3)
          (.bin .add (some u64)
            (.bin .add (some u64) (.bin .mul (some u64) (.var 42) (.var 12))
              (.bin .mul (some u64) (.var 43) (.cast u64 (.const (.int u32 3)))))
            (.cast u64 (.const (.int u32 1)))) 1)
        (.call Gen.fid_ni_clamp_u8 [(.var 60)])) .normal sB := by
    apply ExS.store hptrsA.2.1 hclampsA.2.1 (by simpa [sB, m2, sA, m1] using hro61)
    simpa [addr, crB, cgB, blk1, blk2, m1, m2, sA, sB, Mem.upd] using
      (jpeg_store_u8_at sA.mem outPtr (addr + 1) (jpegClamp gg).toNat blk1
        (UInt8.toNat_lt _) hmemA hlen1)
  apply ExS.seq hst1
  apply ExS.seq hst2
  apply ExS.store hptrsB.2.2 hclampsB.2.2 (by simpa [sB, m2, sA, m1] using hro61)
  have hfinalmem : store sB.mem (.int u8) (.ptr outPtr (addr + 2))
        (.int u8 (jpegClamp bb).toNat) =
      .ok ((loop5ColorFinal s4 outPtr addr outBlk yv cb cr rr gg bb).mem) := by
    have hpatch := jpeg_store_u8_at sB.mem outPtr (addr + 2) (jpegClamp bb).toNat
      blk2 (UInt8.toNat_lt _) hmemB hlen2
    change store sB.mem (.int u8) (.ptr outPtr (addr + 2))
        (.int u8 (jpegClamp bb).toNat) =
      .ok (s4.mem.upd outPtr (jpegPixelSetBytes outBlk addr
        (jpegClamp rr) (jpegClamp gg) (jpegClamp bb)))
    rw [hpatch]
    simp [sB, m2, sA, m1, blk1, blk2, addr, crB, cgB, cbB, Mem.upd]
    rw [jbrPatch_three_eq_pixel_sets]
    · rfl
    · omega
    · omega
    · omega
  exact hfinalmem

/-- Required entry point: concrete loop-5 colour-pixel body. -/
theorem ni_jpeg_decode_loop5_body_concrete_exs
    (s s4 : State) (xx mcuW bx px width py stride channels outPtr : Nat)
    (s0 s1 s2 : Nat) (outBlk : List UInt8)
    (hl41 : s.locals 41 = some (.int u64 xx))
    (hl15 : s.locals 15 = some (.int u64 mcuW))
    (hl19 : s.locals 19 = some (.int u64 bx))
    (hl9 : s.locals 9 = some (.int u32 width))
    (hpx : px = bx * mcuW + xx)
    (hxxlt : xx < mcuW) (hpxwidth : px < width)
    (hmulbx : bx * mcuW < 2 ^ 64)
    (hwidth32 : width < 4294967296)
    (hch8 : channels < 256) (hchNe : channels ≠ 1)
    (hmulpy : py * stride < 2 ^ 64)
    (hmulpx : px * 3 < 2 ^ 64)
    (haddbase : py * stride + px * 3 < 2 ^ 64)
    (hadd2 : py * stride + px * 3 + 2 < 2 ^ 64)
    (houtlen : py * stride + px * 3 + 2 < outBlk.length)
    (hl44 : s4.locals 44 = some (.int u8 s0))
    (hl45 : s4.locals 45 = some (.int u8 s1))
    (hl46 : s4.locals 46 = some (.int u8 s2))
    (hs08 : s0 < 256) (hs18 : s1 < 256) (hs28 : s2 < 256)
    (hl43_4 : s4.locals 43 = some (.int u64 px))
    (hl42_4 : s4.locals 42 = some (.int u64 py))
    (hl12_4 : s4.locals 12 = some (.int u64 stride))
    (hl3_4 : s4.locals 3 = some (.ptr outPtr 0))
    (hl11_4 : s4.locals 11 = some (.int u8 channels))
    (hm4 : s4.mem outPtr = some outBlk)
    (h4ro : s4.ro = false)
    (hloop4 : ExS Gen.prog (loop5PreLoop4 s px) Gen.ni_jpeg_decode_into_loop4 .normal s4) :
    let yv : Int := (s0 : Int)
    let cb : Int := (s1 : Int) - 128
    let cr : Int := (s2 : Int) - 128
    let rr : Int := yv + jpegAshr (91881 * cr) 16
    let gg : Int := yv - jpegAshr (22554 * cb + 46802 * cr) 16
    let bb : Int := yv + jpegAshr (116130 * cb) 16
    ExS Gen.prog s loop5Body .normal
      (loop5ColorFinal s4 outPtr (py * stride + px * 3) outBlk yv cb cr rr gg bb) := by
  exact ni_jpeg_decode_loop5_body_color_exs s s4 xx mcuW bx px width py stride channels outPtr s0 s1 s2 outBlk hl41 hl15 hl19 hl9 hpx hxxlt hpxwidth hmulbx hwidth32 hch8 hchNe hmulpy hmulpx haddbase hadd2 houtlen hl44 hl45 hl46 hs08 hs18 hs28 hl43_4 hl42_4 hl12_4 hl3_4 hl11_4 hm4 h4ro hloop4

end NANO.C.Proofs
