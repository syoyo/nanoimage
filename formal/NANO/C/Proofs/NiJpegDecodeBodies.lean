/-
  Concrete body refinements for the JPEG decode loops.

  `loop4_body_exact` runs the component-sampling body of
  `ni_jpeg_decode_into_loop4` exactly: the three info-block byte loads, the
  sampling-coordinate arithmetic, the decoded-block byte load and the final
  local 44/45/46 store.  All addresses and casts are explicit hypotheses; no
  abstract body-step hypothesis is assumed.

  `mcu_comp_body_exact` chains the four already-proved stages of one MCU
  component block (`jpegBlockBody`) into one exact normal run and pins the
  resulting state down component by component.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.C.Mono
import NANO.Spec
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiGeometryTail
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeOutputLoops
import NANO.C.Proofs.NiJpegDecodeBlock
import NANO.C.Proofs.NiJpegDecodeDcStep
import NANO.C.Proofs.NiJpegDecodeAcLoop
import NANO.C.Proofs.NiJpegDecodeAcFull
import NANO.C.Proofs.NiJpegDecodeAcStore
import NANO.C.Proofs.NiJpegIdctBlock
import NANO.C.Proofs.NiJpegDecodeBlockCompose
import NANO.C.Proofs.NiJpegDecodeLoop4

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Small cast / arithmetic helpers (local, no broad `simp`) -/

theorem bodies_cast_u8_u32 (n : Nat) (hn : n < 256) :
    evalCast ⟨32, false⟩ (.int ⟨8, false⟩ n) = .ok (.int ⟨32, false⟩ n) := by
  unfold evalCast IntTy.wrap IntTy.toInt IntTy.modulus IntTy.width
  simp [IntTy.signed, show n < 4294967296 by omega,
    Nat.mod_eq_of_lt (by omega : n < 4294967296)]

theorem bodies_cast_u8_u64 (n : Nat) (hn : n < 256) :
    evalCast ⟨64, false⟩ (.int ⟨8, false⟩ n) = .ok (.int ⟨64, false⟩ n) := by
  unfold evalCast IntTy.wrap IntTy.toInt IntTy.modulus IntTy.width
  simp [IntTy.signed, show n < 18446744073709551616 by omega,
    Nat.mod_eq_of_lt (by omega : n < 18446744073709551616)]

theorem bodies_cast_u32_u64_c7 :
    evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 7) = .ok (.int ⟨64, false⟩ 7) := by
  exact u32_u64_cast 7 (by norm_num)

theorem bodies_cast_u32_u64_c8 :
    evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 8) = .ok (.int ⟨64, false⟩ 8) := by
  exact u32_u64_cast 8 (by norm_num)

theorem bodies_cast_u32_u64_c4 :
    evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 4) = .ok (.int ⟨64, false⟩ 4) := by
  exact u32_u64_cast 4 (by norm_num)

theorem bodies_cast_u32_u64_c64 :
    evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 64) = .ok (.int ⟨64, false⟩ 64) := by
  exact u32_u64_cast 64 (by norm_num)

theorem bodies_band7 (n : Nat) :
    evalBin .band (some ⟨64, false⟩) (.int ⟨64, false⟩ n) (.int ⟨64, false⟩ 7) =
      .ok (.int ⟨64, false⟩ (n % 8)) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, and_seven]

/-! ### Loop 4: exact component-sampling body -/

/-- The then-branch of the loop-4 body (the part that ends `.normal`). -/
def loop4Then : Stmt :=
  match loop4Body with
  | .ite _ a _ => a
  | _ => .skip

/-- Exact post state of one loop-4 iteration.  Locals 47..55 and one of
    44/45/46 hold the values computed by the body; memory and `ro` are
    unchanged. -/
def loop4ThenFinal (s : State) (kk comp h v px py s52 s53 s54 v55 : Nat) : State :=
  let l0 := s.locals.upd 47 (.int ⟨8, false⟩ comp)
  let l1 := l0.upd 48 (.int ⟨8, false⟩ h)
  let l2 := l1.upd 49 (.int ⟨8, false⟩ v)
  let l3 := l2.upd 50 (.int ⟨64, false⟩ px)
  let l4 := l3.upd 51 (.int ⟨64, false⟩ py)
  let l5 := l4.upd 52 (.int ⟨64, false⟩ s52)
  let l6 := l5.upd 53 (.int ⟨64, false⟩ s53)
  let l7 := l6.upd 54 (.int ⟨64, false⟩ s54)
  let l8 := l7.upd 55 (.int ⟨8, false⟩ v55)
  { s with locals :=
      if kk = 0 then l8.upd 44 (.int ⟨8, false⟩ v55)
      else if kk = 1 then l8.upd 45 (.int ⟨8, false⟩ v55)
      else l8.upd 46 (.int ⟨8, false⟩ v55) }


/-- Suffixes of `loop4Then`, peeled off one statement at a time. -/
def loop4Tail48 : Stmt :=
  match loop4Then with
  | .seq _ b => b
  | _ => .skip

def loop4Tail49 : Stmt :=
  match loop4Tail48 with
  | .seq _ b => b
  | _ => .skip

def loop4Tail50 : Stmt :=
  match loop4Tail49 with
  | .seq _ b => b
  | _ => .skip

def loop4Tail51 : Stmt :=
  match loop4Tail50 with
  | .seq _ b => b
  | _ => .skip

def loop4Tail52 : Stmt :=
  match loop4Tail51 with
  | .seq _ b => b
  | _ => .skip

def loop4Tail53 : Stmt :=
  match loop4Tail52 with
  | .seq _ b => b
  | _ => .skip

def loop4Tail54 : Stmt :=
  match loop4Tail53 with
  | .seq _ b => b
  | _ => .skip

def loop4Tail55 : Stmt :=
  match loop4Tail54 with
  | .seq _ b => b
  | _ => .skip

def loop4TailCond : Stmt :=
  match loop4Tail55 with
  | .seq _ b => b
  | _ => .skip

theorem loop4Then_eq_seq47 : loop4Then = .seq
    (.set 47 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3313) (.var 21) 1)))
    loop4Tail48 := by
  rfl

theorem loop4Tail48_eq_seq : loop4Tail48 = .seq
    (.set 48 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 26) (.var 47) 1)))
    loop4Tail49 := by
  rfl

theorem loop4Tail49_eq_seq : loop4Tail49 = .seq
    (.set 49 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 29) (.var 47) 1)))
    loop4Tail50 := by
  rfl

theorem loop4Tail50_eq_seq : loop4Tail50 = .seq
    (.set 50 (.bin .div (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 41) (.cast ⟨64, false⟩ (.var 48))) (.var 13)))
    loop4Tail51 := by
  rfl

theorem loop4Tail51_eq_seq : loop4Tail51 = .seq
    (.set 51 (.bin .div (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 40) (.cast ⟨64, false⟩ (.var 49))) (.var 14)))
    loop4Tail52 := by
  rfl

theorem loop4Tail52_eq_seq : loop4Tail52 = .seq
    (.set 52 (.bin .add (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩)
        (.bin .div (some ⟨64, false⟩) (.var 51)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
        (.cast ⟨64, false⟩ (.var 48)))
      (.bin .div (some ⟨64, false⟩) (.var 50)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))))
    loop4Tail53 := by
  rfl

theorem loop4Tail53_eq_seq : loop4Tail53 = .seq
    (.set 53 (.bin .band (some ⟨64, false⟩) (.var 50)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))))
    loop4Tail54 := by
  rfl

theorem loop4Tail54_eq_seq : loop4Tail54 = .seq
    (.set 54 (.bin .band (some ⟨64, false⟩) (.var 51)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))))
    loop4Tail55 := by
  rfl

theorem loop4Tail55_eq_seq : loop4Tail55 = .seq
    (.set 55 (.load (.int ⟨8, false⟩)
      (.index (.var 6)
        (.bin .add (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩)
              (.bin .add (some ⟨64, false⟩)
                (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21))
                  (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) (.var 52))
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 64))))
            (.bin .mul (some ⟨64, false⟩) (.var 54)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
          (.var 53)) 1)))
    loop4TailCond := by
  rfl

theorem loop4TailCond_eq : loop4TailCond =
    (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21))
        (.const (.int ⟨32, false⟩ 0))) (.set 44 (.var 55))
      (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21))
        (.const (.int ⟨32, false⟩ 1))) (.set 45 (.var 55)) (.set 46 (.var 55)))) := by
  rfl


theorem loop4_body_exact
    (s : State) (infoPtr blockPtr kk comp h v maxH maxV xx yy px py s52 s53 s54 off v55 : Nat)
    (infoBlk decodedBlk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl6 : s.locals 6 = some (.ptr blockPtr 0))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ kk))
    (hl41 : s.locals 41 = some (.int ⟨64, false⟩ xx))
    (hl40 : s.locals 40 = some (.int ⟨64, false⟩ yy))
    (hl13 : s.locals 13 = some (.int ⟨64, false⟩ maxH))
    (hl14 : s.locals 14 = some (.int ⟨64, false⟩ maxV))
    (hkk256 : kk < 256) (hcomp256 : comp < 256)
    (hh256 : h < 256) (hv256 : v < 256)
    (hmaxHne : maxH ≠ 0) (hmaxVne : maxV ≠ 0)
    (hpx : px = (xx * h) / maxH) (hpy : py = (yy * v) / maxV)
    (hs52 : s52 = (py / 8) * h + px / 8)
    (hs53 : s53 = px % 8) (hs54 : s54 = py % 8)
    (hoff : off = (kk * 4 + s52) * 64 + s54 * 8 + s53)
    (hmulxx : xx * h < 18446744073709551616)
    (hmulyy : yy * v < 18446744073709551616)
    (hmulpyh : (py / 8) * h < 18446744073709551616)
    (hs52lt : s52 < 18446744073709551616)
    (hkk4lt : kk * 4 < 18446744073709551616)
    (hbaselt : kk * 4 + s52 < 18446744073709551616)
    (hmul64lt : (kk * 4 + s52) * 64 < 18446744073709551616)
    (hmul8lt : s54 * 8 < 18446744073709551616)
    (haddAlt : (kk * 4 + s52) * 64 + s54 * 8 < 18446744073709551616)
    (hinfo : s.mem infoPtr = some infoBlk)
    (hlen3313 : 3313 + kk + 1 ≤ infoBlk.length)
    (hlen26 : 26 + comp + 1 ≤ infoBlk.length)
    (hlen29 : 29 + comp + 1 ≤ infoBlk.length)
    (hLoadComp : load s.mem (.int ⟨8, false⟩) (.ptr infoPtr (3313 + kk)) =
      .ok (.int ⟨8, false⟩ comp))
    (hLoadH : load s.mem (.int ⟨8, false⟩) (.ptr infoPtr (26 + comp)) =
      .ok (.int ⟨8, false⟩ h))
    (hLoadV : load s.mem (.int ⟨8, false⟩) (.ptr infoPtr (29 + comp)) =
      .ok (.int ⟨8, false⟩ v))
    (hBlk : s.mem blockPtr = some decodedBlk)
    (hBlkLen : off + 1 ≤ decodedBlk.length)
    (hLoadSample : load s.mem (.int ⟨8, false⟩) (.ptr blockPtr off) =
      .ok (.int ⟨8, false⟩ v55)) :
    ExS Gen.prog s loop4Then .normal
      (loop4ThenFinal s kk comp h v px py s52 s53 s54 v55) := by
  let s1 : State := { s with locals := s.locals.upd 47 (.int ⟨8, false⟩ comp) }
  let s2 : State := { s1 with locals := s1.locals.upd 48 (.int ⟨8, false⟩ h) }
  let s3 : State := { s2 with locals := s2.locals.upd 49 (.int ⟨8, false⟩ v) }
  let s4 : State := { s3 with locals := s3.locals.upd 50 (.int ⟨64, false⟩ px) }
  let s5 : State := { s4 with locals := s4.locals.upd 51 (.int ⟨64, false⟩ py) }
  let s6 : State := { s5 with locals := s5.locals.upd 52 (.int ⟨64, false⟩ s52) }
  let s7 : State := { s6 with locals := s6.locals.upd 53 (.int ⟨64, false⟩ s53) }
  let s8 : State := { s7 with locals := s7.locals.upd 54 (.int ⟨64, false⟩ s54) }
  let s9 : State := { s8 with locals := s8.locals.upd 55 (.int ⟨8, false⟩ v55) }
  -- the three info-block byte loads
  have hField3313 : EvE Gen.prog s (.field (.var 2) 3313) (.ptr infoPtr 3313) :=
    EvE.field (EvE.var hl2) (ptrAddN_ok hinfo (by omega))
  have hIdx3313 : EvE Gen.prog s
      (.index (.field (.var 2) 3313) (.var 21) 1) (.ptr infoPtr (3313 + kk)) := by
    refine EvE.index hField3313 (EvE.var hl21) ?_
    simpa [Nat.mul_one, Nat.add_comm] using
      (ptrAddN_ok (m := s.mem) (b := infoPtr) (o := 3313) (k := kk) hinfo (by omega))
  have hLoadCompEv : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3313) (.var 21) 1))
      (.int ⟨8, false⟩ comp) := EvE.load hIdx3313 hLoadComp
  have hl2s1 : s1.locals 2 = some (.ptr infoPtr 0) := by simpa [s1] using hl2
  have hField26 : EvE Gen.prog s1 (.field (.var 2) 26) (.ptr infoPtr 26) :=
    EvE.field (EvE.var hl2s1) (ptrAddN_ok (by simpa [s1] using hinfo) (by omega))
  have hl47s1 : s1.locals 47 = some (.int ⟨8, false⟩ comp) := by rfl
  have hIdx26 : EvE Gen.prog s1
      (.index (.field (.var 2) 26) (.var 47) 1) (.ptr infoPtr (26 + comp)) := by
    refine EvE.index hField26 (EvE.var hl47s1) ?_
    simpa [Nat.mul_one] using
      (ptrAddN_ok (m := s1.mem) (b := infoPtr) (o := 26) (k := comp) (by simpa [s1] using hinfo) (by omega))
  have hLoadHEv : EvE Gen.prog s1
      (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 26) (.var 47) 1))
      (.int ⟨8, false⟩ h) := EvE.load hIdx26 (by simpa [s1] using hLoadH)
  have hl2s2 : s2.locals 2 = some (.ptr infoPtr 0) := by simpa [s2, s1] using hl2
  have hField29 : EvE Gen.prog s2 (.field (.var 2) 29) (.ptr infoPtr 29) :=
    EvE.field (EvE.var hl2s2) (ptrAddN_ok (by simpa [s2, s1] using hinfo) (by omega))
  have hl47s2 : s2.locals 47 = some (.int ⟨8, false⟩ comp) := by simp [s2, s1]
  have hIdx29 : EvE Gen.prog s2
      (.index (.field (.var 2) 29) (.var 47) 1) (.ptr infoPtr (29 + comp)) := by
    refine EvE.index hField29 (EvE.var hl47s2) ?_
    simpa [Nat.mul_one] using
      (ptrAddN_ok (m := s2.mem) (b := infoPtr) (o := 29) (k := comp)
        (by simpa [s2, s1] using hinfo) (by omega))
  have hLoadVEv : EvE Gen.prog s2
      (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 29) (.var 47) 1))
      (.int ⟨8, false⟩ v) := EvE.load hIdx29 (by simpa [s2, s1] using hLoadV)
  -- coordinate arithmetic
  have hl48s3 : s3.locals 48 = some (.int ⟨8, false⟩ h) := by simp [s3, s2, s1]
  have hl49s3 : s3.locals 49 = some (.int ⟨8, false⟩ v) := by rfl
  have hl41s3 : s3.locals 41 = some (.int ⟨64, false⟩ xx) := by simp [s3, s2, s1, hl41]
  have hl13s3 : s3.locals 13 = some (.int ⟨64, false⟩ maxH) := by simp [s3, s2, s1, hl13]
  have hEv50 : EvE Gen.prog s3
      (.bin .div (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 41)
          (.cast ⟨64, false⟩ (.var 48))) (.var 13))
      (.int ⟨64, false⟩ px) := by
    have hm : EvE Gen.prog s3
        (.bin .mul (some ⟨64, false⟩) (.var 41) (.cast ⟨64, false⟩ (.var 48)))
        (.int ⟨64, false⟩ (xx * h)) :=
      EvE.bin (EvE.var hl41s3)
        (EvE.cast (EvE.var hl48s3) (bodies_cast_u8_u64 h hh256)) (bin_u64_mul xx h hmulxx)
    have hdiv := EvE.bin hm (EvE.var hl13s3) (bin_u64_div (xx * h) maxH hmaxHne)
    simpa [hpx] using hdiv
  have hl40s4 : s4.locals 40 = some (.int ⟨64, false⟩ yy) := by simp [s4, s3, s2, s1, hl40]
  have hl49s4 : s4.locals 49 = some (.int ⟨8, false⟩ v) := by simp [s4, s3, s2, s1]
  have hl14s4 : s4.locals 14 = some (.int ⟨64, false⟩ maxV) := by simp [s4, s3, s2, s1, hl14]
  have hEv51 : EvE Gen.prog s4
      (.bin .div (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 40)
          (.cast ⟨64, false⟩ (.var 49))) (.var 14))
      (.int ⟨64, false⟩ py) := by
    have hm : EvE Gen.prog s4
        (.bin .mul (some ⟨64, false⟩) (.var 40) (.cast ⟨64, false⟩ (.var 49)))
        (.int ⟨64, false⟩ (yy * v)) :=
      EvE.bin (EvE.var hl40s4)
        (EvE.cast (EvE.var hl49s4) (bodies_cast_u8_u64 v hv256)) (bin_u64_mul yy v hmulyy)
    have hdiv := EvE.bin hm (EvE.var hl14s4) (bin_u64_div (yy * v) maxV hmaxVne)
    simpa [hpy] using hdiv
  have hl51s5 : s5.locals 51 = some (.int ⟨64, false⟩ py) := by rfl
  have hl48s5 : s5.locals 48 = some (.int ⟨8, false⟩ h) := by simp [s5, s4, s3, s2, s1]
  have hEv52 : EvE Gen.prog s5
      (.bin .add (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩)
          (.bin .div (some ⟨64, false⟩) (.var 51)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
          (.cast ⟨64, false⟩ (.var 48)))
        (.bin .div (some ⟨64, false⟩) (.var 50)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
      (.int ⟨64, false⟩ s52) := by
    have hdiv51 : EvE Gen.prog s5
        (.bin .div (some ⟨64, false⟩) (.var 51)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
        (.int ⟨64, false⟩ (py / 8)) :=
      EvE.bin (EvE.var hl51s5)
        (EvE.cast (EvE.const (p := Gen.prog) (s := s5) (v := .int ⟨32, false⟩ 8))
          bodies_cast_u32_u64_c8) (bin_u64_div py 8 (by norm_num))
    have hmul : EvE Gen.prog s5
        (.bin .mul (some ⟨64, false⟩)
          (.bin .div (some ⟨64, false⟩) (.var 51)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
          (.cast ⟨64, false⟩ (.var 48)))
        (.int ⟨64, false⟩ ((py / 8) * h)) :=
      EvE.bin hdiv51 (EvE.cast (EvE.var hl48s5) (bodies_cast_u8_u64 h hh256))
        (bin_u64_mul (py / 8) h hmulpyh)
    have hl50s5 : s5.locals 50 = some (.int ⟨64, false⟩ px) := by simp [s5, s4, s3, s2, s1]
    have hdiv50 : EvE Gen.prog s5
        (.bin .div (some ⟨64, false⟩) (.var 50)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
        (.int ⟨64, false⟩ (px / 8)) :=
      EvE.bin (EvE.var hl50s5)
        (EvE.cast (EvE.const (p := Gen.prog) (s := s5) (v := .int ⟨32, false⟩ 8))
          bodies_cast_u32_u64_c8) (bin_u64_div px 8 (by norm_num))
    have hadd := EvE.bin hmul hdiv50 (bin_u64_add ((py / 8) * h) (px / 8) (by omega))
    simpa [hs52] using hadd
  have hl50s6 : s6.locals 50 = some (.int ⟨64, false⟩ px) := by simp [s6, s5, s4, s3, s2, s1]
  have hEv53 : EvE Gen.prog s6
      (.bin .band (some ⟨64, false⟩) (.var 50)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))
      (.int ⟨64, false⟩ s53) := by
    have hband := EvE.bin (EvE.var hl50s6)
      (EvE.cast (EvE.const (p := Gen.prog) (s := s6) (v := .int ⟨32, false⟩ 7))
        bodies_cast_u32_u64_c7) (bodies_band7 px)
    simpa [hs53] using hband
  have hl51s7 : s7.locals 51 = some (.int ⟨64, false⟩ py) := by simp [s7, s6, s5, s4, s3, s2, s1]
  have hEv54 : EvE Gen.prog s7
      (.bin .band (some ⟨64, false⟩) (.var 51)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))
      (.int ⟨64, false⟩ s54) := by
    have hband := EvE.bin (EvE.var hl51s7)
      (EvE.cast (EvE.const (p := Gen.prog) (s := s7) (v := .int ⟨32, false⟩ 7))
        bodies_cast_u32_u64_c7) (bodies_band7 py)
    simpa [hs54] using hband
  -- the decoded-block byte load
  have hl21s8 : s8.locals 21 = some (.int ⟨8, false⟩ kk) := by simp [s8, s7, s6, s5, s4, s3, s2, s1, hl21]
  have hl52s8 : s8.locals 52 = some (.int ⟨64, false⟩ s52) := by rfl
  have hl54s8 : s8.locals 54 = some (.int ⟨64, false⟩ s54) := by rfl
  have hl53s8 : s8.locals 53 = some (.int ⟨64, false⟩ s53) := by simp [s8, s7, s6, s5, s4, s3, s2, s1]
  have hTerm1 : EvE Gen.prog s8
      (.bin .add (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) (.var 52))
      (.int ⟨64, false⟩ (kk * 4 + s52)) := by
    have hm := EvE.bin
      (EvE.cast (EvE.var hl21s8) (bodies_cast_u8_u64 kk hkk256))
      (EvE.cast (EvE.const (p := Gen.prog) (s := s8) (v := .int ⟨32, false⟩ 4))
        bodies_cast_u32_u64_c4) (by simpa using bin_u64_mul kk 4 hkk4lt)
    exact EvE.bin hm (EvE.var hl52s8) (by simpa using bin_u64_add (kk * 4) s52 hbaselt)
  have hTerm2 : EvE Gen.prog s8
      (.bin .add (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) (.var 52))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 64))))
        (.bin .mul (some ⟨64, false⟩) (.var 54)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
      (.int ⟨64, false⟩ ((kk * 4 + s52) * 64 + s54 * 8)) := by
    have hm64 := EvE.bin hTerm1
      (EvE.cast (EvE.const (p := Gen.prog) (s := s8) (v := .int ⟨32, false⟩ 64))
        bodies_cast_u32_u64_c64) (by simpa using bin_u64_mul (kk * 4 + s52) 64 hmul64lt)
    have hm8 := EvE.bin (EvE.var hl54s8)
      (EvE.cast (EvE.const (p := Gen.prog) (s := s8) (v := .int ⟨32, false⟩ 8))
        bodies_cast_u32_u64_c8) (by simpa using bin_u64_mul s54 8 hmul8lt)
    exact EvE.bin hm64 hm8 (by simpa using bin_u64_add ((kk * 4 + s52) * 64) (s54 * 8) haddAlt)
  have hOffEv : EvE Gen.prog s8
      (.bin .add (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩)
              (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21))
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) (.var 52))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 64))))
          (.bin .mul (some ⟨64, false⟩) (.var 54)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
        (.var 53))
      (.int ⟨64, false⟩ off) := by
    exact EvE.bin hTerm2 (EvE.var hl53s8) (by simpa [hoff] using
      (bin_u64_add ((kk * 4 + s52) * 64 + s54 * 8) s53 (by omega)))
  have hl6s8 : s8.locals 6 = some (.ptr blockPtr 0) := by simp [s8, s7, s6, s5, s4, s3, s2, s1, hl6]
  have hSamplePtr : EvE Gen.prog s8
      (.index (.var 6)
        (.bin .add (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩)
              (.bin .add (some ⟨64, false⟩)
                (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21))
                  (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) (.var 52))
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 64))))
            (.bin .mul (some ⟨64, false⟩) (.var 54)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
          (.var 53)) 1)
      (.ptr blockPtr off) := by
    refine EvE.index (EvE.var hl6s8) hOffEv ?_
    simpa [Nat.mul_one] using
      (ptrAddN_ok (m := s8.mem) (b := blockPtr) (o := 0) (k := off)
        (by simpa [s8, s7, s6, s5, s4, s3, s2, s1] using hBlk) (by omega : 0 + off ≤ decodedBlk.length))
  have hSampleEv : EvE Gen.prog s8
      (.load (.int ⟨8, false⟩)
        (.index (.var 6)
          (.bin .add (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩)
              (.bin .mul (some ⟨64, false⟩)
                (.bin .add (some ⟨64, false⟩)
                  (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21))
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) (.var 52))
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 64))))
              (.bin .mul (some ⟨64, false⟩) (.var 54)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
            (.var 53)) 1))
      (.int ⟨8, false⟩ v55) :=
    EvE.load hSamplePtr (by simpa [s8, s7, s6, s5, s4, s3, s2, s1] using hLoadSample)
  -- the final channel test (evaluated at s9, where the test is executed)
  have hl21s9 : s9.locals 21 = some (.int ⟨8, false⟩ kk) := by
    simpa [s9, s8, s7, s6, s5, s4, s3, s2, s1] using hl21
  have hCond0 : EvE Gen.prog s9
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21))
        (.const (.int ⟨32, false⟩ 0))) (boolVal (decide (kk = 0))) := by
    refine EvE.bin (EvE.cast (EvE.var hl21s9) (bodies_cast_u8_u32 kk hkk256))
      (EvE.const (p := Gen.prog) (s := s9) (v := .int ⟨32, false⟩ 0)) ?_
    exact bin_u32_eq kk 0
  have hCond1 : EvE Gen.prog s9
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21))
        (.const (.int ⟨32, false⟩ 1))) (boolVal (decide (kk = 1))) := by
    refine EvE.bin (EvE.cast (EvE.var hl21s9) (bodies_cast_u8_u32 kk hkk256))
      (EvE.const (p := Gen.prog) (s := s9) (v := .int ⟨32, false⟩ 1)) ?_
    exact bin_u32_eq kk 1
  have hl55s9 : s9.locals 55 = some (.int ⟨8, false⟩ v55) := by rfl
  have hSet44 : ExS Gen.prog s9 (.set 44 (.var 55)) .normal
      { s9 with locals := s9.locals.upd 44 (.int ⟨8, false⟩ v55) } :=
    ExS.set (EvE.var hl55s9)
  have hSet45 : ExS Gen.prog s9 (.set 45 (.var 55)) .normal
      { s9 with locals := s9.locals.upd 45 (.int ⟨8, false⟩ v55) } :=
    ExS.set (EvE.var hl55s9)
  have hSet46 : ExS Gen.prog s9 (.set 46 (.var 55)) .normal
      { s9 with locals := s9.locals.upd 46 (.int ⟨8, false⟩ v55) } :=
    ExS.set (EvE.var hl55s9)


  have hFinal : ExS Gen.prog s9
      (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21))
          (.const (.int ⟨32, false⟩ 0))) (.set 44 (.var 55))
        (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21))
          (.const (.int ⟨32, false⟩ 1))) (.set 45 (.var 55)) (.set 46 (.var 55))))
      .normal (loop4ThenFinal s kk comp h v px py s52 s53 s54 v55) := by
    refine ExS.ite (p := Gen.prog) (s := s9)
      (c := (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21))
        (.const (.int ⟨32, false⟩ 0))))
      (a := (.set 44 (.var 55)))
      (b := (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21))
        (.const (.int ⟨32, false⟩ 1))) (.set 45 (.var 55)) (.set 46 (.var 55))))
      (vc := boolVal (decide (kk = 0))) (bc := decide (kk = 0)) (r := .normal)
      (s' := loop4ThenFinal s kk comp h v px py s52 s53 s54 v55)
      hCond0 (truthy_boolVal (decide (kk = 0))) ?_
    by_cases hk0 : kk = 0
    · simpa [hk0, loop4ThenFinal, s9] using hSet44
    · simp [hk0]
      refine ExS.ite (p := Gen.prog) (s := s9)
        (c := (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 21))
          (.const (.int ⟨32, false⟩ 1))))
        (a := (.set 45 (.var 55))) (b := (.set 46 (.var 55)))
        (vc := boolVal (decide (kk = 1))) (bc := decide (kk = 1)) (r := .normal)
        (s' := loop4ThenFinal s kk comp h v px py s52 s53 s54 v55)
        hCond1 (truthy_boolVal (decide (kk = 1))) ?_
      by_cases hk1 : kk = 1
      · simpa [hk1, loop4ThenFinal, s9] using hSet45
      · simpa [hk0, hk1, loop4ThenFinal, s9] using hSet46


  -- Assemble the nine sets and the final channel test one statement at a
  -- time.  Each `loop4Tail*` is peeled from the generated body by its `rfl`
  -- lemma, so the states below are exactly those of the concrete run.
  have hT55 : ExS Gen.prog s8 loop4Tail55 .normal
      (loop4ThenFinal s kk comp h v px py s52 s53 s54 v55) := by
    rw [loop4Tail55_eq_seq]
    exact ExS.seq (p := Gen.prog)
      (a := (.set 55 (.load (.int ⟨8, false⟩)
        (.index (.var 6)
          (.bin .add (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩)
              (.bin .mul (some ⟨64, false⟩)
                (.bin .add (some ⟨64, false⟩)
                  (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21))
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))) (.var 52))
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 64))))
              (.bin .mul (some ⟨64, false⟩) (.var 54)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))
            (.var 53)) 1))))
      (b := loop4TailCond) (s1 := s9)
      (s2 := loop4ThenFinal s kk comp h v px py s52 s53 s54 v55)
      (ExS.set hSampleEv) hFinal
  have hT54 : ExS Gen.prog s7 loop4Tail54 .normal
      (loop4ThenFinal s kk comp h v px py s52 s53 s54 v55) := by
    rw [loop4Tail54_eq_seq]
    exact ExS.seq (p := Gen.prog)
      (a := (.set 54 (.bin .band (some ⟨64, false⟩) (.var 51)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))))
      (b := loop4Tail55) (s1 := s8)
      (s2 := loop4ThenFinal s kk comp h v px py s52 s53 s54 v55)
      (ExS.set hEv54) hT55
  have hT53 : ExS Gen.prog s6 loop4Tail53 .normal
      (loop4ThenFinal s kk comp h v px py s52 s53 s54 v55) := by
    rw [loop4Tail53_eq_seq]
    exact ExS.seq (p := Gen.prog)
      (a := (.set 53 (.bin .band (some ⟨64, false⟩) (.var 50)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))))
      (b := loop4Tail54) (s1 := s7)
      (s2 := loop4ThenFinal s kk comp h v px py s52 s53 s54 v55)
      (ExS.set hEv53) hT54
  have hT52 : ExS Gen.prog s5 loop4Tail52 .normal
      (loop4ThenFinal s kk comp h v px py s52 s53 s54 v55) := by
    rw [loop4Tail52_eq_seq]
    exact ExS.seq (p := Gen.prog)
      (a := (.set 52 (.bin .add (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩)
          (.bin .div (some ⟨64, false⟩) (.var 51)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8))))
          (.cast ⟨64, false⟩ (.var 48)))
        (.bin .div (some ⟨64, false⟩) (.var 50)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))))))
      (b := loop4Tail53) (s1 := s6)
      (s2 := loop4ThenFinal s kk comp h v px py s52 s53 s54 v55)
      (ExS.set hEv52) hT53
  have hT51 : ExS Gen.prog s4 loop4Tail51 .normal
      (loop4ThenFinal s kk comp h v px py s52 s53 s54 v55) := by
    rw [loop4Tail51_eq_seq]
    exact ExS.seq (p := Gen.prog)
      (a := (.set 51 (.bin .div (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 40) (.cast ⟨64, false⟩ (.var 49))) (.var 14))))
      (b := loop4Tail52) (s1 := s5)
      (s2 := loop4ThenFinal s kk comp h v px py s52 s53 s54 v55)
      (ExS.set hEv51) hT52
  have hT50 : ExS Gen.prog s3 loop4Tail50 .normal
      (loop4ThenFinal s kk comp h v px py s52 s53 s54 v55) := by
    rw [loop4Tail50_eq_seq]
    exact ExS.seq (p := Gen.prog)
      (a := (.set 50 (.bin .div (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 41) (.cast ⟨64, false⟩ (.var 48))) (.var 13))))
      (b := loop4Tail51) (s1 := s4)
      (s2 := loop4ThenFinal s kk comp h v px py s52 s53 s54 v55)
      (ExS.set hEv50) hT51
  have hT49 : ExS Gen.prog s2 loop4Tail49 .normal
      (loop4ThenFinal s kk comp h v px py s52 s53 s54 v55) := by
    rw [loop4Tail49_eq_seq]
    exact ExS.seq (p := Gen.prog)
      (a := (.set 49 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 29) (.var 47) 1))))
      (b := loop4Tail50) (s1 := s3)
      (s2 := loop4ThenFinal s kk comp h v px py s52 s53 s54 v55)
      (ExS.set hLoadVEv) hT50
  have hT48 : ExS Gen.prog s1 loop4Tail48 .normal
      (loop4ThenFinal s kk comp h v px py s52 s53 s54 v55) := by
    rw [loop4Tail48_eq_seq]
    exact ExS.seq (p := Gen.prog)
      (a := (.set 48 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 26) (.var 47) 1))))
      (b := loop4Tail49) (s1 := s2)
      (s2 := loop4ThenFinal s kk comp h v px py s52 s53 s54 v55)
      (ExS.set hLoadHEv) hT49
  rw [loop4Then_eq_seq47]
  exact ExS.seq (p := Gen.prog)
    (a := (.set 47 (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3313) (.var 21) 1))))
    (b := loop4Tail48) (s1 := s1)
    (s2 := loop4ThenFinal s kk comp h v px py s52 s53 s54 v55)
    (ExS.set hLoadCompEv) hT48



/-! ### One MCU component block: exact `jpegBlockBody` run -/

/-- Exact final state of one component block: the IDCT call leaves all locals
    and `ro` untouched and replaces the memory by the callee's memory. -/
def mcuBlockFinal (sAc sIdct : State) : State :=
  { sAc with mem := sIdct.mem }

/-- The state after the exact base-address store and the zero stage of one
    component block. -/
def mcuPostZero (s : State) (base blockPtr : Nat) (blk : List UInt8) : State :=
  let s1 : State := { s with locals := s.locals.upd 37 (.int ⟨64, false⟩ base) }
  zblkFinal { s1 with locals := s1.locals.upd 26 (.int ⟨32, false⟩ 0) } blockPtr base 0 blk

/-- The exact `ExS` of one `jpegBlockBody`: the base-address store and the
    zero stage are computed here; the DC and AC stage runs are exact
    hypotheses (both are discharged by the separately proved
    `ni_jpeg_decode_into_dc_step_exs` / `jpeg_ac_stage_exs`), and the trailing
    IDCT call is discharged from an exact callee-body run.  The returned
    post-state is the concrete `mcuBlockFinal` state. -/
theorem mcu_comp_body_exact
    (s sDc sAc sIdct : State)
    (infoPtr blockPtr declkPtr tmpPtr : Nat)
    (c bi base : Nat)
    (blk declkBlk declkBlkAc tmpblk : List UInt8)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl5 : s.locals 5 = some (.ptr blockPtr 0))
    (hl6 : s.locals 6 = some (.ptr declkPtr 0))
    (hl7 : s.locals 7 = some (.ptr tmpPtr 0))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ c))
    (hl27 : s.locals 27 = some (.int ⟨8, false⟩ bi))
    (hc256 : c < 256) (hbi256 : bi < 256)
    (hbase : base = (c * 4 + bi) * 64)
    (hc4lt : c * 4 < 18446744073709551616)
    (hbaselt : c * 4 + bi < 18446744073709551616)
    (hbase64 : base + 64 < 18446744073709551616)
    (hro : s.ro = false)
    (hmB : s.mem blockPtr = some blk)
    (hlenB : (base + 64) * 2 ≤ blk.length)
    (hmD : s.mem declkPtr = some declkBlk)
    (hmT : s.mem tmpPtr = some tmpblk)
    (htmplen : tmpblk.length = 512)
    (hBneD : blockPtr ≠ declkPtr) (hBneT : blockPtr ≠ tmpPtr)
    (hDneT : declkPtr ≠ tmpPtr)
    -- exact DC stage, starting at the concrete post-zero state
    (hDc : ExS Gen.prog (mcuPostZero s base blockPtr blk)
      niJpegDecodeDcStmt .normal sDc)
    -- exact AC stage, starting at the concrete post-DC state
    (hAc : ExS Gen.prog sDc
      (.seq (.set 26 (.const (.int ⟨32, false⟩ 1))) Gen.ni_jpeg_decode_into_loop1)
      .normal sAc)
    -- memory shape needed by the IDCT call, at the post-AC state
    (hmBac : sAc.mem blockPtr = some declkBlkAc)
    (hmDac : sAc.mem declkPtr = some declkBlk)
    (hmTac : sAc.mem tmpPtr = some tmpblk)
    (hl5Ac : sAc.locals 5 = some (.ptr blockPtr 0))
    (hl6Ac : sAc.locals 6 = some (.ptr declkPtr 0))
    (hl7Ac : sAc.locals 7 = some (.ptr tmpPtr 0))
    (hl37Ac : sAc.locals 37 = some (.int ⟨64, false⟩ base))
    (hBlenAc : (base + 64) * 2 ≤ declkBlkAc.length)
    (hDlenAc : base + 64 ≤ declkBlk.length)
    (hroAc : sAc.ro = false)
    -- exact callee-body run of `ni_jpeg_idct_block`
    (hIdctBody : ExS Gen.prog
      ⟨frameLocals [0, 1, 2]
        [.ptr blockPtr (base * 2), .ptr declkPtr base, .ptr tmpPtr 0], sAc.mem, sAc.ro⟩
      Gen.ni_jpeg_idct_block.body .normal sIdct) :
    ExS Gen.prog s jpegBlockBody .normal (mcuBlockFinal sAc sIdct) ∧
      (mcuBlockFinal sAc sIdct).locals = sAc.locals ∧
      (mcuBlockFinal sAc sIdct).ro = sAc.ro := by
  let s1 : State := { s with locals := s.locals.upd 37 (.int ⟨64, false⟩ base) }
  let sZero : State := mcuPostZero s base blockPtr blk
  have hSet37 : ExS Gen.prog s (.set 37 jpegBlockBaseExpr) .normal s1 := by
    apply ExS.set
    dsimp [jpegBlockBaseExpr]
    have hc64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 21)) (.int ⟨64, false⟩ c) :=
      EvE.cast (EvE.var hl21) (bodies_cast_u8_u64 c hc256)
    have hfour : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4)))
        (.int ⟨64, false⟩ 4) :=
      EvE.cast (EvE.const (p := Gen.prog) (s := s) (v := .int ⟨32, false⟩ 4))
        bodies_cast_u32_u64_c4
    have hmulc : EvE Gen.prog s
        (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
        (.int ⟨64, false⟩ (c * 4)) :=
      EvE.bin hc64 hfour (bin_u64_mul c 4 hc4lt)
    have hbi64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 27)) (.int ⟨64, false⟩ bi) :=
      EvE.cast (EvE.var hl27) (bodies_cast_u8_u64 bi hbi256)
    have hsum : EvE Gen.prog s
        (.bin .add (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 21))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4))))
          (.cast ⟨64, false⟩ (.var 27)))
        (.int ⟨64, false⟩ (c * 4 + bi)) :=
      EvE.bin hmulc hbi64 (bin_u64_add (c * 4) bi hbaselt)
    have hs64 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 64)))
        (.int ⟨64, false⟩ 64) :=
      EvE.cast (EvE.const (p := Gen.prog) (s := s) (v := .int ⟨32, false⟩ 64))
        bodies_cast_u32_u64_c64
    have hmul64 := EvE.bin hsum hs64 (bin_u64_mul (c * 4 + bi) 64 (by rw [← hbase]; omega))
    simpa [hbase] using hmul64
  have hZero : ExS Gen.prog s1
      (.seq (.set 26 (.const (.int ⟨32, false⟩ 0))) Gen.ni_jpeg_decode_into_loop0)
      .normal sZero := by
    simpa [s1, sZero, mcuPostZero] using
      (jpeg_zero_stage_exs s1 blockPtr base blk
        (by simpa [s1] using hl5) (by rfl : s1.locals 37 = some (.int ⟨64, false⟩ base))
        (by simpa [s1] using hro) (by simpa [s1] using hmB)
        (by simpa [s1] using hlenB) hbase64)
  have hDc' : ExS Gen.prog sZero niJpegDecodeDcStmt .normal sDc := by
    simpa [s1, sZero, mcuPostZero] using hDc
  have hIdct : ExS Gen.prog sAc jpegIdctCallStmt .normal (mcuBlockFinal sAc sIdct) := by
    simpa [mcuBlockFinal] using
      (jpeg_idct_call_exs sAc blockPtr declkPtr tmpPtr base declkBlkAc declkBlk tmpblk
        hl5Ac hl6Ac hl7Ac hl37Ac hroAc hmBac hmDac hmTac
        hBlenAc hDlenAc (by omega : 512 ≤ tmpblk.length) sIdct hIdctBody)
  refine ⟨?_, ?_, ?_⟩
  · simpa [jpegBlockBody, niJpegDecodePrologueAux, mcuBlockFinal] using
      (ExS.seq (p := Gen.prog)
        (a := (.set 37 jpegBlockBaseExpr))
        (b := .seq (.seq (.set 26 (.const (.int ⟨32, false⟩ 0)))
          Gen.ni_jpeg_decode_into_loop0)
          (.seq niJpegDecodeDcStmt
            (.seq (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
              Gen.ni_jpeg_decode_into_loop1) jpegIdctCallStmt)))
        (s1 := s1) (s2 := mcuBlockFinal sAc sIdct)
        hSet37 (ExS.seq (p := Gen.prog)
          (a := (.seq (.set 26 (.const (.int ⟨32, false⟩ 0)))
            Gen.ni_jpeg_decode_into_loop0))
          (b := .seq niJpegDecodeDcStmt
            (.seq (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
              Gen.ni_jpeg_decode_into_loop1) jpegIdctCallStmt))
          (s1 := sZero) (s2 := mcuBlockFinal sAc sIdct)
          hZero (ExS.seq (p := Gen.prog)
            (a := niJpegDecodeDcStmt)
            (b := .seq (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
              Gen.ni_jpeg_decode_into_loop1) jpegIdctCallStmt)
            (s1 := sDc) (s2 := mcuBlockFinal sAc sIdct)
            hDc' (ExS.seq (p := Gen.prog)
              (a := (.seq (.set 26 (.const (.int ⟨32, false⟩ 1)))
                Gen.ni_jpeg_decode_into_loop1))
              (b := jpegIdctCallStmt)
              (s1 := sAc) (s2 := mcuBlockFinal sAc sIdct) hAc hIdct))))
  · rfl
  · rfl

end NANO.C.Proofs
