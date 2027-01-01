/-
  AC entropy/arithmetic prefix of one `ni_jpeg_decode_into_loop1` iteration.
  Entropy calls are supplied as exact ExS hypotheses.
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
import NANO.C.Proofs.NiBmpLoop
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegBrGetBits
import NANO.C.Proofs.NiJpegPure
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeDc
import NANO.C.Proofs.NiJpegDecodeBlock

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

theorem bin_u32_ge_ac (n k : Nat) :
    evalBin .ge (some ⟨32, false⟩) (.int ⟨32, false⟩ n) (.int ⟨32, false⟩ k) =
      .ok (boolVal (decide (n ≥ k))) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr]

theorem zigzag_ev_exs (s : State) (k z : Nat) (hk : k < 64)
    (hl26 : s.locals 26 = some (.int ⟨32, true⟩ k))
    (hz : z = jpegZigzagAt k) :
    EvE Gen.prog s (.call 42 [.var 26]) (.int ⟨32, true⟩ z) := by
  obtain ⟨sZ, hZ⟩ := ni_jpeg_zigzag_exs s.mem true k hk
  rw [hz]
  exact EvE.call (EvArgs.cons (EvE.var hl26) EvArgs.nil)
    (show Gen.prog 42 = some Gen.ni_jpeg_zigzag from rfl)
    (show Gen.ni_jpeg_zigzag.params.length = 1 from rfl) hZ

/-- The AC entropy prefix (through the sign-extension coefficient). -/
def acIterStmts : List Stmt :=
  [ Stmt.call (some 31) 41 [.var 8, .var 2,
      .cast ⟨32, true⟩ (.bin .add (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 4))
        (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3319) (.var 21) 1))))],
    .ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
      (.ret (some (.const (.int ⟨32, true⟩ 15)))) .skip,
    .set 28 (.load (.int ⟨8, false⟩) (.field (.var 8) 40)),
    .ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 0)))
      .brk .skip,
    .ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 240)))
      (.seq (.set 26 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 26)) (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 16)))))) .cont) .skip,
    .set 38 (.cast ⟨8, false⟩ (.bin .shr (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 28))
      (.const (.int ⟨32, false⟩ 4)))),
    .set 39 (.cast ⟨8, false⟩ (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
      (.const (.int ⟨32, false⟩ 15)))),
    .set 26 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 26)) (.cast ⟨32, false⟩ (.cast ⟨32, false⟩ (.var 38))))),
    .ite (.lor (.lor
      (.bin .ge (some ⟨32, false⟩) (.var 26) (.const (.int ⟨32, false⟩ 64)))
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39)) (.const (.int ⟨32, false⟩ 0))))
      (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39)) (.const (.int ⟨32, false⟩ 10))))
      (.ret (some (.const (.int ⟨32, true⟩ 16)))) .skip,
    Stmt.call (some 31) 40 [.var 8, .cast ⟨32, false⟩ (.var 39)],
    .ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
      (.ret (some (.const (.int ⟨32, true⟩ 17)))) .skip,
    .set 29 (.load (.int ⟨32, false⟩) (.field (.var 8) 36)),
    .set 30 (Expr.call 37 [.var 29, .cast ⟨32, false⟩ (.var 39)]) ]

def acEntropyFinal (s sH sB : State) (sym run sz k1 val ext : Nat) : State :=
  let s1 := huffCallFinal s sH
  let s2 := { s1 with locals := s1.locals.upd 28 (.int ⟨8, false⟩ sym) }
  let s3 := { s2 with locals := s2.locals.upd 38 (.int ⟨8, false⟩ run) }
  let s4 := { s3 with locals := s3.locals.upd 39 (.int ⟨8, false⟩ sz) }
  let s5 := { s4 with locals := s4.locals.upd 26 (.int ⟨32, false⟩ k1) }
  let s6 := getBitsFinal s5 sB
  let s7 := { s6 with locals := s6.locals.upd 29 (.int ⟨32, false⟩ val) }
  { s7 with locals := s7.locals.upd 30 (.int ⟨32, true⟩ ext) }

def niJpegDecodeAcEntropy : Stmt := niJpegDecodePrologueAux acIterStmts

theorem ni_jpeg_decode_ac_entropy_exs_gen (s : State) (brPtr infoPtr : Nat)
    (tbl acTbl sym run sz k k1 val ext base v0 : Nat)
    (tail : List UInt8) (bd esize bp bb bc saw : Nat)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ 0))
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k))
    (hl33 : s.locals 33 = some (.int ⟨32, true⟩ 0))
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base))
    (hro : s.ro = false)
    (hsel : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3319) (.var 21) 1))
      (.int ⟨8, false⟩ acTbl))
    (hacTbl32 : acTbl < 4294967296)
    (hselAdd : evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ 4) (.int ⟨32, false⟩ acTbl) =
      .ok (.int ⟨32, false⟩ (4 + acTbl)))
    (hselCast : evalCast ⟨32, true⟩ (.int ⟨32, false⟩ (4 + acTbl)) =
      .ok (.int ⟨32, true⟩ tbl))
    (hsymGe1 : 1 ≤ sym) (hsymLt240 : sym < 240) (hsym32 : sym < 4294967296)
    (sH : State)
    (hbrH : ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int ⟨32, true⟩ tbl], s.mem, s.ro⟩
      Gen.ni_jpeg_decode_huffman.body (.ret (some (.int ⟨32, true⟩ 1))) sH ∧
      sH.mem brPtr = some (jbrBlockV bd esize bp bb bc saw v0 sym tail))
    (hrun : sym / 16 = run) (hsz : sym % 16 = sz)
    (hShr : evalBin .shr (some ⟨32, true⟩) (.int ⟨32, true⟩ sym) (.int ⟨32, false⟩ 4) =
      .ok (.int ⟨32, true⟩ run))
    (hCastRun : evalCast ⟨8, false⟩ (.int ⟨32, true⟩ run) = .ok (.int ⟨8, false⟩ run))
    (hBand : evalBin .band (some ⟨32, false⟩) (.int ⟨32, false⟩ sym) (.int ⟨32, false⟩ 15) =
      .ok (.int ⟨32, false⟩ sz))
    (hCastSz : evalCast ⟨8, false⟩ (.int ⟨32, false⟩ sz) = .ok (.int ⟨8, false⟩ sz))
    (hk1 : k1 = k + run) (hk1lt : k1 < 64) (hszpos : 0 < sz) (hszle : sz ≤ 10)
    (sB : State)
    (hbrB : ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sz], sH.mem, s.ro⟩
      Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB ∧
      sB.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hval : val < 4294967296) (hsz32 : sz < 4294967296)
    (hextend : IntTy.wrap ⟨32, true⟩ (jpegExtend val sz) = ext) :
    ExS Gen.prog s niJpegDecodeAcEntropy .normal
      (acEntropyFinal s sH sB sym run sz k1 val ext) ∧
      (acEntropyFinal s sH sB sym run sz k1 val ext).locals 26 =
        some (.int ⟨32, false⟩ k1) ∧
      (acEntropyFinal s sH sB sym run sz k1 val ext).locals 30 =
        some (.int ⟨32, true⟩ ext) ∧
      (acEntropyFinal s sH sB sym run sz k1 val ext).mem brPtr =
        some (jbrBlockV bd esize bp bb bc saw val sym tail) := by
  let s1 : State := huffCallFinal s sH
  have hcSelU32 : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ acTbl) =
      .ok (.int ⟨32, false⟩ acTbl) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, Nat.mod_eq_of_lt hacTbl32]
  have hHuffEx := ni_jpeg_huffman_call_exs_gen s brPtr infoPtr
    (.bin .add (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 4))
      (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3319) (.var 21) 1))))
    (.int ⟨32, false⟩ (4 + acTbl)) tbl hl2 hl8
    (EvE.bin (EvE.const _) (EvE.cast hsel hcSelU32) hselAdd) hselCast sH hbrH.1
  have hHCall : ExS Gen.prog s
      (.call (some 31) 41 [.var 8, .var 2,
        .cast ⟨32, true⟩ (.bin .add (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 4))
          (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3319) (.var 21) 1))))])
      .normal s1 := hHuffEx.1
  have hl8_1 : s1.locals 8 = some (.ptr brPtr 0) := (hHuffEx.2 8 (by decide)).trans hl8
  have hl31_1 : s1.locals 31 = some (.int ⟨32, true⟩ 1) := by simp [s1, huffCallFinal]
  have hbr1 : s1.mem brPtr = some (jbrBlockV bd esize bp bb bc saw v0 sym tail) := hbrH.2
  have hOk1 : EvE Gen.prog s1
      (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    refine EvE.bin (EvE.var hl31_1) (EvE.const _) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]
  have hGate1 : ExS Gen.prog s1
      (.ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
        (.ret (some (.const (.int ⟨32, true⟩ 15)))) .skip) .normal s1 :=
    ExS.ite hOk1 (truthy_boolVal false) ExS.skip
  have hF40 : EvE Gen.prog s1 (.field (.var 8) 40) (.ptr brPtr 40) :=
    EvE.field (EvE.var hl8_1) (ptrAddN_ok hbr1 (by simp [jbrBlockV] <;> omega))
  have hLoadSym : EvE Gen.prog s1 (.load (.int ⟨8, false⟩) (.field (.var 8) 40))
      (.int ⟨8, false⟩ sym) :=
    EvE.load hF40 (jpeg_load_u8_at s1.mem brPtr 40 sym
      (jbrBlockV bd esize bp bb bc saw v0 sym tail) hbr1 (by simp [jbrBlockV] <;> omega)
      (jbrBlockV_slice_sym bd esize bp bb bc saw v0 sym tail) (by omega))
  let s2 : State := { s1 with locals := s1.locals.upd 28 (.int ⟨8, false⟩ sym) }
  have hSet28 : ExS Gen.prog s1 (.set 28 (.load (.int ⟨8, false⟩) (.field (.var 8) 40))) .normal s2 :=
    ExS.set hLoadSym
  have hl28_2 : s2.locals 28 = some (.int ⟨8, false⟩ sym) := by simp [s2]
  have hcSym : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sym) =
      .ok (.int ⟨32, false⟩ sym) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, Nat.mod_eq_of_lt (by omega : sym < 4294967296)]
  have hSym0 : EvE Gen.prog s2
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal false) := by
    refine EvE.bin (EvE.cast (EvE.var hl28_2) hcSym) (EvE.const _) ?_
    rw [bin_u32_eq, decide_eq_false (by omega : sym ≠ 0)]
  have hGate0 : ExS Gen.prog s2
      (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 0)))
        .brk .skip) .normal s2 := ExS.ite hSym0 (truthy_boolVal false) ExS.skip
  have hSym240 : EvE Gen.prog s2
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 240)))
      (boolVal false) := by
    refine EvE.bin (EvE.cast (EvE.var hl28_2) hcSym) (EvE.const _) ?_
    rw [bin_u32_eq, decide_eq_false (by omega : sym ≠ 240)]
  have hGateF0 : ExS Gen.prog s2
      (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28)) (.const (.int ⟨32, false⟩ 240)))
        (.seq (.set 26 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.var 26)) (.cast ⟨32, false⟩ (.const (.int ⟨32, false⟩ 16)))))) .cont) .skip)
      .normal s2 := ExS.ite hSym240 (truthy_boolVal false) ExS.skip
  have hcSymI32 : evalCast ⟨32, true⟩ (.int ⟨8, false⟩ sym) =
      .ok (.int ⟨32, true⟩ sym) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, Nat.mod_eq_of_lt (by omega : sym < 4294967296)]
  have hRunEv : EvE Gen.prog s2
      (.cast ⟨8, false⟩ (.bin .shr (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 28))
        (.const (.int ⟨32, false⟩ 4)))) (.int ⟨8, false⟩ run) :=
    EvE.cast (EvE.bin (EvE.cast (EvE.var hl28_2) hcSymI32) (EvE.const _) hShr) hCastRun
  let s3 : State := { s2 with locals := s2.locals.upd 38 (.int ⟨8, false⟩ run) }
  have hSet38 : ExS Gen.prog s2
      (.set 38 (.cast ⟨8, false⟩ (.bin .shr (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 28))
        (.const (.int ⟨32, false⟩ 4))))) .normal s3 := ExS.set hRunEv
  have hl28_3 : s3.locals 28 = some (.int ⟨8, false⟩ sym) := by simp [s3, s2]
  have hSzEv : EvE Gen.prog s3
      (.cast ⟨8, false⟩ (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
        (.const (.int ⟨32, false⟩ 15)))) (.int ⟨8, false⟩ sz) :=
    EvE.cast (EvE.bin (EvE.cast (EvE.var hl28_3) hcSym) (EvE.const _) hBand) hCastSz
  let s4 : State := { s3 with locals := s3.locals.upd 39 (.int ⟨8, false⟩ sz) }
  have hSet39 : ExS Gen.prog s3
      (.set 39 (.cast ⟨8, false⟩ (.bin .band (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
        (.const (.int ⟨32, false⟩ 15))))) .normal s4 := ExS.set hSzEv
  have hl26_4 : s4.locals 26 = some (.int ⟨32, false⟩ k) := by simpa [s4, s3, s2, s1, huffCallFinal] using hl26
  have hl38_4 : s4.locals 38 = some (.int ⟨8, false⟩ run) := by simp [s4, s3]
  have hcRun32 : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ run) =
      .ok (.int ⟨32, false⟩ run) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, Nat.mod_eq_of_lt (by omega : run < 4294967296)]
  have binInt_add_u32_word : evalBin .add (some ⟨32, false⟩)
      (.int ⟨32, false⟩ k) (.int ⟨32, false⟩ run) =
      .ok (.int ⟨32, false⟩ ((k + run) % 4294967296)) := by
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus]
  have haddRun : evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ k) (.int ⟨32, false⟩ run) =
      .ok (.int ⟨32, false⟩ k1) := by
    rw [binInt_add_u32_word]
    rw [Nat.mod_eq_of_lt (by omega : k + run < 4294967296)]
    rw [← hk1]
  have hKev : EvE Gen.prog s4
      (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 26)) (.cast ⟨32, false⟩ (.cast ⟨32, false⟩ (.var 38)))))
      (.int ⟨32, false⟩ k1) := by
    refine EvE.cast (EvE.bin
      (EvE.cast (EvE.var hl26_4) (u32_u32_cast k (by omega)))
      (EvE.cast (EvE.cast (EvE.var hl38_4) hcRun32) (u32_u32_cast run (by omega))) haddRun) ?_
    exact u32_u32_cast k1 (by omega)
  let s5 : State := { s4 with locals := s4.locals.upd 26 (.int ⟨32, false⟩ k1) }
  have hSet26 : ExS Gen.prog s4
      (.set 26 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 26)) (.cast ⟨32, false⟩ (.cast ⟨32, false⟩ (.var 38))))))
      .normal s5 := ExS.set hKev
  have hl26_5 : s5.locals 26 = some (.int ⟨32, false⟩ k1) := by simp [s5]
  have hl39_4 : s4.locals 39 = some (.int ⟨8, false⟩ sz) := by simp [s4]
  have hl39_5 : s5.locals 39 = some (.int ⟨8, false⟩ sz) := by simpa [s5] using hl39_4
  have hGe : EvE Gen.prog s5
      (.bin .ge (some ⟨32, false⟩) (.var 26) (.const (.int ⟨32, false⟩ 64))) (boolVal false) := by
    refine EvE.bin (EvE.var hl26_5) (EvE.const _) ?_
    rw [bin_u32_ge_ac, decide_eq_false (by omega : ¬ k1 ≥ 64)]
  have hSzZero : EvE Gen.prog s5
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39)) (.const (.int ⟨32, false⟩ 0)))
      (boolVal false) := by
    have hc : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sz) =
        .ok (.int ⟨32, false⟩ sz) := by
      simp [evalCast, IntTy.modulus, IntTy.wrap, Nat.mod_eq_of_lt (by omega : sz < 4294967296)]
    refine EvE.bin (EvE.cast (EvE.var hl39_5) hc) (EvE.const _) ?_
    rw [bin_u32_eq, decide_eq_false (by omega : sz ≠ 0)]
  have hSzGt : EvE Gen.prog s5
      (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39)) (.const (.int ⟨32, false⟩ 10)))
      (boolVal false) := by
    have hc : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sz) =
        .ok (.int ⟨32, false⟩ sz) := by
      simp [evalCast, IntTy.modulus, IntTy.wrap, Nat.mod_eq_of_lt (by omega : sz < 4294967296)]
    refine EvE.bin (EvE.cast (EvE.var hl39_5) hc) (EvE.const _) ?_
    rw [bin_u32_gt, decide_eq_false (by omega : ¬ sz > 10)]
  have hRange : EvE Gen.prog s5 (.lor (.lor
      (.bin .ge (some ⟨32, false⟩) (.var 26) (.const (.int ⟨32, false⟩ 64)))
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39)) (.const (.int ⟨32, false⟩ 0))))
      (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39)) (.const (.int ⟨32, false⟩ 10))))
      (boolVal false) := by
    have e01 := EvE.lor_false hGe (truthy_boolVal false) hSzZero (truthy_boolVal false)
    exact EvE.lor_false e01 (truthy_boolVal false) hSzGt (truthy_boolVal false)
  have hGate16 : ExS Gen.prog s5 (.ite (.lor (.lor
      (.bin .ge (some ⟨32, false⟩) (.var 26) (.const (.int ⟨32, false⟩ 64)))
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39)) (.const (.int ⟨32, false⟩ 0))))
      (.bin .gt (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 39)) (.const (.int ⟨32, false⟩ 10))))
      (.ret (some (.const (.int ⟨32, true⟩ 16)))) .skip) .normal s5 :=
    ExS.ite hRange (truthy_boolVal false) ExS.skip
  have hl8_5 : s5.locals 8 = some (.ptr brPtr 0) := by simpa [s5, s4, s3, s2, s1, huffCallFinal] using hl8
  have hbitsBody : ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sz], s5.mem, s.ro⟩
      Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB := by
    simpa [s5, s4, s3, s2, s1, huffCallFinal] using hbrB.1
  have hcSz32 : evalCast ⟨32, false⟩ (.int ⟨8, false⟩ sz) =
      .ok (.int ⟨32, false⟩ sz) := by
    simp [evalCast, IntTy.modulus, IntTy.wrap, Nat.mod_eq_of_lt (by omega : sz < 4294967296)]
  have hBCall : ExS Gen.prog s5
      (.call (some 31) 40 [.var 8, .cast ⟨32, false⟩ (.var 39)]) .normal
      (getBitsFinal s5 sB) :=
    (ni_jpeg_get_bits_call_exs_at s5 brPtr 39 sz hl8_5 hl39_5 hcSz32 sB hbitsBody).1
  let s6 : State := getBitsFinal s5 sB
  have hl8_6 : s6.locals 8 = some (.ptr brPtr 0) := by simpa [s6, getBitsFinal] using hl8_5
  have hl39_6 : s6.locals 39 = some (.int ⟨8, false⟩ sz) := by simpa [s6, getBitsFinal] using hl39_5
  have hl31_6 : s6.locals 31 = some (.int ⟨32, true⟩ 1) := by simp [s6, getBitsFinal]
  have hbr6 : s6.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail) := hbrB.2
  have hOk6 : EvE Gen.prog s6
      (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
    refine EvE.bin (EvE.var hl31_6) (EvE.const _) ?_
    simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.toInt]
  have hGate17 : ExS Gen.prog s6
      (.ite (.bin .eq (some ⟨32, true⟩) (.var 31) (.const (.int ⟨32, true⟩ 0)))
        (.ret (some (.const (.int ⟨32, true⟩ 17)))) .skip) .normal s6 :=
    ExS.ite hOk6 (truthy_boolVal false) ExS.skip
  have hF36 : EvE Gen.prog s6 (.field (.var 8) 36) (.ptr brPtr 36) :=
    EvE.field (EvE.var hl8_6) (ptrAddN_ok hbr6 (by simp [jbrBlockV] <;> omega))
  have hLoadVal : EvE Gen.prog s6 (.load (.int ⟨32, false⟩) (.field (.var 8) 36))
      (.int ⟨32, false⟩ val) :=
    EvE.load hF36 (load_u32_at s6.mem brPtr 36 val
      (jbrBlockV bd esize bp bb bc saw val sym tail) hbr6 (by simp [jbrBlockV] <;> omega)
      (jbrBlockV_slice_val bd esize bp bb bc saw val sym tail) hval)
  let s7 : State := { s6 with locals := s6.locals.upd 29 (.int ⟨32, false⟩ val) }
  have hSet29 : ExS Gen.prog s6 (.set 29 (.load (.int ⟨32, false⟩) (.field (.var 8) 36))) .normal s7 :=
    ExS.set hLoadVal
  have hl29_7 : s7.locals 29 = some (.int ⟨32, false⟩ val) := by simp [s7]
  have hl39_7 : s7.locals 39 = some (.int ⟨8, false⟩ sz) := by simpa [s7, s6, getBitsFinal] using hl39_5
  have hExt : EvE Gen.prog s7 (.call 37 [.var 29, .cast ⟨32, false⟩ (.var 39)])
      (.int ⟨32, true⟩ ext) :=
    ni_jpeg_extend_call_ev_at s7 val sz ext 39 hval hsz32 hl29_7 hl39_7 hcSz32 hextend
  let s8 : State := { s7 with locals := s7.locals.upd 30 (.int ⟨32, true⟩ ext) }
  have hSet30 : ExS Gen.prog s7 (.set 30 (.call 37 [.var 29, .cast ⟨32, false⟩ (.var 39)])) .normal s8 :=
    ExS.set hExt
  have u12 := ExS.seq hSet29 hSet30
  have u11 := ExS.seq hGate17 u12
  have u10 := ExS.seq hBCall u11
  have u9 := ExS.seq hGate16 u10
  have u8 := ExS.seq hSet26 u9
  have u7 := ExS.seq hSet39 u8
  have u6 := ExS.seq hSet38 u7
  have u5 := ExS.seq hGateF0 u6
  have u4 := ExS.seq hGate0 u5
  have u3 := ExS.seq hSet28 u4
  have u2 := ExS.seq hGate1 u3
  have tFinal := ExS.seq hHCall u2
  have hs8 : s8 = acEntropyFinal s sH sB sym run sz k1 val ext := by
    simp [s8, s7, s6, getBitsFinal, s5, s4, s3, s2, s1, huffCallFinal, acEntropyFinal]
  rw [← hs8]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [niJpegDecodeAcEntropy, acIterStmts, niJpegDecodePrologueAux, s8, s7,
      getBitsFinal, s6, s5, s4, s3, s2, s1, huffCallFinal] using tFinal
  · simp [s8, s7, s6, getBitsFinal, s5, s4, s3, s2, s1, huffCallFinal]
  · simp [s8, s7, s6, getBitsFinal, s5, s4, s3, s2, s1, huffCallFinal]
  · exact hbrB.2

/-- Original bounded/nonnegative interface, retaining the historical
    `val = 0` post-Huffman assumption. -/
theorem ni_jpeg_decode_ac_entropy_exs (s : State) (brPtr infoPtr : Nat)
    (tbl acTbl sym run sz k k1 val ext base : Nat)
    (tail : List UInt8) (bd esize bp bb bc saw : Nat)
    (hl2 : s.locals 2 = some (.ptr infoPtr 0))
    (hl8 : s.locals 8 = some (.ptr brPtr 0))
    (hl21 : s.locals 21 = some (.int ⟨8, false⟩ 0))
    (hl26 : s.locals 26 = some (.int ⟨32, false⟩ k))
    (hl33 : s.locals 33 = some (.int ⟨32, true⟩ 0))
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base))
    (hro : s.ro = false)
    (hsel : EvE Gen.prog s
      (.load (.int ⟨8, false⟩) (.index (.field (.var 2) 3319) (.var 21) 1))
      (.int ⟨8, false⟩ acTbl))
    (hacTbl32 : acTbl < 4294967296)
    (hselAdd : evalBin .add (some ⟨32, false⟩) (.int ⟨32, false⟩ 4) (.int ⟨32, false⟩ acTbl) =
      .ok (.int ⟨32, false⟩ (4 + acTbl)))
    (hselCast : evalCast ⟨32, true⟩ (.int ⟨32, false⟩ (4 + acTbl)) =
      .ok (.int ⟨32, true⟩ tbl))
    (hsymGe1 : 1 ≤ sym) (hsymLt240 : sym < 240) (hsym32 : sym < 4294967296)
    (sH : State)
    (hbrH : ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int ⟨32, true⟩ tbl], s.mem, s.ro⟩
      Gen.ni_jpeg_decode_huffman.body (.ret (some (.int ⟨32, true⟩ 1))) sH ∧
      sH.mem brPtr = some (jbrBlockV bd esize bp bb bc saw 0 sym tail))
    (hrun : sym / 16 = run) (hsz : sym % 16 = sz)
    (hShr : evalBin .shr (some ⟨32, true⟩) (.int ⟨32, true⟩ sym) (.int ⟨32, false⟩ 4) =
      .ok (.int ⟨32, true⟩ run))
    (hCastRun : evalCast ⟨8, false⟩ (.int ⟨32, true⟩ run) = .ok (.int ⟨8, false⟩ run))
    (hBand : evalBin .band (some ⟨32, false⟩) (.int ⟨32, false⟩ sym) (.int ⟨32, false⟩ 15) =
      .ok (.int ⟨32, false⟩ sz))
    (hCastSz : evalCast ⟨8, false⟩ (.int ⟨32, false⟩ sz) = .ok (.int ⟨8, false⟩ sz))
    (hk1 : k1 = k + run) (hk1lt : k1 < 64) (hszpos : 0 < sz) (hszle : sz ≤ 10)
    (sB : State)
    (hbrB : ExS Gen.prog
      ⟨frameLocals [0, 1] [.ptr brPtr 0, .int ⟨32, false⟩ sz], sH.mem, s.ro⟩
      Gen.ni_jpeg_br_get_bits.body (.ret (some (.int ⟨32, true⟩ 1))) sB ∧
      sB.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hval : val < 4294967296) (hsz32 : sz < 4294967296)
    (hextend : IntTy.wrap ⟨32, true⟩ (jpegExtend val sz) = ext)
    (hext32 : ext < 2147483648) :
    ExS Gen.prog s niJpegDecodeAcEntropy .normal
      (acEntropyFinal s sH sB sym run sz k1 val ext) ∧
      (acEntropyFinal s sH sB sym run sz k1 val ext).locals 26 =
        some (.int ⟨32, false⟩ k1) ∧
      (acEntropyFinal s sH sB sym run sz k1 val ext).locals 30 =
        some (.int ⟨32, true⟩ ext) ∧
      (acEntropyFinal s sH sB sym run sz k1 val ext).mem brPtr =
        some (jbrBlockV bd esize bp bb bc saw val sym tail) :=
  ni_jpeg_decode_ac_entropy_exs_gen s brPtr infoPtr tbl acTbl sym run sz k k1 val ext base 0
    tail bd esize bp bb bc saw hl2 hl8 hl21 hl26 hl33 hl37 hro hsel hacTbl32 hselAdd hselCast
    hsymGe1 hsymLt240 hsym32 sH hbrH hrun hsz hShr hCastRun hBand hCastSz hk1 hk1lt hszpos
    hszle sB hbrB hval hsz32 hextend

end NANO.C.Proofs
