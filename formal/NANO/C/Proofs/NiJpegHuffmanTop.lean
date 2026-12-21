import NANO.C.Proofs.NiJpegHuffman

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Full `ni_jpeg_decode_huffman` refinement.  The valid-table case reuses the
    already-proved `huff_loop_exs`; the invalid-table case reuses
    `ni_jpeg_decode_huffman_invalid_exs`. -/
theorem ni_jpeg_decode_huffman_exs (m : Mem) (brPtr infoPtr tbl : Nat)
    (st : JpegSt) (hH : HuffInfoHyp m infoPtr st tbl) (htbl : tbl ≤ 7)
    (ent : List UInt8) (esize bd : Nat) (bp bb bc saw val sym : Nat) (tail : List UInt8)
    (hmbr : m brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail))
    (hbd : bd < 4294967296) (hbdne : bd ≠ brPtr) (hmdata : m bd = some ent)
    (hesize : esize ≤ ent.length) (hesize64 : esize < 18446744073709551616)
    (hsaw : saw < 4294967296) (hbp : bp ≤ esize) (hbc32 : bc ≤ 31)
    (hnw : (bb + 1) * 2 ^ (8 * brSteps 1 bc) ≤ 4294967296)
    (hval : val < 4294967296) (hsym : sym < 256) (hinfo_ne : infoPtr ≠ brPtr)
    (ro : Bool) (hro : ro = false) :
    ∃ s' o, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int IntTy.i32 tbl], m, ro⟩
      Gen.ni_jpeg_decode_huffman.body o s' ∧
      ((o = .ret (some (.int IntTy.i32 0)) ∧
          jpegHuffDecode ent esize st tbl ⟨bp, bb, bc⟩ = none ∧
          (∀ j, j ≠ brPtr → s'.mem j = m j)) ∨
       (o = .ret (some (.int IntTy.i32 1)) ∧
          ∃ val' : Nat, val' < 2 ∧ ∃ r : Nat × JBr,
            jpegHuffDecode ent esize st tbl ⟨bp, bb, bc⟩ = some r ∧
            s'.mem brPtr = some (jbrBlockV bd esize r.2.bytePos r.2.bitbuf r.2.bitcount
              saw val' r.1 tail) ∧
            (∀ j, j ≠ brPtr → s'.mem j = m j))) := by
  let s0 : State :=
    ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int IntTy.i32 tbl], m, ro⟩
  have hl0 : s0.locals 0 = some (.ptr brPtr 0) := rfl
  have hl1 : s0.locals 1 = some (.ptr infoPtr 0) := rfl
  have hl2 : s0.locals 2 = some (.int IntTy.i32 tbl) := rfl
  by_cases hInvalid : tbl > 7 ∨ st.haveHuff.getD tbl false = false
  · have hinvalid := hInvalid
    obtain ⟨s', hEx, hmem, hspec⟩ :=
      ni_jpeg_decode_huffman_invalid_exs m brPtr infoPtr tbl st hH htbl hinvalid
    refine ⟨s', .ret (some (.int IntTy.i32 0)), ?_, ?_⟩
    · simpa [hro, dhBody_eq] using hEx
    · left
      refine ⟨rfl, ?_, ?_⟩
      · rw [jpegHuffDecode_eq_go, if_pos hInvalid]
      · intro j hj
        rw [hmem]
  · have hvalid : ¬ (tbl > 7 ∨ st.haveHuff.getD tbl false = false) := hInvalid
    have hhaveTrue : st.haveHuff.getD tbl false = true := by
      by_cases h : st.haveHuff.getD tbl false <;> simp_all
    have hSet3 : ExS Gen.prog s0 (.set 3 (.const (.int IntTy.u32 0))) .normal
        { s0 with locals := s0.locals.upd 3 (.int IntTy.u32 0) } := by
      exact ExS.set (EvE.const _)
    let s1 : State := { s0 with locals := s0.locals.upd 3 (.int IntTy.u32 0) }
    have hl0_1 : s1.locals 0 = some (.ptr brPtr 0) := rfl
    have hl1_1 : s1.locals 1 = some (.ptr infoPtr 0) := rfl
    have hl2_1 : s1.locals 2 = some (.int IntTy.i32 tbl) := rfl
    have hl3_1 : s1.locals 3 = some (.int IntTy.u32 0) := rfl
    have hInvalidF : EvE Gen.prog s1 dhInvalid (boolVal false) := by
      unfold dhInvalid
      have hgtF : EvE Gen.prog s1
          (.bin .gt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 7)))
          (boolVal false) := by
        refine EvE.bin (EvE.var hl2_1) (EvE.const _) ?_
        change evalBin .gt (some (⟨32, true⟩ : IntTy))
          (.int ⟨32, true⟩ tbl) (.int ⟨32, true⟩ 7) = .ok (boolVal false)
        rw [bin_i32_gt, toInt_i32_small (by omega : tbl < 2147483648),
          toInt_i32_small (by omega : 7 < 2147483648), decide_eq_false (by omega)]
      have hltF : EvE Gen.prog s1
          (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
          (boolVal false) := by
        refine EvE.bin (EvE.var hl2_1) (EvE.const _) ?_
        change evalBin .lt (some (⟨32, true⟩ : IntTy))
          (.int ⟨32, true⟩ tbl) (.int ⟨32, true⟩ 0) = .ok (boolVal false)
        rw [bin_i32_lt, toInt_i32_small (by omega : tbl < 2147483648),
          toInt_i32_zero, decide_eq_false (by omega)]
      have hhaveByte : EvE Gen.prog s1
          (.load (.int IntTy.u8) (.index (.field (.var 1) 295) (.var 2) 1))
          (.int IntTy.u8 1) := by
        have hhave := eval_info_have s1 infoPtr tbl st hH hl1_1 hl2_1 htbl
        have hhaveTrue : st.haveHuff.getD tbl false = true := by
          by_cases h : st.haveHuff.getD tbl false <;> simp_all
        rw [hhaveTrue] at hhave
        simpa using hhave
      have hhaveCast : EvE Gen.prog s1
          (.cast IntTy.u32 (.load (.int IntTy.u8) (.index (.field (.var 1) 295) (.var 2) 1)))
          (.int IntTy.u32 1) :=
        EvE.cast hhaveByte (by simp [evalCast, IntTy.modulus, IntTy.u8, IntTy.u32])
      have hhaveF : EvE Gen.prog s1
          (.bin .eq (some IntTy.u32)
            (.cast IntTy.u32 (.load (.int IntTy.u8) (.index (.field (.var 1) 295) (.var 2) 1)))
            (.const (Val.int IntTy.u32 0))) (boolVal false) := by
        refine EvE.bin hhaveCast (EvE.const _) ?_
        simp [evalBin, evalBinInt, binInt, intOf, isPtr, IntTy.modulus, IntTy.u32]
      exact EvE.lor_false
        (EvE.lor_false hltF (truthy_boolVal false) hgtF (truthy_boolVal false))
        (truthy_boolVal false) hhaveF (truthy_boolVal false)
    have hIte : ExS Gen.prog s1 (.ite dhInvalid dhRet0 .skip) .normal s1 :=
      ExS.ite hInvalidF (truthy_boolVal false) ExS.skip
    have hSet4 : ExS Gen.prog s1 (.set 4 (.const (.int IntTy.i32 1))) .normal
        { s1 with locals := s1.locals.upd 4 (.int IntTy.i32 1) } := by
      exact ExS.set (EvE.const _)
    let s2 : State := { s1 with locals := s1.locals.upd 4 (.int IntTy.i32 1) }
    have hl0_2 : s2.locals 0 = some (.ptr brPtr 0) := rfl
    have hl1_2 : s2.locals 1 = some (.ptr infoPtr 0) := rfl
    have hl2_2 : s2.locals 2 = some (.int IntTy.i32 tbl) := rfl
    have hl3_2 : s2.locals 3 = some (.int IntTy.u32 0) := rfl
    have hl4_2 : s2.locals 4 = some (.int IntTy.i32 1) := rfl
    have hmbr2 : s2.mem brPtr = some (jbrBlockV bd esize bp bb bc saw val sym tail) := by
      simpa [s2, s1, s0] using hmbr
    have hinv : HuffInv s2 brPtr infoPtr bd ent esize st tbl ⟨bp, bb, bc⟩
        bp bb bc saw val sym 1 0 16 tail := by
      refine ⟨hl0_2, hl1_2, hl2_2, hl3_2, hl4_2, hmbr2, hro, hbp, hnw, hbc32,
        hval, hsym, ?_, rfl, ?_⟩
      · simp
      · rfl
    obtain ⟨s3, o, hLoop, hLoopSpec⟩ :=
      huff_loop_exs s2 brPtr infoPtr bd ent esize st tbl ⟨bp, bb, bc⟩
        bp bb bc saw val sym 1 0 16 tail hH hbd hbdne hmdata hesize hesize64
        hsaw htbl (by omega) (by omega : 1 < 2147483648) hinfo_ne hinv
    have hLoop' : ExS Gen.prog
        { locals := s1.locals.upd 4 (.int IntTy.i32 1), mem := s1.mem, ro := s1.ro }
        dhLoop o s3 := by
      simpa [s2] using hLoop
    rcases hLoopSpec with hNorm | hRet0 | hRet1
    · rcases hNorm with ⟨ho, hspecNone, bp', bb', bc', val', hm3, hother3⟩
      subst o
      refine ⟨s3, .ret (some (.int IntTy.i32 0)), ?_, ?_⟩
      · rw [← dhBody_eq]
        exact ExS.seq hSet3 (ExS.seq hIte
          (ExS.seq (ExS.seq hSet4 hLoop') (ExS.ret (EvE.const _))))
      · left
        refine ⟨rfl, ?_, ?_⟩
        · rw [jpegHuffDecode_eq_go, if_neg hvalid]
          simpa only [huffTables, if_pos hhaveTrue] using hspecNone
        · intro j hj
          rw [hother3 j hj]
    · rcases hRet0 with ⟨ho, hspecNone, bp', bb', bc', val', sw', hm3, hother3⟩
      subst o
      refine ⟨s3, .ret (some (.int IntTy.i32 0)), ?_, ?_⟩
      · rw [← dhBody_eq]
        exact ExS.seq hSet3 (ExS.seq hIte
          (ExS.seq_ret (ExS.seq hSet4 hLoop')))
      · left
        refine ⟨rfl, ?_, ?_⟩
        · rw [jpegHuffDecode_eq_go, if_neg hvalid]
          simpa only [huffTables, if_pos hhaveTrue] using hspecNone
        · intro j hj
          rw [hother3 j hj]
    · rcases hRet1 with ⟨ho, val', hv, r, hspecSome, hm3, hother3⟩
      subst o
      refine ⟨s3, .ret (some (.int IntTy.i32 1)), ?_, ?_⟩
      · rw [← dhBody_eq]
        exact ExS.seq hSet3 (ExS.seq hIte
          (ExS.seq_ret (ExS.seq hSet4 hLoop')))
      · right
        refine ⟨rfl, val', hv, r, ?_, hm3, ?_⟩
        · rw [jpegHuffDecode_eq_go, if_neg hvalid]
          simpa only [huffTables, if_pos hhaveTrue] using hspecSome
        · intro j hj
          rw [hother3 j hj]

end NANO.C.Proofs
