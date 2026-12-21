/-
  Offset-generalized refinement of `ni_jpeg_decode_huffman` (fid 41).

  This mirrors `NiJpegHuffman.lean` but all bit-reader blocks encode the data
  pointer `.ptr bd off` (`jbrBlockVO bd off ...`), the data block is `tail`,
  and the specification runs on `tail.drop off`.
-/
import NANO.C.Proofs.NiJpegBrOffset

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 6000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Offset bit-reader decode-loop invariant. -/
structure HuffInvO (s : State) (brPtr infoPtr bd off : Nat) (tail data : List UInt8) (esize : Nat)
    (st : JpegSt) (tbl : Nat) (br0 : JBr)
    (bp bb bc saw val sym i code k : Nat) : Prop where
  loc0 : s.locals 0 = some (.ptr brPtr 0)
  loc1 : s.locals 1 = some (.ptr infoPtr 0)
  loc2 : s.locals 2 = some (.int IntTy.i32 tbl)
  loc3 : s.locals 3 = some (.int IntTy.u32 code)
  loc4 : s.locals 4 = some (.int IntTy.i32 i)
  mbr : s.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail)
  ro : s.ro = false
  hbp : bp ≤ esize
  hnw : (bb + 1) * 2 ^ (8 * brSteps 1 bc) ≤ 4294967296
  hbc32 : bc ≤ 31
  hval : val < 4294967296
  hsym : sym < 256
  codeLt : code < 2 ^ (i - 1)
  fuel : k = 17 - i
  spec : jpegHuffDecode.go (data.drop off) esize (st.huffVals.getD tbl [])
      (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
      16 1 0 br0 =
    jpegHuffDecode.go (data.drop off) esize (st.huffVals.getD tbl [])
      (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
      k i (code : Int) ⟨bp, bb, bc⟩

theorem eval_value_fieldO (s : State) (brPtr bd off esize bp bb bc saw val sym : Nat)
    (tail : List UInt8)
    (hm : s.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail))
    (hl0 : s.locals 0 = some (.ptr brPtr 0)) (hval : val < 4294967296) :
    EvE Gen.prog s (.load (.int IntTy.u32) (.field (.var 0) 36)) (.int IntTy.u32 val) := by
  have hf : EvE Gen.prog s (.field (.var 0) 36) (.ptr brPtr 36) :=
    EvE.field (EvE.var hl0) (ptrAddN_ok hm (by simp [jbrBlockVO, encodeLE_length] <;> omega))
  have hs : ((jbrBlockVO bd off esize bp bb bc saw val sym tail).drop 36).take 4 =
      encodeLE 4 val := jbrBlockVO_slice_val bd off esize bp bb bc saw val sym tail
  exact EvE.load hf (load_u32_at s.mem brPtr 36 val _ hm
    (by simp [jbrBlockVO, encodeLE_length] <;> omega) hs hval)

/-! ## One iteration: exact post-state (offset version) -/
theorem huff_step_exsO (s0 : State) (brPtr infoPtr bd off : Nat) (tail data : List UInt8)
    (esize : Nat) (st : JpegSt) (tbl : Nat) (br0 : JBr) (bp bb bc saw val sym i code k : Nat)
    (hH : HuffInfoHyp s0.mem infoPtr st tbl)
    (hbd : bd < 4294967296) (hoff32 : off < 4294967295)
    (hbdne : bd ≠ brPtr) (hmdata : s0.mem bd = some data)
    (hesize : off + esize ≤ data.length) (hesize64 : esize < 18446744073709551616)
    (hsaw : saw < 4294967296) (htbl : tbl ≤ 7) (himin : 1 ≤ i)
    (hinfo_ne : infoPtr ≠ brPtr)
    (hinv : HuffInvO s0 brPtr infoPtr bd off tail data esize st tbl br0
      bp bb bc saw val sym i code k)
    (hguard : i ≤ 16) :
    ∃ sBody : State, ∃ o : Outcome, ExS Gen.prog s0 dhLoopBody o sBody ∧
      (((o = .normal ∨ o = .cont) ∧
        ∃ sNext : State, ExS Gen.prog sBody dhLoopStep .normal sNext ∧
          ∃ bp' bb' bc' val' code' : Nat,
            HuffInvO sNext brPtr infoPtr bd off tail data esize st tbl br0
              bp' bb' bc' saw val' sym (i + 1) code' (k - 1) ∧
            (∀ j, j ≠ brPtr → sNext.mem j = s0.mem j)) ∨
       (o = .ret (some (.int IntTy.i32 0)) ∧
        jpegHuffDecode.go (data.drop off) esize (st.huffVals.getD tbl [])
          (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
          k i (code : Int) ⟨bp, bb, bc⟩ = none ∧
        ∃ bp' bb' bc' val' sw' : Nat,
          sBody.mem brPtr = some (jbrBlockVO bd off esize bp' bb' bc' sw' val' sym tail) ∧
          (∀ j, j ≠ brPtr → sBody.mem j = s0.mem j)) ∨
       (o = .ret (some (.int IntTy.i32 1)) ∧
        ∃ val' : Nat, val' < 2 ∧ ∃ r : Nat × JBr,
          jpegHuffDecode.go (data.drop off) esize (st.huffVals.getD tbl [])
            (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
            k i (code : Int) ⟨bp, bb, bc⟩ = some r ∧
          sBody.mem brPtr = some (jbrBlockVO bd off esize r.2.bytePos r.2.bitbuf r.2.bitcount
            saw val' r.1 tail) ∧
          (∀ j, j ≠ brPtr → sBody.mem j = s0.mem j))) := by
  have hl0 := hinv.loc0
  have hl1 := hinv.loc1
  have hl2 := hinv.loc2
  have hl3 := hinv.loc3
  have hl4 := hinv.loc4
  have hmbr := hinv.mbr
  have hro := hinv.ro
  have hbp := hinv.hbp
  have hnw := hinv.hnw
  have hbc32 := hinv.hbc32
  have hval := hinv.hval
  have hsym := hinv.hsym
  have hcodeLt := hinv.codeLt
  have hfuel := hinv.fuel
  have hbb : bb < 4294967296 := bb_lt_of_hnw bb bc hnw
  have hbc : bc < 4294967296 := by omega
  have hkpos : 0 < k := by omega
  have hkdec : k - 1 + 1 = k := by omega
  have hGuardEv : EvE Gen.prog s0 dhGuard (boolVal true) := by
    unfold dhGuard
    refine EvE.bin (EvE.var hl4) (EvE.const _) ?_
    have h := bin_i32_le i 16
    simpa [IntTy.i32, toInt_i32_small (by omega : i < 2147483648),
      toInt_i32_small (by norm_num : 16 < 2147483648), hguard] using h
  have hargs : EvArgs Gen.prog s0 [(.var 0), (.const (.int IntTy.u32 1))]
      [.ptr brPtr 0, .int IntTy.u32 1] :=
    EvArgs.cons (EvE.var hl0) (EvArgs.cons (EvE.const _) EvArgs.nil)
  have hprog40 : Gen.prog 40 = some Gen.ni_jpeg_br_get_bits := rfl
  have hlen40 : Gen.ni_jpeg_br_get_bits.params.length =
      [Val.ptr brPtr 0, Val.int IntTy.u32 1].length := rfl
  obtain ⟨sg, og, hgetEx, hgetDone⟩ :=
    ni_jpeg_br_get_bits_exs_off s0.mem brPtr bd off data tail esize hesize hesize64
      bp bb bc 1 val sym hbp hbb hbc hsaw hval hsym
      hmbr hbd hoff32 hbdne hmdata (by norm_num : 1 < 4294967296) hnw
      (by norm_num : 1 + 8 ≤ 4294967296) hbc32 s0.ro hro
  rcases hgetDone with hInvalid | hFail | hOk
  · rcases hInvalid with ⟨hog, hbad, hsame⟩
    norm_num at hbad
  · rcases hFail with ⟨hog, hspecGB, bp', bb', bc', sw', hmG, hotherG⟩
    have hgetEx0 : ExS Gen.prog
        ⟨frameLocals [0, 1] [.ptr brPtr 0, .int IntTy.u32 1], s0.mem, s0.ro⟩
        Gen.ni_jpeg_br_get_bits.body (.ret (some (.int IntTy.i32 0))) sg := by
      simpa [IntTy.i32, IntTy.u32, hog] using hgetEx
    let sCall : State := ⟨s0.locals.upd 5 (.int IntTy.i32 0), sg.mem, s0.ro⟩
    have hcallEx : ExS Gen.prog s0 dhCall .normal sCall := by
      unfold dhCall
      exact ExS.call_dst (p := Gen.prog) (d := 5) (f := 40)
        (args := [(.var 0), (.const (.int IntTy.u32 1))])
        (vs := [.ptr brPtr 0, .int IntTy.u32 1])
        (fn := Gen.ni_jpeg_br_get_bits) (v := .int IntTy.i32 0) (s' := sg)
        hargs hprog40 hlen40 hgetEx0
    have hl5Call : sCall.locals 5 = some (.int IntTy.i32 0) := by simp [sCall]
    have hOkTrue : EvE Gen.prog sCall dhOkZero (boolVal true) := by
      unfold dhOkZero
      refine EvE.bin (EvE.var hl5Call) (EvE.const _) ?_
      simpa [IntTy.i32] using (bin_i32_eq 0 0)
    have hOkIte : ExS Gen.prog sCall (.ite dhOkZero dhRet0 .skip)
        (.ret (some (.int IntTy.i32 0))) sCall :=
      ExS.ite (p := Gen.prog) (s := sCall) (c := dhOkZero) (a := dhRet0) (b := .skip)
        (vc := boolVal true) (bc := true) (r := .ret (some (.int IntTy.i32 0))) (s' := sCall)
        hOkTrue (truthy_boolVal true) (ExS.ret (EvE.const _))
    have hRest : ExS Gen.prog sCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep)
        (.ret (some (.int IntTy.i32 0))) sCall :=
      ExS.seq_ret hOkIte
    have hBody : ExS Gen.prog s0 dhLoopBody (.ret (some (.int IntTy.i32 0))) sCall := by
      unfold dhLoopBody
      exact ExS.ite (p := Gen.prog) (s := s0) (c := dhGuard)
        (a := (.seq dhCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep))) (b := .brk)
        (vc := boolVal true) (bc := true) (r := .ret (some (.int IntTy.i32 0))) (s' := sCall)
        hGuardEv (truthy_boolVal true) (ExS.seq hcallEx hRest)
    refine ⟨sCall, .ret (some (.int IntTy.i32 0)), hBody, ?_⟩
    right; left
    refine ⟨rfl, ?_, bp', bb', bc', val, sw', ?_, ?_⟩
    · rw [show k = (k - 1) + 1 by omega]
      rw [jpegHuffDecode.go]
      simp only [hspecGB]
    · simpa [sCall] using hmG
    · intro j hj
      simpa [sCall, Mem.upd, hj] using hotherG j hj
  · rcases hOk with ⟨hog, r, hspecGB, hmG, hotherG⟩
    have hgetEx1 : ExS Gen.prog
        ⟨frameLocals [0, 1] [.ptr brPtr 0, .int IntTy.u32 1], s0.mem, s0.ro⟩
        Gen.ni_jpeg_br_get_bits.body (.ret (some (.int IntTy.i32 1))) sg := by
      simpa [IntTy.i32, IntTy.u32, hog] using hgetEx
    let sCall : State := ⟨s0.locals.upd 5 (.int IntTy.i32 1), sg.mem, s0.ro⟩
    have hcallEx : ExS Gen.prog s0 dhCall .normal sCall := by
      unfold dhCall
      exact ExS.call_dst (p := Gen.prog) (d := 5) (f := 40)
        (args := [(.var 0), (.const (.int IntTy.u32 1))])
        (vs := [.ptr brPtr 0, .int IntTy.u32 1])
        (fn := Gen.ni_jpeg_br_get_bits) (v := .int IntTy.i32 1) (s' := sg)
        hargs hprog40 hlen40 hgetEx1
    have hl0Call : sCall.locals 0 = some (.ptr brPtr 0) := by simpa [sCall] using hl0
    have hl1Call : sCall.locals 1 = some (.ptr infoPtr 0) := by simpa [sCall] using hl1
    have hl2Call : sCall.locals 2 = some (.int IntTy.i32 tbl) := by simpa [sCall] using hl2
    have hl3Call : sCall.locals 3 = some (.int IntTy.u32 code) := by simpa [sCall] using hl3
    have hl4Call : sCall.locals 4 = some (.int IntTy.i32 i) := by simpa [sCall] using hl4
    have hl5Call : sCall.locals 5 = some (.int IntTy.i32 1) := by simp [sCall]
    have hmCall : sCall.mem brPtr =
        some (jbrBlockVO bd off esize r.2.bytePos r.2.bitbuf r.2.bitcount saw r.1 sym tail) := by
      simpa [sCall] using hmG
    have hotherCall : ∀ j, j ≠ brPtr → sCall.mem j = s0.mem j := by
      intro j hj
      simpa [sCall, Mem.upd, hj] using hotherG j hj
    have hHcall : HuffInfoHyp sCall.mem infoPtr st tbl :=
      huffInfoHyp_preserve hH sCall.mem brPtr hinfo_ne hotherCall
    have hbitlt : r.1 < 2 := jpegGetBits_one_bit_lt (data.drop off) esize ⟨bp, bb, bc⟩ r.1 r.2 hspecGB
    obtain ⟨brf, hfill, hvEq, hbcEq, hbufEq, hbpEq⟩ :=
      jpegGetBits_one_spec (data.drop off) esize ⟨bp, bb, bc⟩ r.1 r.2 hspecGB
    have hbb'lt : r.2.bitbuf < 4294967296 := by
      rw [hbufEq]
      split_ifs with hz
      · norm_num
      · exact lt_of_le_of_lt (Nat.mod_le _ _) (by
          have := jpegBrFill_go_bitbuf_lt (data.drop off) esize 1 (esize + 2) ⟨bp, bb, bc⟩ brf hnw hfill
          exact this)
    have hbc'32 : r.2.bitcount ≤ 31 := by
      have hp := jpegBrFill_some_props (data.drop off) esize 1 ⟨bp, bb, bc⟩ brf hfill
      rw [hbcEq]
      rcases hp.2 with heq | hlt
      · rw [heq]
        exact Nat.le_trans (Nat.sub_le _ _) hbc32
      · have : brf.bitcount ≤ 8 := by omega
        omega
    have hbp' : r.2.bytePos ≤ esize := by
      rw [hbpEq]
      exact jpegBrFill_some_bple (data.drop off) esize 1 ⟨bp, bb, bc⟩ brf hbp hfill
    have hnw' : (r.2.bitbuf + 1) * 2 ^ (8 * brSteps 1 r.2.bitcount) ≤ 4294967296 :=
      hnw_of_bitbuf_lt r.2.bitbuf r.2.bitcount hbb'lt (by
        intro hz
        rw [hbufEq]
        have hz' : brf.bitcount - 1 = 0 := by rwa [← hbcEq]
        simp [hz'])
    let code' := code * 2 + r.1
    have hbound : code * 2 < 4294967296 := by
      have hp : 2 ^ (i - 1) ≤ 32768 := Nat.pow_le_pow_right (by norm_num) (by omega : i - 1 ≤ 15)
      nlinarith
    have codeLt' : code' < 2 ^ ((i + 1) - 1) :=
      code_step_lt code r.1 i hcodeLt himin (by omega : i ≤ 16) hbitlt
    -- set local 6 = value
    let sSet6 : State := ⟨sCall.locals.upd 6 (.int IntTy.u32 r.1), sCall.mem, sCall.ro⟩
    have hSet6Ex : ExS Gen.prog sCall dhSetBit .normal sSet6 := by
      unfold dhSetBit
      exact ExS.set (p := Gen.prog) (s := sCall) (i := 6)
        (e := (.load (.int IntTy.u32) (.field (.var 0) 36)))
        (v := (.int IntTy.u32 r.1))
        (eval_value_fieldO sCall brPtr bd off esize r.2.bytePos r.2.bitbuf r.2.bitcount
          saw r.1 sym tail hmCall hl0Call (by have := hbitlt; omega))
    have hl6Set : sSet6.locals 6 = some (.int IntTy.u32 r.1) := by simp [sSet6]
    have hl3Set : sSet6.locals 3 = some (.int IntTy.u32 code) := by simpa [sSet6] using hl3Call
    have hl4Set : sSet6.locals 4 = some (.int IntTy.i32 i) := by simpa [sSet6] using hl4Call
    have hl0Set : sSet6.locals 0 = some (.ptr brPtr 0) := by simpa [sSet6] using hl0Call
    have hl1Set : sSet6.locals 1 = some (.ptr infoPtr 0) := by simpa [sSet6] using hl1Call
    have hl2Set : sSet6.locals 2 = some (.int IntTy.i32 tbl) := by simpa [sSet6] using hl2Call
    let sSet3 : State := ⟨sSet6.locals.upd 3 (.int IntTy.u32 code'), sSet6.mem, sSet6.ro⟩
    have hSet3Ex : ExS Gen.prog sSet6 dhSetCode .normal sSet3 := by
      unfold dhSetCode
      exact ExS.set (p := Gen.prog) (s := sSet6) (i := 3) (e := dhCodeExpr)
        (v := (.int IntTy.u32 code'))
        (by simpa [code'] using eval_code_update sSet6 code r.1 hl3Set hl6Set hbitlt hbound)
    have hl3Set3 : sSet3.locals 3 = some (.int IntTy.u32 code') := by simp [sSet3]
    have hl4Set3 : sSet3.locals 4 = some (.int IntTy.i32 i) := by simpa [sSet3] using hl4Set
    have hH3 : HuffInfoHyp sSet3.mem infoPtr st tbl := by simpa [sSet3, sSet6] using hHcall
    let p : Int := (huffTables st tbl).2.2.getD i (-1)
    let hmn : Int := (huffTables st tbl).1.getD i 0
    let hmx : Int := (huffTables st tbl).2.1.getD i 0
    have hprange := hH.ptrRange i (by omega : i ≤ 16)
    have hmnnonneg := hH.mnNonneg i (by omega : i ≤ 16)
    have hmnUpper := hH.mnUpper i (by omega : i ≤ 16)
    have hmxUpper := hH.mxUpper i (by omega : i ≤ 16)
    have hPtrEv : EvE Gen.prog sSet3 dhPtrNeg (boolVal (decide (p < 0))) := by
      unfold dhPtrNeg
      have hload := eval_info_ptr sSet3 infoPtr tbl i st hH3 hl1Set hl2Set hl4Set3 htbl (by omega : i ≤ 16)
      have hcast : EvE Gen.prog sSet3 (.cast IntTy.i32 (.load (.int IntTy.i16) dhPtrAddr))
          (.int IntTy.i32 (IntTy.wrap IntTy.i32 p)) := by
        refine EvE.cast (va := .int IntTy.i16 (IntTy.wrap IntTy.i16 p))
          (v := .int IntTy.i32 (IntTy.wrap IntTy.i32 p)) hload ?_
        simpa [p, IntTy.i16, IntTy.i32] using cast_i16_i32 p hprange.1 hprange.2
      refine EvE.bin hcast (EvE.const _) ?_
      have ht : IntTy.toInt (⟨32, true⟩ : IntTy) (IntTy.wrap (⟨32, true⟩ : IntTy) p) = p :=
        toInt_wrap_i32 (by omega) (by omega)
      have hb := bin_i32_lt (IntTy.wrap (⟨32, true⟩ : IntTy) p) 0
      rw [ht] at hb
      change evalBin .lt (some (⟨32, true⟩ : IntTy))
        (.int ⟨32, true⟩ (IntTy.wrap (⟨32, true⟩ : IntTy) p)) (.int ⟨32, true⟩ 0) =
        .ok (boolVal (decide (p < 0)))
      exact hb
    by_cases hpneg : p < 0
    · have hPtrTrue : EvE Gen.prog sSet3 dhPtrNeg (boolVal true) := by
        simpa [hpneg] using hPtrEv
      have hContEx : ExS Gen.prog sSet3 (.ite dhPtrNeg .cont .skip) .cont sSet3 :=
        ExS.ite (p := Gen.prog) (s := sSet3) (c := dhPtrNeg) (a := .cont) (b := .skip)
          (vc := boolVal true) (bc := true) (r := .cont) (s' := sSet3)
          hPtrTrue (truthy_boolVal true) (exS_cont Gen.prog sSet3)
      have hContSeq : ExS Gen.prog sSet3
          (.seq (.ite dhPtrNeg .cont .skip)
            (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip))
          .cont sSet3 := exS_seq_cont hContEx
      have hStepEx : ExS Gen.prog sCall dhStep .cont sSet3 := by
        unfold dhStep
        exact ExS.seq hSet6Ex (ExS.seq hSet3Ex hContSeq)
      have hOkFalse : EvE Gen.prog sCall dhOkZero (boolVal false) := by
        unfold dhOkZero
        refine EvE.bin (EvE.var hl5Call) (EvE.const _) ?_
        exact bin_i32_eq_1_0_false
      have hOkSkip : ExS Gen.prog sCall (.ite dhOkZero dhRet0 .skip) .normal sCall :=
        ExS.ite (p := Gen.prog) (s := sCall) (c := dhOkZero) (a := dhRet0) (b := .skip)
          (vc := boolVal false) (bc := false) (r := .normal) (s' := sCall)
          hOkFalse (truthy_boolVal false) (by simpa using ExS.skip)
      have hRest : ExS Gen.prog sCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep) .cont sSet3 :=
        ExS.seq hOkSkip hStepEx
      have hBody : ExS Gen.prog s0 dhLoopBody .cont sSet3 := by
        unfold dhLoopBody
        exact ExS.ite (p := Gen.prog) (s := s0) (c := dhGuard)
          (a := (.seq dhCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep))) (b := .brk)
          (vc := boolVal true) (bc := true) (r := .cont) (s' := sSet3)
          hGuardEv (truthy_boolVal true) (ExS.seq hcallEx hRest)
      obtain ⟨sNext, hNextEx, hl4Next, hlocNext, hmemNext, hroNext⟩ :=
        loop_step_exs sSet3 i hl4Set3 (by omega : i < 2147483647)
      refine ⟨sSet3, .cont, hBody, Or.inl ?_⟩
      refine ⟨Or.inr rfl, sNext, hNextEx, r.2.bytePos, r.2.bitbuf, r.2.bitcount, r.1, code', ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hlocNext 0 (by decide : 0 ≠ 4)]
          simpa [sSet3, sSet6] using hl0Call
        · rw [hlocNext 1 (by decide : 1 ≠ 4)]
          simpa [sSet3, sSet6] using hl1Call
        · rw [hlocNext 2 (by decide : 2 ≠ 4)]
          simpa [sSet3, sSet6] using hl2Call
        · rw [hlocNext 3 (by decide : 3 ≠ 4)]
          simpa [sSet3] using hl3Set3
        · exact hl4Next
        · rw [hmemNext]
          simpa [sSet3, sSet6] using hmCall
        · rw [hroNext]
          simpa [sSet3, sSet6] using (hinv.ro)
        · exact hbp'
        · exact hnw'
        · exact hbc'32
        · have hvv : r.1 < 4294967296 := by omega
          exact hvv
        · exact hsym
        · exact codeLt'
        · have hf := hinv.fuel
          omega
        · rw [hinv.spec]
          rw [show k = (k - 1) + 1 by omega]
          rw [jpegHuffDecode.go]
          simp only [hspecGB]
          rw [if_pos hpneg]
          rfl
      · intro j hj
        rw [hmemNext]
        change sSet3.mem j = s0.mem j
        simpa [sSet3, sSet6, sCall, Mem.upd, hj] using hotherG j hj
    · have hpnonneg : 0 ≤ p := by omega
      have hmnlt' : hmn.toNat < 65536 := by omega
      have hmxlt' : hmx.toNat < 65536 := by omega
      have hminEv : EvE Gen.prog sSet3 (.cast IntTy.u32 (.load (.int IntTy.u16) dhMinAddr))
          (.int IntTy.u32 hmn.toNat) := by
        refine EvE.cast (va := .int IntTy.u16 hmn.toNat) (v := .int IntTy.u32 hmn.toNat)
          (eval_info_min sSet3 infoPtr tbl i st hH3 hl1Set hl2Set hl4Set3 htbl (by omega : i ≤ 16)) ?_
        simpa [hmn, IntTy.u16, IntTy.u32] using cast_u16_u32_small hmn.toNat hmnlt'
      have hmaxEv : EvE Gen.prog sSet3 (.cast IntTy.u32 (.load (.int IntTy.u16) dhMaxAddr))
          (.int IntTy.u32 hmx.toNat) := by
        refine EvE.cast (va := .int IntTy.u16 hmx.toNat) (v := .int IntTy.u32 hmx.toNat)
          (eval_info_max sSet3 infoPtr tbl i st hH3 hl1Set hl2Set hl4Set3 htbl (by omega : i ≤ 16)) ?_
        simpa [hmx, IntTy.u16, IntTy.u32] using cast_u16_u32_small hmx.toNat hmxlt'
      have hgeEv : EvE Gen.prog sSet3
          (.bin .ge (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.load (.int IntTy.u16) dhMinAddr)))
          (boolVal (decide (code' ≥ hmn.toNat))) := by
        refine EvE.bin (va := .int IntTy.u32 code') (vb := .int IntTy.u32 hmn.toNat)
          (v := boolVal (decide (code' ≥ hmn.toNat))) (EvE.var hl3Set3) hminEv ?_
        simpa [IntTy.u32] using bin_u32_ge code' hmn.toNat
      have hleEv : EvE Gen.prog sSet3
          (.bin .le (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.load (.int IntTy.u16) dhMaxAddr)))
          (boolVal (decide (code' ≤ hmx.toNat))) := by
        refine EvE.bin (va := .int IntTy.u32 code') (vb := .int IntTy.u32 hmx.toNat)
          (v := boolVal (decide (code' ≤ hmx.toNat))) (EvE.var hl3Set3) hmaxEv ?_
        simpa [IntTy.u32] using bin_u32_le code' hmx.toNat
      have hPtrFalse : EvE Gen.prog sSet3 dhPtrNeg (boolVal false) := by
        simpa [hpneg] using hPtrEv
      have hPtrSkip : ExS Gen.prog sSet3 (.ite dhPtrNeg .cont .skip) .normal sSet3 :=
        ExS.ite (p := Gen.prog) (s := sSet3) (c := dhPtrNeg) (a := .cont) (b := .skip)
          (vc := boolVal false) (bc := false) (r := .normal) (s' := sSet3)
          hPtrFalse (truthy_boolVal false) (by simpa using ExS.skip)
      have hOkFalse : EvE Gen.prog sCall dhOkZero (boolVal false) := by
        unfold dhOkZero
        refine EvE.bin (EvE.var hl5Call) (EvE.const _) ?_
        exact bin_i32_eq_1_0_false
      have hOkSkip : ExS Gen.prog sCall (.ite dhOkZero dhRet0 .skip) .normal sCall :=
        ExS.ite (p := Gen.prog) (s := sCall) (c := dhOkZero) (a := dhRet0) (b := .skip)
          (vc := boolVal false) (bc := false) (r := .normal) (s' := sCall)
          hOkFalse (truthy_boolVal false) (by simpa using ExS.skip)
      by_cases hge : code' ≥ hmn.toNat
      · have hgeTrue : EvE Gen.prog sSet3
            (.bin .ge (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.load (.int IntTy.u16) dhMinAddr)))
            (boolVal true) := by simpa [hge] using hgeEv
        by_cases hle : code' ≤ hmx.toNat
        · have hleTrue : EvE Gen.prog sSet3
              (.bin .le (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.load (.int IntTy.u16) dhMaxAddr)))
              (boolVal true) := by simpa [hle] using hleEv
          -- in range
          have hmnleInt : hmn ≤ (code' : Int) := by
            have hleNat : (hmn.toNat : Int) ≤ (code' : Int) := by omega
            have hn : (hmn.toNat : Int) = hmn := Int.toNat_of_nonneg hmnnonneg
            rwa [hn] at hleNat
          have hleInt : (code' : Int) ≤ hmx := by
            have hleNat : (code' : Int) ≤ (hmx.toNat : Int) := by omega
            have hmxnonneg : 0 ≤ hmx := by simpa [hmx] using hH.mxNonneg i (by omega : i ≤ 16)
            have hn : (hmx.toNat : Int) = hmx := Int.toNat_of_nonneg hmxnonneg
            rwa [hn] at hleNat
          let idxNat : Nat := (p + ((code' : Int) - hmn)).toNat
          have hidx : idxNat < (st.huffVals.getD tbl []).length := by
            dsimp [idxNat]
            have hsumle : p + ((code' : Int) - hmn) ≤ p + (hmx - hmn) := by omega
            exact lt_of_le_of_lt (Int.toNat_le_toNat hsumle)
              (by simpa [p, hmn, hmx] using hH.idxBound i hguard hpnonneg)
          have hidxEv := eval_idx_expr sSet3 infoPtr tbl i code' st hH3 hl1Set hl2Set
            hl3Set3 hl4Set3 htbl (by omega : i ≤ 16)
            hprange hmnnonneg hmnUpper hmnleInt (by omega : code' < 65536) hpnonneg
          let sSet7 : State := ⟨sSet3.locals.upd 7 (.int IntTy.i32 idxNat), sSet3.mem, sSet3.ro⟩
          have hSet7Ex : ExS Gen.prog sSet3 (.set 7 dhSetIdx) .normal sSet7 := by
            exact ExS.set (p := Gen.prog) (s := sSet3) (i := 7) (e := dhSetIdx)
              (v := (.int IntTy.i32 idxNat)) (by simpa [p, hmn, idxNat] using hidxEv)
          have hl7Set : sSet7.locals 7 = some (.int IntTy.i32 idxNat) := by simp [sSet7]
          have hl0Set3 : sSet3.locals 0 = some (.ptr brPtr 0) := by simpa [sSet3, sSet6] using hl0Call
          have hl1Set3 : sSet3.locals 1 = some (.ptr infoPtr 0) := by simpa [sSet3, sSet6] using hl1Set
          have hl2Set3 : sSet3.locals 2 = some (.int IntTy.i32 tbl) := by simpa [sSet3, sSet6] using hl2Set
          have hValEv := eval_info_val sSet7 infoPtr tbl idxNat st
            (by simpa [sSet7] using hH3) (by simpa [sSet7] using hl1Set3)
            (by simpa [sSet7] using hl2Set3) hl7Set htbl hidx
          let symVal : Nat := (st.huffVals.getD tbl []).getD idxNat 0
          let sFinal : State := ⟨sSet7.locals,
            Mem.upd sSet7.mem brPtr (jbrBlockVO bd off esize r.2.bytePos r.2.bitbuf r.2.bitcount
              saw r.1 symVal tail), sSet7.ro⟩
          have hStoreEx : ExS Gen.prog sSet7 dhStoreSym .normal sFinal := by
            unfold dhStoreSym
            have hf : EvE Gen.prog sSet7 (.field (.var 0) 40) (.ptr brPtr 40) :=
              EvE.field (EvE.var (by simpa [sSet7] using hl0Set3))
                (ptrAddN_ok (by simpa [sSet7, sSet3, sSet6] using hmCall)
                  (by simp [jbrBlockVO, encodeLE_length] <;> omega))
            have hst : store sSet7.mem (.int IntTy.u8) (.ptr brPtr 40) (.int IntTy.u8 symVal) =
                .ok (Mem.upd sSet7.mem brPtr
                  (jbrBlockVO bd off esize r.2.bytePos r.2.bitbuf r.2.bitcount saw r.1 symVal tail)) := by
              have hmSet7 : sSet7.mem brPtr =
                  some (jbrBlockVO bd off esize r.2.bytePos r.2.bitbuf r.2.bitcount saw r.1 sym tail) := by
                simpa [sSet7, sSet3, sSet6] using hmCall
              simpa [jbrBlockVO, IntTy.u8] using
                (store_jbrVO_sym sSet7.mem brPtr bd off esize r.2.bytePos r.2.bitbuf r.2.bitcount
                  saw r.1 sym symVal tail hmSet7 (hH.valsByte idxNat hidx))
            exact ExS.store (p := Gen.prog) (s := sSet7) (ty := (.int IntTy.u8))
              (a := (.field (.var 0) 40)) (e := (.load (.int IntTy.u8) dhValAddr))
              (pa := (.ptr brPtr 40)) (v := (.int IntTy.u8 symVal))
              hf (by simpa [symVal] using hValEv) (by simpa [sFinal] using (hinv.ro)) hst
          have hRetEx : ExS Gen.prog sFinal dhRet1 (.ret (some (.int IntTy.i32 1))) sFinal :=
            ExS.ret (EvE.const _)
          have hRangeTrue : EvE Gen.prog sSet3 dhInRange (boolVal true) :=
            EvE.land_true hgeTrue (truthy_boolVal true) hleTrue (truthy_boolVal true)
          have hRangeIte : ExS Gen.prog sSet3
              (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip)
              (.ret (some (.int IntTy.i32 1))) sFinal :=
            ExS.ite (p := Gen.prog) (s := sSet3) (c := dhInRange)
              (a := (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1))) (b := .skip)
              (vc := boolVal true) (bc := true) (r := .ret (some (.int IntTy.i32 1))) (s' := sFinal)
              hRangeTrue (truthy_boolVal true)
              (ExS.seq hSet7Ex (ExS.seq hStoreEx hRetEx))
          have hInner : ExS Gen.prog sSet3
              (.seq (.ite dhPtrNeg .cont .skip)
                (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip))
              (.ret (some (.int IntTy.i32 1))) sFinal := ExS.seq hPtrSkip hRangeIte
          have hStepEx : ExS Gen.prog sCall dhStep (.ret (some (.int IntTy.i32 1))) sFinal := by
            unfold dhStep
            exact ExS.seq hSet6Ex (ExS.seq hSet3Ex hInner)
          have hRest : ExS Gen.prog sCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep)
              (.ret (some (.int IntTy.i32 1))) sFinal := ExS.seq hOkSkip hStepEx
          have hBody : ExS Gen.prog s0 dhLoopBody (.ret (some (.int IntTy.i32 1))) sFinal := by
            unfold dhLoopBody
            exact ExS.ite (p := Gen.prog) (s := s0) (c := dhGuard)
              (a := (.seq dhCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep))) (b := .brk)
              (vc := boolVal true) (bc := true) (r := .ret (some (.int IntTy.i32 1))) (s' := sFinal)
              hGuardEv (truthy_boolVal true) (ExS.seq hcallEx hRest)
          refine ⟨sFinal, .ret (some (.int IntTy.i32 1)), hBody, ?_⟩
          right; right
          have hvlt : r.1 < 2 := hbitlt
          refine ⟨rfl, r.1, hvlt, ⟨symVal, ⟨r.2.bytePos, r.2.bitbuf, r.2.bitcount⟩⟩, ?_, ?_, ?_⟩
          · rw [show k = (k - 1) + 1 by omega]
            rw [jpegHuffDecode.go]
            simp only [hspecGB]
            rw [if_neg hpneg]
            rw [if_pos ⟨hmnleInt, hleInt⟩]
            rfl
          · change sFinal.mem brPtr =
                some (jbrBlockVO bd off esize r.2.bytePos r.2.bitbuf r.2.bitcount saw r.1 symVal tail)
            simp [sFinal, Mem.upd, jbrBlockVO]
          · intro j hj
            simpa [sFinal, sSet7, sSet3, sSet6, sCall, Mem.upd, hj] using hotherG j hj
        · have hleFalse : EvE Gen.prog sSet3
              (.bin .le (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.load (.int IntTy.u16) dhMaxAddr)))
              (boolVal false) := by simpa [hle] using hleEv
          -- out of range: normal step
          have hRangeFalse : EvE Gen.prog sSet3 dhInRange (boolVal false) :=
            EvE.land_true hgeTrue (truthy_boolVal true) hleFalse (truthy_boolVal false)
          have hRangeSkip : ExS Gen.prog sSet3
              (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip)
              .normal sSet3 :=
            ExS.ite (p := Gen.prog) (s := sSet3) (c := dhInRange)
              (a := (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1))) (b := .skip)
              (vc := boolVal false) (bc := false) (r := .normal) (s' := sSet3)
              hRangeFalse (truthy_boolVal false) (by simpa using ExS.skip)
          have hInner : ExS Gen.prog sSet3
              (.seq (.ite dhPtrNeg .cont .skip)
                (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip))
              .normal sSet3 := ExS.seq hPtrSkip hRangeSkip
          have hStepBody : ExS Gen.prog sCall dhStep .normal sSet3 := by
            unfold dhStep
            exact ExS.seq hSet6Ex (ExS.seq hSet3Ex hInner)
          have hRest : ExS Gen.prog sCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep) .normal sSet3 :=
            ExS.seq hOkSkip hStepBody
          have hBody : ExS Gen.prog s0 dhLoopBody .normal sSet3 := by
            unfold dhLoopBody
            exact ExS.ite (p := Gen.prog) (s := s0) (c := dhGuard)
              (a := (.seq dhCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep))) (b := .brk)
              (vc := boolVal true) (bc := true) (r := .normal) (s' := sSet3)
              hGuardEv (truthy_boolVal true) (ExS.seq hcallEx hRest)
          obtain ⟨sNext, hNextEx, hl4Next, hlocNext, hmemNext, hroNext⟩ :=
            loop_step_exs sSet3 i hl4Set3 (by omega : i < 2147483647)
          refine ⟨sSet3, .normal, hBody, Or.inl ?_⟩
          refine ⟨Or.inl rfl, sNext, hNextEx, r.2.bytePos, r.2.bitbuf, r.2.bitcount, r.1, code', ?_, ?_⟩
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hlocNext 0 (by decide : 0 ≠ 4)]
              simpa [sSet3, sSet6] using hl0Call
            · rw [hlocNext 1 (by decide : 1 ≠ 4)]
              simpa [sSet3, sSet6] using hl1Call
            · rw [hlocNext 2 (by decide : 2 ≠ 4)]
              simpa [sSet3, sSet6] using hl2Call
            · rw [hlocNext 3 (by decide : 3 ≠ 4)]
              simpa [sSet3] using hl3Set3
            · exact hl4Next
            · rw [hmemNext]
              simpa [sSet3, sSet6] using hmCall
            · rw [hroNext]
              simpa [sSet3, sSet6] using (hinv.ro)
            · exact hbp'
            · exact hnw'
            · exact hbc'32
            · exact (by have := hbitlt; omega : r.1 < 4294967296)
            · exact hsym
            · exact codeLt'
            · omega
            · rw [hinv.spec]
              rw [show k = (k - 1) + 1 by omega]
              rw [jpegHuffDecode.go]
              simp only [hspecGB]
              rw [if_neg hpneg]
              have hmxn : 0 ≤ hmx := by simpa [hmx] using hH.mxNonneg i (by omega : i ≤ 16)
              have hn : (hmx.toNat : Int) = hmx := Int.toNat_of_nonneg hmxn
              have hcontra : ¬ ((code' : Int) ≤ hmx) := by
                rw [← hn]
                omega
              rw [if_neg (by intro h; exact hcontra h.2)]
              rfl
          · intro j hj
            rw [hmemNext]
            simpa [sSet3, sSet6, sCall, Mem.upd, hj] using hotherG j hj
      · have hgeFalse : EvE Gen.prog sSet3
            (.bin .ge (some IntTy.u32) (.var 3) (.cast IntTy.u32 (.load (.int IntTy.u16) dhMinAddr)))
            (boolVal false) := by simpa [hge] using hgeEv
        have hRangeFalse : EvE Gen.prog sSet3 dhInRange (boolVal false) :=
          EvE.land_false hgeFalse (truthy_boolVal false)
        have hRangeSkip : ExS Gen.prog sSet3
            (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip)
            .normal sSet3 :=
          ExS.ite (p := Gen.prog) (s := sSet3) (c := dhInRange)
            (a := (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1))) (b := .skip)
            (vc := boolVal false) (bc := false) (r := .normal) (s' := sSet3)
            hRangeFalse (truthy_boolVal false) (by simpa using ExS.skip)
        have hInner : ExS Gen.prog sSet3
            (.seq (.ite dhPtrNeg .cont .skip)
              (.ite dhInRange (.seq (.set 7 dhSetIdx) (.seq dhStoreSym dhRet1)) .skip))
            .normal sSet3 := ExS.seq hPtrSkip hRangeSkip
        have hStepBody : ExS Gen.prog sCall dhStep .normal sSet3 := by
          unfold dhStep
          exact ExS.seq hSet6Ex (ExS.seq hSet3Ex hInner)
        have hRest : ExS Gen.prog sCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep) .normal sSet3 :=
          ExS.seq hOkSkip hStepBody
        have hBody : ExS Gen.prog s0 dhLoopBody .normal sSet3 := by
          unfold dhLoopBody
          exact ExS.ite (p := Gen.prog) (s := s0) (c := dhGuard)
            (a := (.seq dhCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep))) (b := .brk)
            (vc := boolVal true) (bc := true) (r := .normal) (s' := sSet3)
            hGuardEv (truthy_boolVal true) (ExS.seq hcallEx hRest)
        obtain ⟨sNext, hNextEx, hl4Next, hlocNext, hmemNext, hroNext⟩ :=
          loop_step_exs sSet3 i hl4Set3 (by omega : i < 2147483647)
        refine ⟨sSet3, .normal, hBody, Or.inl ?_⟩
        refine ⟨Or.inl rfl, sNext, hNextEx, r.2.bytePos, r.2.bitbuf, r.2.bitcount, r.1, code', ?_, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hlocNext 0 (by decide : 0 ≠ 4)]
            simpa [sSet3, sSet6] using hl0Call
          · rw [hlocNext 1 (by decide : 1 ≠ 4)]
            simpa [sSet3, sSet6] using hl1Call
          · rw [hlocNext 2 (by decide : 2 ≠ 4)]
            simpa [sSet3, sSet6] using hl2Call
          · rw [hlocNext 3 (by decide : 3 ≠ 4)]
            simpa [sSet3] using hl3Set3
          · exact hl4Next
          · rw [hmemNext]
            simpa [sSet3, sSet6] using hmCall
          · rw [hroNext]
            simpa [sSet3, sSet6] using (hinv.ro)
          · exact hbp'
          · exact hnw'
          · exact hbc'32
          · exact (by have := hbitlt; omega : r.1 < 4294967296)
          · exact hsym
          · exact codeLt'
          · have hf := hinv.fuel
            omega
          · rw [hinv.spec]
            rw [show k = (k - 1) + 1 by omega]
            rw [jpegHuffDecode.go]
            simp only [hspecGB]
            rw [if_neg hpneg]
            have hmn0 : 0 ≤ hmn := by simpa [hmn] using hH.mnNonneg i (by omega : i ≤ 16)
            have hn : (hmn.toNat : Int) = hmn := Int.toNat_of_nonneg hmn0
            have hcontra : ¬ (hmn ≤ (code' : Int)) := by
              rw [← hn]
              omega
            rw [if_neg (by intro h; exact hcontra h.1)]
            rfl
        · intro j hj
          rw [hmemNext]
          change sSet3.mem j = s0.mem j
          simpa [sSet3, sSet6, sCall, Mem.upd, hj] using hotherG j hj

/-! ## Fuel induction for the offset decode loop -/
theorem huff_loop_exsO (s0 : State) (brPtr infoPtr bd off : Nat) (tail data : List UInt8)
    (esize : Nat) (st : JpegSt) (tbl : Nat) (br0 : JBr)
    (bp bb bc saw val sym i code k : Nat)
    (hH : HuffInfoHyp s0.mem infoPtr st tbl)
    (hbd : bd < 4294967296) (hoff32 : off < 4294967295)
    (hbdne : bd ≠ brPtr) (hmdata : s0.mem bd = some data)
    (hesize : off + esize ≤ data.length) (hesize64 : esize < 18446744073709551616)
    (hsaw : saw < 4294967296) (htbl : tbl ≤ 7) (himin : 1 ≤ i)
    (hiUpper : i < 2147483648) (hinfo_ne : infoPtr ≠ brPtr)
    (hinv : HuffInvO s0 brPtr infoPtr bd off tail data esize st tbl br0
      bp bb bc saw val sym i code k) :
    ∃ s' o, ExS Gen.prog s0 dhLoop o s' ∧
      ((o = .normal ∧
        jpegHuffDecode.go (data.drop off) esize (st.huffVals.getD tbl [])
          (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
          16 1 0 br0 = none ∧
        ∃ bp' bb' bc' val' : Nat,
          s'.mem brPtr = some (jbrBlockVO bd off esize bp' bb' bc' saw val' sym tail) ∧
          (∀ j, j ≠ brPtr → s'.mem j = s0.mem j)) ∨
       (o = .ret (some (.int IntTy.i32 0)) ∧
        jpegHuffDecode.go (data.drop off) esize (st.huffVals.getD tbl [])
          (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
          16 1 0 br0 = none ∧
        ∃ bp' bb' bc' val' sw' : Nat,
          s'.mem brPtr = some (jbrBlockVO bd off esize bp' bb' bc' sw' val' sym tail) ∧
          (∀ j, j ≠ brPtr → s'.mem j = s0.mem j)) ∨
       (o = .ret (some (.int IntTy.i32 1)) ∧
        ∃ val' : Nat, val' < 2 ∧ ∃ r : Nat × JBr,
          jpegHuffDecode.go (data.drop off) esize (st.huffVals.getD tbl [])
            (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
            16 1 0 br0 = some r ∧
          s'.mem brPtr = some (jbrBlockVO bd off esize r.2.bytePos r.2.bitbuf r.2.bitcount
            saw val' r.1 tail) ∧
          (∀ j, j ≠ brPtr → s'.mem j = s0.mem j))) := by
  induction k generalizing s0 bp bb bc saw val sym i code with
  | zero =>
      have hi : 17 - i = 0 := hinv.fuel.symm
      have higt : 16 < i := by omega
      have hl4 := hinv.loc4
      have hmbr := hinv.mbr
      have hGuardFalse : EvE Gen.prog s0 dhGuard (boolVal false) := by
        unfold dhGuard
        refine EvE.bin (EvE.var hl4) (EvE.const _) ?_
        have h := bin_i32_le i 16
        rw [toInt_i32_small hiUpper,
          toInt_i32_small (by norm_num : 16 < 2147483648)] at h
        change evalBin .le (some IntTy.i32) (.int IntTy.i32 i) (.int IntTy.i32 16) =
          .ok (boolVal (decide ((i : Int) ≤ (16 : Int)))) at h
        have hn : ¬ ((i : Int) ≤ (16 : Int)) := by omega
        rw [decide_eq_false hn] at h
        exact h
      have hBodyBrk : ExS Gen.prog s0 dhLoopBody .brk s0 := by
        unfold dhLoopBody
        exact ExS.ite (p := Gen.prog) (s := s0) (c := dhGuard)
          (a := (.seq dhCall (.seq (.ite dhOkZero dhRet0 .skip) dhStep))) (b := .brk)
          (vc := boolVal false) (bc := false) (r := .brk) (s' := s0)
          hGuardFalse (truthy_boolVal false) (by simpa using ExS.brk)
      have hBody : ExS Gen.prog s0 dhLoop .normal s0 :=
        ExS.loop_brk (p := Gen.prog) (body := dhLoopBody) (step := dhLoopStep) hBodyBrk
      refine ⟨s0, .normal, hBody, Or.inl ?_⟩
      refine ⟨rfl, ?_, bp, bb, bc, val, hmbr, ?_⟩
      · rw [hinv.spec]
        rfl
      · intro j hj
        rfl
  | succ k ih =>
      have hguard : i ≤ 16 := by
        have hf := hinv.fuel
        omega
      obtain ⟨sBody, o, hBodyEx, hRest⟩ :=
        huff_step_exsO s0 brPtr infoPtr bd off tail data esize st tbl br0 bp bb bc saw val sym i code (k + 1)
          hH hbd hoff32 hbdne hmdata hesize hesize64 hsaw htbl himin hinfo_ne hinv hguard
      rcases hRest with hcont | hret0 | hret1
      · rcases hcont with ⟨ho, sNext, hStepEx, bp', bb', bc', val', code', hinvNext, hother⟩
        have hHNext : HuffInfoHyp sNext.mem infoPtr st tbl :=
          huffInfoHyp_preserve hH sNext.mem brPtr hinfo_ne hother
        have hbdne' : bd ≠ brPtr := hbdne
        have hmdataNext : sNext.mem bd = some data := by
          rw [hother bd hbdne']
          exact hmdata
        obtain ⟨sFinal, oFinal, hLoopFinal, hDoneFinal⟩ :=
          ih sNext bp' bb' bc' saw val' sym (i + 1) code'
            hHNext hmdataNext hsaw (by omega) (by omega) hinvNext
        refine ⟨sFinal, oFinal, ?_, ?_⟩
        · exact ExS.loop_next (p := Gen.prog) (body := dhLoopBody) (step := dhLoopStep)
            (s1 := sBody) (s2 := sNext) (r := oFinal) (o := o)
            hBodyEx ho hStepEx hLoopFinal
        · rcases hDoneFinal with hnormF | hret0F | hret1F
          · rcases hnormF with ⟨hoF, hspecF, bp2, bb2, bc2, val2, hmF, hotherF⟩
            refine Or.inl ⟨hoF, hspecF, bp2, bb2, bc2, val2, hmF, ?_⟩
            intro j hj
            rw [hotherF j hj]
            exact hother j hj
          · rcases hret0F with ⟨hoF, hspecF, bp2, bb2, bc2, val2, sw2, hmF, hotherF⟩
            refine Or.inr (Or.inl ⟨hoF, hspecF, bp2, bb2, bc2, val2, sw2, hmF, ?_⟩)
            intro j hj
            rw [hotherF j hj]
            exact hother j hj
          · rcases hret1F with ⟨hoF, val2, hv2, r2, hspecF, hmF, hotherF⟩
            refine Or.inr (Or.inr ⟨hoF, val2, hv2, r2, hspecF, hmF, ?_⟩)
            intro j hj
            rw [hotherF j hj]
            exact hother j hj
      · rcases hret0 with ⟨ho, hspec, bp', bb', bc', val', sw', hmFinal, hother⟩
        refine ⟨sBody, .ret (some (.int IntTy.i32 0)), ?_, ?_⟩
        · have hb0 : ExS Gen.prog s0 dhLoopBody (.ret (some (.int IntTy.i32 0))) sBody := by
            rw [← ho]
            exact hBodyEx
          exact ExS.loop_ret (p := Gen.prog) (body := dhLoopBody) (step := dhLoopStep)
            (v := some (.int IntTy.i32 0)) hb0
        · right; left
          have hspec0 : jpegHuffDecode.go (data.drop off) esize (st.huffVals.getD tbl [])
              (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
              16 1 0 br0 = none := by
            rw [hinv.spec]
            exact hspec
          exact ⟨rfl, hspec0, bp', bb', bc', val', sw', hmFinal, hother⟩
      · rcases hret1 with ⟨ho, val', hv, r, hspec, hmFinal, hother⟩
        refine ⟨sBody, .ret (some (.int IntTy.i32 1)), ?_, ?_⟩
        · have hb1 : ExS Gen.prog s0 dhLoopBody (.ret (some (.int IntTy.i32 1))) sBody := by
            rw [← ho]
            exact hBodyEx
          exact ExS.loop_ret (p := Gen.prog) (body := dhLoopBody) (step := dhLoopStep)
            (v := some (.int IntTy.i32 1)) hb1
        · right; right
          have hspec0 : jpegHuffDecode.go (data.drop off) esize (st.huffVals.getD tbl [])
              (huffTables st tbl).1 (huffTables st tbl).2.1 (huffTables st tbl).2.2
              16 1 0 br0 = some r := by
            rw [hinv.spec]
            exact hspec
          exact ⟨rfl, val', hv, r, hspec0, hmFinal, hother⟩

/-! ## Full offset refinement -/
/-- Offset-generalized `ni_jpeg_decode_huffman` refinement.  Valid-table runs
    reuse `huff_loop_exsO`; invalid-table runs reuse
    `ni_jpeg_decode_huffman_invalid_exs`. -/
theorem ni_jpeg_decode_huffman_exs_off (m : Mem) (brPtr infoPtr tbl : Nat)
    (st : JpegSt) (hH : HuffInfoHyp m infoPtr st tbl) (htbl : tbl ≤ 7)
    (tail data : List UInt8) (esize bd off : Nat) (bp bb bc saw val sym : Nat)
    (hmbr : m brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail))
    (hbd : bd < 4294967296) (hoff32 : off < 4294967295)
    (hbdne : bd ≠ brPtr) (hmdata : m bd = some data)
    (hesize : off + esize ≤ data.length) (hesize64 : esize < 18446744073709551616)
    (hsaw : saw < 4294967296) (hbp : bp ≤ esize) (hbc32 : bc ≤ 31)
    (hnw : (bb + 1) * 2 ^ (8 * brSteps 1 bc) ≤ 4294967296)
    (hval : val < 4294967296) (hsym : sym < 256) (hinfo_ne : infoPtr ≠ brPtr)
    (ro : Bool) (hro : ro = false) :
    ∃ s' o, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr brPtr 0, .ptr infoPtr 0, .int IntTy.i32 tbl], m, ro⟩
      Gen.ni_jpeg_decode_huffman.body o s' ∧
      ((o = .ret (some (.int IntTy.i32 0)) ∧
          jpegHuffDecode (data.drop off) esize st tbl ⟨bp, bb, bc⟩ = none ∧
          (∀ j, j ≠ brPtr → s'.mem j = m j)) ∨
       (o = .ret (some (.int IntTy.i32 1)) ∧
          ∃ val' : Nat, val' < 2 ∧ ∃ r : Nat × JBr,
            jpegHuffDecode (data.drop off) esize st tbl ⟨bp, bb, bc⟩ = some r ∧
            s'.mem brPtr = some (jbrBlockVO bd off esize r.2.bytePos r.2.bitbuf r.2.bitcount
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
    have hmbr2 : s2.mem brPtr = some (jbrBlockVO bd off esize bp bb bc saw val sym tail) := by
      simpa [s2, s1, s0] using hmbr
    have hinv : HuffInvO s2 brPtr infoPtr bd off tail data esize st tbl ⟨bp, bb, bc⟩
        bp bb bc saw val sym 1 0 16 := by
      refine ⟨hl0_2, hl1_2, hl2_2, hl3_2, hl4_2, hmbr2, hro, hbp, hnw, hbc32,
        hval, hsym, ?_, rfl, ?_⟩
      · simp
      · rfl
    obtain ⟨s3, o, hLoop, hLoopSpec⟩ :=
      huff_loop_exsO s2 brPtr infoPtr bd off tail data esize st tbl ⟨bp, bb, bc⟩
        bp bb bc saw val sym 1 0 16 hH hbd hoff32 hbdne hmdata hesize hesize64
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
