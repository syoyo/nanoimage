/-
  Concrete DC stage match theorem for one block component.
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
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegBrGetBits
import NANO.C.Proofs.NiJpegBrOffset
import NANO.C.Proofs.NiJpegHuffmanOff
import NANO.C.Proofs.NiJpegPure
import NANO.C.Proofs.NiJpegDecodeEntry
import NANO.C.Proofs.NiJpegDecodeDc
import NANO.C.Proofs.NiJpegDecodeBlock
import NANO.C.Proofs.NiJpegDecodeRowExact
import NANO.C.Proofs.NiJpegHuffman
import NANO.C.Proofs.NiJpegHuffmanTop
import NANO.C.Proofs.NiJpegBlockDc
import NANO.C.Proofs.NiJpegBlockCtx
import NANO.C.Proofs.NiJpegBlockDcRefine
import NANO.C.Proofs.NiJpegBlockFacts

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs
open NANO NANO.C

theorem ni_jpeg_dc_stage_match
    (ctx : JpegBlockCtx) (base infoPtr blockPtr brPtr declkPtr tmpPtr : Nat)
    (s : State) (dj : DJ)
    (i : JpegStageInv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj)
    (hl37 : s.locals 37 = some (.int ⟨64, false⟩ base))
    (hw : JpegRangeWrapped dj.blocks base)
    (hr : DcSignedRanges dj ctx.c) :
    match jpegDecodeDc ctx.st ctx.ent ctx.esize dj ctx.c base ctx.qtbl ctx.dcTbl with
    | .ok dj' =>
        ∃ s' : State,
          ExS Gen.prog s (niJpegDecodeDcStmtG (dcPredLocal ctx.c)) .normal s' ∧
          JpegStageInvP ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s' dj' ∧
          (∀ j, j < 19 → s'.locals j = s.locals j) ∧
          (∀ a, a ≠ blockPtr → a ≠ brPtr → s'.mem a = s.mem a) ∧
          JpegRangeWrapped dj'.blocks base ∧
          s'.locals 37 = s.locals 37
    | .error e =>
        (e = 12 ∨ e = 13 ∨ e = 14) ∧
        ∃ s' : State,
          ExS Gen.prog s (niJpegDecodeDcStmtG (dcPredLocal ctx.c))
            (.ret (some (.int ⟨32, true⟩ e))) s' := by
  let pred := dcPredLocal ctx.c
  have hpredDef : pred = dcPredLocal ctx.c := rfl
  have hpredCases : pred = 22 ∨ pred = 23 ∨ pred = 24 := by
    rcases i.hcCases with h | h | h <;> simp [pred, dcPredLocal, h]
  have hlpred0 : s.locals pred =
      some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (jpegPd dj ctx.c))) := by
    rcases i.hcCases with h | h | h
    · have hp := i.hpd0; simp [pred, dcPredLocal, h, jpegPd] at hp ⊢; exact hp
    · have hp := i.hpd1; simp [pred, dcPredLocal, h, jpegPd] at hp ⊢; exact hp
    · have hp := i.hpd2; simp [pred, dcPredLocal, h, jpegPd] at hp ⊢; exact hp
  let q0 : Nat := (ctx.st.quant.getD ctx.qtbl []).getD 0 0
  have hqLt : q0 < 256 := ctx.hQuantLt 0 (by norm_num)
  have hqNonneg : (0 : Int) ≤ (q0 : Int) := by exact_mod_cast Nat.zero_le q0
  have hqLtI : (q0 : Int) < 256 := by exact_mod_cast hqLt
  have hpdcOld : jpegPd dj ctx.c = (if ctx.c = 0 then dj.pd0 else if ctx.c = 1 then dj.pd1 else dj.pd2) := by
    simp [jpegPd]
  cases hh : jpegHuffDecode ctx.ent ctx.esize ctx.st ctx.dcTbl dj.br with
  | none =>
      obtain ⟨s1, sH, hcall, hs1eq, hpres⟩ :=
        dc_huff_none_call ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj i hh
      subst s1
      let s1 : State := dcAfterCall s sH 0
      have hcall' : ExS Gen.prog s dcHuffStmt .normal s1 := hcall
      have hl31 : s1.locals 31 = some (.int ⟨32, true⟩ 0) :=
        dcAfterCall_locals_31 s sH 0
      have hG12 := dc_gate12_ret12_exs s1 hl31
      have hFull := dc_body_ret12_asm pred 12 s s1 hcall' hG12
      have hd : jpegDecodeDc ctx.st ctx.ent ctx.esize dj ctx.c base ctx.qtbl ctx.dcTbl =
          .error 12 := by unfold jpegDecodeDc; rw [hh]; rfl
      rw [hd]
      exact ⟨Or.inl rfl, s1, hFull⟩
  | some pair =>
      rcases pair with ⟨sym, br1⟩
      obtain ⟨s1, sH, val', hcall, hs1eq, hval'2, hsym256, hbr1bb, hbr1bp,
        hbr1bc, hmemBr1, hpres⟩ :=
        dc_huff_some_call ctx base infoPtr blockPtr brPtr declkPtr tmpPtr s dj i sym br1 hh
      subst s1
      let s1 : State := dcAfterCall s sH 1
      have hcall' : ExS Gen.prog s dcHuffStmt .normal s1 := hcall
      let djh : DJ := { dj with br := br1 }
      have hl31 : s1.locals 31 = some (.int ⟨32, true⟩ 1) :=
        dcAfterCall_locals_31 s sH 1
      have hG12 := dc_gate12_false_exs s1 hl31
      have hLoc1 : ∀ j, j ≠ 31 → s1.locals j = s.locals j :=
        fun j hj => dcAfterCall_locals_other s sH 1 j hj
      have hMem1 : ∀ j, j ≠ brPtr → s1.mem j = s.mem j := by
        intro j hj; exact hpres j hj
      have hl8_1 := (hLoc1 8 (by decide)).trans i.hl8
      have hl2_1 := (hLoc1 2 (by decide)).trans i.hl2
      have hro_1 : s1.ro = false := by simpa [s1, dcAfterCall_ro] using i.hro
      have hF40 : EvE Gen.prog s1 (.field (.var 8) 40) (.ptr brPtr 40) :=
        EvE.field (EvE.var hl8_1) (ptrAddN_ok hmemBr1 (by simp [jbrBlockVO] <;> omega))
      have hLoadSym : EvE Gen.prog s1
          (.load (.int ⟨8, false⟩) (.field (.var 8) 40)) (.int ⟨8, false⟩ sym) :=
        EvE.load hF40 (jpeg_load_u8_at _ brPtr 40 sym
          (jbrBlockVO ctx.bd ctx.off ctx.esize br1.bytePos br1.bitbuf br1.bitcount
            i.hbr.saw val' sym ctx.tail) hmemBr1 (by simp [jbrBlockVO] <;> omega)
          (jbrBlockVO_slice_sym ctx.bd ctx.off ctx.esize br1.bytePos br1.bitbuf
            br1.bitcount i.hbr.saw val' sym ctx.tail) (by omega))
      let s2 : State := { s1 with locals := s1.locals.upd 28 (.int ⟨8, false⟩ sym) }
      have hSet28 : ExS Gen.prog s1 dcSetSymStmt .normal s2 := ExS.set hLoadSym
      have hl28_2 : s2.locals 28 = some (.int ⟨8, false⟩ sym) :=
        state_upd_locals_self s1 28 (.int ⟨8, false⟩ sym)
      have hl8_2 : s2.locals 8 = some (.ptr brPtr 0) := by
        rw [state_upd_locals_other s1 28 8 _ (by decide)]; exact hl8_1
      have hl2_2 : s2.locals 2 = some (.ptr infoPtr 0) := by
        rw [state_upd_locals_other s1 28 2 _ (by decide)]; exact hl2_1
      have hro_2 : s2.ro = false := hro_1
      have hLoc2 : ∀ j, j ≠ 28 → j ≠ 31 → s2.locals j = s.locals j := by
        intro j hj28 hj31
        rw [state_upd_locals_other s1 28 j _ hj28]
        exact hLoc1 j hj31
      have hMem2 : ∀ j, j ≠ brPtr → s2.mem j = s.mem j := by
        intro j hj; exact hMem1 j hj
      have hinfo_s2 : s2.mem infoPtr = some ctx.infoBlk := by
        rw [hMem2 infoPtr i.hInfoNeBr]; exact i.hinfo
      have hblocks_s2 : s2.mem blockPtr = some (jpegBlockWordsBytes djh.blocks) := by
        rw [hMem2 blockPtr i.hBrNeBlk.symm]; exact i.hblocks
      by_cases hsymGt : sym > 11
      · have hG13 := dc_gate13_ret13_exs s2 sym hl28_2 hsymGt hsym256
        have hFull := dc_body_ret13_asm pred 13 s s1 s2 hcall' hG12 hSet28 hG13
        have hd : jpegDecodeDc ctx.st ctx.ent ctx.esize dj ctx.c base ctx.qtbl ctx.dcTbl =
            .error 13 := by
          simp [jpegDecodeDc, hh, hsymGt, throw, throwThe, MonadExcept.throw,
            MonadExceptOf.throw, Bind.bind, Except.bind, Pure.pure, Except.pure]
        rw [hd]
        exact ⟨Or.inr (Or.inl rfl), s2, hFull⟩
      · have hsymle : sym ≤ 11 := by omega
        have hG13 := dc_gate13_false_exs s2 sym hl28_2 hsymle
        by_cases hsym0 : sym = 0
        · -- sym = 0
          have hpred_s2 : s2.locals pred =
              some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (jpegPd djh ctx.c))) := by
            have hne28 : pred ≠ 28 := by rcases hpredCases with h | h | h <;> omega
            have hne31 : pred ≠ 31 := by rcases hpredCases with h | h | h <;> omega
            rw [hLoc2 pred hne28 hne31]
            simpa [jpegPd, djh] using hlpred0
          have hl5_2 : s2.locals 5 = some (.ptr blockPtr 0) :=
            (hLoc2 5 (by decide) (by decide)).trans i.hl5
          have hl33_2 : s2.locals 33 = some (.int ⟨8, false⟩ ctx.qtbl) :=
            (hLoc2 33 (by decide) (by decide)).trans i.hl33
          have hl37_2 : s2.locals 37 = some (.int ⟨64, false⟩ base) :=
            (hLoc2 37 (by decide) (by decide)).trans hl37
          have hpdR0 : -2147483648 ≤ jpegPd djh ctx.c ∧ jpegPd djh ctx.c ≤ 2147483647 := by
            simpa [djh, jpegPd] using hr.pdRange
          have hprodR0 : -2147483648 ≤ jpegPd djh ctx.c * (q0 : Int) ∧
              jpegPd djh ctx.c * (q0 : Int) ≤ 2147483647 := by
            have hp := hr.prodRange 0 (by norm_num) (by norm_num) (q0 : Int) hqNonneg hqLtI
            simpa [djh, jpegPd] using hp
          have hl28_0 : s2.locals 28 = some (.int ⟨8, false⟩ 0) := by
            simpa [hsym0] using hl28_2
          have hIte := dc_symne_false_exs s2 pred hl28_0
          by_cases hbad : jpegPd djh ctx.c < -32768 ∨ jpegPd djh ctx.c > 32767
          · have hd : jpegDecodeDc ctx.st ctx.ent ctx.esize dj ctx.c base ctx.qtbl ctx.dcTbl =
                .error 13 := by
              rcases i.hcCases with h | h | h <;>
                simp [jpegDecodeDc, hh, hsymGt, hsym0, djh, jpegPd, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, Bind.bind, Except.bind, Pure.pure, Except.pure, h] at hbad ⊢ <;> first | omega | (split <;> first | rfl | omega)
            rw [hd]
            exact ⟨Or.inr (Or.inl rfl), dc_body_range_error pred s s1 s2 s2
              hcall' hG12 hSet28 hG13 hIte hpred_s2 hpdR0 hbad⟩
          obtain ⟨sP, hTailExs, hblocksP, hlocalsP, hroP, hmemP⟩ :=
            dc_tail_normal ctx base infoPtr blockPtr declkPtr tmpPtr brPtr pred s2 djh
              (jpegPd djh ctx.c) hl2_2 hl5_2 hl33_2 hl37_2 hpred_s2 hro_2 hinfo_s2
              hblocks_s2 i.hbaseLen i.hInfoNeBlk hpdR0 hbad hprodR0
          have hbody := dc_body_normal_asm pred s s1 s2 s2 sP
            hcall' hG12 hSet28 hG13 hIte hTailExs
          let dj' := dcStoreDJ djh base (jpegPd djh ctx.c) (q0 : Int)
          have hLocPre22 : 22 ≠ pred → s2.locals 22 = s.locals 22 :=
            fun _ => hLoc2 22 (by decide) (by decide)
          have hLocPre23 : 23 ≠ pred → s2.locals 23 = s.locals 23 :=
            fun _ => hLoc2 23 (by decide) (by decide)
          have hLocPre24 : 24 ≠ pred → s2.locals 24 = s.locals 24 :=
            fun _ => hLoc2 24 (by decide) (by decide)
          have hpre0 : djh.pd0 = if ctx.c = 0 then jpegPd djh ctx.c else dj.pd0 := by
            rcases i.hcCases with h | h | h <;> simp [djh, jpegPd, h]
          have hpre1 : djh.pd1 = if ctx.c = 1 then jpegPd djh ctx.c else dj.pd1 := by
            rcases i.hcCases with h | h | h <;> simp [djh, jpegPd, h]
          have hpre2 : djh.pd2 = if ctx.c = 2 then jpegPd djh ctx.c else dj.pd2 := by
            rcases i.hcCases with h | h | h <;> simp [djh, jpegPd, h]
          have hpds := dc_predictors_post ctx.c pred i.hcCases hpredDef s s2 sP
            dj djh dj' base (jpegPd djh ctx.c) (q0 : Int)
            hLocPre22 hLocPre23 hLocPre24 hpred_s2 hlocalsP rfl hpre0 hpre1 hpre2
            i.hpd0 i.hpd1 i.hpd2
          obtain ⟨hpd0P, hpd1P, hpd2P⟩ := hpds
          have hblocksPost : sP.mem blockPtr =
              some (jpegBlockWordsBytes dj'.blocks) := by simpa [dj', q0] using hblocksP
          have hblocksSet : dj'.blocks = dj.blocks.set base
              (jpegWrapI16 (((if ctx.c = 0 then dj'.pd0 else if ctx.c = 1 then dj'.pd1
                else dj'.pd2)) * (q0 : Int))) := by
            rcases i.hcCases with h | h | h <;> simp [dj', dcStoreDJ, djh, jpegPd, h]
          have hdecEq : dj'.dec = dj.dec := by simp [dj', dcStoreDJ, djh]
          have hMemP : ∀ j, j ≠ brPtr → j ≠ blockPtr → sP.mem j = s.mem j := by
            intro j hjBr hjBlk
            rw [hmemP j hjBlk]
            exact hMem2 j hjBr
          have hroP' : sP.ro = false := by
            rw [hroP]; exact hro_2
          have hlocsP : ∀ j, j ≠ 25 → j ≠ 28 → j ≠ 29 → j ≠ 30 → j ≠ 31 → j ≠ pred →
              sP.locals j = s.locals j := by
            intro j h25 h28 h29 h30 h31 hpred
            rw [hlocalsP, locals_upd_other_val (i := 25) (j := j) h25]
            exact hLoc2 j h28 h31
          have hbrP : BrRel ctx.bd ctx.off ctx.esize ctx.tail brPtr sP dj'.br := by
            refine {
              bp := br1.bytePos, bb := br1.bitbuf, bc := br1.bitcount,
              saw := i.hbr.saw, val := val', sym := sym
              hbr := ?_, hmem := ?_, hbp := hbr1bp, hbc := hbr1bc,
              hbb := hbr1bb, hval := by omega, hsym := hsym256,
              hsaw := i.hbr.hsaw }
            · simp [dj', dcStoreDJ, djh]
            · rw [hmemP brPtr i.hBrNeBlk]
              change sH.mem brPtr = some (jbrBlockVO ctx.bd ctx.off ctx.esize br1.bytePos
                br1.bitbuf br1.bitcount i.hbr.saw val' sym ctx.tail)
              exact hmemBr1
          have hpost := dc_post_inv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr pred
            hpredCases s sP dj dj' i hlocsP hpd0P hpd1P hpd2P hblocksPost hblocksSet
            hdecEq hMemP hroP' hbrP
          have hd : jpegDecodeDc ctx.st ctx.ent ctx.esize dj ctx.c base ctx.qtbl ctx.dcTbl =
              .ok dj' := by
            rcases i.hcCases with h | h | h <;>
              simp [h, jpegPd, djh] at hbad <;>
              simp [h, hbad, jpegDecodeDc, hh, hsymGt, hsym0, dj', dcStoreDJ, djh, jpegPd, q0,
              throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, Bind.bind,
              Except.bind, Pure.pure, Except.pure]
          rw [hd]
          have hlowP : ∀ j, j < 19 → sP.locals j = s.locals j := by
            have hpredgt : 22 ≤ pred := by rcases hpredCases with h | h | h <;> omega
            intro j hj
            exact hlocsP j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          have hmemP' : ∀ a, a ≠ blockPtr → a ≠ brPtr → sP.mem a = s.mem a := by
            intro a haBlk haBr
            exact hMemP a haBr haBlk
          have hwP : JpegRangeWrapped dj'.blocks base := by
            rw [hblocksSet]
            simpa [Nat.add_zero] using
              (jpegRangeWrapped_set dj.blocks base i.hbaseLen hw 0 (by decide) _)
          have hl37P : sP.locals 37 = s.locals 37 :=
            hlocsP 37 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by rcases hpredCases with h | h | h <;> omega)
          exact ⟨sP, hbody, hpost, hlowP, hmemP', hwP, hl37P⟩
        · -- sym ≠ 0
          have hsymne : sym ≠ 0 := hsym0
          have hsym1 : 1 ≤ sym := by omega
          have hsym32 : sym < 4294967296 := by omega
          cases hg : jpegGetBits ctx.ent ctx.esize sym djh.br with
          | none =>
              obtain ⟨s3, sG, hGcall, hs3eq, hpresG⟩ :=
                dc_getbits_none_call ctx s2 brPtr br1.bytePos br1.bitbuf br1.bitcount
                  i.hbr.saw val' sym hl8_2 hl28_2 hsymle hsymne hro_2
                  (by
                    change sH.mem brPtr = some (jbrBlockVO ctx.bd ctx.off ctx.esize
                      br1.bytePos br1.bitbuf br1.bitcount i.hbr.saw val' sym ctx.tail)
                    exact hmemBr1)
                  ctx.hBdLt ctx.hOff32 (by intro h; exact i.hBrNeBd h.symm)
                  (by rw [hMem2 ctx.bd i.hBrNeBd.symm]; exact i.hdata) ctx.hFullLe
                  ctx.hEsize64 i.hbr.hsaw (by omega) hsym256 hbr1bp hbr1bb hbr1bc hg
              subst s3
              let s3 : State := dcAfterCall s2 sG 0
              have hGcall' : ExS Gen.prog s2 dcGetBitsStmt .normal s3 := hGcall
              have hl31_0 : s3.locals 31 = some (.int ⟨32, true⟩ 0) :=
                dcAfterCall_locals_31 s2 sG 0
              have hG14 := dc_gate14_ret14_exs s3 hl31_0
              have hInner : ExS Gen.prog s2 (dcInnerStmtG' pred)
                  (.ret (some (.int ⟨32, true⟩ 14))) s3 := by
                simpa [dcInnerStmtG', dcGetBitsStmt] using
                  ExS.seq hGcall' (ExS.seq_ret (a := dcGate14Stmt)
                    (b := .seq dcSetValStmt (.seq dcSetExtStmt (dcSetPredStmtG pred))) hG14)
              have hIte := dc_symne_true_exs s2 s3 pred sym
                (.ret (some (.int ⟨32, true⟩ 14))) hl28_2 hsymne hsym256 hInner
              have hFull := dc_body_ret14_asm pred 14 s s1 s2 s3 hcall' hG12 hSet28 hG13 hIte
              have hd : jpegDecodeDc ctx.st ctx.ent ctx.esize dj ctx.c base ctx.qtbl ctx.dcTbl =
                  .error 14 := by
                simp [jpegDecodeDc, hh, hsymGt, hsym0, hg, djh, throw, throwThe,
                  MonadExcept.throw, MonadExceptOf.throw, Bind.bind, Except.bind,
                  Pure.pure, Except.pure]
              rw [hd]
              exact ⟨Or.inr (Or.inr rfl), s3, hFull⟩
          | some pair =>
              rcases pair with ⟨bval, br2⟩
              obtain ⟨s3, sG, hGcall, hs3eq, hbvalLt, hbr2bb, hbr2bp, hbr2bc,
                hmemBrG, hpresG⟩ :=
                dc_getbits_some_call ctx s2 brPtr br1.bytePos br1.bitbuf br1.bitcount
                  i.hbr.saw val' sym bval br2 hl8_2 hl28_2 hsymle hsymne hro_2
                  (by
                    change sH.mem brPtr = some (jbrBlockVO ctx.bd ctx.off ctx.esize
                      br1.bytePos br1.bitbuf br1.bitcount i.hbr.saw val' sym ctx.tail)
                    exact hmemBr1)
                  ctx.hBdLt ctx.hOff32 (by intro h; exact i.hBrNeBd h.symm)
                  (by rw [hMem2 ctx.bd i.hBrNeBd.symm]; exact i.hdata) ctx.hFullLe
                  ctx.hEsize64 i.hbr.hsaw (by omega) hsym256 hbr1bp hbr1bb hbr1bc hg
              subst s3
              let s3 : State := dcAfterCall s2 sG 1
              have hGcall' : ExS Gen.prog s2 dcGetBitsStmt .normal s3 := hGcall
              have hl31_1 : s3.locals 31 = some (.int ⟨32, true⟩ 1) :=
                dcAfterCall_locals_31 s2 sG 1
              have hG14 := dc_gate14_false_exs s3 hl31_1
              have hl8_3 : s3.locals 8 = some (.ptr brPtr 0) :=
                (dcAfterCall_locals_other s2 sG 1 8 (by decide)).trans hl8_2
              have hl28_3 : s3.locals 28 = some (.int ⟨8, false⟩ sym) :=
                (dcAfterCall_locals_other s2 sG 1 28 (by decide)).trans hl28_2
              have hro_3 : s3.ro = false := by rw [dcAfterCall_ro]; exact hro_2
              have hval32 : bval < 4294967296 := by
                have hp : 2 ^ sym ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hsymle
                norm_num at hp ⊢; omega
              have hF36 : EvE Gen.prog s3 (.field (.var 8) 36) (.ptr brPtr 36) :=
                EvE.field (EvE.var hl8_3) (ptrAddN_ok hmemBrG (by simp [jbrBlockVO] <;> omega))
              have hLoadVal : EvE Gen.prog s3
                  (.load (.int ⟨32, false⟩) (.field (.var 8) 36)) (.int ⟨32, false⟩ bval) :=
                EvE.load hF36 (load_u32_at _ brPtr 36 bval
                  (jbrBlockVO ctx.bd ctx.off ctx.esize br2.bytePos br2.bitbuf br2.bitcount
                    i.hbr.saw bval sym ctx.tail) hmemBrG (by simp [jbrBlockVO] <;> omega)
                  (jbrBlockVO_slice_val ctx.bd ctx.off ctx.esize br2.bytePos br2.bitbuf
                    br2.bitcount i.hbr.saw bval sym ctx.tail) hval32)
              let s4 : State := { s3 with locals := s3.locals.upd 29 (.int ⟨32, false⟩ bval) }
              have hSet29 : ExS Gen.prog s3 dcSetValStmt .normal s4 := ExS.set hLoadVal
              have hl29_4 : s4.locals 29 = some (.int ⟨32, false⟩ bval) :=
                state_upd_locals_self s3 29 (.int ⟨32, false⟩ bval)
              have hl28_4 : s4.locals 28 = some (.int ⟨8, false⟩ sym) := by
                rw [state_upd_locals_other s3 29 28 _ (by decide)]; exact hl28_3
              have hl8_4 : s4.locals 8 = some (.ptr brPtr 0) := by
                rw [state_upd_locals_other s3 29 8 _ (by decide)]; exact hl8_3
              have hro_4 : s4.ro = false := hro_3
              have hcSym := dc_sym_cast_u32 sym hsym256
              have hExt : EvE Gen.prog s4 (.call 37 [.var 29, .cast ⟨32, false⟩ (.var 28)])
                  (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (jpegExtend bval sym))) :=
                ni_jpeg_extend_call_ev s4 bval sym (IntTy.wrap ⟨32, true⟩ (jpegExtend bval sym))
                  hval32 hsym32 hl29_4 hl28_4 hcSym rfl
              let s5 : State := { s4 with locals := s4.locals.upd 30 (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (jpegExtend bval sym))) }
              have hSet30 : ExS Gen.prog s4 dcSetExtStmt .normal s5 := ExS.set hExt
              have hl8_5 : s5.locals 8 = some (.ptr brPtr 0) := by
                rw [state_upd_locals_other s4 30 8 _ (by decide)]; exact hl8_4
              have hl28_5 : s5.locals 28 = some (.int ⟨8, false⟩ sym) := by
                rw [state_upd_locals_other s4 30 28 _ (by decide)]; exact hl28_4
              have hro_5 : s5.ro = false := hro_4
              let djBits : DJ := { dj with br := br2 }
              let extI : Int := jpegExtend bval sym
              let pdcOld : Int := jpegPd dj ctx.c
              let pdcNew : Int := pdcOld + extI
              let dj2 : DJ := dcPdDJ djBits ctx.c extI
              have hextB := jpegExtend_abs_bound11 bval sym hsym1 hsymle hbvalLt
              have hpdOldR : -2147483648 ≤ pdcOld ∧ pdcOld ≤ 2147483647 := hr.pdRange
              have hpdNewR : -2147483648 ≤ pdcNew ∧ pdcNew ≤ 2147483647 :=
                hr.sumRange extI hextB.1 hextB.2
              have hlpred5 : s5.locals pred =
                  some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdcOld)) := by
                have hne28 : pred ≠ 28 := by rcases hpredCases with h | h | h <;> omega
                have hne29 : pred ≠ 29 := by rcases hpredCases with h | h | h <;> omega
                have hne30 : pred ≠ 30 := by rcases hpredCases with h | h | h <;> omega
                have hne31 : pred ≠ 31 := by rcases hpredCases with h | h | h <;> omega
                rw [state_upd_locals_other s4 30 pred _ hne30,
                  state_upd_locals_other s3 29 pred _ hne29,
                  dcAfterCall_locals_other s2 sG 1 pred hne31]
                rw [hLoc2 pred hne28 hne31]
                simpa [pdcOld, jpegPd, djh] using hlpred0
              have hl30_5 : s5.locals 30 = some (.int ⟨32, true⟩
                  (IntTy.wrap ⟨32, true⟩ extI)) := state_upd_locals_self s4 30 _
              have htoOld : IntTy.toInt ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdcOld) = pdcOld :=
                toInt_wrap_i32 hpdOldR.1 hpdOldR.2
              have htoExt : IntTy.toInt ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ extI) = extI :=
                toInt_wrap_i32 (by omega : -2147483648 ≤ extI) (by omega : extI ≤ 2147483647)
              have hadd : evalBin .add (some ⟨32, true⟩)
                  (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdcOld))
                  (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ extI)) =
                  .ok (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdcNew)) := by
                refine evalBin_i32_add_signed _ _ pdcNew ?_ hpdNewR.1 hpdNewR.2
                rw [htoOld, htoExt]
              have hAddPd : EvE Gen.prog s5
                  (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
                    (.cast ⟨32, true⟩ (.var pred)) (.cast ⟨32, true⟩ (.var 30))))
                  (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdcNew)) := by
                refine EvE.cast (EvE.bin
                  (EvE.cast (EvE.var hlpred5) (evalCast_i32_wrap_self pdcOld))
                  (EvE.cast (EvE.var hl30_5) (evalCast_i32_wrap_self extI)) hadd)
                  (evalCast_i32_wrap_self pdcNew)
              let s6 : State := { s5 with locals := s5.locals.upd pred (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ pdcNew)) }
              have hSetPred : ExS Gen.prog s5 (dcSetPredStmtG pred) .normal s6 :=
                ExS.set hAddPd
              have hInner : ExS Gen.prog s2 (dcInnerStmtG' pred) .normal s6 := by
                simpa [dcInnerStmtG', dcGetBitsStmt] using
                  ExS.seq hGcall' (ExS.seq hG14 (ExS.seq hSet29 (ExS.seq hSet30 hSetPred)))
              have hIte := dc_symne_true_exs s2 s6 pred sym .normal hl28_2 hsymne hsym256 hInner
              have hro_6 : s6.ro = false := hro_5
              have hMem6 : ∀ j, j ≠ brPtr → s6.mem j = s.mem j := by
                intro j hj
                rw [show s6.mem = sG.mem from rfl]
                rw [hpresG j hj]
                rw [hMem2 j hj]
              have hLoc6 : ∀ j, j ≠ pred → j ≠ 29 → j ≠ 30 → j ≠ 31 → j ≠ 28 →
                  s6.locals j = s.locals j := by
                intro j hpredj h29 h30 h31 h28
                rw [state_upd_locals_other s5 pred j _ hpredj]
                rw [state_upd_locals_other s4 30 j _ h30]
                rw [state_upd_locals_other s3 29 j _ h29]
                rw [dcAfterCall_locals_other s2 sG 1 j h31]
                exact hLoc2 j h28 h31
              have hl2_6 : s6.locals 2 = some (.ptr infoPtr 0) := by
                have hneP : 2 ≠ pred := by rcases hpredCases with h | h | h <;> omega
                rw [hLoc6 2 hneP (by decide) (by decide) (by decide) (by decide)]; exact i.hl2
              have hl5_6 : s6.locals 5 = some (.ptr blockPtr 0) := by
                have hneP : 5 ≠ pred := by rcases hpredCases with h | h | h <;> omega
                rw [hLoc6 5 hneP (by decide) (by decide) (by decide) (by decide)]; exact i.hl5
              have hl33_6 : s6.locals 33 = some (.int ⟨8, false⟩ ctx.qtbl) := by
                have hneP : 33 ≠ pred := by rcases hpredCases with h | h | h <;> omega
                rw [hLoc6 33 hneP (by decide) (by decide) (by decide) (by decide)]; exact i.hl33
              have hl37_6 : s6.locals 37 = some (.int ⟨64, false⟩ base) := by
                have hneP : 37 ≠ pred := by rcases hpredCases with h | h | h <;> omega
                rw [hLoc6 37 hneP (by decide) (by decide) (by decide) (by decide)]; exact hl37
              have hpdEq : jpegPd dj2 ctx.c = pdcNew := by
                rcases i.hcCases with h | h | h <;>
                  simp [dj2, djBits, dcPdDJ, jpegPd, pdcNew, pdcOld, extI, djh, h]
              have hlpred6 : s6.locals pred = some (.int ⟨32, true⟩
                  (IntTy.wrap ⟨32, true⟩ (jpegPd dj2 ctx.c))) := by
                rw [state_upd_locals_self s5 pred _]
                rw [hpdEq]
              have hinfo_6 : s6.mem infoPtr = some ctx.infoBlk := by
                rw [hMem6 infoPtr i.hInfoNeBr]; exact i.hinfo
              have hblocks_6 : s6.mem blockPtr = some (jpegBlockWordsBytes dj2.blocks) := by
                rw [hMem6 blockPtr i.hBrNeBlk.symm]
                rcases i.hcCases with h | h | h <;> simp [dj2, djBits, dcPdDJ, djh, h, i.hblocks]
              have hpdR2 : -2147483648 ≤ jpegPd dj2 ctx.c ∧ jpegPd dj2 ctx.c ≤ 2147483647 := by
                rw [hpdEq]; exact hpdNewR
              have hprodR2 : -2147483648 ≤ jpegPd dj2 ctx.c * (q0 : Int) ∧
                  jpegPd dj2 ctx.c * (q0 : Int) ≤ 2147483647 := by
                have hp := hr.prodRange extI hextB.1 hextB.2 (q0 : Int) hqNonneg hqLtI
                rw [hpdEq]; exact hp
              have hdj2blocks : dj2.blocks = dj.blocks := by
                rcases i.hcCases with h | h | h <;> simp [dj2, dcPdDJ, djBits, h]
              by_cases hbad : jpegPd dj2 ctx.c < -32768 ∨ jpegPd dj2 ctx.c > 32767
              · have hd : jpegDecodeDc ctx.st ctx.ent ctx.esize dj ctx.c base ctx.qtbl ctx.dcTbl =
                    .error 13 := by
                  rcases i.hcCases with h | h | h <;>
                    simp [jpegDecodeDc, hh, hsymGt, hsym0, djh, jpegPd, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, Bind.bind, Except.bind, Pure.pure, Except.pure, hg, dj2, djBits, dcPdDJ, extI, h] at hbad ⊢ <;> first | omega | (split <;> first | rfl | omega)
                rw [hd]
                exact ⟨Or.inr (Or.inl rfl), dc_body_range_error pred s s1 s2 s6
                  hcall' hG12 hSet28 hG13 hIte hlpred6 hpdR2 hbad⟩
              obtain ⟨sP, hTailExs, hblocksP, hlocalsP, hroP, hmemP⟩ :=
                dc_tail_normal ctx base infoPtr blockPtr declkPtr tmpPtr brPtr pred s6 dj2
                  (jpegPd dj2 ctx.c) hl2_6 hl5_6 hl33_6 hl37_6 hlpred6 hro_6 hinfo_6
                  hblocks_6 (by rw [hdj2blocks]; exact i.hbaseLen) i.hInfoNeBlk hpdR2 hbad hprodR2
              have hbody := dc_body_normal_asm pred s s1 s2 s6 sP
                hcall' hG12 hSet28 hG13 hIte hTailExs
              let dj' := dcStoreDJ dj2 base (jpegPd dj2 ctx.c) (q0 : Int)
              have hLocPre22 : 22 ≠ pred → s6.locals 22 = s.locals 22 := by
                intro hk; exact hLoc6 22 hk (by decide) (by decide) (by decide) (by decide)
              have hLocPre23 : 23 ≠ pred → s6.locals 23 = s.locals 23 := by
                intro hk; exact hLoc6 23 hk (by decide) (by decide) (by decide) (by decide)
              have hLocPre24 : 24 ≠ pred → s6.locals 24 = s.locals 24 := by
                intro hk; exact hLoc6 24 hk (by decide) (by decide) (by decide) (by decide)
              have hpre0 : dj2.pd0 = if ctx.c = 0 then jpegPd dj2 ctx.c else dj.pd0 := by
                rcases i.hcCases with h | h | h <;> simp [dj2, djBits, dcPdDJ, jpegPd, h]
              have hpre1 : dj2.pd1 = if ctx.c = 1 then jpegPd dj2 ctx.c else dj.pd1 := by
                rcases i.hcCases with h | h | h <;> simp [dj2, djBits, dcPdDJ, jpegPd, h]
              have hpre2 : dj2.pd2 = if ctx.c = 2 then jpegPd dj2 ctx.c else dj.pd2 := by
                rcases i.hcCases with h | h | h <;> simp [dj2, djBits, dcPdDJ, jpegPd, h]
              have hpds := dc_predictors_post ctx.c pred i.hcCases hpredDef s s6 sP
                dj dj2 dj' base (jpegPd dj2 ctx.c) (q0 : Int)
                hLocPre22 hLocPre23 hLocPre24 hlpred6 hlocalsP rfl hpre0 hpre1 hpre2
                i.hpd0 i.hpd1 i.hpd2
              obtain ⟨hpd0P, hpd1P, hpd2P⟩ := hpds
              have hblocksPost : sP.mem blockPtr =
                  some (jpegBlockWordsBytes dj'.blocks) := by simpa [dj', q0] using hblocksP
              have hblocksSet : dj'.blocks = dj.blocks.set base
                  (jpegWrapI16 (((if ctx.c = 0 then dj'.pd0 else if ctx.c = 1 then dj'.pd1
                    else dj'.pd2)) * (q0 : Int))) := by
                have hb2 : dj2.blocks = dj.blocks := by
                  rcases i.hcCases with h | h | h <;> simp [dj2, djBits, dcPdDJ, djh, h]
                rcases i.hcCases with h | h | h <;>
                  simp [dj', dcStoreDJ, jpegPd, hb2, h, dj2, djBits, dcPdDJ, jpegPd]
              have hdecEq : dj'.dec = dj.dec := by
                rcases i.hcCases with h | h | h <;> simp [dj', dcStoreDJ, dj2, djBits, dcPdDJ, djh, h]
              have hMemP : ∀ j, j ≠ brPtr → j ≠ blockPtr → sP.mem j = s.mem j := by
                intro j hjBr hjBlk
                rw [hmemP j hjBlk]
                exact hMem6 j hjBr
              have hroP' : sP.ro = false := by rw [hroP]; exact hro_6
              have hlocsP : ∀ j, j ≠ 25 → j ≠ 28 → j ≠ 29 → j ≠ 30 → j ≠ 31 → j ≠ pred →
                  sP.locals j = s.locals j := by
                intro j h25 h28 h29 h30 h31 hpred
                rw [hlocalsP, locals_upd_other_val (i := 25) (j := j) h25]
                exact hLoc6 j hpred h29 h30 h31 h28
              have hbrP : BrRel ctx.bd ctx.off ctx.esize ctx.tail brPtr sP dj'.br := by
                refine {
                  bp := br2.bytePos, bb := br2.bitbuf, bc := br2.bitcount,
                  saw := i.hbr.saw, val := bval, sym := sym
                  hbr := ?_, hmem := ?_, hbp := hbr2bp, hbc := hbr2bc,
                  hbb := hbr2bb, hval := hval32, hsym := hsym256,
                  hsaw := i.hbr.hsaw }
                · rcases i.hcCases with h | h | h <;>
                    simp [dj', dcStoreDJ, dj2, djBits, dcPdDJ, djh, h]
                · rw [hmemP brPtr i.hBrNeBlk]
                  change sG.mem brPtr = some (jbrBlockVO ctx.bd ctx.off ctx.esize br2.bytePos
                    br2.bitbuf br2.bitcount i.hbr.saw bval sym ctx.tail)
                  exact hmemBrG
              have hpost := dc_post_inv ctx base infoPtr blockPtr brPtr declkPtr tmpPtr pred
                hpredCases s sP dj dj' i hlocsP hpd0P hpd1P hpd2P hblocksPost hblocksSet
                hdecEq hMemP hroP' hbrP
              have hd : jpegDecodeDc ctx.st ctx.ent ctx.esize dj ctx.c base ctx.qtbl ctx.dcTbl =
                  .ok dj' := by
                rcases i.hcCases with h | h | h <;>
                  simp [h, jpegPd, dj2, djBits, dcPdDJ, extI] at hbad <;>
                  simp [hbad, jpegDecodeDc, hh, hsymGt, hsym0, hg, dj', dcStoreDJ, dj2, djBits,
                    dcPdDJ, djh, jpegPd, q0, extI, h, throw, throwThe, MonadExcept.throw,
                    MonadExceptOf.throw, Bind.bind, Except.bind, Pure.pure, Except.pure]
              rw [hd]
              have hlowP : ∀ j, j < 19 → sP.locals j = s.locals j := by
                have hpredgt : 22 ≤ pred := by rcases hpredCases with h | h | h <;> omega
                intro j hj
                exact hlocsP j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              have hmemP' : ∀ a, a ≠ blockPtr → a ≠ brPtr → sP.mem a = s.mem a := by
                intro a haBlk haBr
                exact hMemP a haBr haBlk
              have hwP : JpegRangeWrapped dj'.blocks base := by
                rw [hblocksSet]
                simpa [Nat.add_zero] using
                  (jpegRangeWrapped_set dj.blocks base i.hbaseLen hw 0 (by decide) _)
              have hl37P : sP.locals 37 = s.locals 37 :=
                hlocsP 37 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by rcases hpredCases with h | h | h <;> omega)
              exact ⟨sP, hbody, hpost, hlowP, hmemP', hwP, hl37P⟩

end NANO.C.Proofs
