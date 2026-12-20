/-
  Refinement of the six colour-type branches in `ni_png_decode_raw_into`
  loop0.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.NiPngDecodeRawHelpers
import NANO.C.Proofs.NiPngDecodeRawCopy
import NANO.C.Proofs.NiPngDecodeRawBranches

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 10000000

namespace NANO.C.Proofs
open NANO NANO.C

/-- Evaluate `cur_off + x * c` as stored into the scratch base locals. -/
theorem pdr_ev_base_addr {s : State} {curOff x c : Nat}
    (h34 : s.locals 34 = some (.int u64 curOff))
    (h39 : s.locals 39 = some (.int u32 x))
    (hx32 : x < 4294967296) (hc32 : c < 4294967296)
    (hprod : x * c < 18446744073709551616)
    (hsum : curOff + x * c < 18446744073709551616) :
    EvE Gen.prog s
      (.bin .add (some u64) (.var 34)
        (.bin .mul (some u64) (.cast u64 (.var 39))
          (.cast u64 (.const (.int u32 c)))))
      (.int u64 (curOff + x * c)) := by
  have hx := EvE.var (p := Gen.prog) (s := s) h34
  have h39e : EvE Gen.prog s (.var 39) (.int u32 x) := EvE.var h39
  have hcastX : EvE Gen.prog s (.cast u64 (.var 39)) (.int u64 x) :=
    pdr_ev_u64_cast_u32 h39e hx32
  have hcastC : EvE Gen.prog s (.cast u64 (.const (.int u32 c))) (.int u64 c) :=
    EvE.cast (EvE.const _) (u32_u64_cast c hc32)
  have hmul := pdr_ev_u64_mul_exact hcastX hcastC hprod
  exact pdr_ev_u64_add_exact hx hmul hsum

theorem pdr_getD_row_of_slice (rawBlk row : List UInt8) (curOff rowbytes : Nat)
    (hrowEq : (rawBlk.drop curOff).take rowbytes = row) :
    ∀ i < rowbytes, rawBlk.getD (curOff + i) 0 = row.getD i 0 := by
  intro i hi
  rw [← getD_drop_take rawBlk curOff rowbytes i hi, hrowEq]

/-- Colour type 4 (gray+alpha), either bit depth 8 or 16. -/
theorem pdr_ct4_branch_exs
    (s : State) (h : PngInfo) (d curRow rawBlk outBlk : List UInt8)
    (rawBd outBd curOff x o rowbytes bd : Nat)
    (h4 : s.locals 4 = some (.ptr outBd 0))
    (h1 : s.locals 1 = some (.ptr rawBd 0))
    (h41 : s.locals 41 = some (.int u64 o))
    (h39 : s.locals 39 = some (.int u32 x))
    (h34 : s.locals 34 = some (.int u64 curOff))
    (h9 : s.locals 9 = some (.int u32 bd))
    (hct : h.colorType = 4) (hbd : h.bitDepth = bd)
    (hmemRaw : s.mem rawBd = some rawBlk)
    (hmemOut : s.mem outBd = some outBlk)
    (hne : outBd ≠ rawBd)
    (hro : s.ro = false)
    (hout64 : outBlk.length < 18446744073709551616)
    (hraw64 : rawBlk.length < 18446744073709551616)
    (hrowEq : (rawBlk.drop curOff).take rowbytes = curRow)
    (hcurBound : curOff + rowbytes ≤ rawBlk.length)
    (hbdcase : bd = 8 ∨ bd = 16)
    (hx32 : x < 4294967296)
    (hraw8 : bd = 8 → x * 2 + 2 ≤ rowbytes)
    (hraw16 : bd = 16 → x * 4 + 4 ≤ rowbytes)
    (hout2 : bd = 8 → o + 2 ≤ outBlk.length)
    (hout4 : bd = 16 → o + 4 ≤ outBlk.length) :
    ∃ smp s', pngSample d h curRow x = some smp ∧
      ExS Gen.prog s pdrCt4Stmt .normal s' ∧
      s'.mem outBd = some (pngSetBytes outBlk o smp) ∧
      s'.mem rawBd = some rawBlk ∧
      (∀ b, b ≠ outBd → s'.mem b = s.mem b) ∧
      (∀ k, k < 43 → s'.locals k = s.locals k) ∧
      s'.ro = s.ro := by
  have hrawget := pdr_getD_row_of_slice rawBlk curRow curOff rowbytes hrowEq
  by_cases h8 : bd = 8
  · subst h8
    have hbd8 : h.bitDepth = 8 := hbd
    have hsample : pngSample d h curRow x =
        some [curRow.getD (x * 2) 0, curRow.getD (x * 2 + 1) 0] := by
      simp [pngSample, hct, hbd8]
    have hxrow := hraw8 rfl
    have hrawprod : x * 2 < 18446744073709551616 := by
      have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      omega
    have hrawsum : curOff + x * 2 < 18446744073709551616 := by
      have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      omega
    have hcond : EvE Gen.prog s
        (.bin .eq (some u32) (.var 9) (.const (.int u32 8))) (boolVal true) :=
      pdr_ev_u32_eq_true h9 rfl
    have hbaseEv := pdr_ev_base_addr (s := s) (curOff := curOff) (x := x) (c := 2)
      h34 h39 hx32 (by decide) hrawprod hrawsum
    let vbase : Nat := curOff + x * 2
    let s1 : State := { s with locals := s.locals.upd 46 (.int u64 vbase) }
    have hset : ExS Gen.prog s
        (.set 46 (.bin .add (some u64) (.var 34)
          (.bin .mul (some u64) (.cast u64 (.var 39))
            (.cast u64 (.const (.int u32 2)))))) .normal s1 :=
      ExS.set (i := 46) hbaseEv
    have h4_1 : s1.locals 4 = some (.ptr outBd 0) := by
      simp [s1, Locals.upd, (by decide : (4 : Nat) ≠ 46), h4]
    have h1_1 : s1.locals 1 = some (.ptr rawBd 0) := by
      simp [s1, Locals.upd, (by decide : (1 : Nat) ≠ 46), h1]
    have h41_1 : s1.locals 41 = some (.int u64 o) := by
      simp [s1, Locals.upd, (by decide : (41 : Nat) ≠ 46), h41]
    have h46_1 : s1.locals 46 = some (.int u64 vbase) := by
      simp [s1, Locals.upd]
    have hmemOut1 : s1.mem outBd = some outBlk := by
      show s.mem outBd = some outBlk; exact hmemOut
    have hbnd : ∀ j ∈ ([0, 1] : List Nat), vbase + j < rawBlk.length := by
      intro j hj
      simp at hj
      rcases hj with rfl | rfl
      · simp [vbase]; omega
      · simp [vbase]; omega
    have hj32 : ∀ j ∈ ([0, 1] : List Nat), j < 2 ^ 32 := by
      intro j hj
      simp at hj
      rcases hj with rfl | rfl <;> decide
    have houtb : o + ([0, 1] : List Nat).length ≤ outBlk.length := by
      simpa using hout2 rfl
    have hksmall : ([0, 1] : List Nat).length ≤ 4294967296 := by decide
    obtain ⟨outFinal, hcopy, hOutFinal⟩ :=
      pdr_copy_list_exs s1 outBd rawBd 46 o vbase outBlk rawBlk [0, 1]
        h4_1 h1_1 h41_1 h46_1 hmemOut1
        (by simpa using hmemRaw) hne hro hout64 hraw64 hbnd hj32 houtb hksmall
    have hlist : ([0, 1] : List Nat).map (fun j => rawBlk.getD (vbase + j) 0) =
        [curRow.getD (x * 2) 0, curRow.getD (x * 2 + 1) 0] := by
      simp only [List.map_cons, List.map_nil]
      have g0 : rawBlk.getD (vbase + 0) 0 = curRow.getD (x * 2) 0 := by
        have := hrawget (x * 2) (by omega)
        simpa [vbase] using this
      have g1 : rawBlk.getD (vbase + 1) 0 = curRow.getD (x * 2 + 1) 0 := by
        have := hrawget (x * 2 + 1) (by omega)
        have heq : vbase + 1 = curOff + (x * 2 + 1) := by simp [vbase]; omega
        rw [heq]; exact this
      rw [g0, g1]
    refine ⟨[curRow.getD (x * 2) 0, curRow.getD (x * 2 + 1) 0],
      { s1 with mem := s.mem.upd outBd outFinal }, hsample, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold pdrCt4Stmt
      refine ExS.ite hcond (truthy_boolVal true) ?_
      -- show sequence with generated set/copy
      have hseq : ExS Gen.prog s
          (.seq (.set 46 (.bin .add (some u64) (.var 34)
            (.bin .mul (some u64) (.cast u64 (.var 39))
              (.cast u64 (.const (.int u32 2))))))
            (pdrCopyStmt 46 0 [0, 1])) .normal
          { s1 with mem := s1.mem.upd outBd outFinal } :=
        ExS.seq hset hcopy
      simpa [s1, pdrCopyStmt, pdrCopyStore, pdrOutIdxExpr, pdrRawAddrExpr] using hseq
    · show (s.mem.upd outBd outFinal) outBd = some (pngSetBytes outBlk o
        [curRow.getD (x * 2) 0, curRow.getD (x * 2 + 1) 0])
      rw [Mem.upd_same, hOutFinal, hlist]
    · show (s.mem.upd outBd outFinal) rawBd = some rawBlk
      simp [Mem.upd, hne.symm, hmemRaw]
    · intro b hb
      change (s.mem.upd outBd outFinal) b = s.mem b
      simp [Mem.upd, hb]
    · intro k hk
      have hk46 : ¬ (k = 46) := by omega
      change (if k = 46 then some (.int u64 vbase) else s.locals k) = s.locals k
      simp only [if_neg hk46]
    · rfl
  · have h16 : bd = 16 := by omega
    subst h16
    have hbd16 : h.bitDepth = 16 := hbd
    have hsample : pngSample d h curRow x =
        some [curRow.getD (x * 4) 0, curRow.getD (x * 4 + 1) 0,
              curRow.getD (x * 4 + 2) 0, curRow.getD (x * 4 + 3) 0] := by
      simp [pngSample, hct, hbd16]
    have hxrow := hraw16 rfl
    have hrawprod : x * 4 < 18446744073709551616 := by
      have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      omega
    have hrawsum : curOff + x * 4 < 18446744073709551616 := by
      have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      omega
    have hcond : EvE Gen.prog s
        (.bin .eq (some u32) (.var 9) (.const (.int u32 8))) (boolVal false) :=
      pdr_ev_u32_eq_false h9 (by omega)
    have hbaseEv := pdr_ev_base_addr (s := s) (curOff := curOff) (x := x) (c := 4)
      h34 h39 hx32 (by decide) hrawprod hrawsum
    let vbase : Nat := curOff + x * 4
    let s1 : State := { s with locals := s.locals.upd 47 (.int u64 vbase) }
    have hset : ExS Gen.prog s
        (.set 47 (.bin .add (some u64) (.var 34)
          (.bin .mul (some u64) (.cast u64 (.var 39))
            (.cast u64 (.const (.int u32 4)))))) .normal s1 :=
      ExS.set (i := 47) hbaseEv
    have h4_1 : s1.locals 4 = some (.ptr outBd 0) := by
      simp [s1, Locals.upd, (by decide : (4 : Nat) ≠ 47), h4]
    have h1_1 : s1.locals 1 = some (.ptr rawBd 0) := by
      simp [s1, Locals.upd, (by decide : (1 : Nat) ≠ 47), h1]
    have h41_1 : s1.locals 41 = some (.int u64 o) := by
      simp [s1, Locals.upd, (by decide : (41 : Nat) ≠ 47), h41]
    have h47_1 : s1.locals 47 = some (.int u64 vbase) := by
      simp [s1, Locals.upd]
    have hmemOut1 : s1.mem outBd = some outBlk := by
      show s.mem outBd = some outBlk; exact hmemOut
    have hbnd : ∀ j ∈ ([0, 1, 2, 3] : List Nat), vbase + j < rawBlk.length := by
      intro j hj
      simp at hj
      rcases hj with rfl | rfl | rfl | rfl <;> (simp [vbase]; omega)
    have hj32 : ∀ j ∈ ([0, 1, 2, 3] : List Nat), j < 2 ^ 32 := by
      intro j hj
      simp at hj
      rcases hj with rfl | rfl | rfl | rfl <;> decide
    have houtb : o + ([0, 1, 2, 3] : List Nat).length ≤ outBlk.length := by
      simpa using hout4 rfl
    have hksmall : ([0, 1, 2, 3] : List Nat).length ≤ 4294967296 := by decide
    obtain ⟨outFinal, hcopy, hOutFinal⟩ :=
      pdr_copy_list_exs s1 outBd rawBd 47 o vbase outBlk rawBlk [0, 1, 2, 3]
        h4_1 h1_1 h41_1 h47_1 hmemOut1
        (by simpa using hmemRaw) hne hro hout64 hraw64 hbnd hj32 houtb hksmall
    have hlist : ([0, 1, 2, 3] : List Nat).map (fun j => rawBlk.getD (vbase + j) 0) =
        [curRow.getD (x * 4) 0, curRow.getD (x * 4 + 1) 0,
         curRow.getD (x * 4 + 2) 0, curRow.getD (x * 4 + 3) 0] := by
      simp only [List.map_cons, List.map_nil]
      have g0 : rawBlk.getD (vbase + 0) 0 = curRow.getD (x * 4) 0 := by
        have := hrawget (x * 4) (by omega); simpa [vbase] using this
      have g1 : rawBlk.getD (vbase + 1) 0 = curRow.getD (x * 4 + 1) 0 := by
        have := hrawget (x * 4 + 1) (by omega)
        have heq : vbase + 1 = curOff + (x * 4 + 1) := by simp [vbase]; omega
        rw [heq]; exact this
      have g2 : rawBlk.getD (vbase + 2) 0 = curRow.getD (x * 4 + 2) 0 := by
        have := hrawget (x * 4 + 2) (by omega)
        have heq : vbase + 2 = curOff + (x * 4 + 2) := by simp [vbase]; omega
        rw [heq]; exact this
      have g3 : rawBlk.getD (vbase + 3) 0 = curRow.getD (x * 4 + 3) 0 := by
        have := hrawget (x * 4 + 3) (by omega)
        have heq : vbase + 3 = curOff + (x * 4 + 3) := by simp [vbase]; omega
        rw [heq]; exact this
      rw [g0, g1, g2, g3]
    refine ⟨[curRow.getD (x * 4) 0, curRow.getD (x * 4 + 1) 0,
        curRow.getD (x * 4 + 2) 0, curRow.getD (x * 4 + 3) 0],
      { s1 with mem := s.mem.upd outBd outFinal }, hsample, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold pdrCt4Stmt
      refine ExS.ite hcond (truthy_boolVal false) ?_
      have hseq : ExS Gen.prog s
          (.seq (.set 47 (.bin .add (some u64) (.var 34)
            (.bin .mul (some u64) (.cast u64 (.var 39))
              (.cast u64 (.const (.int u32 4))))))
            (pdrCopyStmt 47 0 [0, 1, 2, 3])) .normal
          { s1 with mem := s1.mem.upd outBd outFinal } :=
        ExS.seq hset hcopy
      simpa [s1, pdrCopyStmt, pdrCopyStore, pdrOutIdxExpr, pdrRawAddrExpr] using hseq
    · show (s.mem.upd outBd outFinal) outBd = some (pngSetBytes outBlk o
        [curRow.getD (x * 4) 0, curRow.getD (x * 4 + 1) 0,
         curRow.getD (x * 4 + 2) 0, curRow.getD (x * 4 + 3) 0])
      rw [Mem.upd_same, hOutFinal, hlist]
    · show (s.mem.upd outBd outFinal) rawBd = some rawBlk
      simp [Mem.upd, hne.symm, hmemRaw]
    · intro b hb
      change (s.mem.upd outBd outFinal) b = s.mem b
      simp [Mem.upd, hb]
    · intro k hk
      have hk47 : ¬ (k = 47) := by omega
      change (if k = 47 then some (.int u64 vbase) else s.locals k) = s.locals k
      simp only [if_neg hk47]
    · rfl


theorem pdr_set_base_exs (s : State) (dst c curOff x : Nat)
    (h34 : s.locals 34 = some (.int u64 curOff))
    (h39 : s.locals 39 = some (.int u32 x))
    (hx32 : x < 4294967296) (hc32 : c < 4294967296)
    (hprod : x * c < 18446744073709551616)
    (hsum : curOff + x * c < 18446744073709551616) :
    ∃ s', ExS Gen.prog s
        (.set dst (.bin .add (some u64) (.var 34)
          (.bin .mul (some u64) (.cast u64 (.var 39))
            (.cast u64 (.const (.int u32 c)))))) .normal s' ∧
      s'.locals dst = some (.int u64 (curOff + x * c)) ∧
      (∀ k, k ≠ dst → s'.locals k = s.locals k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  let v : Nat := curOff + x * c
  let s' : State := { s with locals := s.locals.upd dst (.int u64 v) }
  have he := pdr_ev_base_addr (s := s) (curOff := curOff) (x := x) (c := c)
    h34 h39 hx32 hc32 hprod hsum
  refine ⟨s', ExS.set (i := dst) he, ?_, ?_, rfl, rfl⟩
  · change (if dst = dst then some (.int u64 v) else s.locals dst) = some (.int u64 v)
    simp
  · intro k hk
    change (if k = dst then some (.int u64 v) else s.locals k) = s.locals k
    rw [if_neg hk]

theorem pdr_copy_local_gen_exs
    (s : State) (outBd rawBd baseVar o rawBase : Nat)
    (outBlk rawBlk : List UInt8) (sources : List Nat) (smp : List UInt8)
    (h4 : s.locals 4 = some (.ptr outBd 0))
    (h1 : s.locals 1 = some (.ptr rawBd 0))
    (h41 : s.locals 41 = some (.int u64 o))
    (hbase : s.locals baseVar = some (.int u64 rawBase))
    (hmemOut : s.mem outBd = some outBlk)
    (hraw : s.mem rawBd = some rawBlk)
    (hne : outBd ≠ rawBd)
    (hro : s.ro = false)
    (hout64 : outBlk.length < 18446744073709551616)
    (hraw64 : rawBlk.length < 18446744073709551616)
    (hbnd : ∀ j ∈ sources, rawBase + j < rawBlk.length)
    (hj32 : ∀ j ∈ sources, j < 2 ^ 32)
    (houtb : o + sources.length ≤ outBlk.length)
    (hksmall : sources.length ≤ 4294967296)
    (hval : sources.map (fun j => rawBlk.getD (rawBase + j) 0) = smp) :
    ∃ s', ExS Gen.prog s (pdrCopyStmt baseVar 0 sources) .normal s' ∧
      s'.mem outBd = some (pngSetBytes outBlk o smp) ∧
      (∀ b, b ≠ outBd → s'.mem b = s.mem b) ∧
      s'.locals = s.locals ∧ s'.ro = s.ro := by
  obtain ⟨outFinal, hcopy, hOutFinal⟩ :=
    pdr_copy_list_exs s outBd rawBd baseVar o rawBase outBlk rawBlk sources
      h4 h1 h41 hbase hmemOut hraw hne hro hout64 hraw64 hbnd hj32 houtb hksmall
  refine ⟨{ s with mem := s.mem.upd outBd outFinal }, ?_, ?_, ?_, rfl, rfl⟩
  · simpa using hcopy
  · show (s.mem.upd outBd outFinal) outBd = some (pngSetBytes outBlk o smp)
    rw [Mem.upd_same, hOutFinal, hval]
  · intro b hb
    change (s.mem.upd outBd outFinal) b = s.mem b
    simp [Mem.upd, hb]

theorem pdr_copy_ite_exs
    (s1 : State) (outBd rawBd baseVar o rawBase : Nat)
    (outBlk rawBlk : List UInt8) (cgbi : Nat)
    (trueSrc falseSrc : List Nat) (trueSmp falseSmp : List UInt8)
    (h11 : s1.locals 11 = some (.int u32 cgbi))
    (hcgbi01 : cgbi = 0 ∨ cgbi = 1)
    (h4 : s1.locals 4 = some (.ptr outBd 0))
    (h1 : s1.locals 1 = some (.ptr rawBd 0))
    (h41 : s1.locals 41 = some (.int u64 o))
    (hbase : s1.locals baseVar = some (.int u64 rawBase))
    (hmemOut : s1.mem outBd = some outBlk)
    (hraw : s1.mem rawBd = some rawBlk)
    (hne : outBd ≠ rawBd)
    (hro : s1.ro = false)
    (hout64 : outBlk.length < 18446744073709551616)
    (hraw64 : rawBlk.length < 18446744073709551616)
    (htrueBnd : ∀ j ∈ trueSrc, rawBase + j < rawBlk.length)
    (hfalseBnd : ∀ j ∈ falseSrc, rawBase + j < rawBlk.length)
    (htrueJ32 : ∀ j ∈ trueSrc, j < 2 ^ 32)
    (hfalseJ32 : ∀ j ∈ falseSrc, j < 2 ^ 32)
    (htrueOut : o + trueSrc.length ≤ outBlk.length)
    (hfalseOut : o + falseSrc.length ≤ outBlk.length)
    (htrueSmall : trueSrc.length ≤ 4294967296)
    (hfalseSmall : falseSrc.length ≤ 4294967296)
    (htrueVal : trueSrc.map (fun j => rawBlk.getD (rawBase + j) 0) = trueSmp)
    (hfalseVal : falseSrc.map (fun j => rawBlk.getD (rawBase + j) 0) = falseSmp) :
    ∃ s', ExS Gen.prog s1
        (.ite (.bin .ne (some u32) (.var 11) (.const (.int u32 0)))
          (pdrCopyStmt baseVar 0 trueSrc) (pdrCopyStmt baseVar 0 falseSrc)) .normal s' ∧
      ((cgbi = 1 ∧ s'.mem outBd = some (pngSetBytes outBlk o trueSmp)) ∨
       (cgbi = 0 ∧ s'.mem outBd = some (pngSetBytes outBlk o falseSmp))) ∧
      s'.mem rawBd = some rawBlk ∧
      (∀ b, b ≠ outBd → s'.mem b = s1.mem b) ∧
      s'.locals = s1.locals ∧ s'.ro = s1.ro := by
  rcases hcgbi01 with hcg | hcg
  · subst hcg
    have hcond : EvE Gen.prog s1
        (.bin .ne (some u32) (.var 11) (.const (.int u32 0))) (boolVal false) :=
      pdr_ev_u32_ne_false h11 rfl
    obtain ⟨s', hEx, hOut, hPres, hLoc, hRo⟩ :=
      pdr_copy_local_gen_exs s1 outBd rawBd baseVar o rawBase outBlk rawBlk
        falseSrc falseSmp h4 h1 h41 hbase hmemOut hraw hne hro hout64 hraw64
        hfalseBnd hfalseJ32 hfalseOut hfalseSmall hfalseVal
    refine ⟨s', ?_, Or.inr ⟨rfl, hOut⟩, ?_, hPres, hLoc, hRo⟩
    · exact ExS.ite hcond (truthy_boolVal false) hEx
    · rw [hPres rawBd hne.symm]; exact hraw
  · subst hcg
    have hcond : EvE Gen.prog s1
        (.bin .ne (some u32) (.var 11) (.const (.int u32 0))) (boolVal true) :=
      pdr_ev_u32_ne_true h11 (by decide)
    obtain ⟨s', hEx, hOut, hPres, hLoc, hRo⟩ :=
      pdr_copy_local_gen_exs s1 outBd rawBd baseVar o rawBase outBlk rawBlk
        trueSrc trueSmp h4 h1 h41 hbase hmemOut hraw hne hro hout64 hraw64
        htrueBnd htrueJ32 htrueOut htrueSmall htrueVal
    refine ⟨s', ?_, Or.inl ⟨rfl, hOut⟩, ?_, hPres, hLoc, hRo⟩
    · exact ExS.ite hcond (truthy_boolVal true) hEx
    · rw [hPres rawBd hne.symm]; exact hraw

theorem pdr_map_raw_eq_row (rawBlk curRow : List UInt8) (curOff x c rowbytes base : Nat)
    (sources : List Nat)
    (hbase : base = curOff + x * c)
    (hrawget : ∀ i < rowbytes, rawBlk.getD (curOff + i) 0 = curRow.getD i 0)
    (hbnd : ∀ j ∈ sources, x * c + j < rowbytes) :
    sources.map (fun j => rawBlk.getD (base + j) 0) =
      sources.map (fun j => curRow.getD (x * c + j) 0) := by
  induction sources with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons]
    have hj : x * c + j < rowbytes := hbnd j (by simp)
    have hh : rawBlk.getD (base + j) 0 = curRow.getD (x * c + j) 0 := by
      have := hrawget (x * c + j) hj
      have hb : base + j = curOff + (x * c + j) := by omega
      rw [hb]; exact this
    have hrec : js.map (fun j => rawBlk.getD (base + j) 0) =
        js.map (fun j => curRow.getD (x * c + j) 0) :=
      ih (by intro k hk; exact hbnd k (by simp [hk]))
    rw [hh, hrec]

/-- Colour type 6 (RGBA), bit depth 8 or 16, with CgBI byte swaps. -/
theorem pdr_ct6_branch_exs
    (s : State) (h : PngInfo) (d curRow rawBlk outBlk : List UInt8)
    (rawBd outBd curOff x o rowbytes bd cgbi : Nat)
    (h4 : s.locals 4 = some (.ptr outBd 0))
    (h1 : s.locals 1 = some (.ptr rawBd 0))
    (h41 : s.locals 41 = some (.int u64 o))
    (h39 : s.locals 39 = some (.int u32 x))
    (h34 : s.locals 34 = some (.int u64 curOff))
    (h9 : s.locals 9 = some (.int u32 bd))
    (h11 : s.locals 11 = some (.int u32 cgbi))
    (hct : h.colorType = 6) (hbd : h.bitDepth = bd) (hcgbi : h.cgbi = cgbi)
    (hcgbi01 : cgbi = 0 ∨ cgbi = 1)
    (hmemRaw : s.mem rawBd = some rawBlk)
    (hmemOut : s.mem outBd = some outBlk)
    (hne : outBd ≠ rawBd)
    (hro : s.ro = false)
    (hout64 : outBlk.length < 18446744073709551616)
    (hraw64 : rawBlk.length < 18446744073709551616)
    (hrowEq : (rawBlk.drop curOff).take rowbytes = curRow)
    (hcurBound : curOff + rowbytes ≤ rawBlk.length)
    (hbdcase : bd = 8 ∨ bd = 16)
    (hx32 : x < 4294967296)
    (hraw8 : bd = 8 → x * 4 + 4 ≤ rowbytes)
    (hraw16 : bd = 16 → x * 8 + 8 ≤ rowbytes)
    (hout4 : bd = 8 → o + 4 ≤ outBlk.length)
    (hout8 : bd = 16 → o + 8 ≤ outBlk.length) :
    ∃ smp s', pngSample d h curRow x = some smp ∧
      ExS Gen.prog s pdrCtOtherStmt .normal s' ∧
      s'.mem outBd = some (pngSetBytes outBlk o smp) ∧
      s'.mem rawBd = some rawBlk ∧
      (∀ b, b ≠ outBd → s'.mem b = s.mem b) ∧
      (∀ k, k < 43 → s'.locals k = s.locals k) ∧
      s'.ro = s.ro := by
  have hrawget := pdr_getD_row_of_slice rawBlk curRow curOff rowbytes hrowEq
  by_cases h8 : bd = 8
  · subst h8
    have hbd8 : h.bitDepth = 8 := hbd
    have hxrow := hraw8 rfl
    have hrawprod : x * 4 < 18446744073709551616 := by
      have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      omega
    have hrawsum : curOff + x * 4 < 18446744073709551616 := by
      have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      omega
    have hcond8 : EvE Gen.prog s
        (.bin .eq (some u32) (.var 9) (.const (.int u32 8))) (boolVal true) :=
      pdr_ev_u32_eq_true h9 rfl
    obtain ⟨s1, hset, h48, hpres1, hmem1, hro1⟩ :=
      pdr_set_base_exs s 48 4 curOff x h34 h39 hx32 (by decide) hrawprod hrawsum
    have h4_1 : s1.locals 4 = some (.ptr outBd 0) := by
      have := hpres1 4 (by decide); rw [this]; exact h4
    have h1_1 : s1.locals 1 = some (.ptr rawBd 0) := by
      have := hpres1 1 (by decide); rw [this]; exact h1
    have h41_1 : s1.locals 41 = some (.int u64 o) := by
      have := hpres1 41 (by decide); rw [this]; exact h41
    have h11_1 : s1.locals 11 = some (.int u32 cgbi) := by
      have := hpres1 11 (by decide); rw [this]; exact h11
    have hmemOut1 : s1.mem outBd = some outBlk := by rw [hmem1]; exact hmemOut
    have hraw1 : s1.mem rawBd = some rawBlk := by rw [hmem1]; exact hmemRaw
    have hvTrue : ([2, 1, 0, 3] : List Nat).map
        (fun j => rawBlk.getD (curOff + x * 4 + j) 0) =
        [curRow.getD (x * 4 + 2) 0, curRow.getD (x * 4 + 1) 0,
         curRow.getD (x * 4) 0, curRow.getD (x * 4 + 3) 0] := by
      have hm := pdr_map_raw_eq_row rawBlk curRow curOff x 4 rowbytes (curOff + x * 4)
        [2, 1, 0, 3] rfl hrawget (by
          intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl <;> omega)
      simpa using hm
    have hvFalse : ([0, 1, 2, 3] : List Nat).map
        (fun j => rawBlk.getD (curOff + x * 4 + j) 0) =
        [curRow.getD (x * 4) 0, curRow.getD (x * 4 + 1) 0,
         curRow.getD (x * 4 + 2) 0, curRow.getD (x * 4 + 3) 0] := by
      have hm := pdr_map_raw_eq_row rawBlk curRow curOff x 4 rowbytes (curOff + x * 4)
        [0, 1, 2, 3] rfl hrawget (by
          intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl <;> omega)
      simpa using hm
    have hbndTrue : ∀ j ∈ ([2, 1, 0, 3] : List Nat),
        (curOff + x * 4) + j < rawBlk.length := by
      intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl <;> omega
    have hbndFalse : ∀ j ∈ ([0, 1, 2, 3] : List Nat),
        (curOff + x * 4) + j < rawBlk.length := by
      intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl <;> omega
    have hj32True : ∀ j ∈ ([2, 1, 0, 3] : List Nat), j < 2 ^ 32 := by
      intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl <;> decide
    have hj32False : ∀ j ∈ ([0, 1, 2, 3] : List Nat), j < 2 ^ 32 := by
      intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨s2, hite, hSm, hraw2, hPres2, hLoc2, hRo2⟩ :=
      pdr_copy_ite_exs s1 outBd rawBd 48 o (curOff + x * 4) outBlk rawBlk cgbi
        [2, 1, 0, 3] [0, 1, 2, 3]
        [curRow.getD (x * 4 + 2) 0, curRow.getD (x * 4 + 1) 0,
         curRow.getD (x * 4) 0, curRow.getD (x * 4 + 3) 0]
        [curRow.getD (x * 4) 0, curRow.getD (x * 4 + 1) 0,
         curRow.getD (x * 4 + 2) 0, curRow.getD (x * 4 + 3) 0]
        h11_1 hcgbi01 h4_1 h1_1 h41_1 h48 hmemOut1 hraw1 hne (by rw [hro1]; exact hro) hout64 hraw64
        hbndTrue hbndFalse hj32True hj32False
        (by simpa using hout4 rfl) (by simpa using hout4 rfl)
        (by decide) (by decide) hvTrue hvFalse
    have hbody : ExS Gen.prog s
        (.seq (.set 48 (.bin .add (some u64) (.var 34)
          (.bin .mul (some u64) (.cast u64 (.var 39))
            (.cast u64 (.const (.int u32 4))))))
          (.ite (.bin .ne (some u32) (.var 11) (.const (.int u32 0)))
            (pdrCopyStmt 48 0 [2, 1, 0, 3]) (pdrCopyStmt 48 0 [0, 1, 2, 3])))
        .normal s2 := ExS.seq hset hite
    have hmempres : ∀ b, b ≠ outBd → s2.mem b = s.mem b := by
      intro b hb
      rw [hPres2 b hb]
      show s1.mem b = s.mem b
      rw [hmem1]
    have hlocpres : ∀ k, k < 43 → s2.locals k = s.locals k := by
      intro k hk
      rw [hLoc2]
      exact hpres1 k (by omega)
    have hro2' : s2.ro = s.ro := by rw [hRo2, hro1]
    rcases hcgbi01 with hcg | hcg
    · subst hcg
      have hsample : pngSample d h curRow x = some
          [curRow.getD (x * 4) 0, curRow.getD (x * 4 + 1) 0,
           curRow.getD (x * 4 + 2) 0, curRow.getD (x * 4 + 3) 0] := by
        simp [pngSample, hct, hbd8, hcgbi]
      rcases hSm with ⟨h1', hOutS⟩ | ⟨h0', hOutS⟩
      · omega
      · refine ⟨_, s2, hsample, ?_, ?_, ?_, hmempres, hlocpres, hro2'⟩
        · unfold pdrCtOtherStmt
          refine ExS.ite hcond8 (truthy_boolVal true) ?_
          simpa [pdrCopyStmt, pdrCopyStore, pdrOutIdxExpr, pdrRawAddrExpr] using hbody
        · rw [hOutS]
        · rw [hraw2]
    · subst hcg
      have hsample : pngSample d h curRow x = some
          [curRow.getD (x * 4 + 2) 0, curRow.getD (x * 4 + 1) 0,
           curRow.getD (x * 4) 0, curRow.getD (x * 4 + 3) 0] := by
        simp [pngSample, hct, hbd8, hcgbi]
      rcases hSm with ⟨h1', hOutS⟩ | ⟨h0', hOutS⟩
      · refine ⟨_, s2, hsample, ?_, ?_, ?_, hmempres, hlocpres, hro2'⟩
        · unfold pdrCtOtherStmt
          refine ExS.ite hcond8 (truthy_boolVal true) ?_
          simpa [pdrCopyStmt, pdrCopyStore, pdrOutIdxExpr, pdrRawAddrExpr] using hbody
        · rw [hOutS]
        · rw [hraw2]
      · omega
  · have h16 : bd = 16 := by omega
    subst h16
    have hbd16 : h.bitDepth = 16 := hbd
    have hxrow := hraw16 rfl
    have hrawprod : x * 8 < 18446744073709551616 := by
      have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      omega
    have hrawsum : curOff + x * 8 < 18446744073709551616 := by
      have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      omega
    have hcond16 : EvE Gen.prog s
        (.bin .eq (some u32) (.var 9) (.const (.int u32 8))) (boolVal false) :=
      pdr_ev_u32_eq_false h9 (by omega)
    obtain ⟨s1, hset, h49, hpres1, hmem1, hro1⟩ :=
      pdr_set_base_exs s 49 8 curOff x h34 h39 hx32 (by decide) hrawprod hrawsum
    have h4_1 : s1.locals 4 = some (.ptr outBd 0) := by
      have := hpres1 4 (by decide); rw [this]; exact h4
    have h1_1 : s1.locals 1 = some (.ptr rawBd 0) := by
      have := hpres1 1 (by decide); rw [this]; exact h1
    have h41_1 : s1.locals 41 = some (.int u64 o) := by
      have := hpres1 41 (by decide); rw [this]; exact h41
    have h11_1 : s1.locals 11 = some (.int u32 cgbi) := by
      have := hpres1 11 (by decide); rw [this]; exact h11
    have hmemOut1 : s1.mem outBd = some outBlk := by rw [hmem1]; exact hmemOut
    have hraw1 : s1.mem rawBd = some rawBlk := by rw [hmem1]; exact hmemRaw
    have hvTrue : ([4, 5, 2, 3, 0, 1, 6, 7] : List Nat).map
        (fun j => rawBlk.getD (curOff + x * 8 + j) 0) =
        [curRow.getD (x * 8 + 4) 0, curRow.getD (x * 8 + 5) 0,
         curRow.getD (x * 8 + 2) 0, curRow.getD (x * 8 + 3) 0,
         curRow.getD (x * 8) 0, curRow.getD (x * 8 + 1) 0,
         curRow.getD (x * 8 + 6) 0, curRow.getD (x * 8 + 7) 0] := by
      have hm := pdr_map_raw_eq_row rawBlk curRow curOff x 8 rowbytes (curOff + x * 8)
        [4, 5, 2, 3, 0, 1, 6, 7] rfl hrawget (by
          intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      simpa using hm
    have hvFalse : ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat).map
        (fun j => rawBlk.getD (curOff + x * 8 + j) 0) =
        [curRow.getD (x * 8) 0, curRow.getD (x * 8 + 1) 0,
         curRow.getD (x * 8 + 2) 0, curRow.getD (x * 8 + 3) 0,
         curRow.getD (x * 8 + 4) 0, curRow.getD (x * 8 + 5) 0,
         curRow.getD (x * 8 + 6) 0, curRow.getD (x * 8 + 7) 0] := by
      have hm := pdr_map_raw_eq_row rawBlk curRow curOff x 8 rowbytes (curOff + x * 8)
        [0, 1, 2, 3, 4, 5, 6, 7] rfl hrawget (by
          intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      simpa using hm
    have hbndTrue : ∀ j ∈ ([4, 5, 2, 3, 0, 1, 6, 7] : List Nat),
        (curOff + x * 8) + j < rawBlk.length := by
      intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hbndFalse : ∀ j ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat),
        (curOff + x * 8) + j < rawBlk.length := by
      intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hj32True : ∀ j ∈ ([4, 5, 2, 3, 0, 1, 6, 7] : List Nat), j < 2 ^ 32 := by
      intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hj32False : ∀ j ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List Nat), j < 2 ^ 32 := by
      intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨s2, hite, hSm, hraw2, hPres2, hLoc2, hRo2⟩ :=
      pdr_copy_ite_exs s1 outBd rawBd 49 o (curOff + x * 8) outBlk rawBlk cgbi
        [4, 5, 2, 3, 0, 1, 6, 7] [0, 1, 2, 3, 4, 5, 6, 7]
        [curRow.getD (x * 8 + 4) 0, curRow.getD (x * 8 + 5) 0,
         curRow.getD (x * 8 + 2) 0, curRow.getD (x * 8 + 3) 0,
         curRow.getD (x * 8) 0, curRow.getD (x * 8 + 1) 0,
         curRow.getD (x * 8 + 6) 0, curRow.getD (x * 8 + 7) 0]
        [curRow.getD (x * 8) 0, curRow.getD (x * 8 + 1) 0,
         curRow.getD (x * 8 + 2) 0, curRow.getD (x * 8 + 3) 0,
         curRow.getD (x * 8 + 4) 0, curRow.getD (x * 8 + 5) 0,
         curRow.getD (x * 8 + 6) 0, curRow.getD (x * 8 + 7) 0]
        h11_1 hcgbi01 h4_1 h1_1 h41_1 h49 hmemOut1 hraw1 hne (by rw [hro1]; exact hro) hout64 hraw64
        hbndTrue hbndFalse hj32True hj32False
        (by simpa using hout8 rfl) (by simpa using hout8 rfl)
        (by decide) (by decide) hvTrue hvFalse
    have hbody : ExS Gen.prog s
        (.seq (.set 49 (.bin .add (some u64) (.var 34)
          (.bin .mul (some u64) (.cast u64 (.var 39))
            (.cast u64 (.const (.int u32 8))))))
          (.ite (.bin .ne (some u32) (.var 11) (.const (.int u32 0)))
            (pdrCopyStmt 49 0 [4, 5, 2, 3, 0, 1, 6, 7])
            (pdrCopyStmt 49 0 [0, 1, 2, 3, 4, 5, 6, 7])))
        .normal s2 := ExS.seq hset hite
    have hmempres : ∀ b, b ≠ outBd → s2.mem b = s.mem b := by
      intro b hb
      rw [hPres2 b hb]
      show s1.mem b = s.mem b
      rw [hmem1]
    have hlocpres : ∀ k, k < 43 → s2.locals k = s.locals k := by
      intro k hk
      rw [hLoc2]
      exact hpres1 k (by omega)
    have hro2' : s2.ro = s.ro := by rw [hRo2, hro1]
    rcases hcgbi01 with hcg | hcg
    · subst hcg
      have hsample : pngSample d h curRow x = some
          [curRow.getD (x * 8) 0, curRow.getD (x * 8 + 1) 0,
           curRow.getD (x * 8 + 2) 0, curRow.getD (x * 8 + 3) 0,
           curRow.getD (x * 8 + 4) 0, curRow.getD (x * 8 + 5) 0,
           curRow.getD (x * 8 + 6) 0, curRow.getD (x * 8 + 7) 0] := by
        simp [pngSample, hct, hbd16, hcgbi]
      rcases hSm with ⟨h1', hOutS⟩ | ⟨h0', hOutS⟩
      · omega
      · refine ⟨_, s2, hsample, ?_, ?_, ?_, hmempres, hlocpres, hro2'⟩
        · unfold pdrCtOtherStmt
          refine ExS.ite hcond16 (truthy_boolVal false) ?_
          simpa [pdrCopyStmt, pdrCopyStore, pdrOutIdxExpr, pdrRawAddrExpr] using hbody
        · rw [hOutS]
        · rw [hraw2]
    · subst hcg
      have hsample : pngSample d h curRow x = some
          [curRow.getD (x * 8 + 4) 0, curRow.getD (x * 8 + 5) 0,
           curRow.getD (x * 8 + 2) 0, curRow.getD (x * 8 + 3) 0,
           curRow.getD (x * 8) 0, curRow.getD (x * 8 + 1) 0,
           curRow.getD (x * 8 + 6) 0, curRow.getD (x * 8 + 7) 0] := by
        simp [pngSample, hct, hbd16, hcgbi]
      rcases hSm with ⟨h1', hOutS⟩ | ⟨h0', hOutS⟩
      · refine ⟨_, s2, hsample, ?_, ?_, ?_, hmempres, hlocpres, hro2'⟩
        · unfold pdrCtOtherStmt
          refine ExS.ite hcond16 (truthy_boolVal false) ?_
          simpa [pdrCopyStmt, pdrCopyStore, pdrOutIdxExpr, pdrRawAddrExpr] using hbody
        · rw [hOutS]
        · rw [hraw2]
      · omega


theorem pdr_ev_load_u8_base_expr {s : State} {baseVar k b rawBase : Nat} {rawBlk : List UInt8}
    (h1 : s.locals 1 = some (.ptr b 0))
    (hbase : s.locals baseVar = some (.int u64 rawBase))
    (hmem : s.mem b = some rawBlk)
    (hraw64 : rawBlk.length < 18446744073709551616)
    (hbound : rawBase + k < rawBlk.length) (hk32 : k < 2 ^ 32) :
    EvE Gen.prog s
      (.load (.int u8) (.index (.var 1) (pdrRawAddrExpr baseVar k) 1))
      (.int u8 (byteAt rawBlk (rawBase + k))) := by
  have hidx := pdr_ev_raw_index_expr s b rawBase baseVar k rawBlk h1 hbase hmem hbound hraw64 hk32
  exact pdr_ev_load_u8_at hmem hidx hbound

theorem pdr_store_out_byte_exs
    (s : State) (outBd o k : Nat) (outBlk : List UInt8) (valExpr : Expr) (v : Nat)
    (h4 : s.locals 4 = some (.ptr outBd 0))
    (h41 : s.locals 41 = some (.int u64 o))
    (hmemOut : s.mem outBd = some outBlk)
    (hro : s.ro = false)
    (hout64 : outBlk.length < 18446744073709551616)
    (hvlt : v < 256) (hbound : o + k < outBlk.length) (hk32 : k < 2 ^ 32)
    (hval : EvE Gen.prog s valExpr (.int u8 v)) :
    ∃ s', ExS Gen.prog s
        (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr k) 1) valExpr) .normal s' ∧
      s' = { s with mem := s.mem.upd outBd (outBlk.set (o + k) v.toUInt8) } := by
  have h64 : o + k < 2 ^ 64 := by
    have hp : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    omega
  have haddr := pdr_ev_out_index_expr s outBd o k outBlk h4 h41 hmemOut hbound h64 hk32
  have hst0 := jhStoreU8 (m := s.mem) (b := outBd) (off := o + k) (v := v) (blk := outBlk)
    hmemOut (by omega) hvlt
  have hp := pdr_jbrPatch_one outBlk (o + k) v (by omega) hvlt
  have hst : store s.mem (.int u8) (.ptr outBd (o + k)) (.int u8 v) =
      .ok (s.mem.upd outBd (outBlk.set (o + k) v.toUInt8)) := by
    rw [← hp]; exact hst0
  exact ⟨{ s with mem := s.mem.upd outBd (outBlk.set (o + k) v.toUInt8) },
    ExS.store haddr hval hro hst, rfl⟩

theorem pdr_ev_cond_cast_u8_raw (s : State) (baseVar b rawBase cgbi kThen kElse : Nat)
    (rawBlk : List UInt8)
    (h1 : s.locals 1 = some (.ptr b 0))
    (hbase : s.locals baseVar = some (.int u64 rawBase))
    (h11 : s.locals 11 = some (.int u32 cgbi))
    (hcgbi01 : cgbi = 0 ∨ cgbi = 1)
    (hmem : s.mem b = some rawBlk)
    (hraw64 : rawBlk.length < 18446744073709551616)
    (hbThen : rawBase + kThen < rawBlk.length)
    (hbElse : rawBase + kElse < rawBlk.length)
    (hkThen : kThen < 2 ^ 32) (hkElse : kElse < 2 ^ 32) :
    EvE Gen.prog s
      (.cast u8 (.cond (.bin .ne (some u32) (.var 11) (.const (.int u32 0)))
        (.cast i32 (.load (.int u8) (.index (.var 1) (pdrRawAddrExpr baseVar kThen) 1)))
        (.cast i32 (.load (.int u8) (.index (.var 1) (pdrRawAddrExpr baseVar kElse) 1)))))
      (.int u8 (if cgbi = 1 then byteAt rawBlk (rawBase + kThen)
                else byteAt rawBlk (rawBase + kElse))) := by
  have hloadThen := pdr_ev_load_u8_base_expr (s := s) (baseVar := baseVar) (k := kThen)
    (b := b) (rawBase := rawBase) (rawBlk := rawBlk) h1 hbase hmem hraw64 hbThen hkThen
  have hloadElse := pdr_ev_load_u8_base_expr (s := s) (baseVar := baseVar) (k := kElse)
    (b := b) (rawBase := rawBase) (rawBlk := rawBlk) h1 hbase hmem hraw64 hbElse hkElse
  have hcThen : EvE Gen.prog s
      (.cast i32 (.load (.int u8) (.index (.var 1) (pdrRawAddrExpr baseVar kThen) 1)))
      (.int i32 (byteAt rawBlk (rawBase + kThen))) :=
    EvE.cast hloadThen (pdr_cast_u8_i32 _ (byteAt_lt _ _))
  have hcElse : EvE Gen.prog s
      (.cast i32 (.load (.int u8) (.index (.var 1) (pdrRawAddrExpr baseVar kElse) 1)))
      (.int i32 (byteAt rawBlk (rawBase + kElse))) :=
    EvE.cast hloadElse (pdr_cast_u8_i32 _ (byteAt_lt _ _))
  let condE : Expr := .bin .ne (some u32) (.var 11) (.const (.int u32 0))
  let thenE : Expr :=
    .cast i32 (.load (.int u8) (.index (.var 1) (pdrRawAddrExpr baseVar kThen) 1))
  let elseE : Expr :=
    .cast i32 (.load (.int u8) (.index (.var 1) (pdrRawAddrExpr baseVar kElse) 1))
  change EvE Gen.prog s (.cast u8 (.cond condE thenE elseE))
    (.int u8 (if cgbi = 1 then byteAt rawBlk (rawBase + kThen)
              else byteAt rawBlk (rawBase + kElse)))
  rcases hcgbi01 with hcg | hcg
  · subst hcg
    have hcond : EvE Gen.prog s condE (boolVal false) :=
      pdr_ev_u32_ne_false h11 rfl
    have hcondv : EvE Gen.prog s (.cond condE thenE elseE)
        (.int i32 (byteAt rawBlk (rawBase + kElse))) :=
      EvE.cond (a := thenE) (b := elseE) hcond (truthy_boolVal false) (by simpa using hcElse)
    have hcast := EvE.cast hcondv (pdr_cast_i32_u8 _ (byteAt_lt _ _))
    simpa using hcast
  · subst hcg
    have hcond : EvE Gen.prog s condE (boolVal true) :=
      pdr_ev_u32_ne_true h11 (by decide)
    have hcondv : EvE Gen.prog s (.cond condE thenE elseE)
        (.int i32 (byteAt rawBlk (rawBase + kThen))) :=
      EvE.cond (a := thenE) (b := elseE) hcond (truthy_boolVal true) (by simpa using hcThen)
    have hcast := EvE.cast hcondv (pdr_cast_i32_u8 _ (byteAt_lt _ _))
    simpa using hcast



def pdrNeCgbiExpr : Expr :=
  .bin .ne (some u32) (.var 11) (.const (.int u32 0))

def pdrRawByteLoadExpr (baseVar k : Nat) : Expr :=
  .load (.int u8) (.index (.var 1) (pdrRawAddrExpr baseVar k) 1)

def pdrCondCastByteExpr (baseVar kThen kElse : Nat) : Expr :=
  .cast u8 (.cond pdrNeCgbiExpr
    (.cast i32 (pdrRawByteLoadExpr baseVar kThen))
    (.cast i32 (pdrRawByteLoadExpr baseVar kElse)))

theorem pdr_ct2_bd8_chain_exs
    (s : State) (outBd rawBd o rawBase cgbi : Nat)
    (rawBlk outBlk : List UInt8) (k0T k0E k2T k2E : Nat)
    (h4 : s.locals 4 = some (.ptr outBd 0))
    (h1 : s.locals 1 = some (.ptr rawBd 0))
    (h41 : s.locals 41 = some (.int u64 o))
    (h43 : s.locals 43 = some (.int u64 rawBase))
    (h11 : s.locals 11 = some (.int u32 cgbi))
    (hcgbi01 : cgbi = 0 ∨ cgbi = 1)
    (hmemOut : s.mem outBd = some outBlk)
    (hraw : s.mem rawBd = some rawBlk)
    (hne : outBd ≠ rawBd)
    (hro : s.ro = false)
    (hout64 : outBlk.length < 18446744073709551616)
    (hraw64 : rawBlk.length < 18446744073709551616)
    (hb0T : rawBase + k0T < rawBlk.length)
    (hb0E : rawBase + k0E < rawBlk.length)
    (hb1 : rawBase + 1 < rawBlk.length)
    (hb2T : rawBase + k2T < rawBlk.length)
    (hb2E : rawBase + k2E < rawBlk.length)
    (hk0T : k0T < 2 ^ 32) (hk0E : k0E < 2 ^ 32)
    (hk2T : k2T < 2 ^ 32) (hk2E : k2E < 2 ^ 32)
    (hbound : o + 3 ≤ outBlk.length) :
    let b0 := if cgbi = 1 then byteAt rawBlk (rawBase + k0T)
              else byteAt rawBlk (rawBase + k0E)
    let b1 := byteAt rawBlk (rawBase + 1)
    let b2 := if cgbi = 1 then byteAt rawBlk (rawBase + k2T)
              else byteAt rawBlk (rawBase + k2E)
    ∃ s', ExS Gen.prog s
        (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 0) 1)
            (pdrCondCastByteExpr 43 k0T k0E))
          (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 1) 1)
              (pdrRawByteLoadExpr 43 1))
            (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 2) 1)
              (pdrCondCastByteExpr 43 k2T k2E)))) .normal s' ∧
      s'.mem outBd = some (pngSetBytes outBlk o [b0.toUInt8, b1.toUInt8, b2.toUInt8]) ∧
      s'.mem rawBd = some rawBlk ∧
      (∀ b, b ≠ outBd → s'.mem b = s.mem b) ∧
      s'.locals = s.locals ∧ s'.ro = s.ro := by
  intro b0 b1 b2
  have hb0lt : b0 < 256 := by
    dsimp only [b0]; split <;> exact byteAt_lt _ _
  have hb1lt : b1 < 256 := by
    dsimp only [b1]; exact byteAt_lt _ _
  have hb2lt : b2 < 256 := by
    dsimp only [b2]; split <;> exact byteAt_lt _ _
  have hval0 : EvE Gen.prog s (pdrCondCastByteExpr 43 k0T k0E) (.int u8 b0) := by
    have h := pdr_ev_cond_cast_u8_raw (s := s) (baseVar := 43) (b := rawBd)
      (rawBase := rawBase) (cgbi := cgbi) (kThen := k0T) (kElse := k0E) (rawBlk := rawBlk)
      h1 h43 h11 hcgbi01 hraw hraw64 hb0T hb0E hk0T hk0E
    simpa [pdrCondCastByteExpr, pdrNeCgbiExpr, pdrRawByteLoadExpr, b0] using h
  obtain ⟨t1, hStore0, ht1⟩ :=
    pdr_store_out_byte_exs s outBd o 0 outBlk (pdrCondCastByteExpr 43 k0T k0E) b0
      h4 h41 hmemOut hro hout64 hb0lt (by omega) (by decide) hval0
  let outBlk1 : List UInt8 := outBlk.set (o + 0) b0.toUInt8
  let s1 : State := { s with mem := s.mem.upd outBd outBlk1 }
  have ht1s : t1 = s1 := ht1
  subst t1
  have h4_1 : s1.locals 4 = some (.ptr outBd 0) := h4
  have h1_1 : s1.locals 1 = some (.ptr rawBd 0) := h1
  have h41_1 : s1.locals 41 = some (.int u64 o) := h41
  have h43_1 : s1.locals 43 = some (.int u64 rawBase) := h43
  have h11_1 : s1.locals 11 = some (.int u32 cgbi) := h11
  have hmemOut1 : s1.mem outBd = some outBlk1 := by simp [s1]
  have hraw1 : s1.mem rawBd = some rawBlk := by
    change (s.mem.upd outBd outBlk1) rawBd = some rawBlk
    simp [Mem.upd, hne.symm, hraw]
  have hro1 : s1.ro = false := hro
  have hout64_1 : outBlk1.length < 18446744073709551616 := by
    show (outBlk.set (o + 0) b0.toUInt8).length < _
    rw [List.length_set]; exact hout64
  have hval1 : EvE Gen.prog s1 (pdrRawByteLoadExpr 43 1) (.int u8 b1) := by
    have h := pdr_ev_load_u8_base_expr (s := s1) (baseVar := 43) (k := 1)
      (b := rawBd) (rawBase := rawBase) (rawBlk := rawBlk) h1_1 h43_1 hraw1 hraw64 hb1 (by decide)
    simpa [pdrRawByteLoadExpr, b1] using h
  obtain ⟨t2, hStore1, ht2⟩ :=
    pdr_store_out_byte_exs s1 outBd o 1 outBlk1 (pdrRawByteLoadExpr 43 1) b1
      h4_1 h41_1 hmemOut1 hro1 hout64_1 hb1lt
      (by
        have hlen : outBlk1.length = outBlk.length := by simp [outBlk1]
        omega) (by decide) hval1
  let outBlk2 : List UInt8 := outBlk1.set (o + 1) b1.toUInt8
  let s2 : State := { s1 with mem := s1.mem.upd outBd outBlk2 }
  have ht2s : t2 = s2 := ht2
  subst t2
  have h4_2 : s2.locals 4 = some (.ptr outBd 0) := h4_1
  have h41_2 : s2.locals 41 = some (.int u64 o) := h41_1
  have h1_2 : s2.locals 1 = some (.ptr rawBd 0) := h1_1
  have h43_2 : s2.locals 43 = some (.int u64 rawBase) := h43_1
  have h11_2 : s2.locals 11 = some (.int u32 cgbi) := h11_1
  have hmemOut2 : s2.mem outBd = some outBlk2 := by simp [s2]
  have hraw2 : s2.mem rawBd = some rawBlk := by
    change (s1.mem.upd outBd outBlk2) rawBd = some rawBlk
    simp [Mem.upd, hne.symm, hraw1]
  have hro2 : s2.ro = false := hro1
  have hout64_2 : outBlk2.length < 18446744073709551616 := by
    show (outBlk1.set (o + 1) b1.toUInt8).length < _
    rw [List.length_set]; exact hout64_1
  have hval2 : EvE Gen.prog s2 (pdrCondCastByteExpr 43 k2T k2E) (.int u8 b2) := by
    have h := pdr_ev_cond_cast_u8_raw (s := s2) (baseVar := 43) (b := rawBd)
      (rawBase := rawBase) (cgbi := cgbi) (kThen := k2T) (kElse := k2E) (rawBlk := rawBlk)
      h1_2 h43_2 h11_2 hcgbi01 hraw2 hraw64 hb2T hb2E hk2T hk2E
    simpa [pdrCondCastByteExpr, pdrNeCgbiExpr, pdrRawByteLoadExpr, b2] using h
  obtain ⟨t3, hStore2, ht3⟩ :=
    pdr_store_out_byte_exs s2 outBd o 2 outBlk2 (pdrCondCastByteExpr 43 k2T k2E) b2
      h4_2 h41_2 hmemOut2 hro2 hout64_2 hb2lt
      (by
        have hlen : outBlk2.length = outBlk.length := by simp [outBlk2, outBlk1]
        omega) (by decide) hval2
  let outBlk3 : List UInt8 := outBlk2.set (o + 2) b2.toUInt8
  let s3 : State := { s2 with mem := s2.mem.upd outBd outBlk3 }
  have ht3s : t3 = s3 := ht3
  subst t3
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq hStore0 (ExS.seq hStore1 hStore2)
  · show (s2.mem.upd outBd outBlk3) outBd =
      some (pngSetBytes outBlk o [b0.toUInt8, b1.toUInt8, b2.toUInt8])
    rw [Mem.upd_same]
    have hset : outBlk3 = pngSetBytes outBlk o [b0.toUInt8, b1.toUInt8, b2.toUInt8] := by
      simp only [outBlk3, outBlk2, outBlk1, pngSetBytes]
      rw [Nat.add_zero]
    rw [hset]
  · show (s2.mem.upd outBd outBlk3) rawBd = some rawBlk
    rw [show (s2.mem.upd outBd outBlk3) rawBd = s2.mem rawBd by simp [Mem.upd, hne.symm]]
    exact hraw2
  · intro b hb
    change (s2.mem.upd outBd outBlk3) b = s.mem b
    rw [show (s2.mem.upd outBd outBlk3) b = s2.mem b by simp [Mem.upd, hb]]
    change (s1.mem.upd outBd outBlk2) b = s.mem b
    rw [show (s1.mem.upd outBd outBlk2) b = s1.mem b by simp [Mem.upd, hb]]
    show (s.mem.upd outBd outBlk1) b = s.mem b
    simp [Mem.upd, hb]
  · show s2.locals = s.locals
    show s1.locals = s.locals
    rfl
  · show s2.ro = s.ro
    show s1.ro = s.ro
    rfl


/-- Colour type 2 (truecolor), bit depth 8 or 16. -/
theorem pdr_ct2_branch_exs
    (s : State) (h : PngInfo) (d curRow rawBlk outBlk : List UInt8)
    (rawBd outBd curOff x o rowbytes bd cgbi : Nat)
    (h4 : s.locals 4 = some (.ptr outBd 0))
    (h1 : s.locals 1 = some (.ptr rawBd 0))
    (h41 : s.locals 41 = some (.int u64 o))
    (h39 : s.locals 39 = some (.int u32 x))
    (h34 : s.locals 34 = some (.int u64 curOff))
    (h9 : s.locals 9 = some (.int u32 bd))
    (h11 : s.locals 11 = some (.int u32 cgbi))
    (hct : h.colorType = 2) (hbd : h.bitDepth = bd) (hcgbi : h.cgbi = cgbi)
    (hcgbi01 : cgbi = 0 ∨ cgbi = 1)
    (hmemRaw : s.mem rawBd = some rawBlk)
    (hmemOut : s.mem outBd = some outBlk)
    (hne : outBd ≠ rawBd)
    (hro : s.ro = false)
    (hout64 : outBlk.length < 18446744073709551616)
    (hraw64 : rawBlk.length < 18446744073709551616)
    (hrowEq : (rawBlk.drop curOff).take rowbytes = curRow)
    (hcurBound : curOff + rowbytes ≤ rawBlk.length)
    (hbdcase : bd = 8 ∨ bd = 16)
    (hx32 : x < 4294967296)
    (hraw8 : bd = 8 → x * 3 + 3 ≤ rowbytes)
    (hraw16 : bd = 16 → x * 6 + 6 ≤ rowbytes)
    (hout3 : bd = 8 → o + 3 ≤ outBlk.length)
    (hout6 : bd = 16 → o + 6 ≤ outBlk.length) :
    ∃ smp s', pngSample d h curRow x = some smp ∧
      ExS Gen.prog s pdrCt2Stmt .normal s' ∧
      s'.mem outBd = some (pngSetBytes outBlk o smp) ∧
      s'.mem rawBd = some rawBlk ∧
      (∀ b, b ≠ outBd → s'.mem b = s.mem b) ∧
      (∀ k, k < 43 → s'.locals k = s.locals k) ∧
      s'.ro = s.ro := by
  have hrawget := pdr_getD_row_of_slice rawBlk curRow curOff rowbytes hrowEq
  unfold pdrCt2Stmt
  by_cases h8 : bd = 8
  · subst h8
    have hbd8 : h.bitDepth = 8 := hbd
    have hxrow := hraw8 rfl
    have hrawprod : x * 3 < 18446744073709551616 := by
      have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      omega
    have hrawsum : curOff + x * 3 < 18446744073709551616 := by
      have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      omega
    have hcond8 : EvE Gen.prog s
        (.bin .eq (some u32) (.var 9) (.const (.int u32 8))) (boolVal true) :=
      pdr_ev_u32_eq_true h9 rfl
    obtain ⟨s1, hset, h43, hpres1, hmem1, hro1⟩ :=
      pdr_set_base_exs s 43 3 curOff x h34 h39 hx32 (by decide) hrawprod hrawsum
    have h4_1 : s1.locals 4 = some (.ptr outBd 0) := by
      have := hpres1 4 (by decide); rw [this]; exact h4
    have h1_1 : s1.locals 1 = some (.ptr rawBd 0) := by
      have := hpres1 1 (by decide); rw [this]; exact h1
    have h41_1 : s1.locals 41 = some (.int u64 o) := by
      have := hpres1 41 (by decide); rw [this]; exact h41
    have h11_1 : s1.locals 11 = some (.int u32 cgbi) := by
      have := hpres1 11 (by decide); rw [this]; exact h11
    have hmemOut1 : s1.mem outBd = some outBlk := by rw [hmem1]; exact hmemOut
    have hraw1 : s1.mem rawBd = some rawBlk := by rw [hmem1]; exact hmemRaw
    have hro1' : s1.ro = false := by rw [hro1]; exact hro
    let vbase : Nat := curOff + x * 3
    have hb0T : vbase + 2 < rawBlk.length := by simp [vbase]; omega
    have hb0E : vbase + 0 < rawBlk.length := by simp [vbase]; omega
    have hb1 : vbase + 1 < rawBlk.length := by simp [vbase]; omega
    obtain ⟨s2, hchain, hOut2, hraw2, hPres2, hLoc2, hRo2⟩ :=
      pdr_ct2_bd8_chain_exs s1 outBd rawBd o vbase cgbi rawBlk outBlk 2 0 0 2
        h4_1 h1_1 h41_1 h43 h11_1 hcgbi01 hmemOut1 hraw1 hne hro1' hout64 hraw64
        hb0T hb0E hb1 hb0E hb0T (by decide) (by decide) (by decide) (by decide)
        (by simpa using hout3 rfl)
    have hmempres : ∀ b, b ≠ outBd → s2.mem b = s.mem b := by
      intro b hb
      rw [hPres2 b hb]
      show s1.mem b = s.mem b
      rw [hmem1]
    have hlocpres : ∀ k, k < 43 → s2.locals k = s.locals k := by
      intro k hk
      rw [hLoc2]
      exact hpres1 k (by omega)
    have hro2' : s2.ro = s.ro := by rw [hRo2, hro1]
    have hbody : ExS Gen.prog s
        (.seq (.set 43 (.bin .add (some u64) (.var 34)
          (.bin .mul (some u64) (.cast u64 (.var 39))
            (.cast u64 (.const (.int u32 3))))))
          (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 0) 1)
              (pdrCondCastByteExpr 43 2 0))
            (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 1) 1)
                (pdrRawByteLoadExpr 43 1))
              (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 2) 1)
                (pdrCondCastByteExpr 43 0 2))))) .normal s2 := ExS.seq hset hchain
    have hrawget0 : rawBlk.getD (vbase + 0) 0 = curRow.getD (x * 3) 0 := by
      have := hrawget (x * 3) (by omega)
      have he : vbase + 0 = curOff + x * 3 := by simp [vbase]
      rw [he]; exact this
    have hrawget1 : rawBlk.getD (vbase + 1) 0 = curRow.getD (x * 3 + 1) 0 := by
      have := hrawget (x * 3 + 1) (by omega)
      have he : vbase + 1 = curOff + (x * 3 + 1) := by simp [vbase]; omega
      rw [he]; exact this
    have hrawget2 : rawBlk.getD (vbase + 2) 0 = curRow.getD (x * 3 + 2) 0 := by
      have := hrawget (x * 3 + 2) (by omega)
      have he : vbase + 2 = curOff + (x * 3 + 2) := by simp [vbase]; omega
      rw [he]; exact this
    have htu0 : (byteAt rawBlk (vbase + 0)).toUInt8 = curRow.getD (x * 3) 0 := by
      rw [pdr_toUInt8_byteAt (by omega), hrawget0]
    have htu1 : (byteAt rawBlk (vbase + 1)).toUInt8 = curRow.getD (x * 3 + 1) 0 := by
      rw [pdr_toUInt8_byteAt (by omega), hrawget1]
    have htu2 : (byteAt rawBlk (vbase + 2)).toUInt8 = curRow.getD (x * 3 + 2) 0 := by
      rw [pdr_toUInt8_byteAt (by omega), hrawget2]
    rcases hcgbi01 with hcg | hcg
    · subst hcg
      have hsample : pngSample d h curRow x = some
          [curRow.getD (x * 3) 0, curRow.getD (x * 3 + 1) 0,
           curRow.getD (x * 3 + 2) 0] := by
        simp [pngSample, hct, hbd8, hcgbi]
      refine ⟨_, s2, hsample, ?_, ?_, ?_, hmempres, hlocpres, hro2'⟩
      · refine ExS.ite hcond8 (truthy_boolVal true) ?_
        simpa [pdrOutIdxExpr, pdrRawAddrExpr, pdrCondCastByteExpr, pdrNeCgbiExpr,
          pdrRawByteLoadExpr] using hbody
      · rw [hOut2]
        congr 2
        have hif0 : ¬ ((0 : Nat) = 1) := by decide
        simp only [hif0, if_false, List.cons.injEq, and_true]
        exact ⟨htu0, htu1, htu2⟩
      · rw [hraw2]
    · subst hcg
      have hsample : pngSample d h curRow x = some
          [curRow.getD (x * 3 + 2) 0, curRow.getD (x * 3 + 1) 0,
           curRow.getD (x * 3) 0] := by
        simp [pngSample, hct, hbd8, hcgbi]
      refine ⟨_, s2, hsample, ?_, ?_, ?_, hmempres, hlocpres, hro2'⟩
      · refine ExS.ite hcond8 (truthy_boolVal true) ?_
        simpa [pdrOutIdxExpr, pdrRawAddrExpr, pdrCondCastByteExpr, pdrNeCgbiExpr,
          pdrRawByteLoadExpr] using hbody
      · rw [hOut2]
        congr 2
        have hif1 : ((1 : Nat) = 1) := rfl
        simp only [hif1, if_true, List.cons.injEq, and_true]
        exact ⟨htu2, htu1, htu0⟩
      · rw [hraw2]
  · have h16 : bd = 16 := by omega
    subst h16
    have hbd16 : h.bitDepth = 16 := hbd
    have hxrow := hraw16 rfl
    have hrawprod : x * 6 < 18446744073709551616 := by
      have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      omega
    have hrawsum : curOff + x * 6 < 18446744073709551616 := by
      have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      omega
    have hcond16 : EvE Gen.prog s
        (.bin .eq (some u32) (.var 9) (.const (.int u32 8))) (boolVal false) :=
      pdr_ev_u32_eq_false h9 (by omega)
    obtain ⟨s1, hset, h44, hpres1, hmem1, hro1⟩ :=
      pdr_set_base_exs s 44 6 curOff x h34 h39 hx32 (by decide) hrawprod hrawsum
    have h4_1 : s1.locals 4 = some (.ptr outBd 0) := by
      have := hpres1 4 (by decide); rw [this]; exact h4
    have h1_1 : s1.locals 1 = some (.ptr rawBd 0) := by
      have := hpres1 1 (by decide); rw [this]; exact h1
    have h41_1 : s1.locals 41 = some (.int u64 o) := by
      have := hpres1 41 (by decide); rw [this]; exact h41
    have h11_1 : s1.locals 11 = some (.int u32 cgbi) := by
      have := hpres1 11 (by decide); rw [this]; exact h11
    have hmemOut1 : s1.mem outBd = some outBlk := by rw [hmem1]; exact hmemOut
    have hraw1 : s1.mem rawBd = some rawBlk := by rw [hmem1]; exact hmemRaw
    have hro1' : s1.ro = false := by rw [hro1]; exact hro
    let vbase : Nat := curOff + x * 6
    have hvTrue : ([4, 5, 2, 3, 0, 1] : List Nat).map
        (fun j => rawBlk.getD (vbase + j) 0) =
        [curRow.getD (x * 6 + 4) 0, curRow.getD (x * 6 + 5) 0,
         curRow.getD (x * 6 + 2) 0, curRow.getD (x * 6 + 3) 0,
         curRow.getD (x * 6) 0, curRow.getD (x * 6 + 1) 0] := by
      have hm := pdr_map_raw_eq_row rawBlk curRow curOff x 6 rowbytes vbase
        [4, 5, 2, 3, 0, 1] (by simp [vbase]) hrawget (by
          intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      simpa using hm
    have hvFalse : ([0, 1, 2, 3, 4, 5] : List Nat).map
        (fun j => rawBlk.getD (vbase + j) 0) =
        [curRow.getD (x * 6) 0, curRow.getD (x * 6 + 1) 0,
         curRow.getD (x * 6 + 2) 0, curRow.getD (x * 6 + 3) 0,
         curRow.getD (x * 6 + 4) 0, curRow.getD (x * 6 + 5) 0] := by
      have hm := pdr_map_raw_eq_row rawBlk curRow curOff x 6 rowbytes vbase
        [0, 1, 2, 3, 4, 5] (by simp [vbase]) hrawget (by
          intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      simpa using hm
    have hbndTrue : ∀ j ∈ ([4, 5, 2, 3, 0, 1] : List Nat), vbase + j < rawBlk.length := by
      intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [vbase]; omega)
    have hbndFalse : ∀ j ∈ ([0, 1, 2, 3, 4, 5] : List Nat), vbase + j < rawBlk.length := by
      intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [vbase]; omega)
    have hj32True : ∀ j ∈ ([4, 5, 2, 3, 0, 1] : List Nat), j < 2 ^ 32 := by
      intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hj32False : ∀ j ∈ ([0, 1, 2, 3, 4, 5] : List Nat), j < 2 ^ 32 := by
      intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨s2, hite, hSm, hraw2, hPres2, hLoc2, hRo2⟩ :=
      pdr_copy_ite_exs s1 outBd rawBd 44 o vbase outBlk rawBlk cgbi
        [4, 5, 2, 3, 0, 1] [0, 1, 2, 3, 4, 5]
        [curRow.getD (x * 6 + 4) 0, curRow.getD (x * 6 + 5) 0,
         curRow.getD (x * 6 + 2) 0, curRow.getD (x * 6 + 3) 0,
         curRow.getD (x * 6) 0, curRow.getD (x * 6 + 1) 0]
        [curRow.getD (x * 6) 0, curRow.getD (x * 6 + 1) 0,
         curRow.getD (x * 6 + 2) 0, curRow.getD (x * 6 + 3) 0,
         curRow.getD (x * 6 + 4) 0, curRow.getD (x * 6 + 5) 0]
        h11_1 hcgbi01 h4_1 h1_1 h41_1 h44 hmemOut1 hraw1 hne hro1' hout64 hraw64
        hbndTrue hbndFalse hj32True hj32False
        (by simpa using hout6 rfl) (by simpa using hout6 rfl)
        (by decide) (by decide) hvTrue hvFalse
    have hbody : ExS Gen.prog s
        (.seq (.set 44 (.bin .add (some u64) (.var 34)
          (.bin .mul (some u64) (.cast u64 (.var 39))
            (.cast u64 (.const (.int u32 6))))))
          (.ite (.bin .ne (some u32) (.var 11) (.const (.int u32 0)))
            (pdrCopyStmt 44 0 [4, 5, 2, 3, 0, 1])
            (pdrCopyStmt 44 0 [0, 1, 2, 3, 4, 5]))) .normal s2 := ExS.seq hset hite
    have hmempres : ∀ b, b ≠ outBd → s2.mem b = s.mem b := by
      intro b hb
      rw [hPres2 b hb]
      show s1.mem b = s.mem b
      rw [hmem1]
    have hlocpres : ∀ k, k < 43 → s2.locals k = s.locals k := by
      intro k hk
      rw [hLoc2]
      exact hpres1 k (by omega)
    have hro2' : s2.ro = s.ro := by rw [hRo2, hro1]
    rcases hcgbi01 with hcg | hcg
    · subst hcg
      have hsample : pngSample d h curRow x = some
          [curRow.getD (x * 6) 0, curRow.getD (x * 6 + 1) 0,
           curRow.getD (x * 6 + 2) 0, curRow.getD (x * 6 + 3) 0,
           curRow.getD (x * 6 + 4) 0, curRow.getD (x * 6 + 5) 0] := by
        simp [pngSample, hct, hbd16, hcgbi]
      rcases hSm with ⟨h1', hOutS⟩ | ⟨h0', hOutS⟩
      · omega
      · refine ⟨_, s2, hsample, ?_, hOutS, ?_, hmempres, hlocpres, hro2'⟩
        · refine ExS.ite hcond16 (truthy_boolVal false) ?_
          simpa [pdrCopyStmt, pdrCopyStore, pdrOutIdxExpr, pdrRawAddrExpr] using hbody
        · rw [hraw2]
    · subst hcg
      have hsample : pngSample d h curRow x = some
          [curRow.getD (x * 6 + 4) 0, curRow.getD (x * 6 + 5) 0,
           curRow.getD (x * 6 + 2) 0, curRow.getD (x * 6 + 3) 0,
           curRow.getD (x * 6) 0, curRow.getD (x * 6 + 1) 0] := by
        simp [pngSample, hct, hbd16, hcgbi]
      rcases hSm with ⟨h1', hOutS⟩ | ⟨h0', hOutS⟩
      · refine ⟨_, s2, hsample, ?_, hOutS, ?_, hmempres, hlocpres, hro2'⟩
        · refine ExS.ite hcond16 (truthy_boolVal false) ?_
          simpa [pdrCopyStmt, pdrCopyStore, pdrOutIdxExpr, pdrRawAddrExpr] using hbody
        · rw [hraw2]
      · omega


/-- Colour type 0 (grayscale), bit depths 1/2/4/8/16. -/
theorem pdr_ct0_branch_exs
    (s : State) (h : PngInfo) (d curRow rawBlk outBlk : List UInt8)
    (rawBd outBd curOff x o rowbytes bd : Nat)
    (h4 : s.locals 4 = some (.ptr outBd 0))
    (h1 : s.locals 1 = some (.ptr rawBd 0))
    (h41 : s.locals 41 = some (.int u64 o))
    (h39 : s.locals 39 = some (.int u32 x))
    (h34 : s.locals 34 = some (.int u64 curOff))
    (h9 : s.locals 9 = some (.int u32 bd))
    (hct : h.colorType = 0) (hbd : h.bitDepth = bd)
    (hmemRaw : s.mem rawBd = some rawBlk)
    (hmemOut : s.mem outBd = some outBlk)
    (hne : outBd ≠ rawBd)
    (hro : s.ro = false)
    (hout64 : outBlk.length < 18446744073709551616)
    (hraw64 : rawBlk.length < 18446744073709551616)
    (hrowEq : (rawBlk.drop curOff).take rowbytes = curRow)
    (hcurBound : curOff + rowbytes ≤ rawBlk.length)
    (hbdcase : bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8 ∨ bd = 16)
    (hx32 : x < 4294967296)
    (hpk : bd < 8 → x * bd / 8 < rowbytes)
    (hraw8 : bd = 8 → x < rowbytes)
    (hraw16 : bd = 16 → x * 2 + 2 ≤ rowbytes)
    (houtlt : bd < 8 → o + 1 ≤ outBlk.length)
    (hout1 : bd = 8 → o + 1 ≤ outBlk.length)
    (hout2 : bd = 16 → o + 2 ≤ outBlk.length) :
    ∃ smp s', pngSample d h curRow x = some smp ∧
      ExS Gen.prog s pdrCt0Stmt .normal s' ∧
      s'.mem outBd = some (pngSetBytes outBlk o smp) ∧
      s'.mem rawBd = some rawBlk ∧
      (∀ b, b ≠ outBd → s'.mem b = s.mem b) ∧
      (∀ k, k < 42 → s'.locals k = s.locals k) ∧
      s'.ro = s.ro := by
  have hrawget := pdr_getD_row_of_slice rawBlk curRow curOff rowbytes hrowEq
  unfold pdrCt0Stmt
  by_cases hlt : bd < 8
  · -- packed-bit grayscale path
    have hbd1 : bd = 1 ∨ bd = 2 ∨ bd = 4 := by
      rcases hbdcase with rfl | rfl | rfl | rfl | rfl <;> omega
    have hbd01 : bd ≠ 0 := by omega
    have hbd8le : bd ≤ 8 := by omega
    have hpk' := hpk hlt
    have hcondlt : EvE Gen.prog s
        (.bin .lt (some u32) (.var 9) (.const (.int u32 8))) (boolVal true) :=
      pdr_ev_u32_lt_true h9 hlt
    let row := (rawBlk.drop curOff).take rowbytes
    have hrowlen : row.length = rowbytes := by
      simp [row, List.length_take, List.length_drop]; omega
    have hlenRow : rowbytes < 18446744073709551616 := by omega
    have hx32' : x < 2^32 := by simpa using hx32
    have hbd256 : bd < 256 := by omega
    have hcb : EvE Gen.prog s (.cast u64 (.var 39)) (.int u64 x) :=
      pdr_ev_u64_cast_u32 (EvE.var h39) hx32
    have hcb8 : EvE Gen.prog s (.cast u8 (.var 9)) (.int u8 bd) := by
      refine EvE.cast (EvE.var h9) ?_
      rw [pdr_cast_u32_u8]
      have hmod : bd % 256 = bd := Nat.mod_eq_of_lt hbd256
      simp [hmod]
    have harg0 : EvE Gen.prog s (.index (.var 1) (.var 34) 1) (.ptr rawBd curOff) := by
      have hidx := pdr_ev_index_u64 (elem := 1) hmemRaw (EvE.var h1) (EvE.var h34)
        (by simp; omega)
      simpa using hidx
    have hreadArgs : EvArgs Gen.prog s
        [.index (.var 1) (.var 34) 1, .cast u64 (.var 39), .cast u8 (.var 9)]
        [.ptr rawBd curOff, .int u64 x, .int u8 bd] :=
      EvArgs.cons harg0 (EvArgs.cons hcb (EvArgs.cons hcb8 EvArgs.nil))
    obtain ⟨sread, hreadBodyEx⟩ :=
      pdr_ni_read_packed_bits_exs (m := s.mem) (ob := rawBd) (base := curOff)
        (d := rawBlk) hmemRaw x bd rowbytes hx32
        (by rcases hbd1 with rfl | rfl | rfl <;> simp) hpk' hcurBound true
    have hreadEv : EvE Gen.prog s
        (.call 9 [.index (.var 1) (.var 34) 1, .cast u64 (.var 39),
          .cast u8 (.var 9)])
        (.int u32 (packedBits row x bd)) :=
      EvE.call (f := 9) (args := [.index (.var 1) (.var 34) 1, .cast u64 (.var 39),
          .cast u8 (.var 9)]) (vs := [.ptr rawBd curOff, .int u64 x, .int u8 bd])
        hreadArgs rfl rfl hreadBodyEx
    have hvlt : packedBits row x bd < 4294967296 := by
      unfold packedBits
      change ((byteAt row (x * bd / 8) / 2 ^ (8 - bd - (x * bd) % 8)) &&& (2 ^ bd - 1)) < _
      have hmask : ((byteAt row (x * bd / 8) / 2 ^ (8 - bd - (x * bd) % 8)) &&& (2 ^ bd - 1)) < 2 ^ bd := by
        rw [Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by have := Nat.one_le_two_pow (n := bd); omega)
      have hpow : 2 ^ bd ≤ 16 := by
        rcases hbd1 with rfl | rfl | rfl <;> decide
      omega
    let g : Nat := ((scaleTo8 (packedBits row x bd) bd).getD 0)
    have hscaleSome : scaleTo8 (packedBits row x bd) bd = some g := by
      dsimp only [g]
      have hbo : (decide (bd = 0) || decide (bd > 8)) = false := by
        simp [show bd ≠ 0 by omega, show ¬ bd > 8 by omega]
      unfold scaleTo8
      simp only [hbo, Bool.false_eq_true, if_false, Nat.mod_eq_of_lt hvlt]
      simp
    have hoff : o < outBlk.length := by omega
    have hout64' : outBlk.length < 2^64 := by
      have hp : (2 : Nat)^64 = 18446744073709551616 := by decide
      simpa [hp]
    have ho64 : o < 2^64 := by
      have hp : (2 : Nat)^64 = 18446744073709551616 := by decide
      omega
    have hidxOut : EvE Gen.prog s (.index (.var 4) (.var 41) 1) (.ptr outBd o) := by
      have hidx := pdr_ev_index_u64 (elem := 1) hmemOut (EvE.var h4) (EvE.var h41)
        (by simp; omega)
      simpa using hidx
    have hscaleArgs : EvArgs Gen.prog s
        [.call 9 [.index (.var 1) (.var 34) 1, .cast u64 (.var 39),
            .cast u8 (.var 9)],
         .cast u8 (.var 9), .index (.var 4) (.var 41) 1]
        [.int u32 (packedBits row x bd), .int u8 bd, .ptr outBd o] :=
      EvArgs.cons hreadEv (EvArgs.cons hcb8 (EvArgs.cons hidxOut EvArgs.nil))
    obtain ⟨sscale, hscaleBodyEx, hscaleMemEq⟩ :=
      pdr_ni_scale_to_8bit_exs_ok (m := s.mem) (ob := outBd) (off := o)
        (blk := outBlk) hmemOut hoff hout64' (packedBits row x bd) bd hvlt
        (by have := hlt; omega) hbd8le
    let sW : State := { { s with mem := s.mem.upd outBd (outBlk.set o g.toUInt8) } with
      locals := s.locals.upd 42 (.int ⟨32, true⟩ 1) }
    have hscaleBodyR : ExS Gen.prog
        ⟨frameLocals [0, 1, 2] [.int u32 (packedBits row x bd), .int u8 bd, .ptr outBd o],
          s.mem, s.ro⟩
        Gen.ni_scale_to_8bit.body (.ret (some (.int i32 1))) sscale := by
      simpa [hro] using hscaleBodyEx
    have hcallStmt : ExS Gen.prog s
        (.call (some 42) 8 [.call 9 [.index (.var 1) (.var 34) 1,
            .cast u64 (.var 39), .cast u8 (.var 9)],
          .cast u8 (.var 9), .index (.var 4) (.var 41) 1])
        .normal sW := by
      have hrawcall := ExS.call_dst (f := 8) (d := 42) hscaleArgs rfl rfl hscaleBodyR
      simpa [sW, hscaleMemEq, g] using hrawcall
    have h42 : sW.locals 42 = some (.int ⟨32, true⟩ 1) := by
      simp [sW]
    have heqZero : EvE Gen.prog sW
        (.bin .eq (some i32) (.var 42) (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
      have hb : evalBin .eq (some i32) (.int i32 1) (.int i32 0) = .ok (boolVal false) := by
        have := pdr_bin_i32_eq 1 0 (by decide) (by decide)
        simpa using this
      refine EvE.bin (EvE.var h42) (EvE.const _) ?_
      exact hb
    have hskipCheck : ExS Gen.prog sW
        (.ite (.bin .eq (some i32) (.var 42) (.const (.int ⟨32, true⟩ 0)))
          (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip) .normal sW :=
      ExS.ite heqZero (truthy_boolVal false) ExS.skip
    have hseqCall : ExS Gen.prog s
        (.seq (.call (some 42) 8 [.call 9 [.index (.var 1) (.var 34) 1,
            .cast u64 (.var 39), .cast u8 (.var 9)],
          .cast u8 (.var 9), .index (.var 4) (.var 41) 1])
          (.ite (.bin .eq (some i32) (.var 42) (.const (.int ⟨32, true⟩ 0)))
            (.ret (some (.const (.int ⟨32, true⟩ 18)))) .skip)) .normal sW :=
      ExS.seq hcallStmt hskipCheck
    have hsample : pngSample d h curRow x = some [g.toUInt8] := by
      have hsc : scaleTo8 (packedBits curRow x bd) bd = some g := by
        rw [← hrowEq]
        exact hscaleSome
      simp only [pngSample, hct, hbd, hlt, if_true]
      rw [hsc]
    refine ⟨[g.toUInt8], sW, hsample, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ExS.ite hcondlt (truthy_boolVal true) ?_
      exact hseqCall
    · show sW.mem outBd = some (pngSetBytes outBlk o [g.toUInt8])
      simp only [sW]
      rw [Mem.upd_same]
      rfl
    · show sW.mem rawBd = some rawBlk
      simp only [sW]
      simp [Mem.upd, hne.symm, hmemRaw]
    · intro b hb
      change sW.mem b = s.mem b
      simp only [sW]
      simp [Mem.upd, hb]
    · intro k hk
      have hk42 : ¬ (k = 42) := by omega
      change sW.locals k = s.locals k
      simp only [sW]
      change (if k = 42 then some (.int ⟨32, true⟩ 1) else s.locals k) = s.locals k
      rw [if_neg hk42]
    · rfl
  · -- direct 8/16-bit grayscale paths
    have h8or16 : bd = 8 ∨ bd = 16 := by
      rcases hbdcase with rfl | rfl | rfl | rfl | rfl <;> omega
    have hcondltF : EvE Gen.prog s
        (.bin .lt (some u32) (.var 9) (.const (.int u32 8))) (boolVal false) :=
      pdr_ev_u32_lt_false h9 hlt
    rcases h8or16 with rfl | rfl
    · -- bd = 8
      have hbd8 : h.bitDepth = 8 := hbd
      have hxrow := hraw8 rfl
      have hb : curOff + x < rawBlk.length := by omega
      have hx64 : x < 18446744073709551616 := by
        have hp : (2:Nat)^64 = 18446744073709551616 := by decide
        have hx32' : x < 2^32 := by simpa using hx32
        omega
      have hsum : curOff + x < 18446744073709551616 := by omega
      have hbaseEv : EvE Gen.prog s
          (.bin .add (some u64) (.var 34) (.cast u64 (.var 39))) (.int u64 (curOff + x)) :=
        pdr_ev_u64_add_exact (EvE.var h34) (pdr_ev_u64_cast_u32 (EvE.var h39) hx32) hsum
      have hrawIdx : EvE Gen.prog s
          (.index (.var 1) (.bin .add (some u64) (.var 34) (.cast u64 (.var 39))) 1)
          (.ptr rawBd (curOff + x)) := by
        have hidx := pdr_ev_index_u64 (elem := 1) hmemRaw (EvE.var h1) hbaseEv (by simp; omega)
        simpa using hidx
      have hload : EvE Gen.prog s
          (.load (.int u8) (.index (.var 1)
            (.bin .add (some u64) (.var 34) (.cast u64 (.var 39))) 1))
          (.int u8 (byteAt rawBlk (curOff + x))) :=
        pdr_ev_load_u8_at hmemRaw hrawIdx hb
      obtain ⟨s', hstore, hs'⟩ := pdr_store_out_byte_exs s outBd o 0 outBlk
        (.load (.int u8) (.index (.var 1)
          (.bin .add (some u64) (.var 34) (.cast u64 (.var 39))) 1))
        (byteAt rawBlk (curOff + x)) h4 h41 hmemOut hro hout64
        (byteAt_lt _ _) (by omega) (by decide) hload
      let sDone : State := { s with mem := s.mem.upd outBd (outBlk.set (o + 0) (byteAt rawBlk (curOff + x)).toUInt8) }
      have hs'eq : s' = sDone := hs'
      subst s'
      have htu : (byteAt rawBlk (curOff + x)).toUInt8 = curRow.getD x 0 := by
        rw [pdr_toUInt8_byteAt hb, hrawget x hxrow]
      have hsample : pngSample d h curRow x = some [curRow.getD x 0] := by
        simp [pngSample, hct, hbd8]
      have hcond8 : EvE Gen.prog s
          (.bin .eq (some u32) (.var 9) (.const (.int u32 8))) (boolVal true) :=
        pdr_ev_u32_eq_true h9 rfl
      refine ⟨[curRow.getD x 0], sDone, hsample, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ExS.ite hcondltF (truthy_boolVal false) ?_
        refine ExS.ite hcond8 (truthy_boolVal true) ?_
        simpa [sDone, pdrOutIdxExpr, pdrRawAddrExpr] using hstore
      · show sDone.mem outBd = some (pngSetBytes outBlk o [curRow.getD x 0])
        simp only [sDone]
        rw [Mem.upd_same]
        change some (outBlk.set (o + 0) (byteAt rawBlk (curOff + x)).toUInt8) = _
        rw [Nat.add_zero, htu]
        rfl
      · show sDone.mem rawBd = some rawBlk
        simp only [sDone]
        simp [Mem.upd, hne.symm, hmemRaw]
      · intro b hb'
        change sDone.mem b = s.mem b
        simp only [sDone]
        simp [Mem.upd, hb']
      · intro k hk
        show sDone.locals k = s.locals k
        rfl
      · show sDone.ro = s.ro
        rfl
    · -- bd = 16
      have hbd16 : h.bitDepth = 16 := hbd
      have hxrow := hraw16 rfl
      have hb0 : curOff + x * 2 < rawBlk.length := by omega
      have hb1 : curOff + x * 2 + 1 < rawBlk.length := by omega
      have hxprod : x * 2 < 18446744073709551616 := by
        have hp : (2:Nat)^64 = 18446744073709551616 := by decide
        omega
      have hxsum : curOff + x * 2 < 18446744073709551616 := by
        have hp : (2:Nat)^64 = 18446744073709551616 := by decide
        omega
      have hsum1 : curOff + x * 2 + 1 < 18446744073709551616 := by
        have hp : (2:Nat)^64 = 18446744073709551616 := by decide
        omega
      have hbase0 : EvE Gen.prog s
          (.bin .add (some u64) (.var 34)
            (.bin .mul (some u64) (.cast u64 (.var 39))
              (.cast u64 (.const (.int u32 2)))))
          (.int u64 (curOff + x * 2)) :=
        pdr_ev_base_addr (s := s) (curOff := curOff) (x := x) (c := 2)
          h34 h39 hx32 (by decide) hxprod hxsum
      have hbase1 : EvE Gen.prog s
          (.bin .add (some u64)
            (.bin .add (some u64) (.var 34)
              (.bin .mul (some u64) (.cast u64 (.var 39))
                (.cast u64 (.const (.int u32 2)))))
            (.cast u64 (.const (.int u32 1))))
          (.int u64 (curOff + x * 2 + 1)) := by
        have hc1 : EvE Gen.prog s (.cast u64 (.const (.int u32 1))) (.int u64 1) :=
          EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide))
        exact pdr_ev_u64_add_exact hbase0 hc1 hsum1
      have hidx0 : EvE Gen.prog s
          (.index (.var 1)
            (.bin .add (some u64) (.var 34)
              (.bin .mul (some u64) (.cast u64 (.var 39))
                (.cast u64 (.const (.int u32 2))))) 1)
          (.ptr rawBd (curOff + x * 2)) := by
        have hidx := pdr_ev_index_u64 (elem := 1) hmemRaw (EvE.var h1) hbase0
          (by simp; omega)
        simpa using hidx
      have hidx1 : EvE Gen.prog s
          (.index (.var 1)
            (.bin .add (some u64)
              (.bin .add (some u64) (.var 34)
                (.bin .mul (some u64) (.cast u64 (.var 39))
                  (.cast u64 (.const (.int u32 2)))))
              (.cast u64 (.const (.int u32 1)))) 1)
          (.ptr rawBd (curOff + x * 2 + 1)) := by
        have hidx := pdr_ev_index_u64 (elem := 1) hmemRaw (EvE.var h1) hbase1
          (by simp; omega)
        simpa using hidx
      have hload0 : EvE Gen.prog s
          (.load (.int u8) (.index (.var 1)
            (.bin .add (some u64) (.var 34)
              (.bin .mul (some u64) (.cast u64 (.var 39))
                (.cast u64 (.const (.int u32 2))))) 1))
          (.int u8 (byteAt rawBlk (curOff + x * 2))) :=
        pdr_ev_load_u8_at hmemRaw hidx0 hb0
      have hload1 : EvE Gen.prog s
          (.load (.int u8) (.index (.var 1)
            (.bin .add (some u64)
              (.bin .add (some u64) (.var 34)
                (.bin .mul (some u64) (.cast u64 (.var 39))
                  (.cast u64 (.const (.int u32 2)))))
              (.cast u64 (.const (.int u32 1)))) 1))
          (.int u8 (byteAt rawBlk (curOff + x * 2 + 1))) :=
        pdr_ev_load_u8_at hmemRaw hidx1 hb1
      obtain ⟨t1, hstore0, ht1⟩ := pdr_store_out_byte_exs s outBd o 0 outBlk
        (.load (.int u8) (.index (.var 1)
          (.bin .add (some u64) (.var 34)
            (.bin .mul (some u64) (.cast u64 (.var 39))
              (.cast u64 (.const (.int u32 2))))) 1))
        (byteAt rawBlk (curOff + x * 2)) h4 h41 hmemOut hro hout64
        (byteAt_lt _ _) (by omega) (by decide) hload0
      let outBlk1 : List UInt8 := outBlk.set (o + 0) (byteAt rawBlk (curOff + x * 2)).toUInt8
      let s1 : State := { s with mem := s.mem.upd outBd outBlk1 }
      have ht1s : t1 = s1 := ht1
      subst t1
      have h4_1 : s1.locals 4 = some (.ptr outBd 0) := h4
      have h1_1 : s1.locals 1 = some (.ptr rawBd 0) := h1
      have h41_1 : s1.locals 41 = some (.int u64 o) := h41
      have h34_1 : s1.locals 34 = some (.int u64 curOff) := h34
      have h39_1 : s1.locals 39 = some (.int u32 x) := h39
      have hmemOut1 : s1.mem outBd = some outBlk1 := by simp [s1]
      have hraw1 : s1.mem rawBd = some rawBlk := by
        change (s.mem.upd outBd outBlk1) rawBd = some rawBlk
        simp [Mem.upd, hne.symm, hmemRaw]
      have hro1 : s1.ro = false := hro
      have hout64_1 : outBlk1.length < 18446744073709551616 := by
        show (outBlk.set (o + 0) _).length < _
        rw [List.length_set]; exact hout64
      have hbase1s : EvE Gen.prog s1
          (.bin .add (some u64)
            (.bin .add (some u64) (.var 34)
              (.bin .mul (some u64) (.cast u64 (.var 39))
                (.cast u64 (.const (.int u32 2)))))
            (.cast u64 (.const (.int u32 1))))
          (.int u64 (curOff + x * 2 + 1)) :=
        pdr_ev_base_addr (s := s1) (curOff := curOff) (x := x) (c := 2)
          h34_1 h39_1 hx32 (by decide) hxprod hxsum |> fun h0 => by
            have hc1 : EvE Gen.prog s1 (.cast u64 (.const (.int u32 1))) (.int u64 1) :=
              EvE.cast (EvE.const _) (u32_u64_cast 1 (by decide))
            exact pdr_ev_u64_add_exact h0 hc1 hsum1
      have hidx1s : EvE Gen.prog s1
          (.index (.var 1)
            (.bin .add (some u64)
              (.bin .add (some u64) (.var 34)
                (.bin .mul (some u64) (.cast u64 (.var 39))
                  (.cast u64 (.const (.int u32 2)))))
              (.cast u64 (.const (.int u32 1)))) 1)
          (.ptr rawBd (curOff + x * 2 + 1)) := by
        have hidx := pdr_ev_index_u64 (elem := 1) hraw1 (EvE.var h1_1) hbase1s
          (by simp; omega)
        simpa using hidx
      have hload1s : EvE Gen.prog s1
          (.load (.int u8) (.index (.var 1)
            (.bin .add (some u64)
              (.bin .add (some u64) (.var 34)
                (.bin .mul (some u64) (.cast u64 (.var 39))
                  (.cast u64 (.const (.int u32 2)))))
              (.cast u64 (.const (.int u32 1)))) 1))
          (.int u8 (byteAt rawBlk (curOff + x * 2 + 1))) :=
        pdr_ev_load_u8_at hraw1 hidx1s hb1
      obtain ⟨t2, hstore1, ht2⟩ := pdr_store_out_byte_exs s1 outBd o 1 outBlk1
        (.load (.int u8) (.index (.var 1)
          (.bin .add (some u64)
            (.bin .add (some u64) (.var 34)
              (.bin .mul (some u64) (.cast u64 (.var 39))
                (.cast u64 (.const (.int u32 2)))))
            (.cast u64 (.const (.int u32 1)))) 1))
        (byteAt rawBlk (curOff + x * 2 + 1)) h4_1 h41_1 hmemOut1 hro1 hout64_1
        (byteAt_lt _ _) (by
          have hlen : outBlk1.length = outBlk.length := by simp [outBlk1]
          omega) (by decide) hload1s
      let outBlk2 : List UInt8 := outBlk1.set (o + 1) (byteAt rawBlk (curOff + x * 2 + 1)).toUInt8
      let s2 : State := { s1 with mem := s1.mem.upd outBd outBlk2 }
      have ht2s : t2 = s2 := ht2
      subst t2
      have htu0 : (byteAt rawBlk (curOff + x * 2)).toUInt8 = curRow.getD (x * 2) 0 := by
        rw [pdr_toUInt8_byteAt hb0, hrawget (x * 2) (by omega)]
      have htu1 : (byteAt rawBlk (curOff + x * 2 + 1)).toUInt8 =
          curRow.getD (x * 2 + 1) 0 := by
        have he : curOff + x * 2 + 1 = curOff + (x * 2 + 1) := by omega
        rw [pdr_toUInt8_byteAt hb1, he, hrawget (x * 2 + 1) (by omega)]
      have hsample : pngSample d h curRow x =
          some [curRow.getD (x * 2) 0, curRow.getD (x * 2 + 1) 0] := by
        simp [pngSample, hct, hbd16]
      have hcond8F : EvE Gen.prog s
          (.bin .eq (some u32) (.var 9) (.const (.int u32 8))) (boolVal false) :=
        pdr_ev_u32_eq_false h9 (by omega)
      refine ⟨[curRow.getD (x * 2) 0, curRow.getD (x * 2 + 1) 0], s2, hsample, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ExS.ite hcondltF (truthy_boolVal false) ?_
        refine ExS.ite hcond8F (truthy_boolVal false) ?_
        change ExS Gen.prog s
          (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 0) 1)
              (.load (.int u8) (.index (.var 1)
                (.bin .add (some u64) (.var 34)
                  (.bin .mul (some u64) (.cast u64 (.var 39))
                    (.cast u64 (.const (.int u32 2))))) 1)))
            (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 1) 1)
              (.load (.int u8) (.index (.var 1)
                (.bin .add (some u64)
                  (.bin .add (some u64) (.var 34)
                    (.bin .mul (some u64) (.cast u64 (.var 39))
                      (.cast u64 (.const (.int u32 2)))))
                  (.cast u64 (.const (.int u32 1)))) 1)))) .normal s2
        simpa [pdrOutIdxExpr] using ExS.seq hstore0 hstore1
      · show s2.mem outBd = some (pngSetBytes outBlk o
          [curRow.getD (x * 2) 0, curRow.getD (x * 2 + 1) 0])
        show (s1.mem.upd outBd outBlk2) outBd = _
        rw [Mem.upd_same]
        have hset : outBlk2 = pngSetBytes outBlk o
            [curRow.getD (x * 2) 0, curRow.getD (x * 2 + 1) 0] := by
          simp only [outBlk2, outBlk1, pngSetBytes]
          rw [Nat.add_zero, htu0, htu1]
        rw [hset]
      · show s2.mem rawBd = some rawBlk
        show (s1.mem.upd outBd outBlk2) rawBd = some rawBlk
        simp [Mem.upd, hne.symm, hraw1]
      · intro b hb'
        change (s1.mem.upd outBd outBlk2) b = s.mem b
        rw [show (s1.mem.upd outBd outBlk2) b = s1.mem b by simp [Mem.upd, hb']]
        show (s.mem.upd outBd outBlk1) b = s.mem b
        simp [Mem.upd, hb']
      · intro k hk
        show s1.locals k = s.locals k
        rfl
      · show s2.ro = s.ro
        show s1.ro = s.ro
        rfl


def pdrPalBaseExpr : Expr :=
  .bin .add (some u64) (.var 15)
    (.bin .mul (some u64) (.cast u64 (.var 45))
      (.cast u64 (.const (.int u32 3))))

def pdrPalAddrExpr (k : Nat) : Expr :=
  if k = 0 then pdrPalBaseExpr
  else .bin .add (some u64) pdrPalBaseExpr (.cast u64 (.const (.int u32 k)))

theorem pdr_ev_pal_addr (s : State) (palOff idx k : Nat)
    (h15 : s.locals 15 = some (.int u64 palOff))
    (h45 : s.locals 45 = some (.int u32 idx))
    (hidx32 : idx < 4294967296) (hk32 : k < 4294967296)
    (hprod : idx * 3 < 18446744073709551616)
    (hbase : palOff + idx * 3 < 18446744073709551616)
    (hsum : palOff + idx * 3 + k < 18446744073709551616) :
    EvE Gen.prog s (pdrPalAddrExpr k) (.int u64 (palOff + idx * 3 + k)) := by
  have hidx := EvE.var (p := Gen.prog) (s := s) h45
  have hcastIdx : EvE Gen.prog s (.cast u64 (.var 45)) (.int u64 idx) :=
    pdr_ev_u64_cast_u32 hidx hidx32
  have hcast3 : EvE Gen.prog s (.cast u64 (.const (.int u32 3))) (.int u64 3) :=
    EvE.cast (EvE.const _) (u32_u64_cast 3 (by decide))
  have hmul : EvE Gen.prog s
      (.bin .mul (some u64) (.cast u64 (.var 45)) (.cast u64 (.const (.int u32 3))))
      (.int u64 (idx * 3)) :=
    pdr_ev_u64_mul_exact hcastIdx hcast3 hprod
  have hbaseEv : EvE Gen.prog s pdrPalBaseExpr (.int u64 (palOff + idx * 3)) :=
    pdr_ev_u64_add_exact (EvE.var h15) hmul hbase
  by_cases hk : k = 0
  · subst hk
    have he : pdrPalAddrExpr 0 = pdrPalBaseExpr := by simp [pdrPalAddrExpr]
    rw [he]
    simpa using hbaseEv
  · have he : pdrPalAddrExpr k =
        .bin .add (some u64) pdrPalBaseExpr (.cast u64 (.const (.int u32 k))) := by
      simp [pdrPalAddrExpr, hk]
    rw [he]
    have hcastK : EvE Gen.prog s (.cast u64 (.const (.int u32 k))) (.int u64 k) :=
      EvE.cast (EvE.const _) (u32_u64_cast k hk32)
    exact pdr_ev_u64_add_exact hbaseEv hcastK hsum


theorem pdr_pngSetBytes_snoc (buf : List UInt8) (off : Nat) (pre : List UInt8) (v : UInt8) :
    pngSetBytes buf off (pre ++ [v]) =
      (pngSetBytes buf off pre).set (off + pre.length) v := by
  rw [pdr_pngSetBytes_append]
  simp [pngSetBytes]

def pdrPal3Sample (d : List UInt8) (h : PngInfo) (idx : Nat) : List UInt8 :=
  [(byteAt d (h.paletteOffset + idx * 3)).toUInt8,
   (byteAt d (h.paletteOffset + idx * 3 + 1)).toUInt8,
   (byteAt d (h.paletteOffset + idx * 3 + 2)).toUInt8]

def pdrPalSample (d : List UInt8) (h : PngInfo) (idx : Nat) : List UInt8 :=
  if h.outChannels = 4 then
    pdrPal3Sample d h idx ++
      [(if idx < h.trnsEntries then (byteAt d (h.trnsOffset + idx)).toUInt8 else 255)]
  else pdrPal3Sample d h idx

theorem pdr_ev_u32_lt_var_true {s : State} {ka kb x y : Nat}
    (ha : s.locals ka = some (.int u32 x)) (hb : s.locals kb = some (.int u32 y))
    (hxy : x < y) :
    EvE Gen.prog s (.bin .lt (some u32) (.var ka) (.var kb)) (boolVal true) := by
  refine EvE.bin (EvE.var ha) (EvE.var hb) ?_
  rw [pdr_bin_u32_lt, decide_eq_true hxy]

theorem pdr_ev_u32_lt_var_false {s : State} {ka kb x y : Nat}
    (ha : s.locals ka = some (.int u32 x)) (hb : s.locals kb = some (.int u32 y))
    (hxy : ¬ x < y) :
    EvE Gen.prog s (.bin .lt (some u32) (.var ka) (.var kb)) (boolVal false) := by
  refine EvE.bin (EvE.var ha) (EvE.var hb) ?_
  rw [pdr_bin_u32_lt, decide_eq_false hxy]

theorem pdr_pal3_exs
    (s : State) (h : PngInfo) (d outBlk : List UInt8)
    (bytesBd outBd o idx : Nat)
    (h0 : s.locals 0 = some (.ptr bytesBd 0))
    (h4 : s.locals 4 = some (.ptr outBd 0))
    (h41 : s.locals 41 = some (.int u64 o))
    (h15 : s.locals 15 = some (.int u64 h.paletteOffset))
    (h45 : s.locals 45 = some (.int u32 idx))
    (hmemD : s.mem bytesBd = some d)
    (hmemOut : s.mem outBd = some outBlk)
    (hneOB : outBd ≠ bytesBd)
    (hro : s.ro = false)
    (hout64 : outBlk.length < 18446744073709551616)
    (hd64 : d.length < 18446744073709551616)
    (hidxlt : idx < h.paletteEntries)
    (hidx32 : idx < 4294967296)
    (hpalBound : h.paletteOffset + h.paletteEntries * 3 ≤ d.length)
    (houtb : o + 3 ≤ outBlk.length) :
    ∃ s', ExS Gen.prog s
        (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 0) 1)
            (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 0) 1)))
          (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 1) 1)
              (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 1) 1)))
            (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 2) 1)
              (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 2) 1))))) .normal s' ∧
      s'.mem outBd = some (pngSetBytes outBlk o (pdrPal3Sample d h idx)) ∧
      (∀ b, b ≠ outBd → s'.mem b = s.mem b) ∧
      s'.locals = s.locals ∧ s'.ro = s.ro ∧
      (∀ (tail : Stmt) (r : Outcome) (sfin : State),
        ExS Gen.prog s' tail r sfin →
        ExS Gen.prog s
          (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 0) 1)
              (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 0) 1)))
            (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 1) 1)
                (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 1) 1)))
              (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 2) 1)
                  (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 2) 1))) tail))) r sfin) := by
  have hbound0 : h.paletteOffset + idx * 3 + 2 < d.length := by
    have hm : idx * 3 + 2 < h.paletteEntries * 3 := by
      have : idx + 1 ≤ h.paletteEntries := by omega
      have : (idx + 1) * 3 ≤ h.paletteEntries * 3 := Nat.mul_le_mul_right 3 this
      nlinarith
    omega
  have hboundBase : h.paletteOffset + idx * 3 < d.length := by omega
  have hprod : idx * 3 < 18446744073709551616 := by
    have hp : (2 : Nat)^64 = 18446744073709551616 := by decide
    omega
  have hbase64 : h.paletteOffset + idx * 3 < 18446744073709551616 := by omega
  have hsum64 (k : Nat) (hk : k ≤ 2) : h.paletteOffset + idx * 3 + k < 18446744073709551616 := by
    have : h.paletteOffset + idx * 3 + k < d.length := by omega
    omega
  have hboundK (k : Nat) (hk : k ≤ 2) : h.paletteOffset + idx * 3 + k < d.length := by omega
  -- value 0
  have haddr0 : EvE Gen.prog s (pdrPalAddrExpr 0) (.int u64 (h.paletteOffset + idx * 3 + 0)) :=
    pdr_ev_pal_addr s h.paletteOffset idx 0 h15 h45 hidx32 (by decide) hprod hbase64 (hsum64 0 (by omega))
  have hidx0 : EvE Gen.prog s (.index (.var 0) (pdrPalAddrExpr 0) 1)
      (.ptr bytesBd (h.paletteOffset + idx * 3 + 0)) := by
    have hi := pdr_ev_index_u64 (elem := 1) hmemD (EvE.var h0) haddr0
      (by rw [Nat.mul_one]; omega)
    simpa using hi
  have hval0 : EvE Gen.prog s
      (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 0) 1))
      (.int u8 (byteAt d (h.paletteOffset + idx * 3 + 0))) :=
    pdr_ev_load_u8_at hmemD hidx0 (by omega)
  obtain ⟨t1, hst0, ht1⟩ := pdr_store_out_byte_exs s outBd o 0 outBlk
    (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 0) 1))
    (byteAt d (h.paletteOffset + idx * 3 + 0)) h4 h41 hmemOut hro hout64
    (byteAt_lt _ _) (by omega) (by decide) hval0
  let outBlk1 : List UInt8 := outBlk.set (o + 0) (byteAt d (h.paletteOffset + idx * 3 + 0)).toUInt8
  let s1 : State := { s with mem := s.mem.upd outBd outBlk1 }
  have ht1s : t1 = s1 := ht1
  subst t1
  have h0_1 : s1.locals 0 = some (.ptr bytesBd 0) := h0
  have h4_1 : s1.locals 4 = some (.ptr outBd 0) := h4
  have h41_1 : s1.locals 41 = some (.int u64 o) := h41
  have h15_1 : s1.locals 15 = some (.int u64 h.paletteOffset) := h15
  have h45_1 : s1.locals 45 = some (.int u32 idx) := h45
  have hmemOut1 : s1.mem outBd = some outBlk1 := by simp [s1]
  have hmemD1 : s1.mem bytesBd = some d := by
    change (s.mem.upd outBd outBlk1) bytesBd = some d
    simp [Mem.upd, hneOB.symm, hmemD]
  have hro1 : s1.ro = false := hro
  have hout64_1 : outBlk1.length < 18446744073709551616 := by
    show (outBlk.set (o + 0) _).length < _
    rw [List.length_set]; exact hout64
  -- value 1
  have haddr1 : EvE Gen.prog s1 (pdrPalAddrExpr 1) (.int u64 (h.paletteOffset + idx * 3 + 1)) :=
    pdr_ev_pal_addr s1 h.paletteOffset idx 1 h15_1 h45_1 hidx32 (by decide) hprod hbase64 (hsum64 1 (by omega))
  have hidx1 : EvE Gen.prog s1 (.index (.var 0) (pdrPalAddrExpr 1) 1)
      (.ptr bytesBd (h.paletteOffset + idx * 3 + 1)) := by
    have hi := pdr_ev_index_u64 (elem := 1) hmemD1 (EvE.var h0_1) haddr1
      (by rw [Nat.mul_one]; omega)
    simpa using hi
  have hval1 : EvE Gen.prog s1
      (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 1) 1))
      (.int u8 (byteAt d (h.paletteOffset + idx * 3 + 1))) :=
    pdr_ev_load_u8_at hmemD1 hidx1 (by omega)
  obtain ⟨t2, hst1, ht2⟩ := pdr_store_out_byte_exs s1 outBd o 1 outBlk1
    (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 1) 1))
    (byteAt d (h.paletteOffset + idx * 3 + 1)) h4_1 h41_1 hmemOut1 hro1 hout64_1
    (byteAt_lt _ _) (by
      have hlen : outBlk1.length = outBlk.length := by simp [outBlk1]
      omega) (by decide) hval1
  let outBlk2 : List UInt8 := outBlk1.set (o + 1) (byteAt d (h.paletteOffset + idx * 3 + 1)).toUInt8
  let s2 : State := { s1 with mem := s1.mem.upd outBd outBlk2 }
  have ht2s : t2 = s2 := ht2
  subst t2
  have h0_2 : s2.locals 0 = some (.ptr bytesBd 0) := h0_1
  have h4_2 : s2.locals 4 = some (.ptr outBd 0) := h4_1
  have h41_2 : s2.locals 41 = some (.int u64 o) := h41_1
  have h15_2 : s2.locals 15 = some (.int u64 h.paletteOffset) := h15_1
  have h45_2 : s2.locals 45 = some (.int u32 idx) := h45_1
  have hmemOut2 : s2.mem outBd = some outBlk2 := by simp [s2]
  have hmemD2 : s2.mem bytesBd = some d := by
    change (s1.mem.upd outBd outBlk2) bytesBd = some d
    simp [Mem.upd, hneOB.symm, hmemD1]
  have hro2 : s2.ro = false := hro1
  have hout64_2 : outBlk2.length < 18446744073709551616 := by
    show (outBlk1.set (o + 1) _).length < _
    rw [List.length_set]; exact hout64_1
  -- value 2
  have haddr2 : EvE Gen.prog s2 (pdrPalAddrExpr 2) (.int u64 (h.paletteOffset + idx * 3 + 2)) :=
    pdr_ev_pal_addr s2 h.paletteOffset idx 2 h15_2 h45_2 hidx32 (by decide) hprod hbase64 (hsum64 2 (by omega))
  have hidx2 : EvE Gen.prog s2 (.index (.var 0) (pdrPalAddrExpr 2) 1)
      (.ptr bytesBd (h.paletteOffset + idx * 3 + 2)) := by
    have hi := pdr_ev_index_u64 (elem := 1) hmemD2 (EvE.var h0_2) haddr2
      (by rw [Nat.mul_one]; omega)
    simpa using hi
  have hval2 : EvE Gen.prog s2
      (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 2) 1))
      (.int u8 (byteAt d (h.paletteOffset + idx * 3 + 2))) :=
    pdr_ev_load_u8_at hmemD2 hidx2 (by omega)
  obtain ⟨t3, hst2, ht3⟩ := pdr_store_out_byte_exs s2 outBd o 2 outBlk2
    (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 2) 1))
    (byteAt d (h.paletteOffset + idx * 3 + 2)) h4_2 h41_2 hmemOut2 hro2 hout64_2
    (byteAt_lt _ _) (by
      have hlen : outBlk2.length = outBlk.length := by simp [outBlk2, outBlk1]
      omega) (by decide) hval2
  let outBlk3 : List UInt8 := outBlk2.set (o + 2) (byteAt d (h.paletteOffset + idx * 3 + 2)).toUInt8
  let s3 : State := { s2 with mem := s2.mem.upd outBd outBlk3 }
  have ht3s : t3 = s3 := ht3
  subst t3
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq hst0 (ExS.seq hst1 hst2)
  · show (s2.mem.upd outBd outBlk3) outBd = some (pngSetBytes outBlk o (pdrPal3Sample d h idx))
    rw [Mem.upd_same]
    have hset : outBlk3 = pngSetBytes outBlk o (pdrPal3Sample d h idx) := by
      simp only [outBlk3, outBlk2, outBlk1, pdrPal3Sample, pngSetBytes]
      rw [Nat.add_zero, show h.paletteOffset + idx * 3 + 0 = h.paletteOffset + idx * 3 by omega,
        show o + 1 + 1 = o + 2 by omega]
    rw [hset]
  · intro b hb
    change (s2.mem.upd outBd outBlk3) b = s.mem b
    rw [show (s2.mem.upd outBd outBlk3) b = s2.mem b by simp [Mem.upd, hb]]
    change (s1.mem.upd outBd outBlk2) b = s.mem b
    rw [show (s1.mem.upd outBd outBlk2) b = s1.mem b by simp [Mem.upd, hb]]
    show (s.mem.upd outBd outBlk1) b = s.mem b
    simp [Mem.upd, hb]
  · show s2.locals = s.locals
    show s1.locals = s.locals
    rfl
  · show s2.ro = s.ro
    show s1.ro = s.ro
    rfl
  · intro tail r sfin htail
    exact ExS.seq hst0 (ExS.seq hst1 (ExS.seq hst2 htail))


theorem pdr_ev_pal_alpha (s : State) (h : PngInfo) (d : List UInt8)
    (bytesBd idx : Nat)
    (h0 : s.locals 0 = some (.ptr bytesBd 0))
    (h17 : s.locals 17 = some (.int u64 h.trnsOffset))
    (h18 : s.locals 18 = some (.int u32 h.trnsEntries))
    (h45 : s.locals 45 = some (.int u32 idx))
    (hmemD : s.mem bytesBd = some d)
    (hd64 : d.length < 18446744073709551616)
    (hidx32 : idx < 4294967296)
    (htrnsBound : h.trnsOffset + h.trnsEntries ≤ d.length) :
    EvE Gen.prog s
      (.cast u8 (.cond (.bin .lt (some u32) (.var 45) (.var 18))
        (.cast u32 (.load (.int u8)
          (.index (.var 0) (.bin .add (some u64) (.var 17) (.cast u64 (.var 45))) 1)))
        (.const (.int u32 255))))
      (.int u8 (if idx < h.trnsEntries then byteAt d (h.trnsOffset + idx) else 255)) := by
  let condE : Expr := .bin .lt (some u32) (.var 45) (.var 18)
  let thenE : Expr :=
    .cast u32 (.load (.int u8)
      (.index (.var 0) (.bin .add (some u64) (.var 17) (.cast u64 (.var 45))) 1))
  let elseE : Expr := .const (.int u32 255)
  change EvE Gen.prog s (.cast u8 (.cond condE thenE elseE))
    (.int u8 (if idx < h.trnsEntries then byteAt d (h.trnsOffset + idx) else 255))
  by_cases htr : idx < h.trnsEntries
  · have hcond : EvE Gen.prog s condE (boolVal true) :=
      pdr_ev_u32_lt_var_true h45 h18 htr
    have hoff : h.trnsOffset + idx < d.length := by omega
    have hoff64 : h.trnsOffset + idx < 18446744073709551616 := by omega
    have hidxEv : EvE Gen.prog s (.cast u64 (.var 45)) (.int u64 idx) :=
      pdr_ev_u64_cast_u32 (EvE.var h45) hidx32
    have haddrEv : EvE Gen.prog s
        (.bin .add (some u64) (.var 17) (.cast u64 (.var 45)))
        (.int u64 (h.trnsOffset + idx)) :=
      pdr_ev_u64_add_exact (EvE.var h17) hidxEv hoff64
    have hptrEv : EvE Gen.prog s
        (.index (.var 0) (.bin .add (some u64) (.var 17) (.cast u64 (.var 45))) 1)
        (.ptr bytesBd (h.trnsOffset + idx)) := by
      have hi := pdr_ev_index_u64 (elem := 1) hmemD (EvE.var h0) haddrEv
        (by rw [Nat.mul_one]; omega)
      simpa using hi
    have hloadEv : EvE Gen.prog s
        (.load (.int u8) (.index (.var 0)
          (.bin .add (some u64) (.var 17) (.cast u64 (.var 45))) 1))
        (.int u8 (byteAt d (h.trnsOffset + idx))) :=
      pdr_ev_load_u8_at hmemD hptrEv hoff
    have hthenEv : EvE Gen.prog s thenE (.int u32 (byteAt d (h.trnsOffset + idx))) := by
      refine EvE.cast hloadEv ?_
      have hlt : byteAt d (h.trnsOffset + idx) < 256 := byteAt_lt _ _
      simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (show byteAt d (h.trnsOffset + idx) < 4294967296 by omega)]
    have hcondv : EvE Gen.prog s (.cond condE thenE elseE)
        (.int u32 (byteAt d (h.trnsOffset + idx))) :=
      EvE.cond (a := thenE) (b := elseE) hcond (truthy_boolVal true) hthenEv
    have hcast : EvE Gen.prog s (.cast u8 (.cond condE thenE elseE))
        (.int u8 (byteAt d (h.trnsOffset + idx))) := by
      refine EvE.cast hcondv ?_
      rw [pdr_cast_u32_u8, Nat.mod_eq_of_lt (byteAt_lt _ _)]
    rw [if_pos htr]
    exact hcast
  · have hcond : EvE Gen.prog s condE (boolVal false) :=
      pdr_ev_u32_lt_var_false h45 h18 htr
    have helseEv : EvE Gen.prog s elseE (.int u32 255) := EvE.const _
    have hcondv : EvE Gen.prog s (.cond condE thenE elseE) (.int u32 255) :=
      EvE.cond (a := thenE) (b := elseE) hcond (truthy_boolVal false) (by simpa using helseEv)
    have hcast : EvE Gen.prog s (.cast u8 (.cond condE thenE elseE))
        (.int u8 255) := by
      refine EvE.cast hcondv ?_
      rw [pdr_cast_u32_u8, Nat.mod_eq_of_lt (by decide : 255 < 256)]
    rw [if_neg htr]
    exact hcast


def pdrCt3IdxExpr : Expr :=
  .cond (.bin .eq (some u32) (.var 9) (.const (.int u32 8)))
    (.cast u32 (.load (.int u8) (.index (.var 1)
      (.bin .add (some u64) (.var 34) (.cast u64 (.var 39))) 1)))
    (.call 9 [.index (.var 1) (.var 34) 1, .cast u64 (.var 39), .cast u8 (.var 9)])

def pdrCt3AlphaExpr : Expr :=
  .cast u8 (.cond (.bin .lt (some u32) (.var 45) (.var 18))
    (.cast u32 (.load (.int u8)
      (.index (.var 0) (.bin .add (some u64) (.var 17) (.cast u64 (.var 45))) 1)))
    (.const (.int u32 255)))


theorem pdr_ct3_set45_exs
    (s : State) (h : PngInfo) (rawBlk curRow : List UInt8)
    (rawBd curOff x rowbytes bd : Nat)
    (h1 : s.locals 1 = some (.ptr rawBd 0))
    (h34 : s.locals 34 = some (.int u64 curOff))
    (h39 : s.locals 39 = some (.int u32 x))
    (h9 : s.locals 9 = some (.int u32 bd))
    (hct : h.colorType = 3) (hbd : h.bitDepth = bd)
    (hmemRaw : s.mem rawBd = some rawBlk)
    (hraw64 : rawBlk.length < 18446744073709551616)
    (hrowEq : (rawBlk.drop curOff).take rowbytes = curRow)
    (hcurBound : curOff + rowbytes ≤ rawBlk.length)
    (hbdcase : bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8)
    (hx32 : x < 4294967296)
    (hpk : bd < 8 → x * bd / 8 < rowbytes)
    (hraw8 : bd = 8 → x < rowbytes) :
    ∃ s', ExS Gen.prog s (.set 45 pdrCt3IdxExpr) .normal s' ∧
      s'.locals 45 = some (.int u32
        (if bd = 8 then (curRow.getD x 0).toNat else packedBits curRow x bd)) ∧
      (∀ k, k ≠ 45 → s'.locals k = s.locals k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  let row : List UInt8 := (rawBlk.drop curOff).take rowbytes
  have hrawget := pdr_getD_row_of_slice rawBlk curRow curOff rowbytes hrowEq
  let idxSpec : Nat := if bd = 8 then (curRow.getD x 0).toNat else packedBits curRow x bd
  have hstepVal : EvE Gen.prog s pdrCt3IdxExpr (.int u32 idxSpec) := by
    change EvE Gen.prog s
      (.cond (.bin .eq (some u32) (.var 9) (.const (.int u32 8)))
        (.cast u32 (.load (.int u8) (.index (.var 1)
          (.bin .add (some u64) (.var 34) (.cast u64 (.var 39))) 1)))
        (.call 9 [.index (.var 1) (.var 34) 1, .cast u64 (.var 39), .cast u8 (.var 9)]))
      (.int u32 idxSpec)
    by_cases h8 : bd = 8
    · have hcond : EvE Gen.prog s
          (.bin .eq (some u32) (.var 9) (.const (.int u32 8))) (boolVal true) :=
        pdr_ev_u32_eq_true h9 h8
      have hxrow := hraw8 h8
      have hb : curOff + x < rawBlk.length := by omega
      have hsum : curOff + x < 18446744073709551616 := by omega
      have hbaseEv : EvE Gen.prog s
          (.bin .add (some u64) (.var 34) (.cast u64 (.var 39))) (.int u64 (curOff + x)) :=
        pdr_ev_u64_add_exact (EvE.var h34) (pdr_ev_u64_cast_u32 (EvE.var h39) hx32) hsum
      have hrawIdx : EvE Gen.prog s
          (.index (.var 1) (.bin .add (some u64) (.var 34) (.cast u64 (.var 39))) 1)
          (.ptr rawBd (curOff + x)) := by
        have hi := pdr_ev_index_u64 (elem := 1) hmemRaw (EvE.var h1) hbaseEv (by simp; omega)
        simpa using hi
      have hload : EvE Gen.prog s
          (.load (.int u8) (.index (.var 1)
            (.bin .add (some u64) (.var 34) (.cast u64 (.var 39))) 1))
          (.int u8 (byteAt rawBlk (curOff + x))) :=
        pdr_ev_load_u8_at hmemRaw hrawIdx hb
      have hthen : EvE Gen.prog s
          (.cast u32 (.load (.int u8) (.index (.var 1)
            (.bin .add (some u64) (.var 34) (.cast u64 (.var 39))) 1)))
          (.int u32 (byteAt rawBlk (curOff + x))) :=
        EvE.cast hload (pdr_cast_u8_u32 _ (byteAt_lt _ _))
      have hcondv : EvE Gen.prog s
          (.cond (.bin .eq (some u32) (.var 9) (.const (.int u32 8)))
            (.cast u32 (.load (.int u8) (.index (.var 1)
              (.bin .add (some u64) (.var 34) (.cast u64 (.var 39))) 1)))
            (.call 9 [.index (.var 1) (.var 34) 1, .cast u64 (.var 39), .cast u8 (.var 9)]))
          (.int u32 (byteAt rawBlk (curOff + x))) :=
        EvE.cond (a := _) (b := _) hcond (truthy_boolVal true) hthen
      have hbyte : byteAt rawBlk (curOff + x) = (curRow.getD x 0).toNat := by
        unfold byteAt
        rw [hrawget x hxrow]
      simpa [idxSpec, h8, hbyte] using hcondv
    · have hcondF : EvE Gen.prog s
          (.bin .eq (some u32) (.var 9) (.const (.int u32 8))) (boolVal false) :=
        pdr_ev_u32_eq_false h9 h8
      have hbdlt : bd < 8 := by
        rcases hbdcase with rfl | rfl | rfl | rfl <;> omega
      have harg0 : EvE Gen.prog s (.index (.var 1) (.var 34) 1) (.ptr rawBd curOff) := by
        have hi := pdr_ev_index_u64 (elem := 1) hmemRaw (EvE.var h1) (EvE.var h34)
          (by simp; omega)
        simpa using hi
      have hcb : EvE Gen.prog s (.cast u64 (.var 39)) (.int u64 x) :=
        pdr_ev_u64_cast_u32 (EvE.var h39) hx32
      have hcb8 : EvE Gen.prog s (.cast u8 (.var 9)) (.int u8 bd) := by
        refine EvE.cast (EvE.var h9) ?_
        rw [pdr_cast_u32_u8, Nat.mod_eq_of_lt (show bd < 256 by omega)]
      have hreadArgs : EvArgs Gen.prog s
          [.index (.var 1) (.var 34) 1, .cast u64 (.var 39), .cast u8 (.var 9)]
          [.ptr rawBd curOff, .int u64 x, .int u8 bd] :=
        EvArgs.cons harg0 (EvArgs.cons hcb (EvArgs.cons hcb8 EvArgs.nil))
      obtain ⟨sread, hreadBodyEx⟩ :=
        pdr_ni_read_packed_bits_exs (m := s.mem) (ob := rawBd) (base := curOff)
          (d := rawBlk) hmemRaw x bd rowbytes hx32
          (by rcases hbdcase with rfl | rfl | rfl | rfl <;> simp)
          (hpk hbdlt) hcurBound true
      have hcallEv : EvE Gen.prog s
          (.call 9 [.index (.var 1) (.var 34) 1, .cast u64 (.var 39), .cast u8 (.var 9)])
          (.int u32 (packedBits row x bd)) :=
        EvE.call (f := 9) (args := [.index (.var 1) (.var 34) 1, .cast u64 (.var 39),
            .cast u8 (.var 9)]) (vs := [.ptr rawBd curOff, .int u64 x, .int u8 bd])
          hreadArgs rfl rfl hreadBodyEx
      have hcondv : EvE Gen.prog s
          (.cond (.bin .eq (some u32) (.var 9) (.const (.int u32 8)))
            (.cast u32 (.load (.int u8) (.index (.var 1)
              (.bin .add (some u64) (.var 34) (.cast u64 (.var 39))) 1)))
            (.call 9 [.index (.var 1) (.var 34) 1, .cast u64 (.var 39), .cast u8 (.var 9)]))
          (.int u32 (packedBits row x bd)) :=
        EvE.cond (a := _) (b := _) hcondF (truthy_boolVal false) hcallEv
      have hrow : row = curRow := hrowEq
      simpa [idxSpec, h8, row, hrowEq] using hcondv
  let v45 : Val := .int u32 idxSpec
  let s' : State := { s with locals := s.locals.upd 45 v45 }
  refine ⟨s', ExS.set (i := 45) hstepVal, ?_, ?_, rfl, rfl⟩
  · change (if 45 = 45 then some v45 else s.locals 45) = some (.int u32 idxSpec)
    simp [v45]
  · intro k hk
    change (if k = 45 then some v45 else s.locals k) = s.locals k
    rw [if_neg hk]


/-- Colour type 3 (indexed), bit depths 1/2/4/8. -/
theorem pdr_ct3_branch_exs
    (s : State) (h : PngInfo) (d curRow rawBlk outBlk : List UInt8)
    (bytesBd rawBd outBd curOff x o rowbytes bd : Nat)
    (h0 : s.locals 0 = some (.ptr bytesBd 0))
    (h1 : s.locals 1 = some (.ptr rawBd 0))
    (h4 : s.locals 4 = some (.ptr outBd 0))
    (h41 : s.locals 41 = some (.int u64 o))
    (h39 : s.locals 39 = some (.int u32 x))
    (h34 : s.locals 34 = some (.int u64 curOff))
    (h9 : s.locals 9 = some (.int u32 bd))
    (h12 : s.locals 12 = some (.int u32 h.outChannels))
    (h15 : s.locals 15 = some (.int u64 h.paletteOffset))
    (h16 : s.locals 16 = some (.int u32 h.paletteEntries))
    (h17 : s.locals 17 = some (.int u64 h.trnsOffset))
    (h18 : s.locals 18 = some (.int u32 h.trnsEntries))
    (hct : h.colorType = 3) (hbd : h.bitDepth = bd)
    (hmemD : s.mem bytesBd = some d)
    (hmemRaw : s.mem rawBd = some rawBlk)
    (hmemOut : s.mem outBd = some outBlk)
    (hneOR : outBd ≠ rawBd) (hneOB : outBd ≠ bytesBd)
    (hro : s.ro = false)
    (hout64 : outBlk.length < 18446744073709551616)
    (hraw64 : rawBlk.length < 18446744073709551616)
    (hd64 : d.length < 18446744073709551616)
    (hrowEq : (rawBlk.drop curOff).take rowbytes = curRow)
    (hcurBound : curOff + rowbytes ≤ rawBlk.length)
    (hbdcase : bd = 1 ∨ bd = 2 ∨ bd = 4 ∨ bd = 8)
    (hx32 : x < 4294967296)
    (hpk : bd < 8 → x * bd / 8 < rowbytes)
    (hraw8 : bd = 8 → x < rowbytes)
    (hpal32 : h.paletteEntries < 4294967296)
    (htrns32 : h.trnsEntries < 4294967296)
    (hpalBound : h.paletteOffset + h.paletteEntries * 3 ≤ d.length)
    (htrnsBound : h.trnsOffset + h.trnsEntries ≤ d.length)
    (hout3 : o + 3 ≤ outBlk.length)
    (hout4 : h.outChannels = 4 → o + 4 ≤ outBlk.length) :
    (∃ smp s', pngSample d h curRow x = some smp ∧
      ExS Gen.prog s pdrCt3Stmt .normal s' ∧
      s'.mem outBd = some (pngSetBytes outBlk o smp) ∧
      s'.mem rawBd = some rawBlk ∧
      (∀ b, b ≠ outBd → s'.mem b = s.mem b) ∧
      (∀ k, k < 42 → s'.locals k = s.locals k) ∧
      s'.ro = s.ro) ∨
    (pngSample d h curRow x = none ∧
      ∃ s', ExS Gen.prog s pdrCt3Stmt (.ret (some (.int ⟨32, true⟩ 29))) s') := by
  let idxSpec : Nat := if bd = 8 then (curRow.getD x 0).toNat else packedBits curRow x bd
  obtain ⟨s1, hset45, h45_1, hpres45, hmem1, hro1⟩ :=
    pdr_ct3_set45_exs s h rawBlk curRow rawBd curOff x rowbytes bd
      h1 h34 h39 h9 hct hbd hmemRaw hraw64 hrowEq hcurBound hbdcase hx32 hpk hraw8
  have h0_1 : s1.locals 0 = some (.ptr bytesBd 0) := by
    rw [hpres45 0 (by decide)]; exact h0
  have h4_1 : s1.locals 4 = some (.ptr outBd 0) := by
    rw [hpres45 4 (by decide)]; exact h4
  have h41_1 : s1.locals 41 = some (.int u64 o) := by
    rw [hpres45 41 (by decide)]; exact h41
  have h15_1 : s1.locals 15 = some (.int u64 h.paletteOffset) := by
    rw [hpres45 15 (by decide)]; exact h15
  have h16_1 : s1.locals 16 = some (.int u32 h.paletteEntries) := by
    rw [hpres45 16 (by decide)]; exact h16
  have hmemD1 : s1.mem bytesBd = some d := by rw [hmem1]; exact hmemD
  have hmemOut1 : s1.mem outBd = some outBlk := by rw [hmem1]; exact hmemOut
  have hidxlt32 : idxSpec < 4294967296 := by
    by_cases h8 : bd = 8
    · simp only [idxSpec, h8, if_true]
      have := UInt8.toNat_lt (curRow.getD x 0)
      omega
    · simp only [idxSpec, h8, if_false]
      unfold packedBits
      change ((byteAt curRow (x * bd / 8) / 2 ^ (8 - bd - (x * bd) % 8)) &&& (2 ^ bd - 1)) < 4294967296
      have hmask : ((byteAt curRow (x * bd / 8) / 2 ^ (8 - bd - (x * bd) % 8)) &&& (2 ^ bd - 1)) < 2 ^ bd := by
        rw [Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by have := Nat.one_le_two_pow (n := bd); omega)
      have hpow : 2 ^ bd ≤ 256 := by
        rcases hbdcase with rfl | rfl | rfl | rfl <;> decide
      omega
  let geCond : Expr := .bin .ge (some u32) (.var 45) (.var 16)
  by_cases hect : h.paletteEntries ≤ idxSpec
  · have hgeTrue : EvE Gen.prog s1 geCond (boolVal true) :=
      pdr_ev_u32_ge_true (EvE.var h45_1) (EvE.var h16_1) hect
    have hsampleNone : pngSample d h curRow x = none := by
      have hidxEq : (if bd = 8 then (curRow.getD x 0).toNat else packedBits curRow x bd) = idxSpec := rfl
      have hge' : idxSpec ≥ h.paletteEntries := by omega
      unfold pngSample
      dsimp only
      rw [hct, hbd, if_neg (by decide), if_neg (by decide), if_pos rfl, hidxEq, if_pos hge']
    have hguardRet : ExS Gen.prog s1
        (.ite geCond (.ret (some (.const (.int ⟨32, true⟩ 29)))) .skip)
        (.ret (some (.int ⟨32, true⟩ 29))) s1 :=
      ExS.ite hgeTrue (truthy_boolVal true) (ExS.ret (EvE.const _))
    have hrestRet : ExS Gen.prog s1
        (.seq (.ite geCond (.ret (some (.const (.int ⟨32, true⟩ 29)))) .skip)
          (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 0) 1)
              (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 0) 1)))
            (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 1) 1)
                (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 1) 1)))
              (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 2) 1)
                  (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 2) 1)))
                (.ite (.bin .eq (some u32) (.var 12) (.const (.int u32 4)))
                  (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 3) 1) pdrCt3AlphaExpr)
                  .skip)))))
        (.ret (some (.int ⟨32, true⟩ 29))) s1 :=
      ExS.seq_ret (b := _) hguardRet
    have hstmtErr : ExS Gen.prog s pdrCt3Stmt
        (.ret (some (.int ⟨32, true⟩ 29))) s1 := by
      have hfull := ExS.seq hset45 hrestRet
      simpa [pdrCt3Stmt, pdrCt3IdxExpr, pdrOutIdxExpr, pdrPalAddrExpr, pdrPalBaseExpr,
        pdrCt3AlphaExpr] using hfull
    exact Or.inr ⟨hsampleNone, s1, hstmtErr⟩
  · have hltpal : idxSpec < h.paletteEntries := by omega
    have hgeFalse : EvE Gen.prog s1 geCond (boolVal false) :=
      pdr_ev_u32_ge_false (EvE.var h45_1) (EvE.var h16_1) (by omega)
    have hguardSkip : ExS Gen.prog s1
        (.ite geCond (.ret (some (.const (.int ⟨32, true⟩ 29)))) .skip) .normal s1 :=
      ExS.ite hgeFalse (truthy_boolVal false) ExS.skip
    have h45_1' : s1.locals 45 = some (.int u32 idxSpec) := h45_1
    have h15_1' : s1.locals 15 = some (.int u64 h.paletteOffset) := h15_1
    obtain ⟨s3, hpal3, hOut3, hPres3, hLoc3, hRo3, hTail⟩ :=
      pdr_pal3_exs s1 h d outBlk bytesBd outBd o idxSpec
        h0_1 h4_1 h41_1 h15_1' h45_1' hmemD1 hmemOut1 hneOB (by rw [hro1]; exact hro)
        hout64 hd64 hltpal hidxlt32 hpalBound hout3
    have h4_3 : s3.locals 4 = some (.ptr outBd 0) := by rw [hLoc3]; exact h4_1
    have h41_3 : s3.locals 41 = some (.int u64 o) := by rw [hLoc3]; exact h41_1
    have h0_3 : s3.locals 0 = some (.ptr bytesBd 0) := by rw [hLoc3]; exact h0_1
    have h12_3 : s3.locals 12 = some (.int u32 h.outChannels) := by
      rw [hLoc3]
      rw [hpres45 12 (by decide)]
      exact h12
    have h15_3 : s3.locals 15 = some (.int u64 h.paletteOffset) := by rw [hLoc3]; exact h15_1
    have h17_3 : s3.locals 17 = some (.int u64 h.trnsOffset) := by
      rw [hLoc3]; rw [hpres45 17 (by decide)]; exact h17
    have h18_3 : s3.locals 18 = some (.int u32 h.trnsEntries) := by
      rw [hLoc3]; rw [hpres45 18 (by decide)]; exact h18
    have h45_3 : s3.locals 45 = some (.int u32 idxSpec) := by rw [hLoc3]; exact h45_1
    have hmemD3 : s3.mem bytesBd = some d := by
      rw [hPres3 bytesBd hneOB.symm]
      show s1.mem bytesBd = some d
      rw [hmem1]; exact hmemD
    have hraw3 : s3.mem rawBd = some rawBlk := by
      rw [hPres3 rawBd hneOR.symm]
      show s1.mem rawBd = some rawBlk
      rw [hmem1]; exact hmemRaw
    have hro3' : s3.ro = false := by rw [hRo3, hro1]; exact hro
    have hmemOut3 : s3.mem outBd = some (pngSetBytes outBlk o (pdrPal3Sample d h idxSpec)) := hOut3
    have hidxEq : (if bd = 8 then (curRow.getD x 0).toNat else packedBits curRow x bd) = idxSpec := rfl
    have hnotge : ¬ ((if bd = 8 then (curRow.getD x 0).toNat else packedBits curRow x bd) ≥
        h.paletteEntries) := by rw [hidxEq]; omega
    have hsample : pngSample d h curRow x = some (pdrPalSample d h idxSpec) := by
      unfold pngSample
      dsimp only
      rw [hct, hbd, if_neg (by decide), if_neg (by decide), if_pos rfl]
      have hnotge' : ¬ (idxSpec ≥ h.paletteEntries) := by omega
      rw [hidxEq, if_neg hnotge']
      by_cases h4 : h.outChannels = 4
      · simp [pdrPalSample, pdrPal3Sample, h4]
      · simp [pdrPalSample, pdrPal3Sample, h4]
    have hlocpres : ∀ k, k < 42 → s3.locals k = s.locals k := by
      intro k hk
      rw [hLoc3]
      exact hpres45 k (by omega)
    have hmempres : ∀ b, b ≠ outBd → s3.mem b = s.mem b := by
      intro b hb
      rw [hPres3 b hb]
      show s1.mem b = s.mem b
      rw [hmem1]
    by_cases hch4 : h.outChannels = 4
    · -- add alpha channel byte
      have hcond4 : EvE Gen.prog s3
          (.bin .eq (some u32) (.var 12) (.const (.int u32 4))) (boolVal true) :=
        pdr_ev_u32_eq_true h12_3 hch4
      let alphaVal : Nat := if idxSpec < h.trnsEntries then byteAt d (h.trnsOffset + idxSpec) else 255
      have hAlphaEv : EvE Gen.prog s3 pdrCt3AlphaExpr (.int u8 alphaVal) := by
        unfold pdrCt3AlphaExpr
        simpa [alphaVal] using
          pdr_ev_pal_alpha s3 h d bytesBd idxSpec h0_3 h17_3 h18_3 h45_3 hmemD3 hd64
            hidxlt32 htrnsBound
      have halphaLt : alphaVal < 256 := by
        dsimp only [alphaVal]
        split <;> [exact byteAt_lt _ _; decide]
      let curOut : List UInt8 := pngSetBytes outBlk o (pdrPal3Sample d h idxSpec)
      have hmemOut3' : s3.mem outBd = some curOut := hmemOut3
      have hcurLen : curOut.length = outBlk.length := pdr_pngSetBytes_length outBlk o _
      have hout64Cur : curOut.length < 18446744073709551616 := by rw [hcurLen]; exact hout64
      have hbound3 : o + 3 < curOut.length := by
        have := hout4 hch4
        omega
      obtain ⟨t4, hStore4, ht4⟩ :=
        pdr_store_out_byte_exs s3 outBd o 3 curOut pdrCt3AlphaExpr alphaVal
          h4_3 h41_3 hmemOut3' hro3' hout64Cur halphaLt hbound3 (by decide) hAlphaEv
      let outBlk4 : List UInt8 := curOut.set (o + 3) alphaVal.toUInt8
      let s4 : State := { s3 with mem := s3.mem.upd outBd outBlk4 }
      have ht4s : t4 = s4 := ht4
      subst t4
      have halphaU : alphaVal.toUInt8 =
          (if idxSpec < h.trnsEntries then (byteAt d (h.trnsOffset + idxSpec)).toUInt8 else 255) := by
        dsimp only [alphaVal]
        split <;> simp
      have hsetEq : outBlk4 = pngSetBytes outBlk o (pdrPalSample d h idxSpec) := by
        simp only [outBlk4, curOut, pdrPalSample, hch4, if_true]
        rw [pdr_pngSetBytes_snoc]
        simp [pdrPal3Sample, halphaU]
      have halphaStmt : ExS Gen.prog s3
          (.ite (.bin .eq (some u32) (.var 12) (.const (.int u32 4)))
            (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 3) 1) pdrCt3AlphaExpr) .skip)
          .normal s4 :=
        ExS.ite hcond4 (truthy_boolVal true) hStore4
      have hrest : ExS Gen.prog s1
          (.seq (.ite geCond (.ret (some (.const (.int ⟨32, true⟩ 29)))) .skip)
            (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 0) 1)
                (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 0) 1)))
              (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 1) 1)
                  (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 1) 1)))
                (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 2) 1)
                    (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 2) 1)))
                  (.ite (.bin .eq (some u32) (.var 12) (.const (.int u32 4)))
                    (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 3) 1) pdrCt3AlphaExpr)
                    .skip))))) .normal s4 :=
        ExS.seq hguardSkip (hTail _ .normal s4 halphaStmt)
      have hfull : ExS Gen.prog s pdrCt3Stmt .normal s4 := by
        have := ExS.seq hset45 hrest
        simpa [pdrCt3Stmt, pdrCt3IdxExpr, pdrOutIdxExpr, pdrPalAddrExpr, pdrPalBaseExpr,
          pdrCt3AlphaExpr] using this
      refine Or.inl ⟨pdrPalSample d h idxSpec, s4, hsample, hfull, ?_, ?_, ?_, ?_, ?_⟩
      · show (s3.mem.upd outBd outBlk4) outBd = some (pngSetBytes outBlk o (pdrPalSample d h idxSpec))
        rw [Mem.upd_same, hsetEq]
      · show (s3.mem.upd outBd outBlk4) rawBd = some rawBlk
        rw [show (s3.mem.upd outBd outBlk4) rawBd = s3.mem rawBd by simp [Mem.upd, hneOR.symm]]
        exact hraw3
      · intro b hb
        change (s3.mem.upd outBd outBlk4) b = s.mem b
        rw [show (s3.mem.upd outBd outBlk4) b = s3.mem b by simp [Mem.upd, hb]]
        exact hmempres b hb
      · intro k hk
        show s3.locals k = s.locals k
        exact hlocpres k hk
      · show s3.ro = s.ro
        rw [hro3', hro]
    · -- 3-byte output, skip alpha
      have hcond4F : EvE Gen.prog s3
          (.bin .eq (some u32) (.var 12) (.const (.int u32 4))) (boolVal false) :=
        pdr_ev_u32_eq_false h12_3 hch4
      have hskipAlpha : ExS Gen.prog s3
          (.ite (.bin .eq (some u32) (.var 12) (.const (.int u32 4)))
            (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 3) 1) pdrCt3AlphaExpr) .skip)
          .normal s3 :=
        ExS.ite hcond4F (truthy_boolVal false) ExS.skip
      have hrest : ExS Gen.prog s1
          (.seq (.ite geCond (.ret (some (.const (.int ⟨32, true⟩ 29)))) .skip)
            (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 0) 1)
                (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 0) 1)))
              (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 1) 1)
                  (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 1) 1)))
                (.seq (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 2) 1)
                    (.load (.int u8) (.index (.var 0) (pdrPalAddrExpr 2) 1)))
                  (.ite (.bin .eq (some u32) (.var 12) (.const (.int u32 4)))
                    (.store (.int u8) (.index (.var 4) (pdrOutIdxExpr 3) 1) pdrCt3AlphaExpr)
                    .skip))))) .normal s3 :=
        ExS.seq hguardSkip (hTail _ .normal s3 hskipAlpha)
      have hfull : ExS Gen.prog s pdrCt3Stmt .normal s3 := by
        have := ExS.seq hset45 hrest
        simpa [pdrCt3Stmt, pdrCt3IdxExpr, pdrOutIdxExpr, pdrPalAddrExpr, pdrPalBaseExpr,
          pdrCt3AlphaExpr] using this
      have hOut3' : s3.mem outBd = some (pngSetBytes outBlk o (pdrPalSample d h idxSpec)) := by
        rw [hOut3]
        simp [pdrPalSample, hch4]
      refine Or.inl ⟨pdrPalSample d h idxSpec, s3, hsample, hfull, hOut3', hraw3,
        hmempres, hlocpres, ?_⟩
      rw [hro3', hro]


structure PdrDispatchPre
    (s : State) (h : PngInfo) (d curRow rawBlk outBlk : List UInt8)
    (bytesBd rawBd outBd curOff x o rowbytes : Nat) : Prop where
  h0 : s.locals 0 = some (.ptr bytesBd 0)
  h1 : s.locals 1 = some (.ptr rawBd 0)
  h4 : s.locals 4 = some (.ptr outBd 0)
  h41 : s.locals 41 = some (.int u64 o)
  h39 : s.locals 39 = some (.int u32 x)
  h34 : s.locals 34 = some (.int u64 curOff)
  h8 : s.locals 8 = some (.int u32 h.colorType)
  h9 : s.locals 9 = some (.int u32 h.bitDepth)
  h11 : s.locals 11 = some (.int u32 h.cgbi)
  h12 : s.locals 12 = some (.int u32 h.outChannels)
  h15 : s.locals 15 = some (.int u64 h.paletteOffset)
  h16 : s.locals 16 = some (.int u32 h.paletteEntries)
  h17 : s.locals 17 = some (.int u64 h.trnsOffset)
  h18 : s.locals 18 = some (.int u32 h.trnsEntries)
  hmemD : s.mem bytesBd = some d
  hmemRaw : s.mem rawBd = some rawBlk
  hmemOut : s.mem outBd = some outBlk
  hneOR : outBd ≠ rawBd
  hneOB : outBd ≠ bytesBd
  hro : s.ro = false
  hout64 : outBlk.length < 18446744073709551616
  hraw64 : rawBlk.length < 18446744073709551616
  hd64 : d.length < 18446744073709551616
  hrowEq : (rawBlk.drop curOff).take rowbytes = curRow
  hcurBound : curOff + rowbytes ≤ rawBlk.length
  hx32 : x < 4294967296
  hctCase : h.colorType = 0 ∨ h.colorType = 2 ∨ h.colorType = 3 ∨
    h.colorType = 4 ∨ h.colorType = 6
  hcgbi01 : h.cgbi = 0 ∨ h.cgbi = 1
  hpal32 : h.paletteEntries < 4294967296
  htrns32 : h.trnsEntries < 4294967296
  hpalBound : h.paletteOffset + h.paletteEntries * 3 ≤ d.length
  htrnsBound : h.trnsOffset + h.trnsEntries ≤ d.length
  hbd0 : h.colorType = 0 → h.bitDepth = 1 ∨ h.bitDepth = 2 ∨ h.bitDepth = 4 ∨
    h.bitDepth = 8 ∨ h.bitDepth = 16
  hbd2 : h.colorType = 2 → h.bitDepth = 8 ∨ h.bitDepth = 16
  hbd3 : h.colorType = 3 → h.bitDepth = 1 ∨ h.bitDepth = 2 ∨ h.bitDepth = 4 ∨ h.bitDepth = 8
  hbd4 : h.colorType = 4 → h.bitDepth = 8 ∨ h.bitDepth = 16
  hbd6 : h.colorType = 6 → h.bitDepth = 8 ∨ h.bitDepth = 16
  hpk0 : h.colorType = 0 → h.bitDepth < 8 → x * h.bitDepth / 8 < rowbytes
  hraw8_0 : h.colorType = 0 → h.bitDepth = 8 → x < rowbytes
  hraw16_0 : h.colorType = 0 → h.bitDepth = 16 → x * 2 + 2 ≤ rowbytes
  houtlt0 : h.colorType = 0 → h.bitDepth < 8 → o + 1 ≤ outBlk.length
  hout1_0 : h.colorType = 0 → h.bitDepth = 8 → o + 1 ≤ outBlk.length
  hout2_0 : h.colorType = 0 → h.bitDepth = 16 → o + 2 ≤ outBlk.length
  hraw8_2 : h.colorType = 2 → h.bitDepth = 8 → x * 3 + 3 ≤ rowbytes
  hraw16_2 : h.colorType = 2 → h.bitDepth = 16 → x * 6 + 6 ≤ rowbytes
  hout3_2 : h.colorType = 2 → h.bitDepth = 8 → o + 3 ≤ outBlk.length
  hout6_2 : h.colorType = 2 → h.bitDepth = 16 → o + 6 ≤ outBlk.length
  hpk3 : h.colorType = 3 → h.bitDepth < 8 → x * h.bitDepth / 8 < rowbytes
  hraw8_3 : h.colorType = 3 → h.bitDepth = 8 → x < rowbytes
  hout3_3 : h.colorType = 3 → o + 3 ≤ outBlk.length
  hout4_3 : h.colorType = 3 → h.outChannels = 4 → o + 4 ≤ outBlk.length
  hraw8_4 : h.colorType = 4 → h.bitDepth = 8 → x * 2 + 2 ≤ rowbytes
  hraw16_4 : h.colorType = 4 → h.bitDepth = 16 → x * 4 + 4 ≤ rowbytes
  hout2_4 : h.colorType = 4 → h.bitDepth = 8 → o + 2 ≤ outBlk.length
  hout4_4 : h.colorType = 4 → h.bitDepth = 16 → o + 4 ≤ outBlk.length
  hraw8_6 : h.colorType = 6 → h.bitDepth = 8 → x * 4 + 4 ≤ rowbytes
  hraw16_6 : h.colorType = 6 → h.bitDepth = 16 → x * 8 + 8 ≤ rowbytes
  hout4_6 : h.colorType = 6 → h.bitDepth = 8 → o + 4 ≤ outBlk.length
  hout8_6 : h.colorType = 6 → h.bitDepth = 16 → o + 8 ≤ outBlk.length

theorem pdr_ct_dispatch_exs
    (s : State) (h : PngInfo) (d curRow rawBlk outBlk : List UInt8)
    (bytesBd rawBd outBd curOff x o rowbytes : Nat)
    (hp : PdrDispatchPre s h d curRow rawBlk outBlk bytesBd rawBd outBd curOff x o rowbytes) :
    (∃ smp s', pngSample d h curRow x = some smp ∧
      ExS Gen.prog s pdrCtDispatch .normal s' ∧
      s'.mem outBd = some (pngSetBytes outBlk o smp) ∧
      s'.mem rawBd = some rawBlk ∧
      (∀ b, b ≠ outBd → s'.mem b = s.mem b) ∧
      (∀ k, k < 42 → s'.locals k = s.locals k) ∧
      s'.ro = s.ro) ∨
    (pngSample d h curRow x = none ∧
      ∃ s', ExS Gen.prog s pdrCtDispatch (.ret (some (.int ⟨32, true⟩ 29))) s') := by
  have eqTrue (c : Nat) (hc : h.colorType = c) :
      EvE Gen.prog s (.bin .eq (some u32) (.var 8) (.const (.int u32 c))) (boolVal true) := by
    refine EvE.bin (EvE.var hp.h8) (EvE.const _) ?_
    rw [pdr_bin_u32_eq, decide_eq_true hc]
  have eqFalse (c : Nat) (hc : h.colorType ≠ c) :
      EvE Gen.prog s (.bin .eq (some u32) (.var 8) (.const (.int u32 c))) (boolVal false) := by
    refine EvE.bin (EvE.var hp.h8) (EvE.const _) ?_
    rw [pdr_bin_u32_eq, decide_eq_false hc]
  rcases hp.hctCase with hct | hct | hct | hct | hct
  · -- ct = 0
    have hcond := eqTrue 0 hct
    obtain ⟨smp, s', hsample, hstmt, hout, hraw, hpres, hloc, hro⟩ :=
      pdr_ct0_branch_exs s h d curRow rawBlk outBlk rawBd outBd curOff x o rowbytes
        h.bitDepth hp.h4 hp.h1 hp.h41 hp.h39 hp.h34 hp.h9 hct rfl hp.hmemRaw hp.hmemOut
        hp.hneOR hp.hro hp.hout64 hp.hraw64 hp.hrowEq hp.hcurBound (hp.hbd0 hct) hp.hx32
        (hp.hpk0 hct) (hp.hraw8_0 hct) (hp.hraw16_0 hct) (hp.houtlt0 hct) (hp.hout1_0 hct)
        (hp.hout2_0 hct)
    left
    refine ⟨smp, s', hsample, ?_, hout, hraw, hpres, hloc, hro⟩
    unfold pdrCtDispatch
    exact ExS.ite hcond (truthy_boolVal true) hstmt
  · -- ct = 2
    have hcond2 := eqTrue 2 hct
    have hcond0 := eqFalse 0 (by omega)
    obtain ⟨smp, s', hsample, hstmt, hout, hraw, hpres, hloc, hro⟩ :=
      pdr_ct2_branch_exs s h d curRow rawBlk outBlk rawBd outBd curOff x o rowbytes
        h.bitDepth h.cgbi hp.h4 hp.h1 hp.h41 hp.h39 hp.h34 hp.h9 hp.h11 hct rfl rfl
        hp.hcgbi01 hp.hmemRaw hp.hmemOut hp.hneOR hp.hro hp.hout64 hp.hraw64 hp.hrowEq
        hp.hcurBound (hp.hbd2 hct) hp.hx32 (hp.hraw8_2 hct) (hp.hraw16_2 hct)
        (hp.hout3_2 hct) (hp.hout6_2 hct)
    left
    refine ⟨smp, s', hsample, ?_, hout, hraw, hpres, fun k hk => hloc k (by omega), hro⟩
    unfold pdrCtDispatch
    refine ExS.ite hcond0 (truthy_boolVal false) ?_
    exact ExS.ite hcond2 (truthy_boolVal true) hstmt
  · -- ct = 3
    have hcond3 := eqTrue 3 hct
    have hcond0 := eqFalse 0 (by omega)
    have hcond2 := eqFalse 2 (by omega)
    have hraw8_3 : h.bitDepth = 8 → x < rowbytes := hp.hraw8_3 hct
    have hpk3 : h.bitDepth < 8 → x * h.bitDepth / 8 < rowbytes := hp.hpk3 hct
    have hst3 := pdr_ct3_branch_exs s h d curRow rawBlk outBlk bytesBd rawBd outBd curOff x
      o rowbytes h.bitDepth hp.h0 hp.h1 hp.h4 hp.h41 hp.h39 hp.h34 hp.h9 hp.h12 hp.h15
      hp.h16 hp.h17 hp.h18 hct rfl hp.hmemD hp.hmemRaw hp.hmemOut hp.hneOR hp.hneOB hp.hro
      hp.hout64 hp.hraw64 hp.hd64 hp.hrowEq hp.hcurBound (hp.hbd3 hct) hp.hx32 hpk3 hraw8_3
      hp.hpal32 hp.htrns32 hp.hpalBound hp.htrnsBound (hp.hout3_3 hct) (hp.hout4_3 hct)
    rcases hst3 with hst3 | hst3
    · rcases hst3 with ⟨smp, s', hsample, hstmt, hout, hraw, hpres, hloc, hro⟩
      left
      refine ⟨smp, s', hsample, ?_, hout, hraw, hpres, hloc, hro⟩
      unfold pdrCtDispatch
      refine ExS.ite hcond0 (truthy_boolVal false) ?_
      refine ExS.ite hcond2 (truthy_boolVal false) ?_
      exact ExS.ite hcond3 (truthy_boolVal true) hstmt
    · rcases hst3 with ⟨hsampleNone, s', hstmt⟩
      right
      refine ⟨hsampleNone, s', ?_⟩
      unfold pdrCtDispatch
      refine ExS.ite hcond0 (truthy_boolVal false) ?_
      refine ExS.ite hcond2 (truthy_boolVal false) ?_
      exact ExS.ite hcond3 (truthy_boolVal true) hstmt
  · -- ct = 4
    have hcond0 := eqFalse 0 (by omega)
    have hcond2 := eqFalse 2 (by omega)
    have hcond3 := eqFalse 3 (by omega)
    have hcond4 := eqTrue 4 hct
    obtain ⟨smp, s', hsample, hstmt, hout, hraw, hpres, hloc, hro⟩ :=
      pdr_ct4_branch_exs s h d curRow rawBlk outBlk rawBd outBd curOff x o rowbytes
        h.bitDepth hp.h4 hp.h1 hp.h41 hp.h39 hp.h34 hp.h9 hct rfl hp.hmemRaw hp.hmemOut
        hp.hneOR hp.hro hp.hout64 hp.hraw64 hp.hrowEq hp.hcurBound (hp.hbd4 hct) hp.hx32
        (hp.hraw8_4 hct) (hp.hraw16_4 hct) (hp.hout2_4 hct) (hp.hout4_4 hct)
    left
    refine ⟨smp, s', hsample, ?_, hout, hraw, hpres, fun k hk => hloc k (by omega), hro⟩
    unfold pdrCtDispatch
    refine ExS.ite hcond0 (truthy_boolVal false) ?_
    refine ExS.ite hcond2 (truthy_boolVal false) ?_
    refine ExS.ite hcond3 (truthy_boolVal false) ?_
    exact ExS.ite hcond4 (truthy_boolVal true) hstmt
  · -- ct = 6 (else arm)
    have hcond0 := eqFalse 0 (by omega)
    have hcond2 := eqFalse 2 (by omega)
    have hcond3 := eqFalse 3 (by omega)
    have hcond4 := eqFalse 4 (by omega)
    obtain ⟨smp, s', hsample, hstmt, hout, hraw, hpres, hloc, hro⟩ :=
      pdr_ct6_branch_exs s h d curRow rawBlk outBlk rawBd outBd curOff x o rowbytes
        h.bitDepth h.cgbi hp.h4 hp.h1 hp.h41 hp.h39 hp.h34 hp.h9 hp.h11 hct rfl rfl
        hp.hcgbi01 hp.hmemRaw hp.hmemOut hp.hneOR hp.hro hp.hout64 hp.hraw64 hp.hrowEq
        hp.hcurBound (hp.hbd6 hct) hp.hx32 (hp.hraw8_6 hct) (hp.hraw16_6 hct)
        (hp.hout4_6 hct) (hp.hout8_6 hct)
    left
    refine ⟨smp, s', hsample, ?_, hout, hraw, hpres, fun k hk => hloc k (by omega), hro⟩
    unfold pdrCtDispatch
    refine ExS.ite hcond0 (truthy_boolVal false) ?_
    refine ExS.ite hcond2 (truthy_boolVal false) ?_
    refine ExS.ite hcond3 (truthy_boolVal false) ?_
    exact ExS.ite hcond4 (truthy_boolVal false) hstmt

end NANO.C.Proofs
