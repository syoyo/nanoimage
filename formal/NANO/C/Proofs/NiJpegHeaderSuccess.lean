import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderDqt
import NANO.C.Proofs.NiJpegHeaderSofFull
import NANO.C.Proofs.NiJpegHeaderSofTop3
import NANO.C.Proofs.NiJpegHeaderDhtSegment
import NANO.C.Proofs.NiJpegHeaderDhtTop3
import NANO.C.Proofs.NiJpegHeaderSosFull
import NANO.C.Proofs.NiJpegHeaderSosTop2
import NANO.C.Proofs.NiJpegHeaderSosTop3
import NANO.C.Proofs.NiJpegHeaderWalk3
import NANO.C.Proofs.NiJpegHeaderWalkFull
import NANO.C.Proofs.NiJpegHeaderWalkSegments
import NANO.C.Proofs.NiJpegHeaderWalkRelaxed
import NANO.C.Proofs.NiJpegHeaderFinal
import NANO.C.Mono

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 10000000

namespace NANO.C.Proofs.Success
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.Full

abbrev dqU8 : IntTy := ⟨8, false⟩
abbrev dqU32 : IntTy := ⟨32, false⟩
abbrev dqU64 : IntTy := ⟨64, false⟩
abbrev dqI32 : IntTy := ⟨32, true⟩

theorem succDq_ptrAddN_ok {m : Mem} {b o k : Nat} {blk : List UInt8}
    (hm : m b = some blk) (hk : o + k ≤ blk.length) :
    ptrAddN m (.ptr b o) k = .ok (.ptr b (o + k)) := by
  simp [ptrAddN, hm, ite_eq_left_iff]
  omega

theorem succDq_evalCast_u8_i32 {n : Nat} (hn : n < 256) :
    evalCast dqI32 (.int dqU8 n) = .ok (.int dqI32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

theorem succDq_evalCast_u8_u32 {n : Nat} (hn : n < 256) :
    evalCast dqU32 (.int dqU8 n) = .ok (.int dqU32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

theorem succDq_evalCast_i32_u8 {n : Nat} (hn : n < 256) :
    evalCast dqU8 (.int dqI32 n) = .ok (.int dqU8 n) := by
  have ht : IntTy.toInt dqI32 n = (n : Int) := toInt_i32_small (by omega)
  simp [evalCast, IntTy.modulus, ht, Nat.mod_eq_of_lt hn]

theorem succDq_evalCast_u32_u8 {n : Nat} (hn : n < 256) :
    evalCast dqU8 (.int dqU32 n) = .ok (.int dqU8 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hn]

theorem succDq_and15 (x : Nat) : x &&& 15 = x % 16 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 4
  simpa using this

theorem succDq_bin_u32_gt (n k : Nat) :
    evalBin .gt (some dqU32) (.int dqU32 n) (.int dqU32 k)
      = .ok (boolVal (decide (n > k))) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, boolVal]

theorem succDq_store_u8 (m : Mem) (b off n : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 1 ≤ blk.length) :
    store m (.int dqU8) (.ptr b off) (.int dqU8 n) =
      .ok (m.upd b (jbrPatch blk off (encodeLE 1 n))) := by
  have hb : (IntTy.bytes dqU8) = 1 := rfl
  simp [store, writeBytes, hm, jbrPatch, hb, ho]

theorem dqt_bytes_eq_jbrPatch_long (L : Nat) (blkF blk' : List UInt8) (base : Nat) (bs : List UInt8)
    (hlenF : blkF.length = L) (hlen' : blk'.length = L)
    (hbaseLen : base + bs.length ≤ L)
    (hbytes : ∀ j, j < bs.length → byteAt blkF (base + j) = (bs.getD j 0).toNat)
    (hout : ∀ j, j < L → (j < base ∨ base + bs.length ≤ j) →
      byteAt blkF j = byteAt blk' j) :
    blkF = jbrPatch blk' base bs := by
  have hbase_le : base ≤ blk'.length := by omega
  have hbase_end : base + bs.length ≤ blk'.length := by omega
  have hlenJ : (jbrPatch blk' base bs).length = L := by
    unfold jbrPatch
    rw [List.length_append, List.length_append]
    simp [Nat.min_eq_left hbase_le, Nat.min_eq_left hbase_end, hlen']
    omega
  apply List.ext_getElem (hl := by omega)
  intro j hjF hjJ
  apply UInt8.ext
  have hgetF : (blkF[j]).toNat = byteAt blkF j := by
    unfold NANO.byteAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjF]
    simp
  have hgetJ : ((jbrPatch blk' base bs)[j]).toNat = byteAt (jbrPatch blk' base bs) j := by
    unfold NANO.byteAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjJ]
    simp
  rw [hgetF, hgetJ]
  by_cases hjBase : j < base
  · rw [hout j (by omega) (Or.inl hjBase)]
    unfold NANO.byteAt
    rw [jbrPatch_getD _ _ _ _ hbase_le]
    simp [hjBase]
  · by_cases hjEnd : j < base + bs.length
    · have hr : j - base < bs.length := by omega
      have hjEq : base + (j - base) = j := by omega
      rw [← hjEq]
      rw [hbytes (j - base) hr]
      unfold NANO.byteAt
      rw [jbrPatch_getD _ _ _ _ hbase_le]
      simp [hjBase, hjEnd, hjEq]
    · rw [hout j (by omega) (Or.inr (by omega))]
      unfold NANO.byteAt
      rw [jbrPatch_getD _ _ _ _ hbase_le]
      simp [hjBase, hjEnd]

theorem dq_copy_loop_from_long (m : Mem) (bd infoPtr off p tid base k : Nat) (L : Nat) (d blk blk' : List UInt8)
    (hL295 : 295 ≤ L)
    (hm : m bd = some d) (hlen : L ≤ blk.length)
    (hiInst : off + p + 64 ≤ d.length) (htid : tid ≤ 3)
    (s : State) (hro : s.ro = false) (hbdne : bd ≠ infoPtr)
    (hdl : d.length < 18446744073709551616)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.ptr infoPtr 0))
    (hl2 : s.locals 2 = some (.int dqU64 off))
    (hl4 : s.locals 4 = some (.int dqU64 p))
    (hl7 : s.locals 7 = some (.int dqU8 tid))
    (hl8 : s.locals 8 = some (.int dqU64 k))
    (hinfo' : s.mem infoPtr = some blk')
    (hlen' : blk'.length = L)
    (hwritten : ∀ j, j < k → byteAt blk' (base + j) = byteAt d (off + p + j))
    (hout : ∀ j, j < L → (j < base ∨ base + 64 ≤ j) → byteAt blk' j = byteAt blk j)
    (hmem : ∀ j, j ≠ infoPtr → s.mem j = m j)
    (hbase : base = 39 + tid * 64)
    (n : Nat) (hkn : k + n = 64) :
    ∃ s' blkF, ExS Gen.prog s Gen.ni_jpeg_header_dqt_loop0 .normal s' ∧
      s'.locals 8 = some (.int dqU64 64) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 3 = s.locals 3 ∧ s'.locals 4 = s.locals 4 ∧ s'.locals 7 = s.locals 7 ∧
      s'.mem infoPtr = some blkF ∧
      blkF.length = L ∧
      s'.ro = false ∧
      (∀ j, j < 64 → byteAt blkF (base + j) = byteAt d (off + p + j)) ∧
      (∀ j, j < L → (j < base ∨ base + 64 ≤ j) → byteAt blkF j = byteAt blk j) ∧
      (∀ j, j ≠ infoPtr → s'.mem j = m j) := by
  induction n generalizing s blk' k with
  | zero =>
      have hk64 : k = 64 := by omega
      subst k
      refine ⟨s, blk', ExS.loop_brk ?_, hl8, rfl, rfl, rfl, rfl, rfl, rfl, hinfo', hlen', hro, ?_, hout, hmem⟩
      · have hg := dq_guard_lt64 s 64 hl8
        rw [show decide (64 < 64) = false from decide_eq_false (by omega)] at hg
        exact ExS.ite hg (truthy_boolVal false) ExS.brk
      · intro j hj
        exact hwritten j hj
  | succ n ih =>
      have hklt : k < 64 := by omega
      have hgT := dq_guard_lt64 s k hl8
      rw [show decide (k < 64) = true from decide_eq_true hklt] at hgT
      have haddr := dq_info_quant_addr s infoPtr tid k blk' hl1 hl7 hl8 hinfo' htid hklt (by omega)
      have hsbd : s.mem bd = some d := by rw [hmem bd hbdne]; exact hm
      have hsrcaddr := dq_data_addr s bd off p k d hl0 hl2 hl4 hl8 hsbd (by omega) hdl
      have hload : EvE Gen.prog s
          (.load (.int dqU8) (.index (.var 0)
            (.bin .add (some dqU64) (.bin .add (some dqU64) (.var 2) (.var 4)) (.var 8)) 1))
          (.int dqU8 (byteAt d (off + p + k))) :=
        EvE.load hsrcaddr (load_u8_at s.mem bd (off + p + k) d hsbd (by omega))
      have hStore : ExS Gen.prog s
          (.store (.int dqU8) (.index (.index (.field (.var 1) 39) (.var 7) 64) (.var 8) 1)
            (.load (.int dqU8) (.index (.var 0)
              (.bin .add (some dqU64) (.bin .add (some dqU64) (.var 2) (.var 4)) (.var 8)) 1)))
          .normal { s with mem := (Mem.upd s.mem infoPtr
            (blk'.set (base + k) ((byteAt d (off + p + k)).toUInt8))) } := by
        apply ExS.store haddr hload hro
        rw [← hbase]
        rw [store_u8_set s.mem infoPtr (base + k) blk'
          hinfo' (by omega) (byteAt d (off + p + k)) (byteAt_lt d (off + p + k))]
      let s1 : State := { s with mem := (Mem.upd s.mem infoPtr
        (blk'.set (base + k) ((byteAt d (off + p + k)).toUInt8))) }
      have hl01 : s1.locals 0 = some (.ptr bd 0) := hl0
      have hl11 : s1.locals 1 = some (.ptr infoPtr 0) := hl1
      have hl21 : s1.locals 2 = some (.int dqU64 off) := hl2
      have hl41 : s1.locals 4 = some (.int dqU64 p) := hl4
      have hl71 : s1.locals 7 = some (.int dqU8 tid) := hl7
      have hro1 : s1.ro = false := hro
      have hinfo1 : s1.mem infoPtr = some (blk'.set (base + k) ((byteAt d (off + p + k)).toUInt8)) := by
        simp [s1, Mem.upd]
      have hmem1 : ∀ j, j ≠ infoPtr → s1.mem j = m j := by
        intro j hj
        simp [s1, Mem.upd, hj, hmem j hj]
      have hstep : ExS Gen.prog s1
          (.set 8 (.cast dqU64 (.bin .add (some dqU64) (.cast dqU64 (.var 8))
            (.const (.int dqU64 1))))) .normal
          { s1 with locals := s1.locals.upd 8 (.int dqU64 (k + 1)) } := by
        exact ExS.set (dq_step_i s1 k (by simpa using hl8) (by omega))
      let s2 : State := { s1 with locals := s1.locals.upd 8 (.int dqU64 (k + 1)) }
      have hl82 : s2.locals 8 = some (.int dqU64 (k + 1)) := by simp [s2]
      have hl02 : s2.locals 0 = some (.ptr bd 0) := hl01
      have hl12 : s2.locals 1 = some (.ptr infoPtr 0) := hl11
      have hl22 : s2.locals 2 = some (.int dqU64 off) := hl21
      have hl42 : s2.locals 4 = some (.int dqU64 p) := hl41
      have hl72 : s2.locals 7 = some (.int dqU8 tid) := hl71
      have hro2 : s2.ro = false := hro1
      have hinfo2 : s2.mem infoPtr = some (blk'.set (base + k) ((byteAt d (off + p + k)).toUInt8)) := by
        simpa [s2] using hinfo1
      have hmem2 : ∀ j, j ≠ infoPtr → s2.mem j = m j := by
        intro j hj; simpa [s2] using hmem1 j hj
      have hout2 : ∀ j, j < L →
          (j < base ∨ base + 64 ≤ j) →
          byteAt (blk'.set (base + k) ((byteAt d (off + p + k)).toUInt8)) j = byteAt blk j := by
        intro j hj hjout
        by_cases hEq : j = base + k
        · omega
        · rw [dq_set_byteAt_ne (blk := blk') (base := base + k) (j := j)
            (v := (byteAt d (off + p + k)).toUInt8) (by omega) (by omega)]
          exact hout j hj hjout
      have hwritten2 : ∀ j, j < k + 1 →
          byteAt (blk'.set (base + k) ((byteAt d (off + p + k)).toUInt8)) (base + j) =
            byteAt d (off + p + j) := by
        intro j hj
        by_cases hjEq : j = k
        · subst j
          rw [dq_set_byteAt_eq (blk := blk') (base := base + k) (j := base + k)
            (v := (byteAt d (off + p + k)).toUInt8) (by omega) rfl]
          simp [UInt8.toNat_ofNat, byteAt_lt d (off + p + k)]
        · have hj' : j < k := by omega
          rw [dq_set_byteAt_ne (blk := blk') (base := base + k) (j := base + j)
            (v := (byteAt d (off + p + k)).toUInt8) (by omega) (by omega)]
          exact hwritten j hj'
      obtain ⟨sf, blkF, hsf, hlf, hL0F, hL1F, hL2F, hL3F, hL4F, hL7F, hif, hlenF, hrof, hbytesf, houtF, hmemf⟩ := ih (s := s2)
        (blk' := blk'.set (base + k) ((byteAt d (off + p + k)).toUInt8)) (k := k + 1)
        hro2 hl02 hl12 hl22 hl42 hl72 hl82 hinfo2 (by simp [hlen']) hwritten2 hout2 hmem2 (by omega)
      refine ⟨sf, blkF, ?_, hlf,
        by rw [hL0F]; rfl, by rw [hL1F]; rfl, by rw [hL2F]; rfl,
        by rw [hL3F]; rfl, by rw [hL4F]; rfl, by rw [hL7F]; rfl,
        hif, hlenF, hrof, ?_, ?_, hmemf⟩
      · exact ExS.loop_next (body := (.ite (.bin .lt (some dqU64) (.var 8)
            (.cast dqU64 (.const (.int dqU32 64))))
          (.store (.int dqU8) (.index (.index (.field (.var 1) 39) (.var 7) 64) (.var 8) 1)
            (.load (.int dqU8) (.index (.var 0)
              (.bin .add (some dqU64) (.bin .add (some dqU64) (.var 2) (.var 4)) (.var 8)) 1))) .brk))
          (step := .set 8 (.cast dqU64 (.bin .add (some dqU64) (.cast dqU64 (.var 8))
            (.const (.int dqU64 1))))) (o := .normal)
          (ExS.ite hgT (truthy_boolVal true) hStore) (Or.inl rfl) hstep hsf
      · intro j hj
        exact hbytesf j hj
      · intro j hj hjout
        exact houtF j hj hjout

theorem dqt_segment_loop_exs_long (m : Mem) (bd infoPtr off sdl p : Nat) (L : Nat) (d blk blk' : List UInt8)
    (hL295 : 295 ≤ L)
    (st : JpegSt) (s : State)
    (hm : m bd = some d) (hdl : d.length < 18446744073709551616)
    (hsdl64 : sdl + 65 < 18446744073709551616)
    (hinst : off + sdl ≤ d.length) (hlenBlk : L ≤ blk.length)
    (hro : s.ro = false) (hbdne : bd ≠ infoPtr)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.ptr infoPtr 0))
    (hl2 : s.locals 2 = some (.int dqU64 off))
    (hl3 : s.locals 3 = some (.int dqU64 sdl))
    (hl4 : s.locals 4 = some (.int dqU64 p))
    (hinfo : s.mem infoPtr = some blk')
    (hlen' : blk'.length = L)
    (hout : ∀ j, j < L → (j < 35 ∨ L ≤ j) → byteAt blk' j = byteAt blk j)
    (hmem : ∀ j, j ≠ infoPtr → s.mem j = m j)
    (hp : p ≤ sdl) :
    ∃ s' o blkF, ExS Gen.prog s Gen.ni_jpeg_header_dqt_loop1 o s' ∧
      s'.mem infoPtr = some blkF ∧ s'.ro = false ∧
      (∀ j, j ≠ infoPtr → s'.mem j = m j) ∧
      (let r := dqtRunFrom d sdl off st blk' p;
        ((∃ stF, r.1 = .ok stF ∧ o = .normal) ∨
        ∃ e, r.1 = .error e ∧ o = .ret (some (.int dqI32 e)))) := by
  induction h : sdl - p using Nat.strong_induction_on generalizing p s blk' st with
  | h k ih =>
    by_cases hplt : p < sdl
    · have hguardT : EvE Gen.prog s dqtCond (boolVal true) :=
        EvE.bin (EvE.var hl4) (EvE.var hl3) (by rw [bin_u64_lt]; simp [hplt])
      by_cases htr1 : p + 1 > sdl
      · have hc1 : EvE Gen.prog s (.cast dqU64 (.const (.int dqU32 1))) (.int dqU64 1) :=
          EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
        have hgt : EvE Gen.prog s (.bin .gt (some dqU64)
            (.bin .add (some dqU64) (.var 4) (.cast dqU64 (.const (.int dqU32 1)))) (.var 3))
            (boolVal true) := by
          exact EvE.bin (EvE.bin (EvE.var hl4) hc1 (by rw [bin_u64_add p 1 (by omega)]))
            (EvE.var hl3) (by rw [bin_u64_gt]; simp [htr1])
        have hg18 : ExS Gen.prog s dqtGate18 (.ret (some (.int dqI32 18))) s :=
          ExS.ite hgt (truthy_boolVal true) (ExS.ret (EvE.const _))
        refine ⟨s, .ret (some (.int dqI32 18)), blk', ?_, hinfo, hro, hmem, ?_⟩
        · rw [← dqtLoop1_eq]
          exact ExS.loop_ret (ExS.ite hguardT (truthy_boolVal true) (ExS.seq_ret hg18))
        · rw [dqtRunFrom_step]
          simp only [hplt, htr1, ↓reduceDIte]
          exact Or.inr ⟨18, rfl, rfl⟩
      · have hc1F : EvE Gen.prog s (.cast dqU64 (.const (.int dqU32 1))) (.int dqU64 1) :=
          EvE.cast (EvE.const _) (u32_u64_cast 1 (by omega))
        have hgtF : EvE Gen.prog s (.bin .gt (some dqU64)
            (.bin .add (some dqU64) (.var 4) (.cast dqU64 (.const (.int dqU32 1)))) (.var 3))
            (boolVal false) := by
          exact EvE.bin (EvE.bin (EvE.var hl4) hc1F (by rw [bin_u64_add p 1 (by omega)]))
            (EvE.var hl3) (by rw [bin_u64_gt]; simp [htr1])
        have hg18F : ExS Gen.prog s dqtGate18 .normal s :=
          ExS.ite hgtF (truthy_boolVal false) ExS.skip
        have hsbd : s.mem bd = some d := by rw [hmem bd hbdne]; exact hm
        have hSrcAddr : EvE Gen.prog s (.index (.var 0)
            (.bin .add (some dqU64) (.var 2) (.var 4)) 1) (.ptr bd (off + p)) := by
          refine EvE.index (i := off + p) (t := dqU64) (EvE.var hl0) ?_ ?_
          · exact EvE.bin (EvE.var hl2) (EvE.var hl4) (by rw [bin_u64_add off p (by omega)])
          · simpa using (succDq_ptrAddN_ok (m := s.mem) (b := bd) (o := 0) (k := off + p) hsbd (by omega))
        have hLoad : EvE Gen.prog s (.load (.int dqU8) (.index (.var 0)
            (.bin .add (some dqU64) (.var 2) (.var 4)) 1)) (.int dqU8 (byteAt d (off + p))) :=
          EvE.load hSrcAddr (load_u8_at s.mem bd (off + p) d hsbd (by omega))
        let sA : State := { s with locals := s.locals.upd 5 (.int dqU8 (byteAt d (off + p))) }
        have hs5 : ExS Gen.prog s dqtSet5 .normal sA := ExS.set hLoad
        have hl5A : sA.locals 5 = some (.int dqU8 (byteAt d (off + p))) := by simp [sA]
        have hl4A : sA.locals 4 = some (.int dqU64 p) := hl4
        have hcA : EvE Gen.prog sA (.cast dqU64 (.var 4)) (.int dqU64 p) :=
          EvE.cast (EvE.var hl4A) (by simp [evalCast, IntTy.modulus,
            Nat.mod_eq_of_lt (by omega : p < 18446744073709551616)])
        have hSet4E : EvE Gen.prog sA (.cast dqU64 (.bin .add (some dqU64)
            (.cast dqU64 (.var 4)) (.const (.int dqU64 1)))) (.int dqU64 (p + 1)) :=
          EvE.cast (EvE.bin hcA (EvE.const _) (bin_u64_add p 1 (by omega)))
            (by simp [evalCast, IntTy.modulus,
              Nat.mod_eq_of_lt (by omega : p + 1 < 18446744073709551616)])
        let sB : State := { sA with locals := sA.locals.upd 4 (.int dqU64 (p + 1)) }
        have hs4 : ExS Gen.prog sA dqtSet4 .normal sB := ExS.set hSet4E
        have hl4B : sB.locals 4 = some (.int dqU64 (p + 1)) := by simp [sB]
        have hl5B : sB.locals 5 = some (.int dqU8 (byteAt d (off + p))) := hl5A
        have hc5 : EvE Gen.prog sB (.cast dqI32 (.var 5)) (.int dqI32 (byteAt d (off + p))) :=
          EvE.cast (EvE.var hl5B) (succDq_evalCast_u8_i32 (byteAt_lt d (off + p)))
        have hshr : EvE Gen.prog sB (.bin .shr (some dqI32) (.cast dqI32 (.var 5))
            (.const (.int dqU32 4))) (.int dqI32 (byteAt d (off + p) / 16)) :=
          EvE.bin hc5 (EvE.const _) (bin_shr_i32 (x := byteAt d (off + p)) (k := 4)
            (by have := byteAt_lt d (off + p); omega) (by omega))
        have hprecE : EvE Gen.prog sB (.cast dqU8 (.bin .shr (some dqI32)
            (.cast dqI32 (.var 5)) (.const (.int dqU32 4))))
            (.int dqU8 (byteAt d (off + p) / 16)) :=
          EvE.cast hshr (succDq_evalCast_i32_u8 (by have := byteAt_lt d (off + p); omega))
        let sC : State := { sB with locals := sB.locals.upd 6 (.int dqU8 (byteAt d (off + p) / 16)) }
        have hs6 : ExS Gen.prog sB dqtSet6 .normal sC := ExS.set hprecE
        have hl6C : sC.locals 6 = some (.int dqU8 (byteAt d (off + p) / 16)) := by simp [sC]
        have hl4C : sC.locals 4 = some (.int dqU64 (p + 1)) := by simpa [sC] using hl4B
        have hl5C : sC.locals 5 = some (.int dqU8 (byteAt d (off + p))) := by simpa [sC] using hl5B
        have hc5C : EvE Gen.prog sC (.cast dqU32 (.var 5)) (.int dqU32 (byteAt d (off + p))) :=
          EvE.cast (EvE.var hl5C) (succDq_evalCast_u8_u32 (byteAt_lt d (off + p)))
        have hband : EvE Gen.prog sC (.bin .band (some dqU32) (.cast dqU32 (.var 5))
            (.const (.int dqU32 15))) (.int dqU32 (byteAt d (off + p) % 16)) :=
          EvE.bin hc5C (EvE.const _) (by simp [evalBin, evalBinInt, binInt, intOf, isPtr, succDq_and15, boolVal])
        have htidE : EvE Gen.prog sC (.cast dqU8 (.bin .band (some dqU32)
            (.cast dqU32 (.var 5)) (.const (.int dqU32 15))))
            (.int dqU8 (byteAt d (off + p) % 16)) :=
          EvE.cast hband (succDq_evalCast_u32_u8 (by have := byteAt_lt d (off + p); omega))
        let sD : State := { sC with locals := sC.locals.upd 7 (.int dqU8 (byteAt d (off + p) % 16)) }
        have hs7 : ExS Gen.prog sC dqtSet7 .normal sD := ExS.set htidE
        have hl7D : sD.locals 7 = some (.int dqU8 (byteAt d (off + p) % 16)) := by simp [sD]
        have hl4D : sD.locals 4 = some (.int dqU64 (p + 1)) := by simpa [sD] using hl4C
        have hl6D : sD.locals 6 = some (.int dqU8 (byteAt d (off + p) / 16)) := by simpa [sD] using hl6C
        have hl3D : sD.locals 3 = some (.int dqU64 sdl) := hl3
        have hl2D : sD.locals 2 = some (.int dqU64 off) := hl2
        let tid := byteAt d (off + p) % 16
        have hc7 : EvE Gen.prog sD (.cast dqU32 (.var 7)) (.int dqU32 tid) :=
          EvE.cast (EvE.var hl7D) (succDq_evalCast_u8_u32 (by have := byteAt_lt d (off + p); omega))
        have hc6 : EvE Gen.prog sD (.cast dqU32 (.var 6)) (.int dqU32 (byteAt d (off + p) / 16)) :=
          EvE.cast (EvE.var hl6D) (succDq_evalCast_u8_u32 (by have := byteAt_lt d (off + p); omega))
        have hgt7 (ht : tid > 3) : EvE Gen.prog sD
            (.bin .gt (some dqU32) (.cast dqU32 (.var 7)) (.const (.int dqU32 3))) (boolVal true) :=
          EvE.bin hc7 (EvE.const _) (by rw [succDq_bin_u32_gt]; simp [ht])
        have hgt7F (ht : ¬ tid > 3) : EvE Gen.prog sD
            (.bin .gt (some dqU32) (.cast dqU32 (.var 7)) (.const (.int dqU32 3))) (boolVal false) :=
          EvE.bin hc7 (EvE.const _) (by rw [succDq_bin_u32_gt]; simp [ht])
        have hne6 (ht : byteAt d (off + p) / 16 ≠ 0) : EvE Gen.prog sD
            (.bin .ne (some dqU32) (.cast dqU32 (.var 6)) (.const (.int dqU32 0))) (boolVal true) :=
          EvE.bin hc6 (EvE.const _) (by rw [bin_u32_ne]; simp [ht])
        have hne6F (ht : ¬ byteAt d (off + p) / 16 ≠ 0) : EvE Gen.prog sD
            (.bin .ne (some dqU32) (.cast dqU32 (.var 6)) (.const (.int dqU32 0))) (boolVal false) :=
          EvE.bin hc6 (EvE.const _) (by rw [bin_u32_ne]; simp [ht])
        by_cases hbad : tid > 3 ∨ byteAt d (off + p) / 16 ≠ 0
        · have hbadE : EvE Gen.prog sD (.lor
              (.bin .gt (some dqU32) (.cast dqU32 (.var 7)) (.const (.int dqU32 3)))
              (.bin .ne (some dqU32) (.cast dqU32 (.var 6)) (.const (.int dqU32 0)))) (boolVal true) := by
            rcases hbad with hb | hb
            · exact EvE.lor_true (hgt7 hb) (truthy_boolVal true)
            · by_cases ht : tid > 3
              · exact EvE.lor_true (hgt7 ht) (truthy_boolVal true)
              · exact EvE.lor_false (hgt7F ht) (truthy_boolVal false)
                  (hne6 hb) (truthy_boolVal true)
          have hgBad : ExS Gen.prog sD dqtGateBad (.ret (some (.int dqI32 19))) sD :=
            ExS.ite hbadE (truthy_boolVal true) (ExS.ret (EvE.const _))
          refine ⟨sD, .ret (some (.int dqI32 19)), blk', ?_, hinfo, hro, hmem, ?_⟩
          · rw [← dqtLoop1_eq]
            exact ExS.loop_ret (ExS.ite hguardT (truthy_boolVal true)
              (ExS.seq hg18F (ExS.seq hs5 (ExS.seq hs4 (ExS.seq hs6 (ExS.seq hs7 (ExS.seq_ret hgBad)))))))
          · rw [dqtRunFrom_step]
            simp only [hplt, htr1, ↓reduceDIte]
            have hbad' : byteAt d (off+p) % 16 > 3 ∨ byteAt d (off+p) / 16 ≠ 0 := by simpa [tid] using hbad
            rw [dif_pos hbad']
            exact Or.inr ⟨19, rfl, rfl⟩
        · have htid_le : tid ≤ 3 := by omega
          have hbadE : EvE Gen.prog sD (.lor
              (.bin .gt (some dqU32) (.cast dqU32 (.var 7)) (.const (.int dqU32 3)))
              (.bin .ne (some dqU32) (.cast dqU32 (.var 6)) (.const (.int dqU32 0)))) (boolVal false) :=
            EvE.lor_false (hgt7F (by omega)) (truthy_boolVal false)
              (hne6F (by omega)) (truthy_boolVal false)
          by_cases htr2 : p + 1 + 64 > sdl
          · have haddB : p + 1 + 64 < 18446744073709551616 := by omega
            have hc64 : EvE Gen.prog sD (.cast dqU64 (.const (.int dqU32 64))) (.int dqU64 64) :=
              EvE.cast (EvE.const _) (u32_u64_cast 64 (by omega))
            have hgt2 : EvE Gen.prog sD (.bin .gt (some dqU64)
                (.bin .add (some dqU64) (.var 4) (.cast dqU64 (.const (.int dqU32 64)))) (.var 3))
                (boolVal true) := by
              exact EvE.bin (EvE.bin (EvE.var hl4D) hc64
                (by rw [bin_u64_add (p+1) 64 haddB])) (EvE.var hl3D) (by rw [bin_u64_gt]; simp [htr2])
            have hgTr : ExS Gen.prog sD dqtGateTr (.ret (some (.int dqI32 20))) sD :=
              ExS.ite hgt2 (truthy_boolVal true) (ExS.ret (EvE.const _))
            refine ⟨sD, .ret (some (.int dqI32 20)), blk', ?_, hinfo, hro, hmem, ?_⟩
            · rw [← dqtLoop1_eq]
              exact ExS.loop_ret (ExS.ite hguardT (truthy_boolVal true)
                (ExS.seq hg18F (ExS.seq hs5 (ExS.seq hs4 (ExS.seq hs6
                  (ExS.seq hs7 (ExS.seq (ExS.ite hbadE (truthy_boolVal false) ExS.skip)
                    (ExS.seq_ret hgTr))))))))
            · rw [dqtRunFrom_step]
              simp only [hplt, htr1, ↓reduceDIte]
              have hbad' : ¬ (byteAt d (off+p) % 16 > 3 ∨ byteAt d (off+p) / 16 ≠ 0) := by simpa [tid] using hbad
              rw [dif_neg hbad']
              rw [dif_pos htr2]
              exact Or.inr ⟨20, rfl, rfl⟩
          · have haddB : p + 1 + 64 < 18446744073709551616 := by omega
            have hc64 : EvE Gen.prog sD (.cast dqU64 (.const (.int dqU32 64))) (.int dqU64 64) :=
              EvE.cast (EvE.const _) (u32_u64_cast 64 (by omega))
            have hgt2F : EvE Gen.prog sD (.bin .gt (some dqU64)
                (.bin .add (some dqU64) (.var 4) (.cast dqU64 (.const (.int dqU32 64)))) (.var 3))
                (boolVal false) := by
              exact EvE.bin (EvE.bin (EvE.var hl4D) hc64
                (by rw [bin_u64_add (p+1) 64 haddB])) (EvE.var hl3D) (by rw [bin_u64_gt]; simp [htr2])
            have hgTrF : ExS Gen.prog sD dqtGateTr .normal sD :=
              ExS.ite hgt2F (truthy_boolVal false) ExS.skip
            have hgBadF : ExS Gen.prog sD dqtGateBad .normal sD :=
              ExS.ite hbadE (truthy_boolVal false) ExS.skip
            have hSet8E : EvE Gen.prog sD (.cast dqU64 (.const (.int dqU32 0))) (.int dqU64 0) :=
              EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega))
            let sE : State := { sD with locals := sD.locals.upd 8 (.int dqU64 0) }
            have hs8 : ExS Gen.prog sD (.set 8 (.cast dqU64 (.const (.int dqU32 0)))) .normal sE := ExS.set hSet8E
            have hl1E : sE.locals 1 = some (.ptr infoPtr 0) := by simpa [sE, sD, sC, sB, sA] using hl1
            have hl7E : sE.locals 7 = some (.int dqU8 tid) := by simpa [sE] using hl7D
            obtain ⟨sF, blkF, hcopy, hl8F, hL0F, hL1F, hL2F, hL3F, hL4F, hL7F,
              hinfoF, hlenF, hroF, hbytesF, houtF, hmemF⟩ :=
              dq_copy_loop_from_long m bd infoPtr off (p+1) tid (39+tid*64) 0 L d blk' blk' hL295 hm (by omega) (by omega) htid_le sE hro hbdne hdl
                (by simpa [sE, sD, sC, sB, sA] using hl0) hl1E (by simpa [sE] using hl2D)
                (by simpa [sE] using hl4D) hl7E (by simp [sE]) hinfo hlen' (by omega)
                (by intros; rfl) hmem rfl 64 (by omega)
            have hcopySeq : ExS Gen.prog sD dqtCopy .normal sF := ExS.seq hs8 hcopy
            have hblkF : blkF = jbrPatch blk' (39+tid*64) (dqtBytes d (off+p+1)) :=
              dqt_bytes_eq_jbrPatch_long L blkF blk' (39+tid*64) (dqtBytes d (off+p+1))
                hlenF hlen' (by
                  rw [dqtBytes_length]
                  exact le_trans (dqt_base_len tid htid_le) hL295) (by
                  intro j hj
                  have hj64 : j < 64 := by
                    rw [← dqtBytes_length d (off + p + 1)]
                    exact hj
                  rw [dqtBytes_getD d (off + p + 1) j hj64]
                  rw [show off + p + 1 + j = off + (p + 1) + j by omega]
                  simpa [Nat.mod_eq_of_lt (byteAt_lt d (off + (p + 1) + j))] using
                    hbytesF j hj64) (by
                  intro j hj hjout
                  apply houtF j hj
                  rcases hjout with hj35 | hjL
                  · left; omega
                  · right; exact hjL)
            have hHaveAddr : EvE Gen.prog sF (.index (.field (.var 1) 35) (.var 7) 1)
                (.ptr infoPtr (35 + tid)) :=
              dq_info_have_addr sF infoPtr tid blkF (by rw [hL1F]; exact hl1E)
                (by rw [hL7F]; exact hl7E) hinfoF htid_le (by omega)
            have hHaveStore : ExS Gen.prog sF
                (.store (.int dqU8) (.index (.field (.var 1) 35) (.var 7) 1)
                  (.cast dqU8 (.const (.int dqI32 1))))
                .normal { sF with mem := (Mem.upd sF.mem infoPtr (blkF.set (35+tid) (1 : UInt8))) } := by
              apply ExS.store hHaveAddr (EvE.cast (EvE.const _) dq_cast_one_u8) hroF
              rw [show store sF.mem (.int dqU8) (.ptr infoPtr (35+tid)) (.int dqU8 1) =
                .ok (Mem.upd sF.mem infoPtr (blkF.set (35+tid) (1 : UInt8))) from
                store_u8_set (m := sF.mem) (bd := infoPtr) (o := 35+tid) (blk := blkF)
                  hinfoF (by omega) 1 (by norm_num)]
            let sG : State := { sF with mem := (Mem.upd sF.mem infoPtr (blkF.set (35+tid) (1 : UInt8))) }
            have hl0F : sF.locals 0 = some (.ptr bd 0) := by rw [hL0F]; simpa [sE, sD, sC, sB, sA] using hl0
            have hl1F : sF.locals 1 = some (.ptr infoPtr 0) := by rw [hL1F]; exact hl1E
            have hl2F : sF.locals 2 = some (.int dqU64 off) := by rw [hL2F]; simpa [sE] using hl2D
            have hl4F : sF.locals 4 = some (.int dqU64 (p+1)) := by rw [hL4F]; simpa [sE] using hl4D
            have hl3F : sF.locals 3 = some (.int dqU64 sdl) := by rw [hL3F]; simpa [sE] using hl3D
            have hl4G : sG.locals 4 = some (.int dqU64 (p+1)) := by simpa [sG] using hl4F
            have hl0G : sG.locals 0 = some (.ptr bd 0) := by simpa [sG] using hl0F
            have hl1G : sG.locals 1 = some (.ptr infoPtr 0) := by simpa [sG] using hl1F
            have hl2G : sG.locals 2 = some (.int dqU64 off) := by simpa [sG] using hl2F
            have hl3G : sG.locals 3 = some (.int dqU64 sdl) := by simpa [sG] using hl3F
            have hroG : sG.ro = false := hroF
            have hinfoG : sG.mem infoPtr = some (blkF.set (35+tid) (1 : UInt8)) := by simp [sG, Mem.upd]
            have hmemG : ∀ j, j ≠ infoPtr → sG.mem j = m j := by
              intro j hj; simp [sG, Mem.upd, hj, hmemF j hj]
            have hc4G : EvE Gen.prog sG (.cast dqU64 (.var 4)) (.int dqU64 (p+1)) :=
              EvE.cast (EvE.var hl4G) (by simp [evalCast, IntTy.modulus,
                Nat.mod_eq_of_lt (by omega : p + 1 < 18446744073709551616)])
            have hc64G : EvE Gen.prog sG (.cast dqU64 (.cast dqU64 (.const (.int dqU32 64)))) (.int dqU64 64) := by
              have h64 : EvE Gen.prog sG (.cast dqU64 (.const (.int dqU32 64))) (.int dqU64 64) :=
                EvE.cast (EvE.const _) (u32_u64_cast 64 (by omega))
              exact EvE.cast h64 (by simp [evalCast, IntTy.modulus,
                Nat.mod_eq_of_lt (by omega : 64 < 18446744073709551616)])
            have hIncE : EvE Gen.prog sG (.cast dqU64 (.bin .add (some dqU64)
                (.cast dqU64 (.var 4)) (.cast dqU64 (.cast dqU64 (.const (.int dqU32 64))))))
                (.int dqU64 (p + 1 + 64)) := by
              exact EvE.cast (EvE.bin hc4G hc64G (by rw [bin_u64_add (p+1) 64 haddB]))
                (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt haddB])
            let sH : State := { sG with locals := sG.locals.upd 4 (.int dqU64 (p+1+64)) }
            have hsP : ExS Gen.prog sG (.set 4 (.cast dqU64 (.bin .add (some dqU64)
                (.cast dqU64 (.var 4)) (.cast dqU64 (.cast dqU64 (.const (.int dqU32 64))))))) .normal sH :=
              ExS.set hIncE
            have hHaveSeq : ExS Gen.prog sF dqtHaveSetP .normal sH := ExS.seq hHaveStore hsP
            have hl4H : sH.locals 4 = some (.int dqU64 (p+1+64)) := by simp [sH]
            have hl0H : sH.locals 0 = some (.ptr bd 0) := hl0G
            have hl1H : sH.locals 1 = some (.ptr infoPtr 0) := hl1G
            have hl2H : sH.locals 2 = some (.int dqU64 off) := hl2G
            have hl3H : sH.locals 3 = some (.int dqU64 sdl) := hl3G
            have hroH : sH.ro = false := hroG
            have hinfoH : sH.mem infoPtr = some (blkF.set (35+tid) (1 : UInt8)) := hinfoG
            have hmemH : ∀ j, j ≠ infoPtr → sH.mem j = m j := hmemG
            have hlenH : (blkF.set (35+tid) (1 : UInt8)).length = L := by simp [hlenF]
            have houtH : ∀ j, j < L → (j < 35 ∨ L ≤ j) →
                byteAt (blkF.set (35+tid) (1 : UInt8)) j = byteAt blk j := by
              intro j hj hjout
              rw [dq_set_byteAt_ne (blk := blkF) (base := 35+tid) (j := j)
                (v := (1 : UInt8)) (by rw [hlenF]; exact hj) (by omega)]
              exact Eq.trans (houtF j hj (by
                rcases hjout with hj35 | hjL
                · left; omega
                · right; omega)) (hout j hj hjout)
            have hp' : p + 1 + 64 ≤ sdl := by omega
            have hk' : sdl - (p+1+64) < k := by rw [← h]; omega
            let st' : JpegSt := { st with
              quant := st.quant.set tid (dqtVals d (off + p + 1)),
              haveQuant := st.haveQuant.set tid true }
            obtain ⟨sI, oI, blkI, hloopI, hinfoI, hroI, hmemI, hresI⟩ :=
              ih (m := sdl - (p+1+64)) hk' (p+1+64) (blkF.set (35+tid) (1 : UInt8)) st' sH
                hroH hl0H hl1H hl2H hl3H hl4H hinfoH hlenH houtH hmemH hp' rfl
            have hAfterGates : ExS Gen.prog sD
                (.seq dqtGateBad (.seq dqtGateTr (.seq dqtCopy dqtHaveSetP))) .normal sH :=
              ExS.seq hgBadF (ExS.seq hgTrF (ExS.seq hcopySeq hHaveSeq))
            have hThen : ExS Gen.prog s dqtThen .normal sH := by
              dsimp [dqtThen]
              exact ExS.seq hg18F (ExS.seq hs5 (ExS.seq hs4 (ExS.seq hs6 (ExS.seq hs7 hAfterGates))))
            have hBody : ExS Gen.prog s (.ite dqtCond dqtThen .brk) .normal sH :=
              ExS.ite hguardT (truthy_boolVal true) hThen
            have hLoop : ExS Gen.prog s Gen.ni_jpeg_header_dqt_loop1 oI sI := by
              rw [← dqtLoop1_eq]
              exact ExS.loop_next hBody (Or.inl rfl) ExS.skip hloopI
            refine ⟨sI, oI, blkI, hLoop, hinfoI, hroI, hmemI, ?_⟩
            rw [dqtRunFrom_step]
            simp only [hplt, htr1, ↓reduceDIte]
            have hbad' : ¬ (byteAt d (off+p) % 16 > 3 ∨ byteAt d (off+p) / 16 ≠ 0) := by simpa [tid] using hbad
            rw [dif_neg hbad']
            rw [dif_neg htr2]
            have hsetHave :
                (jbrPatch blk' (39 + tid * 64) (dqtBytes d (off + p + 1))).set
                    (35 + tid) (1 : UInt8) =
                  jbrPatch (jbrPatch blk' (39 + tid * 64) (dqtBytes d (off + p + 1)))
                    (35 + tid) (encodeLE 1 1) :=
              set_eq_jbrPatch_u8 _ (35 + tid) 1 (by
                unfold jbrPatch
                simp [Nat.min_eq_left (by omega : 39 + tid * 64 ≤ blk'.length),
                  Nat.min_eq_left (by omega : 39 + tid * 64 + 64 ≤ blk'.length), hlen']
                omega) (by norm_num)
            simpa [tid, st', hblkF, hsetHave] using hresI
    · have hguardF : EvE Gen.prog s dqtCond (boolVal false) :=
        EvE.bin (EvE.var hl4) (EvE.var hl3) (by rw [bin_u64_lt]; simp [hplt])
      refine ⟨s, .normal, blk', ExS.loop_brk (ExS.ite hguardF (truthy_boolVal false) ExS.brk),
        hinfo, hro, hmem, ?_⟩
      simp [dqtRunFrom_step, hplt]

theorem ni_jpeg_header_dqt_exs_long (m : Mem) (bd infoPtr off sdl : Nat) (L : Nat) (d blk : List UInt8)
    (hL295 : 295 ≤ L)
    (hm : m bd = some d) (hdl : d.length < 18446744073709551616)
    (hsdl64 : sdl + 65 < 18446744073709551616) (hinst : off + sdl ≤ d.length)
    (hinfo : m infoPtr = some blk) (hlenBlk : blk.length = L)
    (hbdne : bd ≠ infoPtr) (ro : Bool) (hro : ro = false) :
    ∃ s' o blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr infoPtr 0, .int dqU64 off, .int dqU64 sdl], m, ro⟩
      Gen.ni_jpeg_header_dqt.body o s' ∧
      s'.mem infoPtr = some blkF ∧ s'.ro = false ∧
      (∀ j, j ≠ infoPtr → s'.mem j = m j) ∧
      ((o = .ret (some (.int dqI32 0)) ∧
          ∃ stF, jpegDQT d sdl off {} = .ok stF) ∨
       ∃ e, o = .ret (some (.int dqI32 e)) ∧ jpegDQT d sdl off {} = .error e) := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .ptr infoPtr 0, .int dqU64 off, .int dqU64 sdl], m, ro⟩
  have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s0.locals 1 = some (.ptr infoPtr 0) := rfl
  have hl2 : s0.locals 2 = some (.int dqU64 off) := rfl
  have hl3 : s0.locals 3 = some (.int dqU64 sdl) := rfl
  have hsetE : EvE Gen.prog s0 (.cast dqU64 (.const (.int dqU32 0))) (.int dqU64 0) :=
    EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega))
  let s1 : State := { s0 with locals := s0.locals.upd 4 (.int dqU64 0) }
  have hset : ExS Gen.prog s0 (.set 4 (.cast dqU64 (.const (.int dqU32 0)))) .normal s1 :=
    ExS.set hsetE
  have hl41 : s1.locals 4 = some (.int dqU64 0) := by simp [s1]
  have hl01 : s1.locals 0 = some (.ptr bd 0) := hl0
  have hl11 : s1.locals 1 = some (.ptr infoPtr 0) := hl1
  have hl21 : s1.locals 2 = some (.int dqU64 off) := hl2
  have hl31 : s1.locals 3 = some (.int dqU64 sdl) := hl3
  have hro1 : s1.ro = false := hro
  have hinfo1 : s1.mem infoPtr = some blk := hinfo
  have hmem1 : ∀ j, j ≠ infoPtr → s1.mem j = m j := by
    intro j hj; rfl
  obtain ⟨sI, oI, blkI, hloop, hinfoI, hroI, hmemI, hresI⟩ :=
    dqt_segment_loop_exs_long m bd infoPtr off sdl 0 L d blk blk hL295 ({} : JpegSt)
      s1 hm hdl hsdl64 hinst (by omega) hro1 hbdne hl01 hl11 hl21 hl31 hl41
      hinfo1 hlenBlk (by intros; rfl) hmem1 (by omega)
  have hspec := dqtRun_spec d sdl off ({} : JpegSt) blk
  rcases hresI with hresOk | hresErr
  · rcases hresOk with ⟨stF, hOk, ho⟩
    subst oI
    refine ⟨sI, .ret (some (.int dqI32 0)), blkI, ?_, hinfoI, hroI, hmemI, ?_⟩
    · exact ExS.seq hset (ExS.seq hloop (ExS.ret (EvE.const _)))
    · exact Or.inl ⟨rfl, stF, by rw [← hspec]; exact hOk⟩
  · rcases hresErr with ⟨e, hErr, ho⟩
    subst oI
    refine ⟨sI, .ret (some (.int dqI32 e)), blkI, ?_, hinfoI, hroI, hmemI, ?_⟩
    · exact ExS.seq hset (ExS.seq_ret hloop)
    · exact Or.inr ⟨e, rfl, by rw [← hspec]; exact hErr⟩

/-! ### Success traces for the marker walk

A non-terminal segment step records the exact `ExS` of one `loop1` iteration
whose body ends normally, together with the next state and spec state.  The
terminal SOS step records the `ExS` returning 0.  No trace hypothesis is a
callee witness: those are built from the segment theorems below.
-/

@[simp] theorem frameLocals012_zero (a b c : Val) :
    frameLocals [0, 1, 2] [a, b, c] 0 = some a := by rfl

@[simp] theorem frameLocals012_one (a b c : Val) :
    frameLocals [0, 1, 2] [a, b, c] 1 = some b := by rfl

@[simp] theorem frameLocals012_two (a b c : Val) :
    frameLocals [0, 1, 2] [a, b, c] 2 = some c := by rfl

def targetLocals (bd ip size nextOff : Nat) : Locals :=
  (frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0]).upd 3 (.int u64 nextOff)

def nextOffOf (off segLen : Nat) : Nat := off + 3 + (segLen - 2)

structure WalkSeg (bd ip size : Nat) (d : List UInt8) (ro : Bool) (m : Mem)
    (off mk segLen : Nat) (st st' : JpegSt) (blkF : List UInt8) : Type where
  sEnd : State
  hlt : off + 1 < size
  hmark : byteAt d off = mk
  hmk255 : mk ≠ 255
  hmk217 : mk ≠ 217
  hmk218 : mk ≠ 218
  hoff3 : off + 3 < U64MAX
  hnotTrunc : ¬ off + 3 > size
  hSegLen : rd16be d (off + 1) = segLen
  hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size)
  hseg2 : 2 ≤ segLen
  hseg16 : segLen < 65536
  hoff4 : off + 4 < U64MAX
  hoffseg : off + 3 + segLen < U64MAX
  htail : ExS Gen.prog (Full.stateAfterPrologue bd ip size off m ro mk)
      Full.walkTailStmt .normal sEnd
  hmem : sEnd.mem = m.upd ip blkF
  hmemD : sEnd.mem bd = some d
  hro : sEnd.ro = false
  hloc : sEnd.locals = targetLocals bd ip size (nextOffOf off segLen)
  hspec : jpegSeg d size mk (off + 1) st = .ok (st', nextOffOf off segLen)

structure WalkSos (bd ip size : Nat) (d : List UInt8) (ro : Bool) (m : Mem)
    (fuel off mk : Nat) (st stF : JpegSt) (blkF : List UInt8) : Type where
  sEnd : State
  hlt : off + 1 < size
  hmark : byteAt d off = mk
  hmk255 : mk ≠ 255
  hmk217 : mk ≠ 217
  hmk218 : mk = 218
  hoff3 : off + 3 < U64MAX
  hfuel : 0 < fuel
  htail : ExS Gen.prog (Full.stateAfterPrologue bd ip size off m ro mk)
      Full.walkTailStmt (.ret (some (.int i32 0))) sEnd
  hmem : sEnd.mem = m.upd ip blkF
  hmemD : sEnd.mem bd = some d
  hro : sEnd.ro = false
  hspec : jpegSOS d size (off + 1) st = .ok stF
  hloop : jpegHeaderLoop fuel d size off st = .ok stF

inductive WalkTraceSuccess (bd ip size : Nat) (d : List UInt8) (ro : Bool) :
    Mem → Nat → Nat → JpegSt → JpegSt → Prop where
  | seg : ∀ (m : Mem) (fuel off mk segLen : Nat) (st st' stF : JpegSt)
      (blkF : List UInt8) (hs : WalkSeg bd ip size d ro m off mk segLen st st' blkF),
      0 < fuel →
      jpegHeaderLoop fuel d size off st =
        jpegHeaderLoop (fuel - 1) d size (nextOffOf off segLen) st' →
      WalkTraceSuccess bd ip size d ro hs.sEnd.mem (fuel - 1) (nextOffOf off segLen) st' stF →
      WalkTraceSuccess bd ip size d ro m fuel off st stF
  | sos : ∀ (m : Mem) (fuel off mk : Nat) (st stF : JpegSt)
      (blkF : List UInt8) (hs : WalkSos bd ip size d ro m fuel off mk st stF blkF),
      WalkTraceSuccess bd ip size d ro m fuel off st stF

theorem walk_success_exs (m : Mem) (bd ip size off : Nat) (d : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (st stF : JpegSt) (fuel : Nat)
    (H : WalkTraceSuccess bd ip size d ro m fuel off st stF) :
    ∃ s' blkF, ExS Gen.prog (Full.is0 bd ip size off m ro)
      Gen.ni_jpeg_header_walk_loop1 (.ret (some (.int i32 0))) s' ∧
      s'.mem = m.upd ip blkF ∧ s'.ro = false ∧
      jpegHeaderLoop fuel d size off st = .ok stF := by
  induction H with
  | seg m fuel off mk segLen st st' stF blkF hs hf hloopEq ih ihRes =>
      obtain ⟨sFF, sMloc, hFF, hFFl, hFFm, hFFro, hGe, hSet4, hMeq, hInc1, hguard⟩ :=
        Full.prologue_parts m bd ip size off d ro hro hm hsl hlen hs.hoff3
          mk hs.hlt hs.hmark hs.hmk255
      have htail' : ExS Gen.prog (Full.stateAfterPrologue bd ip size off m ro mk)
          Full.walkTailStmt .normal hs.sEnd := by
        simpa [Full.walkTailStmt, Gen.ni_jpeg_header_walk_loop1] using hs.htail
      have hbody : ExS Gen.prog (Full.is0 bd ip size off m ro)
          Full.walkBranchStmt .normal hs.sEnd :=
        ExS.seq hFF (ExS.seq hGe (ExS.seq hSet4 (ExS.seq hInc1 htail')))
      have hfull : ExS Gen.prog (Full.is0 bd ip size off m ro)
          NANO.C.Proofs.walkOuterBody .normal hs.sEnd := by
        dsimp [NANO.C.Proofs.walkOuterBody]
        exact ExS.ite hguard (truthy_boolVal true) hbody
      obtain ⟨sF, blkFF, hloopF, hmemF, hroF, hspecF⟩ := ihRes hs.hmemD
      have hsEndEq : Full.is0 bd ip size (nextOffOf off segLen) hs.sEnd.mem false = hs.sEnd := by
        rcases hE : hs.sEnd with ⟨lc, mm, rr⟩
        have hloc' : lc = targetLocals bd ip size (nextOffOf off segLen) := by
          simpa [hE] using hs.hloc
        have hro' : rr = false := by
          simpa [hE] using hs.hro.symm
        simp [Full.is0, targetLocals, hloc', hro']
      have hloop : ExS Gen.prog (Full.is0 bd ip size off m ro)
          Gen.ni_jpeg_header_walk_loop1 (.ret (some (.int i32 0))) sF := by
        dsimp [Gen.ni_jpeg_header_walk_loop1]
        exact ExS.loop_next
          (by simpa [NANO.C.Proofs.walkOuterBody, Gen.ni_jpeg_header_walk_loop1] using hfull)
          (Or.inl rfl) ExS.skip
          (by simpa [hsEndEq, hro, Gen.ni_jpeg_header_walk_loop1] using hloopF)
      refine ⟨sF, blkFF, hloop, ?_, hroF, ?_⟩
      · rw [hmemF, hs.hmem]
        ext j
        by_cases hj : j = ip
        · subst j
          simp [Mem.upd]
        · simp [Mem.upd, hj]
      · rw [hloopEq]
        exact hspecF
  | sos m fuel off mk st stF blkF hs =>
      obtain ⟨sFF, sMloc, hFF, hFFl, hFFm, hFFro, hGe, hSet4, hMeq, hInc1, hguard⟩ :=
        Full.prologue_parts m bd ip size off d ro hro hm hsl hlen hs.hoff3
          mk hs.hlt hs.hmark hs.hmk255
      have htail' : ExS Gen.prog (Full.stateAfterPrologue bd ip size off m ro mk)
          Full.walkTailStmt (.ret (some (.int i32 0))) hs.sEnd := by
        simpa [Full.walkTailStmt, Gen.ni_jpeg_header_walk_loop1] using hs.htail
      have hbody : ExS Gen.prog (Full.is0 bd ip size off m ro)
          Full.walkBranchStmt (.ret (some (.int i32 0))) hs.sEnd :=
        ExS.seq hFF (ExS.seq hGe (ExS.seq hSet4 (ExS.seq hInc1 htail')))
      have hfull : ExS Gen.prog (Full.is0 bd ip size off m ro)
          NANO.C.Proofs.walkOuterBody (.ret (some (.int i32 0))) hs.sEnd := by
        dsimp [NANO.C.Proofs.walkOuterBody]
        exact ExS.ite hguard (truthy_boolVal true) hbody
      have hloop : ExS Gen.prog (Full.is0 bd ip size off m ro)
          Gen.ni_jpeg_header_walk_loop1 (.ret (some (.int i32 0))) hs.sEnd := by
        dsimp [Gen.ni_jpeg_header_walk_loop1]
        exact ExS.loop_ret (by
          simpa [NANO.C.Proofs.walkOuterBody, Gen.ni_jpeg_header_walk_loop1] using hfull)
      exact ⟨hs.sEnd, blkF, hloop, hs.hmem, hs.hro, hs.hloop⟩

theorem walk_body_success_exs (m : Mem) (bd ip size : Nat) (d : List UInt8)
    (ro : Bool) (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < U64MAX) (st stF : JpegSt) (fuel : Nat)
    (H : WalkTraceSuccess bd ip size d ro m fuel 2 st stF) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 0))) s' ∧
      s'.mem = m.upd ip blkF ∧ s'.ro = false ∧
      jpegHeaderLoop fuel d size 2 st = .ok stF := by
  obtain ⟨sL, blkF, hloop, hmem, hroL, hspec⟩ :=
    walk_success_exs m bd ip size 2 d ro hro hm hsl hlen st stF fuel H
  refine ⟨sL, blkF, ?_, hmem, hroL, hspec⟩
  dsimp [Gen.ni_jpeg_header_walk]
  exact ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
    (ExS.seq_ret (by simpa [Full.is0, hro] using hloop))


/-! ### Generic segment tail

All four non-terminal segment branches share the same prologue, length gates,
callee dispatch and final `wAddSdl`.  The only branch-specific part is the
`ExS` of `dispatchChain`, supplied by the caller.
-/

def segPState (bd ip size : Nat) (d : List UInt8) (ro : Bool) (m : Mem)
    (off mk : Nat) : State := Full.stateAfterPrologue bd ip size off m ro mk

def segSegState (bd ip size : Nat) (d : List UInt8) (ro : Bool) (m : Mem)
    (off mk segLen : Nat) : State :=
  ⟨(segPState bd ip size d ro m off mk).locals.upd 6 (.int u16 segLen), m, false⟩

def segDstState (bd ip size : Nat) (d : List UInt8) (ro : Bool) (m : Mem)
    (off mk segLen : Nat) : State :=
  ⟨(segSegState bd ip size d ro m off mk segLen).locals.upd 3 (.int u64 (off + 3)), m, false⟩

def segSdlState (bd ip size : Nat) (d : List UInt8) (ro : Bool) (m : Mem)
    (off mk segLen : Nat) : State :=
  ⟨(segDstState bd ip size d ro m off mk segLen).locals.upd 7 (.int u64 (segLen - 2)), m, false⟩

theorem segPre_facts (bd ip size : Nat) (d : List UInt8) (ro : Bool) (m : Mem)
    (off mk segLen : Nat) :
    (segPState bd ip size d ro m off mk).locals 0 = some (.ptr bd 0) ∧
    (segPState bd ip size d ro m off mk).locals 1 = some (.int u64 size) ∧
    (segPState bd ip size d ro m off mk).locals 3 = some (.int u64 (off + 1)) ∧
    (segSdlState bd ip size d ro m off mk segLen).locals 0 = some (.ptr bd 0) ∧
    (segSdlState bd ip size d ro m off mk segLen).locals 1 = some (.int u64 size) ∧
    (segSdlState bd ip size d ro m off mk segLen).locals 2 = some (.ptr ip 0) ∧
    (segSdlState bd ip size d ro m off mk segLen).locals 3 = some (.int u64 (off + 3)) ∧
    (segSdlState bd ip size d ro m off mk segLen).locals 7 = some (.int u64 (segLen - 2)) := by
  simp [frameLocals, Locals.upd, List.idxOf?, List.findIdx?, List.findIdx?.go,
    segSdlState, segDstState, segSegState, segPState, Full.stateAfterPrologue, Full.is0]

theorem walkTail_of_dispatch (m : Mem) (bd ip size off mk segLen : Nat)
    (d : List UInt8) (ro : Bool) (hro : ro = false) (hm : m bd = some d)
    (hsl : size ≤ d.length) (hlen : d.length < U64MAX)
    (hlt : off + 1 < size) (hmark : byteAt d off = mk)
    (hnotTrunc : ¬ off + 3 > size) (hSegLen : rd16be d (off + 1) = segLen)
    (hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size))
    (hseg2 : 2 ≤ segLen) (hseg16 : segLen < 65536)
    (hoff3 : off + 3 < U64MAX) (hoff4 : off + 4 < U64MAX)
    (hoffseg : off + 3 + segLen < U64MAX)
    (hmk32 : mk < 4294967296) (hmk255 : mk ≠ 255) (hmk217 : mk ≠ 217) (hmk218 : mk ≠ 218)
    (sCall : State)
    (hl3Call : sCall.locals 3 = some (.int u64 (off + 3)))
    (hl7Call : sCall.locals 7 = some (.int u64 (segLen - 2)))
    (hroCall : sCall.ro = false)
    (hdisp : ExS Gen.prog (segSdlState bd ip size d ro m off mk segLen)
      Full.dispatchChain .normal sCall) :
    ∃ sEnd : State,
      ExS Gen.prog (segPState bd ip size d ro m off mk) Full.walkTailStmt .normal sEnd ∧
      sEnd.locals = sCall.locals.upd 3 (.int u64 (nextOffOf off segLen)) ∧
      sEnd.mem = sCall.mem ∧ sEnd.ro = false := by
  let sP := segPState bd ip size d ro m off mk
  let sSeg := segSegState bd ip size d ro m off mk segLen
  let sDst := segDstState bd ip size d ro m off mk segLen
  let sSdl := segSdlState bd ip size d ro m off mk segLen
  obtain ⟨hP0, hP1, hP3, hS0, hS1, hS2, hS3, hS7⟩ :=
    segPre_facts bd ip size d ro m off mk segLen
  have hmemP : sP.mem bd = some d := by simpa [sP, segPState, Full.stateAfterPrologue] using hm
  have hoff3le : off + 3 ≤ d.length := by omega
  have hread : off + 1 + 2 ≤ d.length := by simpa [Nat.add_assoc] using hoff3le
  have hEoi : ExS Gen.prog sP NANO.C.Proofs.wEoi .normal sP :=
    Full.eoi_skip sP mk (by rfl) hmk32 hmk217
  have hSos : ExS Gen.prog sP Full.wSosITE .normal sP :=
    Full.sos_skip sP mk (by rfl) hmk32 hmk218
  have hTr : ExS Gen.prog sP NANO.C.Proofs.wTrunc .normal sP :=
    Full.trunc_skip sP size (off + 1) (by rfl) (by rfl)
      (by simpa [Nat.add_assoc] using hoff3) (by simpa [Nat.add_assoc] using hnotTrunc)
  have hsetE : EvE Gen.prog sP (.call 3 [(.index (.var 0) (.var 3) 1)])
      (.int u16 segLen) := by
    have h := Full.w_setseglen_ev sP bd (off + 1) d hmemP hread hlen hoff4
      (by simpa [sP, segPState] using hP0) (by simpa [sP, segPState] using hP3)
    simpa [hSegLen] using h
  have hset6 : ExS Gen.prog sP NANO.C.Proofs.wSetSegLen .normal sSeg := by
    dsimp [NANO.C.Proofs.wSetSegLen, sSeg, segSegState]
    simpa [sP, segPState, Full.stateAfterPrologue] using (ExS.set hsetE)
  have hinc2E : EvE Gen.prog sSeg NANO.C.Proofs.wInc2Expr (.int u64 (off + 1 + 2)) :=
    NANO.C.Proofs.w_inc2_ev sSeg (off + 1) (by rfl) hoff4
  have hinc2 : ExS Gen.prog sSeg NANO.C.Proofs.wInc2 .normal sDst := by
    simpa [NANO.C.Proofs.wInc2, NANO.C.Proofs.wInc2Expr, sDst, sSeg, segDstState,
      segSegState, sP, segPState, Full.stateAfterPrologue, Full.is0, Nat.add_assoc]
      using (ExS.set hinc2E)
  have hbadSkip : ExS Gen.prog sDst NANO.C.Proofs.wBadLen .normal sDst :=
    Full.badlen_skip_u16 sDst size segLen (off + 1) (by rfl)
      (by simpa [sDst, sSeg, segDstState, segSegState] using hP1) (by rfl)
      (by simpa [Nat.add_assoc] using hoffseg) hseg16
      (by simpa [Nat.add_assoc] using hnotBad)
  have hsdlE : EvE Gen.prog sDst
      (.bin .sub (some u64) (.cast u64 (.var 6)) (.cast u64 (.const (.int u32 2))))
      (.int u64 (segLen - 2)) := Full.w_setsdl_ev sDst segLen (by rfl) hseg2 hseg16
  have hsetsdl : ExS Gen.prog sDst NANO.C.Proofs.wSetSdl .normal sSdl := by
    dsimp [NANO.C.Proofs.wSetSdl, sSdl, segSdlState]
    exact ExS.set hsdlE
  let sEnd : State := ⟨sCall.locals.upd 3 (.int u64 (nextOffOf off segLen)), sCall.mem, false⟩
  have haddE : EvE Gen.prog sCall
      (.cast u64 (.bin .add (some u64) (.cast u64 (.var 3)) (.cast u64 (.var 7))))
      (.int u64 (nextOffOf off segLen)) := by
    have hc3 : EvE Gen.prog sCall (.cast u64 (.var 3)) (.int u64 (off + 3)) :=
      EvE.cast (EvE.var hl3Call) (by simp [evalCast, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : off + 3 < U64MAX)])
    have hc7 : EvE Gen.prog sCall (.cast u64 (.var 7)) (.int u64 (segLen - 2)) :=
      EvE.cast (EvE.var hl7Call) (by simp [evalCast, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : segLen - 2 < U64MAX)])
    have hboundSeg : (off + 3) + (segLen - 2) < U64MAX := by omega
    have hb := EvE.bin hc3 hc7 (bin_u64_add (off + 3) (segLen - 2) hboundSeg)
    exact EvE.cast hb (by simp [evalCast, IntTy.modulus, nextOffOf, Nat.mod_eq_of_lt hboundSeg])
  have hadd : ExS Gen.prog sCall NANO.C.Proofs.wAddSdl .normal sEnd := by
    dsimp [NANO.C.Proofs.wAddSdl, sEnd]
    simpa [hroCall] using (ExS.set (i := 3) haddE)
  have htail : ExS Gen.prog sP Full.walkTailStmt .normal sEnd := by
    rw [Full.walkTailStmt_eq]
    exact ExS.seq hEoi (ExS.seq hSos (ExS.seq hTr
      (ExS.seq hset6 (ExS.seq hinc2 (ExS.seq hbadSkip
        (ExS.seq hsetsdl (ExS.seq (by simpa [sSdl, segSdlState] using hdisp) hadd)))))))
  refine ⟨sEnd, htail, ?_, ?_, rfl⟩
  · rfl
  · rfl




/-! ### Final SOS-success composition

The terminal SOS helper theorem supplies the callee run returning 0.  It is
composed into one `walk1` iteration and then through the walk/header bodies.
The final info block is the exact `sosFinalBlock` written by the SOS helper.
-/

theorem ni_jpeg_header_sos_success_exs (m : Mem) (bd ip size off segLen nscan sofN : Nat)
    (d blk : List UInt8) (compId sel sofIdx qIdx : Nat → Nat) (sofIds : List Nat)
    (width height channels restart : Nat) (haveRestart : Bool) (ro : Bool)
    (hro : ro = false)
    (hm : m bd = some d) (hsl : size ≤ d.length)
    (hdlen : d.length < U64MAX) (hsize64 : size < U64MAX) (hoff64 : off < U64MAX)
    (hseg : rd16be d (off + 1) = segLen) (hseg64 : (off + 1) + segLen < U64MAX)
    (hinfo : m ip = some blk) (hlen : blk.length = 3328)
    (hwslice : (blk.drop 8).take 4 = encodeLE 4 width) (hw32 : width < 4294967296)
    (hhslice : (blk.drop 12).take 4 = encodeLE 4 height) (hh32 : height < 4294967296)
    (hchslice : (blk.drop 18).take 1 = [channels.toUInt8]) (hch8 : channels < 256)
    (hnsslice : (d.drop ((off + 1) + 2)).take 1 = [nscan.toUInt8]) (hns8 : nscan < 256)
    (hnsCh : nscan = channels) (hbdne : bd ≠ ip)
    (hcnt : (blk.drop 22).take 1 = [sofN.toUInt8]) (hsofN8 : sofN < 256)
    (hids : ∀ j, j < sofN → (blk.drop (23 + j)).take 1 = [(sofIds.getD j 0).toUInt8])
    (hids8 : ∀ j, sofIds.getD j 0 < 256)
    (hFindAt : ∀ j, j < nscan → sofIds.getD (sofIdx j) 0 = compId j)
    (hFindBefore : ∀ j t, j < nscan → t < sofIdx j → sofIds.getD t 0 ≠ compId j)
    (hSofIdx : ∀ j, j < nscan → sofIdx j < sofN)
    (hSofIdx255 : ∀ j, j < nscan → sofIdx j ≠ 255)
    (htd3 : ∀ j, j < nscan → sel j / 16 ≤ 3)
    (hta3 : ∀ j, j < nscan → sel j % 16 ≤ 3)
    (hHuffD : ∀ j, j < nscan → (blk.drop (295 + sel j / 16)).take 1 = [(1 : Nat).toUInt8])
    (hHuffA : ∀ j, j < nscan → (blk.drop (295 + 4 + sel j % 16)).take 1 = [(1 : Nat).toUInt8])
    (hQIdx : ∀ j, j < nscan → (blk.drop (32 + sofIdx j)).take 1 = [(qIdx j).toUInt8])
    (hqIdx8 : ∀ j, j < nscan → qIdx j < 256)
    (hQuant : ∀ j, j < nscan → (blk.drop (35 + qIdx j)).take 1 = [(1 : Nat).toUInt8])
    (hrSlice : (blk.drop 16).take 2 = encodeLE 2 restart) (hr16 : restart < 65536)
    (hhrSlice : (blk.drop 3322).take 1 = [((if haveRestart then 1 else 0 : Nat)).toUInt8])
  (hcase :
    (off + 1) + 2 ≤ size ∧ (off + 1) + 2 + segLen < U64MAX ∧
    (6 ≤ segLen ∧ (off + 1) + segLen ≤ size) ∧ width ≠ 0 ∧ height ≠ 0 ∧
    (channels = 1 ∨ channels = 3) ∧ nscan ≤ 7 ∧ nscan ≤ 3 ∧
    (1 + nscan * 2 + 3 ≤ segLen - 2) ∧
    (∀ j, j < nscan → (d.drop ((off + 1) + 2 + 1 + j * 2)).take 1 = [(compId j).toUInt8]) ∧
    (∀ j, j < nscan → (d.drop ((off + 1) + 2 + 2 + j * 2)).take 1 = [(sel j).toUInt8]) ∧
    (∀ j, j < nscan → compId j < 256) ∧ (∀ j, j < nscan → sel j < 256) ∧
    (∀ j, j < nscan → (off + 1) + 2 + 1 + j * 2 < U64MAX) ∧
    (∀ j, j < nscan → (off + 1) + 2 + 2 + j * 2 < U64MAX) ∧
    (∀ j, j < nscan → (off + 1) + 2 + 3 + j * 2 ≤ d.length) ∧
    ((off + 1) + 2 + 1 + nscan * 2 + 2 < U64MAX) ∧
    (d.drop ((off + 1) + 2 + 1 + nscan * 2)).take 1 = [(0 : Nat).toUInt8] ∧
    (d.drop ((off + 1) + 2 + 2 + nscan * 2)).take 1 = [(63 : Nat).toUInt8] ∧
    (d.drop ((off + 1) + 2 + 3 + nscan * 2)).take 1 = [(0 : Nat).toUInt8] ∧
    (off + 1) + 2 + 4 + nscan * 2 ≤ d.length ∧
    (haveRestart = false ∨ restart = 0) ∧
    (off + 1) + 2 + (segLen - 2) < U64MAX ∧ 2 ≤ segLen)
    (st stF : JpegSt) (fuel : Nat) (hfuel : 0 < fuel)
    (hlt : off + 1 < size) (hmark : byteAt d off = 218)
    (hnotFF : ¬ byteAt d off = 255 ∧ ¬ byteAt d off = 217)
    (hoff3 : off + 3 < U64MAX)
    (hspecSos : jpegSOS d size (off + 1) st = .ok stF)
    (hspecLoop : jpegHeaderLoop fuel d size off st = .ok stF)
    (hdr : JpegHdr) (hspec : jpegHeader size d = .ok hdr)
    (hsize4 : 4 ≤ size) (hd0 : byteAt d 0 = 255) (hd1 : byteAt d 1 = 216)
    (hoff_eq : off = 2) :
    ∃ s' blkF, ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header.body (.ret (some (.int i32 0))) s' ∧
      s'.mem = m.upd ip blkF ∧ jpegHeader size d = .ok hdr := by
  classical
  subst ro
  subst off
  obtain ⟨hOff2, hSeg64Plus, hsegGood, hwne, hhne, hchvalid, hnscan7, hnscan3,
    hgood7, hsl1, hsl2, hcomp8, hsel8, haddr1, haddr2, hlenD, hsp64,
    hslB0, hslB1, hslB2, hspLen, hgood10, hscanOff64, hseg2⟩ := hcase
  obtain ⟨sF, hbodySos, hpost⟩ := sos_success_full_exs m bd ip size (2 + 1) segLen nscan sofN
    d blk compId sel sofIdx qIdx sofIds width height channels restart haveRestart
    false rfl hm hsl hdlen hsize64 (by dsimp [U64MAX] at hsize64 ⊢; omega) hOff2 hseg hseg64 hSeg64Plus hsegGood
    hinfo hlen hwslice hw32 hhslice hh32 hchslice hch8 hwne hhne hchvalid
    hnsslice hns8 hnsCh hnscan7 hnscan3 hgood7 hbdne hsl1 hsl2 hcomp8 hsel8
    haddr1 haddr2 hlenD hcnt hsofN8 hids hids8 hFindAt hFindBefore hSofIdx
    hSofIdx255 htd3 hta3 hHuffD hHuffA hQIdx hqIdx8 hQuant hsp64
    ⟨hslB0, hslB1, hslB2⟩ hspLen hrSlice hr16 hhrSlice hgood10 hscanOff64 hseg2
  rcases hpost with ⟨hmemIp, hroF, hmemOther⟩
  let sP := segPState bd ip size d false m 2 218
  let sCall : State := ⟨sP.locals.upd 5 (.int i32 0), sF.mem, false⟩
  obtain ⟨hP0, hP1, hP3, _, _, _, _, _⟩ := segPre_facts bd ip size d false m 2 218 segLen
  have hargs : EvArgs Gen.prog sP [(.var 0), (.var 1), (.var 2), (.var 3)]
      [.ptr bd 0, .int u64 size, .ptr ip 0, .int u64 (2 + 1)] := by
    refine EvArgs.cons (EvE.var (by simpa [sP, segPState] using hP0))
      (EvArgs.cons (EvE.var (by simpa [sP, segPState] using hP1))
        (EvArgs.cons (EvE.var (by rfl : sP.locals 2 = some (.ptr ip 0)))
          (EvArgs.cons (EvE.var (by simpa [sP, segPState] using hP3)) EvArgs.nil)))
  have hb0 : ExS Gen.prog
      ⟨frameLocals Gen.ni_jpeg_header_sos.params
        [.ptr bd 0, .int u64 size, .ptr ip 0, .int u64 (2 + 1)], m, false⟩
      Gen.ni_jpeg_header_sos.body (.ret (some (.int i32 0))) sF := by
    change ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .int u64 size, .ptr ip 0, .int u64 (2 + 1)], m, false⟩
      Gen.ni_jpeg_header_sos.body (.ret (some (.int i32 0))) sF
    simpa [sosInit] using hbodySos
  have hcall0 : ExS Gen.prog sP
      (.call (some 5) 52 [(.var 0), (.var 1), (.var 2), (.var 3)]) .normal sCall := by
    have hc := ExS.call_dst (d := 5) (s' := sF) (v := .int i32 0) hargs
      (show Gen.prog 52 = some Gen.ni_jpeg_header_sos from rfl)
      (show Gen.ni_jpeg_header_sos.params.length = 4 from rfl)
      (by simpa [sP, segPState, Full.stateAfterPrologue, Full.is0] using hb0)
    simpa [sCall, sP, segPState, Full.stateAfterPrologue, Full.is0] using hc
  have hcallTail : ExS Gen.prog sP NANO.C.Proofs.wSosCall
      (.ret (some (.int i32 0))) sCall :=
    ExS.seq hcall0 (ExS.ret (EvE.var (by rfl)))
  have hmk32 : (218 : Nat) < 4294967296 := by omega
  have hsoE : EvE Gen.prog sP NANO.C.Proofs.wSosExpr (boolVal true) := by
    have h := NANO.C.Proofs.w_marker_ev sP 218 (by rfl) 218 hmk32
      (decide (218 = 218)) rfl
    simpa [NANO.C.Proofs.wSosExpr, hmark] using h
  have hsoITE : ExS Gen.prog sP Full.wSosITE (.ret (some (.int i32 0))) sCall := by
    dsimp [Full.wSosITE]
    exact ExS.ite hsoE (truthy_boolVal true) hcallTail
  have hEoi : ExS Gen.prog sP NANO.C.Proofs.wEoi .normal sP :=
    Full.eoi_skip sP 218 (by rfl) hmk32 (by omega : (218 : Nat) ≠ 217)
  have htail : ExS Gen.prog sP Full.walkTailStmt (.ret (some (.int i32 0))) sCall := by
    rw [Full.walkTailStmt_eq]
    exact ExS.seq hEoi (ExS.seq_ret hsoITE)
  obtain ⟨sFF, sMloc, hFF, hFFl, hFFm, hFFro, hGe, hSet4, hMeq, hInc1, hguard⟩ :=
    Full.prologue_parts m bd ip size 2 d false rfl hm hsl hdlen hoff3 218
      hlt hmark (by omega)
  have htail' : ExS Gen.prog (Full.stateAfterPrologue bd ip size 2 m false 218)
      Full.walkTailStmt (.ret (some (.int i32 0))) sCall := by
    simpa [Full.walkTailStmt, Gen.ni_jpeg_header_walk_loop1, sP, segPState] using htail
  have hbody : ExS Gen.prog (Full.is0 bd ip size 2 m false)
      Full.walkBranchStmt (.ret (some (.int i32 0))) sCall :=
    ExS.seq hFF (ExS.seq hGe (ExS.seq hSet4 (ExS.seq hInc1 htail')))
  have hfull : ExS Gen.prog (Full.is0 bd ip size 2 m false)
      NANO.C.Proofs.walkOuterBody (.ret (some (.int i32 0))) sCall := by
    dsimp [NANO.C.Proofs.walkOuterBody]
    exact ExS.ite hguard (truthy_boolVal true) hbody
  have hloop : ExS Gen.prog (Full.is0 bd ip size 2 m false)
      Gen.ni_jpeg_header_walk_loop1 (.ret (some (.int i32 0))) sCall := by
    dsimp [Gen.ni_jpeg_header_walk_loop1]
    exact ExS.loop_ret (by
      simpa [NANO.C.Proofs.walkOuterBody, Gen.ni_jpeg_header_walk_loop1] using hfull)
  let sw := sCall
  have hwalk : ExS Gen.prog
      ⟨frameLocals [0, 1, 2] [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
      Gen.ni_jpeg_header_walk.body (.ret (some (.int i32 0))) sw := by
    dsimp [Gen.ni_jpeg_header_walk]
    exact ExS.seq (ExS.set (EvE.cast (EvE.const _) (u32_u64_cast 2 (by omega))))
      (ExS.seq_ret (by simpa [Full.is0, sw] using hloop))
  have hmemSw : sw.mem = m.upd ip (sosFinalBlock blk ((2 + 1) + 2 + (segLen - 2)) nscan sofIdx sel) := by
    ext j
    by_cases hj : j = ip
    · subst j
      simpa [sw, sCall, hmemIp]
    · simp [sw, sCall, Mem.upd, hj, hmemOther j hj]
  let s0 : State := ⟨frameLocals [0, 1, 2]
    [.ptr bd 0, .int u64 size, .ptr ip 0], m, false⟩
  have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s0.locals 1 = some (.int u64 size) := rfl
  have hl2 : s0.locals 2 = some (.ptr ip 0) := rfl
  have hdne : d ≠ [] := by cases d with
    | nil => simp at hsl; omega
    | cons x xs => simp
  have h1lt : 1 < d.length := by omega
  have hld0 : EvE Gen.prog s0
      (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1)))
      (.int u32 255) := by
    have hp : EvE Gen.prog s0 (.index (.var 0) (.const (.int i32 0)) 1) (.ptr bd 0) := by
      refine EvE.index (EvE.var hl0) (EvE.const _) ?_
      simp [s0, ptrAdd, IntTy.toInt, hm, hdne]
    have hb : EvE Gen.prog s0
        (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))
        (.int u8 255) := by
      have hb' := EvE.load hp (load_u8_at m bd 0 d hm (by omega))
      simpa [hd0] using hb'
    exact EvE.cast hb (by simp [evalCast, IntTy.modulus,
      show 255 < 4294967296 by omega])
  have hld1 : EvE Gen.prog s0
      (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1)))
      (.int u32 216) := by
    have hp : EvE Gen.prog s0 (.index (.var 0) (.const (.int i32 1)) 1) (.ptr bd 1) := by
      refine EvE.index (EvE.var hl0) (EvE.const _) ?_
      simp [s0, ptrAdd, IntTy.toInt, hm, h1lt, hdne, show 1 + 1 ≤ d.length by omega]
    have hb : EvE Gen.prog s0
        (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))
        (.int u8 216) := by
      have hb' := EvE.load hp (load_u8_at m bd 1 d hm h1lt)
      simpa [hd1] using hb'
    exact EvE.cast hb (by simp [evalCast, IntTy.modulus,
      show 216 < 4294967296 by omega])
  have hne0 : EvE Gen.prog s0
      (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1)))
        (.const (.int u32 255))) (boolVal false) :=
    EvE.bin hld0 (EvE.const _) (by rw [bin_u32_ne]; simp)
  have hne1 : EvE Gen.prog s0
      (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1)))
        (.const (.int u32 216))) (boolVal false) :=
    EvE.bin hld1 (EvE.const _) (by rw [bin_u32_ne]; simp)
  have hszF : EvE Gen.prog s0
      (.bin .lt (some u64) (.var 1) (.cast u64 (.const (.int u32 4)))) (boolVal false) := by
    have hc : EvE Gen.prog s0 (.cast u64 (.const (.int u32 4))) (.int u64 4) :=
      EvE.cast (EvE.const _) (u32_u64_cast 4 (by omega))
    have h := EvE.bin (EvE.var hl1) hc (by rw [bin_u64_lt])
    rw [show decide (size < 4) = false from decide_eq_false (by omega)] at h
    exact h
  have hNull0 : EvE Gen.prog s0 (.bin .eq none (.var 0) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl0) (EvE.const _) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  have hNull2 : EvE Gen.prog s0 (.bin .eq none (.var 2) (.const .null)) (boolVal false) :=
    EvE.bin (EvE.var hl2) (EvE.const _) (by simp [evalBin, evalBinInt, ptrEq, isPtr])
  have hNotNull : EvE Gen.prog s0
      (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
      (boolVal false) := EvE.lor_false hNull0 (truthy_boolVal false) hNull2 (truthy_boolVal false)
  have hnoNull : ExS Gen.prog s0
      (.ite (.lor (.bin .eq none (.var 0) (.const .null)) (.bin .eq none (.var 2) (.const .null)))
        (.ret (some (.const (.int i32 1)))) .skip) .normal s0 :=
    ExS.ite hNotNull (truthy_boolVal false) ExS.skip
  have hgate : EvE Gen.prog s0
      (.lor (.lor (.bin .lt (some u64) (.var 1) (.cast u64 (.const (.int u32 4))))
                  (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 0)) 1))) (.const (.int u32 255))))
              (.bin .ne (some u32) (.cast u32 (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int i32 1)) 1))) (.const (.int u32 216))))
      (boolVal false) :=
    EvE.lor_false (EvE.lor_false hszF (truthy_boolVal false) hne0 (truthy_boolVal false))
      (truthy_boolVal false) hne1 (truthy_boolVal false)
  have hcall : ExS Gen.prog s0 (.call (some 3) 53 [(.var 0), (.var 1), (.var 2)]) .normal
      ⟨s0.locals.upd 3 (.int i32 0), sw.mem, false⟩ := by
    exact ExS.call_dst (s' := sw) (v := .int i32 0)
      (EvArgs.cons (EvE.var hl0) (EvArgs.cons (EvE.var hl1) (EvArgs.cons (EvE.var hl2) EvArgs.nil)))
      (show Gen.prog 53 = some Gen.ni_jpeg_header_walk from rfl)
      (show Gen.ni_jpeg_header_walk.params.length = 3 from rfl)
      (by simpa [s0, Gen.ni_jpeg_header_walk] using hwalk)
  refine ⟨⟨s0.locals.upd 3 (.int i32 0), sw.mem, false⟩,
    sosFinalBlock blk ((2 + 1) + 2 + (segLen - 2)) nscan sofIdx sel, ?_, hmemSw, hspec⟩
  dsimp [Gen.ni_jpeg_header]
  exact ExS.seq hnoNull (ExS.seq
    (ExS.ite hgate (truthy_boolVal false) ExS.skip)
    (ExS.seq hcall (ExS.ret (EvE.var rfl))))

end NANO.C.Proofs.Success
