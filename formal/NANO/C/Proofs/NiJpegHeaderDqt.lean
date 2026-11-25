/-
  Refinement of the generated DQT segment helper `ni_jpeg_header_dqt` (fid 49)
  against `NANO.jpegDQT` (the DQT branch of `NANO.jpegSeg`).

  The generated function walks the segment payload in 65-byte records:
  one info byte (precision nibble + table id), followed by 64 quant bytes.
  We prove both loops by induction on the remaining payload, with an explicit
  model of the writes into the caller's `ni_jpeg_info` block (offsets 35..38
  for `have_quant`, 39..294 for `quant`).
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiPngUnfilter
import NANO.C.Proofs.NiJpegHeaderSpec

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ## Small generic helpers -/

abbrev dqU8 : IntTy := ⟨8, false⟩
abbrev dqU32 : IntTy := ⟨32, false⟩
abbrev dqU64 : IntTy := ⟨64, false⟩
abbrev dqI32 : IntTy := ⟨32, true⟩

private theorem dq_ptrAddN_ok {m : Mem} {b o k : Nat} {blk : List UInt8}
    (hm : m b = some blk) (hk : o + k ≤ blk.length) :
    ptrAddN m (.ptr b o) k = .ok (.ptr b (o + k)) := by
  simp [ptrAddN, hm, ite_eq_left_iff]
  omega

private theorem dq_evalCast_u8_i32 {n : Nat} (hn : n < 256) :
    evalCast dqI32 (.int dqU8 n) = .ok (.int dqI32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

private theorem dq_evalCast_u8_u32 {n : Nat} (hn : n < 256) :
    evalCast dqU32 (.int dqU8 n) = .ok (.int dqU32 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

private theorem dq_evalCast_i32_u8 {n : Nat} (hn : n < 256) :
    evalCast dqU8 (.int dqI32 n) = .ok (.int dqU8 n) := by
  have ht : IntTy.toInt dqI32 n = (n : Int) := toInt_i32_small (by omega)
  simp [evalCast, IntTy.modulus, ht, Nat.mod_eq_of_lt hn]

private theorem dq_evalCast_u32_u8 {n : Nat} (hn : n < 256) :
    evalCast dqU8 (.int dqU32 n) = .ok (.int dqU8 n) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hn]

private theorem dq_and15 (x : Nat) : x &&& 15 = x % 16 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 4
  simpa using this

private theorem dq_bin_u32_gt (n k : Nat) :
    evalBin .gt (some dqU32) (.int dqU32 n) (.int dqU32 k)
      = .ok (boolVal (decide (n > k))) := by
  simp [evalBin, evalBinInt, binInt, intOf, isPtr, boolVal]

private theorem dq_store_u8 (m : Mem) (b off n : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 1 ≤ blk.length) :
    store m (.int dqU8) (.ptr b off) (.int dqU8 n) =
      .ok (m.upd b (jbrPatch blk off (encodeLE 1 n))) := by
  have hb : (IntTy.bytes dqU8) = 1 := rfl
  simp [store, writeBytes, hm, jbrPatch, hb, ho]

/-! ## Spec mirror: record-by-record DQT run with final info block -/

def dqtSpecGo (d : List UInt8) (sdl off : Nat) : Nat → Nat → JpegSt → Except Nat JpegSt :=
  NANO.jpegDQT.go d sdl off

theorem jpegDQT_eq_dqtSpecGo (d : List UInt8) (sdl off : Nat) (st : JpegSt) :
    jpegDQT d sdl off st = dqtSpecGo d sdl off (sdl + 1) 0 st := by
  rfl

/-- The 64 quant values of one DQT record (Nat, as in the spec). -/
def dqtVals (d : List UInt8) (o : Nat) : List Nat :=
  (List.range 64).map (fun i => byteAt d (o + i))

/-- The same values as bytes, for splicing into the info block. -/
def dqtBytes (d : List UInt8) (o : Nat) : List UInt8 :=
  (List.range 64).map (fun i => (byteAt d (o + i)).toUInt8)

@[simp] theorem dqtVals_getD (d : List UInt8) (o k : Nat) (hk : k < 64) :
    (dqtVals d o).getD k 0 = byteAt d (o + k) := by
  simp [dqtVals, hk]

@[simp] theorem dqtBytes_getD (d : List UInt8) (o k : Nat) (hk : k < 64) :
    (dqtBytes d o).getD k 0 = (byteAt d (o + k)).toUInt8 := by
  simp [dqtBytes, hk]

@[simp] theorem dqtVals_length (d : List UInt8) (o : Nat) : (dqtVals d o).length = 64 := by simp [dqtVals]

@[simp] theorem dqtBytes_length (d : List UInt8) (o : Nat) : (dqtBytes d o).length = 64 := by simp [dqtBytes]

/-- Our quant-value model is definitionally the spec's `List.range` update. -/
theorem dqtVals_set_tid (d : List UInt8) (off p tid : Nat) (st : JpegSt) :
    st.quant.set tid (dqtVals d (off + p + 1)) =
      st.quant.set tid ((List.range 64).map (fun i => byteAt d (off + p + 1 + i))) := by
  rfl

theorem dqtVals_set_tid_state (d : List UInt8) (off p tid : Nat) (st : JpegSt) :
    { st with quant := st.quant.set tid (dqtVals d (off + p + 1)) } =
      { st with quant := (st.quant.set tid
          ((List.range 64).map (fun i => byteAt d (off + p + 1 + i)))) } := by
  rfl


/-- The `Except` result and the final `ni_jpeg_info` block of a DQT walk. -/
def dqtRunFrom (d : List UInt8) (sdl off : Nat) (st : JpegSt) (blk : List UInt8)
    (p : Nat) : Except Nat JpegSt × List UInt8 :=
  if hlt : p < sdl then
    if htr1 : p + 1 > sdl then (.error 18, blk)
    else
      let info := byteAt d (off + p)
      let tid := info % 16
      let prec := info / 16
      if hbad : tid > 3 ∨ prec ≠ 0 then (.error 19, blk)
      else if htr2 : p + 1 + 64 > sdl then (.error 20, blk)
      else
        let bs := dqtBytes d (off + p + 1)
        let st' : JpegSt := { st with
          quant := st.quant.set tid (dqtVals d (off + p + 1)),
          haveQuant := st.haveQuant.set tid true }
        let blk' := jbrPatch (jbrPatch blk (39 + tid * 64) bs) (35 + tid) (encodeLE 1 1)
        dqtRunFrom d sdl off st' blk' (p + 1 + 64)
  else (.ok st, blk)
termination_by sdl - p
decreasing_by omega

theorem dqtRunFrom_step (d : List UInt8) (sdl off p : Nat) (st : JpegSt) (blk : List UInt8) :
    dqtRunFrom d sdl off st blk p =
      if hlt : p < sdl then
        if htr1 : p + 1 > sdl then (.error 18, blk)
        else
          let info := byteAt d (off + p)
          let tid := info % 16
          let prec := info / 16
          if hbad : tid > 3 ∨ prec ≠ 0 then (.error 19, blk)
          else if htr2 : p + 1 + 64 > sdl then (.error 20, blk)
          else
            let bs := dqtBytes d (off + p + 1)
            let st' : JpegSt := { st with
              quant := st.quant.set tid (dqtVals d (off + p + 1)),
              haveQuant := st.haveQuant.set tid true }
            let blk' := jbrPatch (jbrPatch blk (39 + tid * 64) bs) (35 + tid) (encodeLE 1 1)
            dqtRunFrom d sdl off st' blk' (p + 1 + 64)
      else (.ok st, blk) := by
  unfold dqtRunFrom
  dsimp only

theorem dqtRun_spec_go (d : List UInt8) (sdl off p fuel : Nat) (st : JpegSt) (blk : List UInt8)
    (hfuel : sdl - p + 1 ≤ fuel) :
    (dqtRunFrom d sdl off st blk p).1 = NANO.jpegDQT.go d sdl off fuel p st := by
  induction fuel generalizing p st blk with
  | zero => omega
  | succ fuel ih =>
    rw [dqtRunFrom_step]
    simp only [NANO.jpegDQT.go]
    by_cases hlt : p < sdl
    · simp only [hlt, ↓reduceDIte]
      by_cases htr1 : p + 1 > sdl
      · simp [htr1]
      · simp only [htr1, ↓reduceDIte]
        by_cases hbad : byteAt d (off + p) % 16 > 3 ∨ byteAt d (off + p) / 16 ≠ 0
        · have hbad' : 3 < byteAt d (off + p) % 16 ∨ 16 ≤ byteAt d (off + p) := by
            rcases hbad with h | h
            · exact Or.inl (by omega)
            · right
              by_contra hc
              have : byteAt d (off + p) / 16 = 0 := by omega
              exact h this
          simp [hbad, hbad']
        · have hbad' : ¬ (3 < byteAt d (off + p) % 16 ∨ 16 ≤ byteAt d (off + p)) := by
            intro hh
            rcases hh with h | h
            · exact hbad (Or.inl (by omega))
            · apply hbad
              right
              intro hz
              have : byteAt d (off + p) < 16 := by omega
              omega
          simp only [hbad, hbad', ↓reduceDIte]
          by_cases htr2 : p + 1 + 64 > sdl
          · simp [htr2]
          · simp only [hlt, htr1, hbad, hbad', htr2, ↓reduceDIte, if_true, if_false]
            have hfuel' : sdl - (p + 1 + 64) + 1 ≤ fuel := by omega
            simpa only [dqtVals] using ih (p := p + 1 + 64) (st := ({ st with
              quant := st.quant.set (byteAt d (off + p) % 16)
                (dqtVals d (off + p + 1)),
              haveQuant := st.haveQuant.set (byteAt d (off + p) % 16) true } : JpegSt))
              (blk := jbrPatch (jbrPatch blk (39 + (byteAt d (off + p) % 16) * 64)
                (dqtBytes d (off + p + 1))) (35 + byteAt d (off + p) % 16) (encodeLE 1 1))
              hfuel'
    · simp [hlt]

theorem dqtRun_spec (d : List UInt8) (sdl off : Nat) (st : JpegSt) (blk : List UInt8) :
    (dqtRunFrom d sdl off st blk 0).1 = jpegDQT d sdl off st := by
  rw [jpegDQT_eq_dqtSpecGo]
  have h := dqtRun_spec_go d sdl off 0 (sdl + 1) st blk (by omega)
  simpa only [dqtSpecGo] using h



/-! ## Address helpers for the generated DQT statements -/

theorem dq_info_quant_addr (s : State) (ip tid i : Nat) (blk : List UInt8)
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl7 : s.locals 7 = some (.int dqU8 tid))
    (hl8 : s.locals 8 = some (.int dqU64 i))
    (hinfo : s.mem ip = some blk) (htid : tid ≤ 3) (hi : i < 64)
    (hlen : 295 ≤ blk.length) :
    EvE Gen.prog s (.index (.index (.field (.var 1) 39) (.var 7) 64) (.var 8) 1)
      (.ptr ip (39 + tid * 64 + i)) := by
  have hf : EvE Gen.prog s (.field (.var 1) 39) (.ptr ip 39) :=
    EvE.field (EvE.var hl1) (dq_ptrAddN_ok hinfo (by omega))
  have hidx1 : EvE Gen.prog s (.index (.field (.var 1) 39) (.var 7) 64)
      (.ptr ip (39 + tid * 64)) := by
    refine EvE.index hf (EvE.var hl7) ?_
    simpa using (dq_ptrAddN_ok hinfo (by omega : 39 + tid * 64 ≤ blk.length))
  refine EvE.index hidx1 (EvE.var hl8) ?_
  simpa using (dq_ptrAddN_ok hinfo (by omega : 39 + tid * 64 + i ≤ blk.length))

theorem dq_info_have_addr (s : State) (ip tid : Nat) (blk : List UInt8)
    (hl1 : s.locals 1 = some (.ptr ip 0))
    (hl7 : s.locals 7 = some (.int dqU8 tid))
    (hinfo : s.mem ip = some blk) (htid : tid ≤ 3) (hlen : 295 ≤ blk.length) :
    EvE Gen.prog s (.index (.field (.var 1) 35) (.var 7) 1) (.ptr ip (35 + tid)) := by
  have hf : EvE Gen.prog s (.field (.var 1) 35) (.ptr ip 35) :=
    EvE.field (EvE.var hl1) (dq_ptrAddN_ok hinfo (by omega))
  refine EvE.index hf (EvE.var hl7) ?_
  simpa using (dq_ptrAddN_ok hinfo (by omega : 35 + tid ≤ blk.length))

theorem dq_data_addr (s : State) (bd off p i : Nat) (d : List UInt8)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl2 : s.locals 2 = some (.int dqU64 off))
    (hl4 : s.locals 4 = some (.int dqU64 p))
    (hl8 : s.locals 8 = some (.int dqU64 i))
    (hm : s.mem bd = some d) (h : off + p + i ≤ d.length)
    (hdl : d.length < 18446744073709551616) :
    EvE Gen.prog s (.index (.var 0)
      (.bin .add (some dqU64) (.bin .add (some dqU64) (.var 2) (.var 4)) (.var 8)) 1)
      (.ptr bd (off + p + i)) := by
  have h1 : EvE Gen.prog s (.bin .add (some dqU64) (.var 2) (.var 4))
      (.int dqU64 (off + p)) :=
    EvE.bin (EvE.var hl2) (EvE.var hl4) (by
      rw [bin_u64_add off p (by omega)])
  have h2 : EvE Gen.prog s (.bin .add (some dqU64)
      (.bin .add (some dqU64) (.var 2) (.var 4)) (.var 8))
      (.int dqU64 (off + p + i)) :=
    EvE.bin h1 (EvE.var hl8) (by
      rw [bin_u64_add (off + p) i (by omega)])
  refine EvE.index (EvE.var hl0) h2 ?_
  simp only [dqU64, IntTy.signed, Bool.false_eq_true, ↓reduceIte, mul_one]
  simpa using (dq_ptrAddN_ok (m := s.mem) (b := bd) (o := 0) (k := off + p + i) hm (by omega))

theorem dq_guard_lt64 (s : State) (i : Nat) (hl8 : s.locals 8 = some (.int dqU64 i)) :
    EvE Gen.prog s (.bin .lt (some dqU64) (.var 8)
      (.cast dqU64 (.const (.int dqU32 64)))) (boolVal (decide (i < 64))) := by
  have hc : EvE Gen.prog s (.cast dqU64 (.const (.int dqU32 64))) (.int dqU64 64) :=
    EvE.cast (EvE.const _) (u32_u64_cast 64 (by omega))
  exact EvE.bin (EvE.var hl8) hc (by rw [bin_u64_lt])

theorem dq_step_i (s : State) (i : Nat) (hl8 : s.locals 8 = some (.int dqU64 i))
    (hi : i + 1 < 18446744073709551616) :
    EvE Gen.prog s (.cast dqU64 (.bin .add (some dqU64) (.cast dqU64 (.var 8))
      (.const (.int dqU64 1)))) (.int dqU64 (i + 1)) := by
  have hc : EvE Gen.prog s (.cast dqU64 (.var 8)) (.int dqU64 i) :=
    EvE.cast (EvE.var hl8) (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt (by omega : i < 18446744073709551616)])
  exact EvE.cast (EvE.bin hc (EvE.const _) (bin_u64_add i 1 (by omega)))
    (by simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt hi])


theorem dq_set_byteAt_eq (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j = base) :
    byteAt (blk.set base v) j = v.toNat := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_pos (by omega)]
  rfl

theorem dq_set_byteAt_ne (blk : List UInt8) (base j : Nat) (v : UInt8)
    (hj : j < blk.length) (h : j ≠ base) :
    byteAt (blk.set base v) j = byteAt blk j := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hj)]
  rw [List.getElem_set (by rw [List.length_set]; exact hj)]
  rw [if_neg (by omega)]
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hj]

/-! ## Inner 64-byte quant-table copy loop -/

theorem dq_copy_loop_from (m : Mem) (bd infoPtr off p tid base k : Nat) (d blk blk' : List UInt8)
    (hm : m bd = some d) (hlen : 295 ≤ blk.length)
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
    (hlen' : blk'.length = 295)
    (hwritten : ∀ j, j < k → byteAt blk' (base + j) = byteAt d (off + p + j))
    (hout : ∀ j, j < 295 → (j < base ∨ base + 64 ≤ j) → byteAt blk' j = byteAt blk j)
    (hmem : ∀ j, j ≠ infoPtr → s.mem j = m j)
    (hbase : base = 39 + tid * 64)
    (n : Nat) (hkn : k + n = 64) :
    ∃ s' blkF, ExS Gen.prog s Gen.ni_jpeg_header_dqt_loop0 .normal s' ∧
      s'.locals 8 = some (.int dqU64 64) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 3 = s.locals 3 ∧ s'.locals 4 = s.locals 4 ∧ s'.locals 7 = s.locals 7 ∧
      s'.mem infoPtr = some blkF ∧
      blkF.length = 295 ∧
      s'.ro = false ∧
      (∀ j, j < 64 → byteAt blkF (base + j) = byteAt d (off + p + j)) ∧
      (∀ j, j < 295 → (j < base ∨ base + 64 ≤ j) → byteAt blkF j = byteAt blk j) ∧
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
      have hout2 : ∀ j, j < 295 →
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




/-! ## Statement aliases for the generated DQT loop body -/

def dqtCond : Expr := .bin .lt (some dqU64) (.var 4) (.var 3)
def dqtGate18 : Stmt := .ite (.bin .gt (some dqU64)
    (.bin .add (some dqU64) (.var 4) (.cast dqU64 (.const (.int dqU32 1)))) (.var 3))
    (.ret (some (.const (.int dqI32 18)))) .skip
def dqtSet5 : Stmt := .set 5 (.load (.int dqU8)
    (.index (.var 0) (.bin .add (some dqU64) (.var 2) (.var 4)) 1))
def dqtSet4 : Stmt := .set 4 (.cast dqU64 (.bin .add (some dqU64)
    (.cast dqU64 (.var 4)) (.const (.int dqU64 1))))
def dqtSet6 : Stmt := .set 6 (.cast dqU8 (.bin .shr (some dqI32)
    (.cast dqI32 (.var 5)) (.const (.int dqU32 4))))
def dqtSet7 : Stmt := .set 7 (.cast dqU8 (.bin .band (some dqU32)
    (.cast dqU32 (.var 5)) (.const (.int dqU32 15))))
def dqtGateBad : Stmt := .ite (.lor
    (.bin .gt (some dqU32) (.cast dqU32 (.var 7)) (.const (.int dqU32 3)))
    (.bin .ne (some dqU32) (.cast dqU32 (.var 6)) (.const (.int dqU32 0))))
    (.ret (some (.const (.int dqI32 19)))) .skip
def dqtGateTr : Stmt := .ite (.bin .gt (some dqU64)
    (.bin .add (some dqU64) (.var 4) (.cast dqU64 (.const (.int dqU32 64)))) (.var 3))
    (.ret (some (.const (.int dqI32 20)))) .skip
def dqtCopy : Stmt := .seq (.set 8 (.cast dqU64 (.const (.int dqU32 0))))
    Gen.ni_jpeg_header_dqt_loop0
def dqtHaveSetP : Stmt := .seq
    (.store (.int dqU8) (.index (.field (.var 1) 35) (.var 7) 1)
      (.cast dqU8 (.const (.int dqI32 1))))
    (.set 4 (.cast dqU64 (.bin .add (some dqU64) (.cast dqU64 (.var 4))
      (.cast dqU64 (.cast dqU64 (.const (.int dqU32 64)))))))
def dqtThen : Stmt := .seq dqtGate18 (.seq dqtSet5 (.seq dqtSet4
    (.seq dqtSet6 (.seq dqtSet7 (.seq dqtGateBad
      (.seq dqtGateTr (.seq dqtCopy dqtHaveSetP)))))))

theorem dqtLoop1_eq : .loop (.ite dqtCond dqtThen .brk) .skip = Gen.ni_jpeg_header_dqt_loop1 := by
  rfl

theorem jbrPatch_getD (buf bs : List UInt8) (off j : Nat) (hoff : off ≤ buf.length) :
    (jbrPatch buf off bs).getD j 0 =
      if j < off then buf.getD j 0
      else if j < off + bs.length then bs.getD (j - off) 0
      else buf.getD j 0 := by
  unfold jbrPatch
  have htake : (buf.take off).length = off := by simp [hoff]
  rw [List.getD_eq_getElem?_getD]
  by_cases h1 : j < off
  · have hjbuf : j < buf.length := by omega
    simp [h1, htake, List.getElem?_append, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hjbuf]
  · simp [h1, htake, List.getElem?_append]
    by_cases h2 : j < off + bs.length
    · simp [h2]
      have hk : j - off < bs.length := by omega
      simp [hk]
    · have hidx : j - off - bs.length = j - (off + bs.length) := by omega
      have hkF : ¬ j - off < bs.length := by omega
      simp [h2, hidx, hkF, show off + bs.length + (j - (off + bs.length)) = j by omega]

/-- A block written byte-by-byte with `set` equals the single `jbrPatch`
    splice of the same 64 bytes, proved by list extensionality. -/
theorem dqt_bytes_eq_jbrPatch (blkF blk' : List UInt8) (base : Nat) (bs : List UInt8)
    (hlenF : blkF.length = 295) (hlen' : blk'.length = 295)
    (hbaseLen : base + bs.length ≤ 295)
    (hbytes : ∀ j, j < bs.length → byteAt blkF (base + j) = (bs.getD j 0).toNat)
    (hout : ∀ j, j < 295 → (j < base ∨ base + bs.length ≤ j) →
      byteAt blkF j = byteAt blk' j) :
    blkF = jbrPatch blk' base bs := by
  have hbase_le : base ≤ blk'.length := by omega
  have hbase_end : base + bs.length ≤ blk'.length := by omega
  have hlenJ : (jbrPatch blk' base bs).length = 295 := by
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

theorem set_eq_jbrPatch_u8 (blk : List UInt8) (off v : Nat)
    (h : off < blk.length) (hv : v < 256) :
    blk.set off v.toUInt8 = jbrPatch blk off (encodeLE 1 v) := by
  simp [jbrPatch, encodeLE, Nat.mod_eq_of_lt hv, show off + 1 ≤ blk.length by omega]
  rw [← set_eq_take_cons_drop blk off v.toUInt8 h]

theorem dq_cast_one_u8 : evalCast dqU8 (.int dqI32 1) = .ok (.int dqU8 1) := by
  norm_num [evalCast, IntTy.modulus, IntTy.wrap, toInt_i32_small (by omega : 1 < 2147483648)]

/-! ## Outer segment walk loop -/

theorem dqt_base_len (tid : Nat) (h : tid ≤ 3) : 39 + tid * 64 + 64 ≤ 295 := by
  interval_cases tid <;> norm_num

theorem dqt_segment_loop_exs (m : Mem) (bd infoPtr off sdl p : Nat) (d blk blk' : List UInt8)
    (st : JpegSt) (s : State)
    (hm : m bd = some d) (hdl : d.length < 18446744073709551616)
    (hsdl64 : sdl + 65 < 18446744073709551616)
    (hinst : off + sdl ≤ d.length) (hlenBlk : 295 ≤ blk.length)
    (hro : s.ro = false) (hbdne : bd ≠ infoPtr)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl1 : s.locals 1 = some (.ptr infoPtr 0))
    (hl2 : s.locals 2 = some (.int dqU64 off))
    (hl3 : s.locals 3 = some (.int dqU64 sdl))
    (hl4 : s.locals 4 = some (.int dqU64 p))
    (hinfo : s.mem infoPtr = some blk')
    (hlen' : blk'.length = 295)
    (hout : ∀ j, j < 295 → (j < 35 ∨ 295 ≤ j) → byteAt blk' j = byteAt blk j)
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
          · simpa using (dq_ptrAddN_ok (m := s.mem) (b := bd) (o := 0) (k := off + p) hsbd (by omega))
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
          EvE.cast (EvE.var hl5B) (dq_evalCast_u8_i32 (byteAt_lt d (off + p)))
        have hshr : EvE Gen.prog sB (.bin .shr (some dqI32) (.cast dqI32 (.var 5))
            (.const (.int dqU32 4))) (.int dqI32 (byteAt d (off + p) / 16)) :=
          EvE.bin hc5 (EvE.const _) (bin_shr_i32 (x := byteAt d (off + p)) (k := 4)
            (by have := byteAt_lt d (off + p); omega) (by omega))
        have hprecE : EvE Gen.prog sB (.cast dqU8 (.bin .shr (some dqI32)
            (.cast dqI32 (.var 5)) (.const (.int dqU32 4))))
            (.int dqU8 (byteAt d (off + p) / 16)) :=
          EvE.cast hshr (dq_evalCast_i32_u8 (by have := byteAt_lt d (off + p); omega))
        let sC : State := { sB with locals := sB.locals.upd 6 (.int dqU8 (byteAt d (off + p) / 16)) }
        have hs6 : ExS Gen.prog sB dqtSet6 .normal sC := ExS.set hprecE
        have hl6C : sC.locals 6 = some (.int dqU8 (byteAt d (off + p) / 16)) := by simp [sC]
        have hl4C : sC.locals 4 = some (.int dqU64 (p + 1)) := by simpa [sC] using hl4B
        have hl5C : sC.locals 5 = some (.int dqU8 (byteAt d (off + p))) := by simpa [sC] using hl5B
        have hc5C : EvE Gen.prog sC (.cast dqU32 (.var 5)) (.int dqU32 (byteAt d (off + p))) :=
          EvE.cast (EvE.var hl5C) (dq_evalCast_u8_u32 (byteAt_lt d (off + p)))
        have hband : EvE Gen.prog sC (.bin .band (some dqU32) (.cast dqU32 (.var 5))
            (.const (.int dqU32 15))) (.int dqU32 (byteAt d (off + p) % 16)) :=
          EvE.bin hc5C (EvE.const _) (by simp [evalBin, evalBinInt, binInt, intOf, isPtr, dq_and15, boolVal])
        have htidE : EvE Gen.prog sC (.cast dqU8 (.bin .band (some dqU32)
            (.cast dqU32 (.var 5)) (.const (.int dqU32 15))))
            (.int dqU8 (byteAt d (off + p) % 16)) :=
          EvE.cast hband (dq_evalCast_u32_u8 (by have := byteAt_lt d (off + p); omega))
        let sD : State := { sC with locals := sC.locals.upd 7 (.int dqU8 (byteAt d (off + p) % 16)) }
        have hs7 : ExS Gen.prog sC dqtSet7 .normal sD := ExS.set htidE
        have hl7D : sD.locals 7 = some (.int dqU8 (byteAt d (off + p) % 16)) := by simp [sD]
        have hl4D : sD.locals 4 = some (.int dqU64 (p + 1)) := by simpa [sD] using hl4C
        have hl6D : sD.locals 6 = some (.int dqU8 (byteAt d (off + p) / 16)) := by simpa [sD] using hl6C
        have hl3D : sD.locals 3 = some (.int dqU64 sdl) := hl3
        have hl2D : sD.locals 2 = some (.int dqU64 off) := hl2
        let tid := byteAt d (off + p) % 16
        have hc7 : EvE Gen.prog sD (.cast dqU32 (.var 7)) (.int dqU32 tid) :=
          EvE.cast (EvE.var hl7D) (dq_evalCast_u8_u32 (by have := byteAt_lt d (off + p); omega))
        have hc6 : EvE Gen.prog sD (.cast dqU32 (.var 6)) (.int dqU32 (byteAt d (off + p) / 16)) :=
          EvE.cast (EvE.var hl6D) (dq_evalCast_u8_u32 (by have := byteAt_lt d (off + p); omega))
        have hgt7 (ht : tid > 3) : EvE Gen.prog sD
            (.bin .gt (some dqU32) (.cast dqU32 (.var 7)) (.const (.int dqU32 3))) (boolVal true) :=
          EvE.bin hc7 (EvE.const _) (by rw [dq_bin_u32_gt]; simp [ht])
        have hgt7F (ht : ¬ tid > 3) : EvE Gen.prog sD
            (.bin .gt (some dqU32) (.cast dqU32 (.var 7)) (.const (.int dqU32 3))) (boolVal false) :=
          EvE.bin hc7 (EvE.const _) (by rw [dq_bin_u32_gt]; simp [ht])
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
              dq_copy_loop_from m bd infoPtr off (p+1) tid (39+tid*64) 0 d blk' blk'
                hm (by omega) (by omega) htid_le sE hro hbdne hdl
                (by simpa [sE, sD, sC, sB, sA] using hl0) hl1E (by simpa [sE] using hl2D)
                (by simpa [sE] using hl4D) hl7E (by simp [sE]) hinfo hlen' (by omega)
                (by intros; rfl) hmem rfl 64 (by omega)
            have hcopySeq : ExS Gen.prog sD dqtCopy .normal sF := ExS.seq hs8 hcopy
            have hblkF : blkF = jbrPatch blk' (39+tid*64) (dqtBytes d (off+p+1)) :=
              dqt_bytes_eq_jbrPatch blkF blk' (39+tid*64) (dqtBytes d (off+p+1))
                hlenF hlen' (by
                  rw [dqtBytes_length]
                  exact dqt_base_len tid htid_le) (by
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
                  rcases hjout with hj35 | hj295
                  · left; omega
                  · right; exact hj295)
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
            have hlenH : (blkF.set (35+tid) (1 : UInt8)).length = 295 := by simp [hlenF]
            have houtH : ∀ j, j < 295 → (j < 35 ∨ 295 ≤ j) →
                byteAt (blkF.set (35+tid) (1 : UInt8)) j = byteAt blk j := by
              intro j hj hjout
              rw [dq_set_byteAt_ne (blk := blkF) (base := 35+tid) (j := j)
                (v := (1 : UInt8)) (by rw [hlenF]; exact hj) (by omega)]
              exact Eq.trans (houtF j hj (by
                rcases hjout with hj35 | hj295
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

/-! ## Top-level refinement -/

theorem ni_jpeg_header_dqt_exs (m : Mem) (bd infoPtr off sdl : Nat) (d blk : List UInt8)
    (hm : m bd = some d) (hdl : d.length < 18446744073709551616)
    (hsdl64 : sdl + 65 < 18446744073709551616) (hinst : off + sdl ≤ d.length)
    (hinfo : m infoPtr = some blk) (hlenBlk : blk.length = 295)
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
    dqt_segment_loop_exs m bd infoPtr off sdl 0 d blk blk ({} : JpegSt)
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

end NANO.C.Proofs
