/-
  Generic output-copy store sequences used by the PNG raw decode refinement.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Png
import NANO.C.Proofs.NiPngDecodeRawHelpers

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 10000000

namespace NANO.C.Proofs
open NANO NANO.C

def pdrOutIdxExpr (k : Nat) : Expr :=
  if k = 0 then .var 41
  else .bin .add (some u64) (.var 41) (.cast u64 (.const (.int u32 k)))

def pdrRawAddrExpr (baseVar : Nat) (j : Nat) : Expr :=
  if j = 0 then .var baseVar
  else .bin .add (some u64) (.var baseVar) (.cast u64 (.const (.int u32 j)))

def pdrCopyStore (baseVar : Nat) (k j : Nat) : Stmt :=
  .store (.int u8)
    (.index (.var 4) (pdrOutIdxExpr k) 1)
    (.load (.int u8) (.index (.var 1) (pdrRawAddrExpr baseVar j) 1))

def pdrCopyStmt (baseVar : Nat) : Nat → List Nat → Stmt
  | _, [] => .skip
  | k, [j] => pdrCopyStore baseVar k j
  | k, j :: j2 :: rest => .seq (pdrCopyStore baseVar k j) (pdrCopyStmt baseVar (k + 1) (j2 :: rest))

theorem pdr_mem_upd_self (m : Mem) {b : Nat} {blk : List UInt8} (hm : m b = some blk) :
    m.upd b blk = m := by
  funext x
  by_cases hx : x = b
  · subst hx; simp [Mem.upd, hm]
  · simp [Mem.upd, hx]

theorem pdr_ev_out_index_expr (s : State) (ob o k : Nat) (blk : List UInt8)
    (h4 : s.locals 4 = some (.ptr ob 0))
    (h41 : s.locals 41 = some (.int u64 o))
    (hmem : s.mem ob = some blk)
    (hbound : o + k < blk.length) (h64 : o + k < 2 ^ 64) (hk32 : k < 2 ^ 32) :
    EvE Gen.prog s (.index (.var 4) (pdrOutIdxExpr k) 1) (.ptr ob (o + k)) := by
  by_cases hk : k = 0
  · subst hk
    have hexpr : pdrOutIdxExpr 0 = .var 41 := by simp [pdrOutIdxExpr]
    rw [hexpr]
    have hidx := pdr_ev_index_u64 (elem := 1) hmem (EvE.var h4) (EvE.var h41)
      (by simp; omega)
    simpa using hidx
  · have hexpr : pdrOutIdxExpr k =
        .bin .add (some u64) (.var 41) (.cast u64 (.const (.int u32 k))) := by
      simp [pdrOutIdxExpr, hk]
    rw [hexpr]
    have hcast : EvE Gen.prog s (.cast u64 (.const (.int u32 k))) (.int u64 k) :=
      EvE.cast (EvE.const _) (u32_u64_cast k (by omega))
    have hadd : EvE Gen.prog s
        (.bin .add (some u64) (.var 41) (.cast u64 (.const (.int u32 k))))
        (.int u64 (o + k)) :=
      EvE.bin (EvE.var h41) hcast (by
        rw [pdr_bin_u64_add]
        have h64' : o + k < 18446744073709551616 := by
          have hp : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
          omega
        rw [Nat.mod_eq_of_lt h64'])
    have hidx := pdr_ev_index_u64 (elem := 1) hmem (EvE.var h4) hadd
      (by simp; omega)
    simpa using hidx

theorem pdr_ev_raw_index_expr (s : State) (b rawBase baseVar j : Nat) (blk : List UInt8)
    (h1 : s.locals 1 = some (.ptr b 0))
    (hbase : s.locals baseVar = some (.int u64 rawBase))
    (hmem : s.mem b = some blk)
    (hbound : rawBase + j < blk.length) (h64 : blk.length < 2 ^ 64)
    (hj32 : j < 2 ^ 32) :
    EvE Gen.prog s (.index (.var 1) (pdrRawAddrExpr baseVar j) 1) (.ptr b (rawBase + j)) := by
  by_cases hj : j = 0
  · subst hj
    have hexpr : pdrRawAddrExpr baseVar 0 = .var baseVar := by simp [pdrRawAddrExpr]
    rw [hexpr]
    have hidx := pdr_ev_index_u64 (elem := 1) hmem (EvE.var h1) (EvE.var hbase)
      (by simp; omega)
    simpa using hidx
  · have hexpr : pdrRawAddrExpr baseVar j =
        .bin .add (some u64) (.var baseVar) (.cast u64 (.const (.int u32 j))) := by
      simp [pdrRawAddrExpr, hj]
    rw [hexpr]
    have hcast : EvE Gen.prog s (.cast u64 (.const (.int u32 j))) (.int u64 j) :=
      EvE.cast (EvE.const _) (u32_u64_cast j (by omega))
    have hadd : EvE Gen.prog s
        (.bin .add (some u64) (.var baseVar) (.cast u64 (.const (.int u32 j))))
        (.int u64 (rawBase + j)) :=
      EvE.bin (EvE.var hbase) hcast (by
        rw [pdr_bin_u64_add]
        have h64' : rawBase + j < 18446744073709551616 := by
          have hp : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
          omega
        rw [Nat.mod_eq_of_lt h64'])
    have hidx := pdr_ev_index_u64 (elem := 1) hmem (EvE.var h1) hadd
      (by simp; omega)
    simpa using hidx

theorem pdr_copy_list_aux
    (outBd rawBd baseVar o rawBase : Nat) (sources : List Nat) :
    ∀ (s : State) (outBlk rawBlk : List UInt8) (k : Nat),
    s.locals 4 = some (.ptr outBd 0) →
    s.locals 1 = some (.ptr rawBd 0) →
    s.locals 41 = some (.int u64 o) →
    s.locals baseVar = some (.int u64 rawBase) →
    s.mem outBd = some outBlk →
    s.mem rawBd = some rawBlk →
    outBd ≠ rawBd →
    s.ro = false →
    outBlk.length < 2 ^ 64 →
    rawBlk.length < 2 ^ 64 →
    (∀ j ∈ sources, rawBase + j < rawBlk.length) →
    (∀ j ∈ sources, j < 2 ^ 32) →
    o + k + sources.length ≤ outBlk.length →
    k + sources.length ≤ 4294967296 →
    ∃ outFinal, ExS Gen.prog s (pdrCopyStmt baseVar k sources) .normal
        { s with mem := s.mem.upd outBd outFinal } ∧
      outFinal = pngSetBytes outBlk (o + k)
        (sources.map (fun j => rawBlk.getD (rawBase + j) 0)) := by
  induction sources with
  | nil =>
    intro s outBlk rawBlk k h4 h1 h41 hbase hmemOut hraw hne hro hout64 hraw64 hbnd hj32 houtb hksmall
    refine ⟨outBlk, ?_, ?_⟩
    · have hs : ({ s with mem := s.mem.upd outBd outBlk } : State) = s := by
        rw [show s.mem.upd outBd outBlk = s.mem from pdr_mem_upd_self s.mem hmemOut]
      rw [hs]
      exact ExS.skip
    · simp [pngSetBytes]
  | cons j rest ih =>
    intro s outBlk rawBlk k h4 h1 h41 hbase hmemOut hraw hne hro hout64 hraw64 hbnd hj32 houtb hksmall
    have hjmem : j ∈ j :: rest := by simp
    have hrawlt : rawBase + j < rawBlk.length := hbnd j hjmem
    have hjlt32 : j < 2 ^ 32 := hj32 j hjmem
    have hksmall32 : k < 2 ^ 32 := by
      have hpow : (2 : Nat) ^ 32 = 4294967296 := by decide
      have : k + 1 ≤ k + (j :: rest).length := by simp
      omega
    have houtbound : o + k < outBlk.length := by
      simp only [List.length_cons] at houtb
      omega
    have hout64b : o + k < 2 ^ 64 := by
      have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      have hout64' : outBlk.length < 18446744073709551616 := by omega
      omega
    have haddr := pdr_ev_out_index_expr s outBd o k outBlk h4 h41 hmemOut houtbound hout64b hksmall32
    have hsrcidx := pdr_ev_raw_index_expr s rawBd rawBase baseVar j rawBlk
      h1 hbase hraw hrawlt hraw64 hjlt32
    have hload := pdr_ev_load_u8_at (s := s) (addr := .index (.var 1) (pdrRawAddrExpr baseVar j) 1)
      hraw hsrcidx hrawlt
    have hvlt : byteAt rawBlk (rawBase + j) < 256 := byteAt_lt rawBlk _
    have hst0 := jhStoreU8 (m := s.mem) (b := outBd) (off := o + k)
      (v := byteAt rawBlk (rawBase + j)) (blk := outBlk) hmemOut (by omega) hvlt
    have hpatch := pdr_jbrPatch_one outBlk (o + k) (byteAt rawBlk (rawBase + j))
      (by omega) hvlt
    have hvByte : (byteAt rawBlk (rawBase + j)).toUInt8 = rawBlk.getD (rawBase + j) 0 :=
      pdr_toUInt8_byteAt hrawlt
    have hst : store s.mem (.int u8) (.ptr outBd (o + k)) (.int u8 (byteAt rawBlk (rawBase + j))) =
        .ok (s.mem.upd outBd (outBlk.set (o + k) (rawBlk.getD (rawBase + j) 0))) := by
      have hp2 : jbrPatch outBlk (o + k) (encodeLE 1 (byteAt rawBlk (rawBase + j))) =
          outBlk.set (o + k) (rawBlk.getD (rawBase + j) 0) := by
        rw [hpatch, hvByte]
      rw [← hp2]
      exact hst0
    let outBlk1 : List UInt8 := outBlk.set (o + k) (rawBlk.getD (rawBase + j) 0)
    let s1 : State := { s with mem := s.mem.upd outBd outBlk1 }
    have hstore : ExS Gen.prog s (pdrCopyStore baseVar k j) .normal s1 :=
      ExS.store haddr hload hro hst
    have hlen1 : outBlk1.length = outBlk.length := List.length_set ..
    cases rest with
    | nil =>
      refine ⟨outBlk1, ?_, ?_⟩
      · change ExS Gen.prog s (pdrCopyStore baseVar k j) .normal s1
        exact hstore
      · simp [outBlk1, pdrCopyStmt, pngSetBytes]
    | cons j2 rest' =>
      have hmemOut1 : s1.mem outBd = some outBlk1 := by simp [s1]
      have hraw1 : s1.mem rawBd = some rawBlk := by
        change (s.mem.upd outBd outBlk1) rawBd = some rawBlk
        simp [Mem.upd, hne.symm, hraw]
      have hbnd' : ∀ x ∈ j2 :: rest', rawBase + x < rawBlk.length := by
        intro x hx; exact hbnd x (by simp [hx])
      have hj32' : ∀ x ∈ j2 :: rest', x < 2 ^ 32 := by
        intro x hx; exact hj32 x (by simp [hx])
      have houtb' : o + (k + 1) + (j2 :: rest').length ≤ outBlk1.length := by
        simp only [List.length_cons] at houtb
        simp only [List.length_cons, Nat.add_assoc]
        rw [hlen1]; omega
      have hksmall' : (k + 1) + (j2 :: rest').length ≤ 4294967296 := by
        simp only [List.length_cons] at hksmall
        simp only [List.length_cons]
        omega
      obtain ⟨outFinal, hExRest, hOutFinal⟩ :=
        ih s1 outBlk1 rawBlk (k + 1) h4 h1 h41 hbase hmemOut1 hraw1 hne hro
          (by omega) hraw64 hbnd' hj32' houtb' hksmall'
      refine ⟨outFinal, ?_, ?_⟩
      · have hseq : ExS Gen.prog s
            (.seq (pdrCopyStore baseVar k j) (pdrCopyStmt baseVar (k + 1) (j2 :: rest')))
            .normal { s1 with mem := s1.mem.upd outBd outFinal } :=
          ExS.seq hstore hExRest
        simpa [pdrCopyStmt, s1, Mem.upd_upd] using hseq
      · have hv : outBlk1 = outBlk.set (o + k) (rawBlk.getD (rawBase + j) 0) := rfl
        rw [hOutFinal]
        have hadd : o + (k + 1) = (o + k) + 1 := by omega
        rw [hadd, hv]
        rfl

/-- Output copy sequence starting at `k = 0`. -/
theorem pdr_copy_list_exs
    (s : State) (outBd rawBd baseVar o rawBase : Nat)
    (outBlk rawBlk : List UInt8) (sources : List Nat)
    (h4 : s.locals 4 = some (.ptr outBd 0))
    (h1 : s.locals 1 = some (.ptr rawBd 0))
    (h41 : s.locals 41 = some (.int u64 o))
    (hbase : s.locals baseVar = some (.int u64 rawBase))
    (hmemOut : s.mem outBd = some outBlk)
    (hraw : s.mem rawBd = some rawBlk)
    (hne : outBd ≠ rawBd)
    (hro : s.ro = false)
    (hout64 : outBlk.length < 2 ^ 64)
    (hraw64 : rawBlk.length < 2 ^ 64)
    (hbnd : ∀ j ∈ sources, rawBase + j < rawBlk.length)
    (hj32 : ∀ j ∈ sources, j < 2 ^ 32)
    (houtb : o + sources.length ≤ outBlk.length)
    (hksmall : sources.length ≤ 4294967296) :
    ∃ outFinal, ExS Gen.prog s (pdrCopyStmt baseVar 0 sources) .normal
        { s with mem := s.mem.upd outBd outFinal } ∧
      outFinal = pngSetBytes outBlk o
        (sources.map (fun j => rawBlk.getD (rawBase + j) 0)) := by
  obtain ⟨outFinal, hEx, hOut⟩ :=
    pdr_copy_list_aux outBd rawBd baseVar o rawBase sources s outBlk rawBlk 0
      h4 h1 h41 hbase hmemOut hraw hne hro hout64 hraw64 hbnd hj32 (by simpa using houtb)
      (by simpa using hksmall)
  exact ⟨outFinal, by simpa using hEx, by simpa using hOut⟩

end NANO.C.Proofs
