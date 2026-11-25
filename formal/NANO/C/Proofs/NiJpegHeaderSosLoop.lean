import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderSos
import NANO.C.Proofs.NiJpegHeaderSosFull

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### Folded scan patches and the loop induction -/

/-- The info block after the first `c` scan components have been stored. -/
def sosPatchesFrom (blk : List UInt8) (c : Nat) (sofIdx sel : Nat → Nat) : List UInt8 :=
  (List.range c).foldl (fun b i =>
    sosScanPatch b i (sofIdx i) (sel i / 16) (sel i % 16)) blk

/-- The `ni_jpeg_info` block after a successful SOS helper: scan tables for all
    components followed by `nscan`, `channels` and `scan_offset`. -/
def sosFinalBlock (blk : List UInt8) (scanOff nscan : Nat)
    (sofIdx : Nat → Nat) (sel : Nat → Nat) : List UInt8 :=
  let b := sosPatchesFrom blk nscan sofIdx sel
  jbrPatch (jbrPatch (jbrPatch b 3312 (encodeLE 1 nscan))
    (18) (encodeLE 1 nscan)) 0 (encodeLE 8 scanOff)

theorem sos_patchesFrom_succ (blk : List UInt8) (c : Nat) (sofIdx sel : Nat → Nat) :
    sosPatchesFrom blk (c + 1) sofIdx sel =
      sosScanPatch (sosPatchesFrom blk c sofIdx sel) c
        (sofIdx c) (sel c / 16) (sel c % 16) := by
  simp [sosPatchesFrom, List.range_succ, List.foldl_append]

theorem sos_patch_length_one (buf : List UInt8) (off v : Nat)
    (h : off + 1 ≤ buf.length) :
    (jbrPatch buf off (encodeLE 1 v)).length = buf.length := by
  simp [jbrPatch, List.length_take, encodeLE_length, List.length_drop]
  omega

theorem sos_scanPatch_length (blk : List UInt8) (c v1 v2 v3 : Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 6) :
    (sosScanPatch blk c v1 v2 v3).length = 3328 := by
  have h1 : (jbrPatch blk (3313 + c) (encodeLE 1 v1)).length = 3328 := by
    rw [sos_patch_length_one]
    · omega
    · rw [hlen]; omega
  have h2 : (jbrPatch (jbrPatch blk (3313 + c) (encodeLE 1 v1)) (3316 + c)
      (encodeLE 1 v2)).length = 3328 := by
    rw [sos_patch_length_one]
    · omega
    · rw [h1]; omega
  dsimp [sosScanPatch]
  rw [sos_patch_length_one]
  · omega
  · rw [h2]; omega

theorem sos_patchesFrom_length (blk : List UInt8) (c : Nat) (sofIdx sel : Nat → Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 7) :
    (sosPatchesFrom blk c sofIdx sel).length = 3328 := by
  induction c with
  | zero => simpa [sosPatchesFrom] using hlen
  | succ c ih =>
      rw [sos_patchesFrom_succ]
      exact sos_scanPatch_length _ c _ _ _ (ih (by omega)) (by omega)

/-- A patch at offset at least 3313 leaves every info-block field below 3313
    untouched. -/
theorem sos_patch_slice (buf bs : List UInt8) (off k n : Nat)
    (h : k + n ≤ off) (hlen : k + n ≤ buf.length) :
    ((jbrPatch buf off bs).drop k).take n = (buf.drop k).take n := by
  rw [jbrPatch, List.drop_append, List.drop_append, List.drop_take]
  have hlen1 : n ≤ (List.take (off - k) (List.drop k buf)).length := by
    simp only [List.length_take, List.length_drop]
    omega
  have hlen2 : n ≤ (List.take (off - k) (List.drop k buf) ++
      List.drop (k - (buf.take off).length) bs).length := by
    simp only [List.length_append]
    omega
  rw [List.take_append_of_le_length hlen2]
  rw [List.take_append_of_le_length hlen1]
  rw [List.take_take]
  have hm : min n (off - k) = n := by omega
  rw [hm]

theorem sos_scanPatch_slice (blk : List UInt8) (c v1 v2 v3 k n : Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 6) (hkn : k + n ≤ 3313) :
    ((sosScanPatch blk c v1 v2 v3).drop k).take n = (blk.drop k).take n := by
  have h1 : (jbrPatch blk (3313 + c) (encodeLE 1 v1)).length = 3328 := by
    rw [sos_patch_length_one]
    · omega
    · rw [hlen]; omega
  have h2 : (jbrPatch (jbrPatch blk (3313 + c) (encodeLE 1 v1)) (3316 + c)
      (encodeLE 1 v2)).length = 3328 := by
    rw [sos_patch_length_one]
    · omega
    · rw [h1]; omega
  dsimp [sosScanPatch]
  calc
    ((jbrPatch (jbrPatch (jbrPatch blk (3313 + c) (encodeLE 1 v1)) (3316 + c) (encodeLE 1 v2))
        (3319 + c) (encodeLE 1 v3)).drop k).take n
        = ((jbrPatch (jbrPatch blk (3313 + c) (encodeLE 1 v1)) (3316 + c)
            (encodeLE 1 v2)).drop k).take n :=
      sos_patch_slice (buf := jbrPatch (jbrPatch blk (3313 + c) (encodeLE 1 v1)) (3316 + c) (encodeLE 1 v2))
        (bs := encodeLE 1 v3) (off := 3319 + c) (k := k) (n := n) (by omega) (by rw [h2]; omega)
    _ = ((jbrPatch blk (3313 + c) (encodeLE 1 v1)).drop k).take n :=
      sos_patch_slice (buf := jbrPatch blk (3313 + c) (encodeLE 1 v1))
        (bs := encodeLE 1 v2) (off := 3316 + c) (k := k) (n := n) (by omega) (by rw [h1]; omega)
    _ = (blk.drop k).take n :=
      sos_patch_slice (buf := blk) (bs := encodeLE 1 v1) (off := 3313 + c) (k := k) (n := n)
        (by omega) (by rw [hlen]; omega)

theorem sos_patchesFrom_slice (blk : List UInt8) (c : Nat) (sofIdx sel : Nat → Nat)
    (hlen : blk.length = 3328) (hc : c ≤ 7) (k n : Nat) (hkn : k + n ≤ 3313) :
    ((sosPatchesFrom blk c sofIdx sel).drop k).take n = (blk.drop k).take n := by
  induction c with
  | zero => simpa [sosPatchesFrom] using hkn
  | succ c ih =>
      rw [sos_patchesFrom_succ]
      rw [sos_scanPatch_slice (blk := sosPatchesFrom blk c sofIdx sel) (c := c)
        (v1 := sofIdx c) (v2 := sel c / 16) (v3 := sel c % 16) (k := k) (n := n)
        (sos_patchesFrom_length blk c sofIdx sel hlen (by omega)) (by omega) hkn]
      exact ih (by omega)

theorem sos_mem_upd_self (m : Mem) (b : Nat) (blk : List UInt8) (h : m b = some blk) :
    m.upd b blk = m := by
  funext b'
  by_cases hb : b' = b
  · subst b'
    simp [Mem.upd, h]
  · simp [Mem.upd, hb]

theorem sos_mem_upd_upd (m : Mem) (b : Nat) (a c : List UInt8) :
    (m.upd b a).upd b c = m.upd b c := by
  funext b'
  by_cases hb : b' = b <;> simp [Mem.upd, hb]

/-- Fuel-indexed scan loop: `c + fuel = nscan`. -/
theorem sos_scan_loop_exs_fuel (s : State) (bd ip off2 : Nat) (d blk : List UInt8)
    (c fuel nscan : Nat) (compId sel sofIdx qIdx : Nat → Nat) (sofIds : List Nat)
    (sofN : Nat)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl2 : s.locals 2 = some (.ptr ip 0))
    (hl3 : s.locals 3 = some (.int sosU64 off2))
    (hl5 : s.locals 5 = some (.int sosU8 nscan))
    (hl7 : s.locals 7 = some (.int sosU8 c))
    (hmD : s.mem bd = some d)
    (hmI : s.mem ip = some (sosPatchesFrom blk c sofIdx sel))
    (hro : s.ro = false) (hbdne : bd ≠ ip)
    (hns8 : nscan < 256) (hnscan7 : nscan ≤ 7) (hcf : c + fuel = nscan)
    (hdlen : d.length < 18446744073709551616) (hblklen : blk.length = 3328)
    (hsl1 : ∀ j, j < nscan → (d.drop (off2 + 1 + j * 2)).take 1 = [(compId j).toUInt8])
    (hsl2 : ∀ j, j < nscan → (d.drop (off2 + 2 + j * 2)).take 1 = [(sel j).toUInt8])
    (hcomp8 : ∀ j, j < nscan → compId j < 256)
    (hsel8 : ∀ j, j < nscan → sel j < 256)
    (haddr1 : ∀ j, j < nscan → off2 + 1 + j * 2 < 18446744073709551616)
    (haddr2 : ∀ j, j < nscan → off2 + 2 + j * 2 < 18446744073709551616)
    (hlenD : ∀ j, j < nscan → off2 + 3 + j * 2 ≤ d.length)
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
    (hQuant : ∀ j, j < nscan → (blk.drop (35 + qIdx j)).take 1 = [(1 : Nat).toUInt8]) :
    ∃ s', ExS Gen.prog s sosScanLoop .normal s' ∧
      s'.locals 7 = some (.int sosU8 nscan) ∧
      s'.mem = s.mem.upd ip (sosPatchesFrom blk nscan sofIdx sel) ∧
      s'.ro = s.ro ∧ s'.locals 0 = s.locals 0 ∧ s'.locals 2 = s.locals 2 ∧
      s'.locals 3 = s.locals 3 ∧ s'.locals 4 = s.locals 4 ∧ s'.locals 5 = s.locals 5 := by
  induction fuel generalizing s c with
  | zero =>
      have hcEq : c = nscan := by omega
      subst c
      have hcond : EvE Gen.prog s sosScanCond (boolVal false) := by
        have hcI : EvE Gen.prog s (.cast sosI32 (.var 7)) (.int sosI32 nscan) :=
          EvE.cast (EvE.var hl7) (sos_cast_u8_i32 nscan hns8)
        have hnI : EvE Gen.prog s (.cast sosI32 (.var 5)) (.int sosI32 nscan) :=
          EvE.cast (EvE.var hl5) (sos_cast_u8_i32 nscan hns8)
        exact EvE.bin hcI hnI (by
          rw [bin_i32_lt]
          simp [toInt_i32_small (by omega : nscan < 2147483648)])
      have hbrk : ExS Gen.prog s (.ite sosScanCond sosScanBody .brk) .brk s :=
        ExS.ite hcond (truthy_boolVal false) ExS.brk
      refine ⟨s, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · dsimp [sosScanLoop]
        exact ExS.loop_brk hbrk
      · exact hl7
      · simpa [sos_mem_upd_self s.mem ip (sosPatchesFrom blk nscan sofIdx sel) hmI]
  | succ fuel ih =>
      have hclt : c < nscan := by omega
      let blkC := sosPatchesFrom blk c sofIdx sel
      have hmIC : s.mem ip = some blkC := hmI
      have hblkC : blkC.length = 3328 := sos_patchesFrom_length blk c sofIdx sel hblklen (by omega)
      have hcntC : (blkC.drop 22).take 1 = [sofN.toUInt8] := by
        dsimp [blkC]
        rw [sos_patchesFrom_slice blk c sofIdx sel hblklen (by omega) 22 1 (by omega)]
        exact hcnt
      have hidsC : ∀ j, j < sofN → (blkC.drop (23 + j)).take 1 = [(sofIds.getD j 0).toUInt8] := by
        intro j hj
        dsimp [blkC]
        rw [sos_patchesFrom_slice blk c sofIdx sel hblklen (by omega) (23 + j) 1 (by omega)]
        exact hids j hj
      have hHuffDC : (blkC.drop (295 + sel c / 16)).take 1 = [(1 : Nat).toUInt8] := by
        dsimp [blkC]
        rw [sos_patchesFrom_slice blk c sofIdx sel hblklen (by omega) (295 + sel c / 16) 1 (by have := htd3 c hclt; omega)]
        exact hHuffD c hclt
      have hHuffAC : (blkC.drop (295 + 4 + sel c % 16)).take 1 = [(1 : Nat).toUInt8] := by
        dsimp [blkC]
        rw [sos_patchesFrom_slice blk c sofIdx sel hblklen (by omega) (295 + 4 + sel c % 16) 1 (by have := hta3 c hclt; omega)]
        exact hHuffA c hclt
      have hQIdxC : (blkC.drop (32 + sofIdx c)).take 1 = [(qIdx c).toUInt8] := by
        dsimp [blkC]
        rw [sos_patchesFrom_slice blk c sofIdx sel hblklen (by omega) (32 + sofIdx c) 1 (by have := hSofIdx c hclt; omega)]
        exact hQIdx c hclt
      have hQuantC : (blkC.drop (35 + qIdx c)).take 1 = [(1 : Nat).toUInt8] := by
        dsimp [blkC]
        rw [sos_patchesFrom_slice blk c sofIdx sel hblklen (by omega) (35 + qIdx c) 1 (by have := hqIdx8 c hclt; omega)]
        exact hQuant c hclt
      have hcond : EvE Gen.prog s sosScanCond (boolVal true) := by
        have hcI : EvE Gen.prog s (.cast sosI32 (.var 7)) (.int sosI32 c) :=
          EvE.cast (EvE.var hl7) (sos_cast_u8_i32 c (by omega))
        have hnI : EvE Gen.prog s (.cast sosI32 (.var 5)) (.int sosI32 nscan) :=
          EvE.cast (EvE.var hl5) (sos_cast_u8_i32 nscan hns8)
        exact EvE.bin hcI hnI (by
          rw [bin_i32_lt]
          simp [toInt_i32_small (by omega : c < 2147483648),
            toInt_i32_small (by omega : nscan < 2147483648), hclt])
      obtain ⟨sB, hbody, hmemB, h9B, h10B, h11B, h12B, h13B,
        h0B, h2B, h3B, h4B, h5B, h7B, hroB⟩ :=
        sos_scan_step_exs s bd ip off2 d blkC c nscan (compId c) (sel c)
          (sofIdx c) (sel c / 16) (sel c % 16) sofN (qIdx c) sofIds
          hl0 hl2 hl3 hl7 hmD hmIC hro hclt hns8 (by omega)
          hdlen hblkC (haddr1 c hclt) (haddr2 c hclt) (hlenD c hclt)
          (hsl1 c hclt) (hsl2 c hclt) (hcomp8 c hclt) (hsel8 c hclt)
          rfl rfl hcntC hsofN8 hidsC hids8 (hFindAt c hclt) (fun j hj => hFindBefore c j hclt hj) 
          (hSofIdx c hclt) (hSofIdx255 c hclt) (htd3 c hclt) (hta3 c hclt)
          hHuffDC hHuffAC hQIdxC (hqIdx8 c hclt) hQuantC
      have hmDB : sB.mem bd = some d := by
        rw [hmemB]
        simp [Mem.upd, hbdne, hmD]
      have hl7B : sB.locals 7 = some (.int sosU8 c) := by
        rw [h7B]
        exact hl7
      have hl5B : sB.locals 5 = some (.int sosU8 nscan) := by
        rw [h5B]
        exact hl5
      have hl3B : sB.locals 3 = some (.int sosU64 off2) := by
        rw [h3B]
        exact hl3
      have hl2B : sB.locals 2 = some (.ptr ip 0) := by
        rw [h2B]
        exact hl2
      have hc1_256 : c + 1 < 256 := by omega
      have hcI32 : evalCast sosI32 (.int sosU8 c) = .ok (.int sosI32 c) :=
        sos_cast_u8_i32 c (by omega)
      have haddE : EvE Gen.prog sB
          (.bin .add (some sosI32) (.cast sosI32 (.var 7)) (.const (.int sosI32 1)))
          (.int sosI32 (c + 1)) := by
        refine EvE.bin (EvE.cast (EvE.var hl7B) hcI32) (EvE.const _) ?_
        have hz : evalBin .add (some sosI32) (.int sosI32 c) (.int sosI32 1) =
            .ok (.int sosI32 (c + 1)) := by
          simpa only [Int.natCast_one] using sos_i32_add_one_u8 c hc1_256
        exact hz
      let sC : State := { sB with locals := sB.locals.upd 7 (.int sosU8 (c + 1)) }
      have hstepC : ExS Gen.prog sB sosScanStep .normal sC := by
        dsimp [sosScanStep]
        exact ExS.set (EvE.cast haddE (sos_cast_i32_u8 (c + 1) hc1_256))
      have hmICnext : sC.mem ip = some (sosPatchesFrom blk (c + 1) sofIdx sel) := by
        change sB.mem ip = some (sosPatchesFrom blk (c + 1) sofIdx sel)
        rw [hmemB, sos_patchesFrom_succ]
        simp [blkC, Mem.upd]
      have hl0C : sC.locals 0 = some (.ptr bd 0) := by
        change sB.locals 0 = some (.ptr bd 0)
        rw [h0B]
        exact hl0
      have hl2C : sC.locals 2 = some (.ptr ip 0) := by
        rw [show sC.locals 2 = sB.locals 2 from rfl]
        exact hl2B
      have hl3C : sC.locals 3 = some (.int sosU64 off2) := by
        rw [show sC.locals 3 = sB.locals 3 from rfl]
        exact hl3B
      have hl5C : sC.locals 5 = some (.int sosU8 nscan) := by
        rw [show sC.locals 5 = sB.locals 5 from rfl]
        exact hl5B
      have hl7C : sC.locals 7 = some (.int sosU8 (c + 1)) := by
        simp [sC, Locals.upd]
      have hroC : sC.ro = false := by
        change sB.ro = false
        rw [hroB]
        exact hro
      have hcf' : (c + 1) + fuel = nscan := by omega
      obtain ⟨sfin, hrest, hl7fin, hmemfin, hrofin, h0fin, h2fin, h3fin, h4fin, h5fin⟩ :=
        ih sC (c + 1) hl0C hl2C hl3C hl5C hl7C hmDB hmICnext hroC hcf'
      have hrofin' : sfin.ro = s.ro := by
        rw [hrofin, hroC, hro]
      refine ⟨sfin, ?_, hl7fin, ?_, hrofin', ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [sosScanLoop]
        exact ExS.loop_next (ExS.ite hcond (truthy_boolVal true) hbody)
          (Or.inl rfl) hstepC hrest
      · rw [hmemfin]
        rw [show sC.mem = sB.mem from rfl, hmemB]
        exact sos_mem_upd_upd s.mem ip _ _
      · rw [h0fin, show sC.locals 0 = sB.locals 0 from rfl, h0B]
      · rw [h2fin, show sC.locals 2 = sB.locals 2 from rfl, h2B]
      · rw [h3fin, show sC.locals 3 = sB.locals 3 from rfl, h3B]
      · rw [h4fin, show sC.locals 4 = sB.locals 4 from rfl, h4B]
      · rw [h5fin, show sC.locals 5 = sB.locals 5 from rfl, h5B]

theorem sos_scan_loop_exs (s : State) (bd ip off2 : Nat) (d blk : List UInt8)
    (c nscan : Nat) (compId sel sofIdx qIdx : Nat → Nat) (sofIds : List Nat)
    (sofN : Nat)
    (hl0 : s.locals 0 = some (.ptr bd 0))
    (hl2 : s.locals 2 = some (.ptr ip 0))
    (hl3 : s.locals 3 = some (.int sosU64 off2))
    (hl5 : s.locals 5 = some (.int sosU8 nscan))
    (hl7 : s.locals 7 = some (.int sosU8 c))
    (hmD : s.mem bd = some d)
    (hmI : s.mem ip = some (sosPatchesFrom blk c sofIdx sel))
    (hro : s.ro = false) (hbdne : bd ≠ ip)
    (hns8 : nscan < 256) (hnscan7 : nscan ≤ 7) (hc : c ≤ nscan)
    (hdlen : d.length < 18446744073709551616) (hblklen : blk.length = 3328)
    (hsl1 : ∀ j, j < nscan → (d.drop (off2 + 1 + j * 2)).take 1 = [(compId j).toUInt8])
    (hsl2 : ∀ j, j < nscan → (d.drop (off2 + 2 + j * 2)).take 1 = [(sel j).toUInt8])
    (hcomp8 : ∀ j, j < nscan → compId j < 256)
    (hsel8 : ∀ j, j < nscan → sel j < 256)
    (haddr1 : ∀ j, j < nscan → off2 + 1 + j * 2 < 18446744073709551616)
    (haddr2 : ∀ j, j < nscan → off2 + 2 + j * 2 < 18446744073709551616)
    (hlenD : ∀ j, j < nscan → off2 + 3 + j * 2 ≤ d.length)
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
    (hQuant : ∀ j, j < nscan → (blk.drop (35 + qIdx j)).take 1 = [(1 : Nat).toUInt8]) :
    ∃ s', ExS Gen.prog s sosScanLoop .normal s' ∧
      s'.locals 7 = some (.int sosU8 nscan) ∧
      s'.mem = s.mem.upd ip (sosPatchesFrom blk nscan sofIdx sel) ∧
      s'.ro = s.ro ∧ s'.locals 0 = s.locals 0 ∧ s'.locals 2 = s.locals 2 ∧
      s'.locals 3 = s.locals 3 ∧ s'.locals 4 = s.locals 4 ∧ s'.locals 5 = s.locals 5 :=
  sos_scan_loop_exs_fuel s bd ip off2 d blk c (nscan - c) nscan compId sel
    sofIdx qIdx sofIds sofN hl0 hl2 hl3 hl5 hl7 hmD hmI hro hbdne
    hns8 hnscan7 (by omega) hdlen hblklen hsl1 hsl2 hcomp8 hsel8 haddr1
    haddr2 hlenD hcnt hsofN8 hids hids8 hFindAt hFindBefore hSofIdx
    hSofIdx255 htd3 hta3 hHuffD hHuffA hQIdx hqIdx8 hQuant

/-- The three concluding stores and `return 0`, with the exact final info block. -/
theorem sos_final_stores_exs (s : State) (ip : Nat) (blk : List UInt8)
    (nscan scanOff : Nat) (sofIdx sel : Nat → Nat)
    (hl2 : s.locals 2 = some (.ptr ip 0))
    (hl5 : s.locals 5 = some (.int sosU8 nscan))
    (hl3 : s.locals 3 = some (.int sosU64 scanOff))
    (hmI : s.mem ip = some (sosPatchesFrom blk nscan sofIdx sel))
    (hro : s.ro = false) (hnscan7 : nscan ≤ 7) (hnscan8 : nscan < 256)
    (hblklen : blk.length = 3328) (hscanOff64 : scanOff < 18446744073709551616) :
    ∃ s', ExS Gen.prog s sosFinalStores (.ret (some (.int sosI32 0))) s' ∧
      s'.mem = s.mem.upd ip (sosFinalBlock blk scanOff nscan sofIdx sel) := by
  let scanned := sosPatchesFrom blk nscan sofIdx sel
  have hlenScanned : scanned.length = 3328 :=
    sos_patchesFrom_length blk nscan sofIdx sel hblklen hnscan7
  have hf3312 : EvE Gen.prog s (.field (.var 2) 3312) (.ptr ip 3312) :=
    sos_field s ip 3312 scanned hl2 hmI (by rw [hlenScanned]; omega)
  let b1 := jbrPatch scanned 3312 (encodeLE 1 nscan)
  let s1 : State := { s with mem := s.mem.upd ip b1 }
  have hs1 : ExS Gen.prog s (.store (.int sosU8) (.field (.var 2) 3312) (.var 5)) .normal s1 := by
    dsimp [s1]
    exact ExS.store hf3312 (EvE.var hl5) hro (by
      dsimp [b1, scanned]
      exact jhStoreU8 hmI (by rw [hlenScanned]; omega) hnscan8)
  have hlen1 : b1.length = 3328 := by
    dsimp [b1]
    rw [sos_patch_length_one]
    · omega
    · rw [hlenScanned]; omega
  have hmI1 : s1.mem ip = some b1 := by
    dsimp [s1, Mem.upd]
    simp [hmI]
  have hl2s1 : s1.locals 2 = some (.ptr ip 0) := by
    rw [show s1.locals 2 = s.locals 2 from rfl]
    exact hl2
  have hl5s1 : s1.locals 5 = some (.int sosU8 nscan) := by
    rw [show s1.locals 5 = s.locals 5 from rfl]
    exact hl5
  have hl3s1 : s1.locals 3 = some (.int sosU64 scanOff) := by
    rw [show s1.locals 3 = s.locals 3 from rfl]
    exact hl3
  have hro1 : s1.ro = false := by
    rw [show s1.ro = s.ro from rfl]
    exact hro
  have hf18 : EvE Gen.prog s1 (.field (.var 2) 18) (.ptr ip 18) :=
    sos_field s1 ip 18 b1 hl2s1 hmI1 (by rw [hlen1]; omega)
  let b2 := jbrPatch b1 18 (encodeLE 1 nscan)
  let s2 : State := { s1 with mem := s1.mem.upd ip b2 }
  have hs2 : ExS Gen.prog s1 (.store (.int sosU8) (.field (.var 2) 18) (.var 5)) .normal s2 := by
    dsimp [s2]
    exact ExS.store hf18 (EvE.var hl5s1) hro1 (by
      dsimp [b2]
      exact jhStoreU8 hmI1 (by rw [hlen1]; omega) hnscan8)
  have hlen2 : b2.length = 3328 := by
    dsimp [b2]
    rw [sos_patch_length_one]
    · omega
    · rw [hlen1]; omega
  have hmI2 : s2.mem ip = some b2 := by
    dsimp [s2, Mem.upd]
    simp [hmI1]
  have hl2s2 : s2.locals 2 = some (.ptr ip 0) := by
    rw [show s2.locals 2 = s1.locals 2 from rfl]
    exact hl2s1
  have hf0 : EvE Gen.prog s2 (.field (.var 2) 0) (.ptr ip 0) :=
    sos_field s2 ip 0 b2 hl2s2 hmI2 (by rw [hlen2]; omega)
  have hro2 : s2.ro = false := by
    rw [show s2.ro = s1.ro from rfl]
    exact hro1
  let b3 := jbrPatch b2 0 (encodeLE 8 scanOff)
  let s3 : State := { s2 with mem := s2.mem.upd ip b3 }
  have hs3 : ExS Gen.prog s2 (.store (.int sosU64) (.field (.var 2) 0) (.var 3)) .normal s3 := by
    dsimp [s3]
    exact ExS.store hf0 (EvE.var hl3s1) hro2 (by
      dsimp [b3]
      exact jhStoreU64 hmI2 (by rw [hlen2]; omega) hscanOff64)
  have hret : ExS Gen.prog s3 (.ret (some (.const (.int sosI32 0))))
      (.ret (some (.int sosI32 0))) s3 := ExS.ret (EvE.const _)
  refine ⟨s3, ?_, ?_⟩
  · dsimp [sosFinalStores]
    exact ExS.seq hs1 (ExS.seq hs2 (ExS.seq hs3 hret))
  · rw [show s3.mem = (s2.mem.upd ip b3) from rfl,
      show s2.mem = (s1.mem.upd ip b2) from rfl,
      show s1.mem = (s.mem.upd ip b1) from rfl]
    rw [sos_mem_upd_upd, sos_mem_upd_upd]
    rfl

end NANO.C.Proofs
