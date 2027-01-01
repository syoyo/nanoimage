/-
  Bridges between the canonical Huffman build `NANO.jpegBuildHuff` and the
  Nat mirror `dhtBuildNat` used by the DHT writer, plus zero-row facts for the
  header info-block slices.
-/
import Mathlib
import NANO.C.Proofs.NiJpegDhtSlices
import NANO.C.Proofs.NiJpegHuffman

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace NANO.C.Proofs
open NANO NANO.C NANO.C.Proofs.StateInv

private theorem jpegBuildHuffGo_zero_eq (bits : List Nat) (i : Nat) (code k : Int)
    (mn mx ptr : List Int) :
    jpegBuildHuffGo bits 0 i code k mn mx ptr = (mn, mx, ptr) := rfl

private theorem jpegBuildHuffGo_succ_eq (bits : List Nat) (n i : Nat) (code k : Int)
    (mn mx ptr : List Int) :
    jpegBuildHuffGo bits (n + 1) i code k mn mx ptr =
      let bb : Int := (bits.getD (i - 1) 0 : Int)
      if bb = 0 then
        jpegBuildHuffGo bits n (i + 1) (code * 2) k (mn.set i 0) (mx.set i 0xFFFF)
          (ptr.set i (-1))
      else
        jpegBuildHuffGo bits n (i + 1) ((code + bb) * 2) (k + bb)
          (mn.set i code) (mx.set i (code + bb - 1)) (ptr.set i k) := rfl

private theorem dhtBuildNat_zero_eq (bits : List Nat) (i code k : Nat)
    (mn mx ptr : List Nat) :
    dhtBuildNat bits 0 i code k mn mx ptr = (mn, mx, ptr) := rfl

private theorem dhtBuildNat_succ_eq (bits : List Nat) (n i code k : Nat)
    (mn mx ptr : List Nat) :
    dhtBuildNat bits (n + 1) i code k mn mx ptr =
      let bb := bits.getD (i - 1) 0
      let r := dhtStepArrays bb code k mn mx ptr i
      dhtBuildNat bits n (i + 1) r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 := rfl

private theorem wrap_i16_neg_one :
    IntTy.wrap (⟨16, true⟩ : IntTy) (-1) = 65535 := by
  decide

private theorem wrap_i16_small (z : Int) (h1 : 0 ≤ z) (h2 : z < 65536) :
    IntTy.wrap (⟨16, true⟩ : IntTy) z = z.toNat := by
  unfold IntTy.wrap
  change (z % (65536 : Int)).toNat = z.toNat
  rw [Int.emod_eq_of_lt h1 h2]

private theorem wrap_i16_nat (n : Nat) (hn : n < 65536) :
    IntTy.wrap (⟨16, true⟩ : IntTy) (n : Int) = n := by
  have h := wrap_i16_small (n : Int) (by omega) (by exact_mod_cast hn)
  simpa using h

private theorem getD_set_zero {α : Type} (l : List α) (i j : Nat)
    (a d : α) (hlen : l.length = 17) (hi : i < 17) (hj : j < 17) :
    (l.set i a).getD j d =
      if j = i then a else l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [List.length_set]; omega)]
  rw [List.getElem?_eq_getElem (by omega)]
  rw [List.getElem_set (by rw [List.length_set]; omega)]
  by_cases hji : j = i
  · subst j
    simp
  · have hij : i ≠ j := by omega
    simp [hji, hij]

private theorem jpegBuildHuffGo_zeroIndex (bits : List Nat) :
    ∀ (n i : Nat) (code k : Int) (mn mx ptr : List Int),
      1 ≤ i →
      (jpegBuildHuffGo bits n i code k mn mx ptr).1.getD 0 0 = mn.getD 0 0 ∧
      (jpegBuildHuffGo bits n i code k mn mx ptr).2.1.getD 0 0 = mx.getD 0 0 ∧
      (jpegBuildHuffGo bits n i code k mn mx ptr).2.2.getD 0 (-1) = ptr.getD 0 (-1) := by
  intro n
  induction n with
  | zero =>
      intro i code k mn mx ptr hi
      rw [jpegBuildHuffGo_zero_eq]
      exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
      intro i code k mn mx ptr hi
      rw [jpegBuildHuffGo_succ_eq]
      dsimp only
      let bb : Int := (bits.getD (i - 1) 0 : Int)
      let bbN : Nat := bits.getD (i - 1) 0
      have hbbN : (bb : Int) = (bbN : Int) := rfl
      have hi0 : i ≠ 0 := by omega
      have hset0 : ∀ (l : List Int) (a d : Int), List.getD (l.set i a) 0 d = l.getD 0 d := by
        intro l a d
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        rw [List.getElem?_set]
        simp [hi0]
      by_cases hbb : bb = 0
      · have hcond : (bits.getD (i - 1) 0 : Int) = 0 := by exact hbb
        rw [if_pos hcond]
        have hset := hset0 mn 0 0
        have hsetx := hset0 mx 0xFFFF 0
        have hsetp := hset0 ptr (-1) (-1)
        have hrec := ih (i + 1) (code * 2) k (mn.set i 0) (mx.set i 0xFFFF)
          (ptr.set i (-1)) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [hrec.1, hset]
        · rw [hrec.2.1, hsetx]
        · rw [hrec.2.2, hsetp]
      · have hcond : ¬ ((bits.getD (i - 1) 0 : Int) = 0) := by exact hbb
        rw [if_neg hcond]
        have hset := hset0 mn code 0
        have hsetx := hset0 mx (code + (bbN : Int) - 1) 0
        have hsetp := hset0 ptr k (-1)
        have hrec := ih (i + 1) ((code + (bbN : Int)) * 2) (k + (bbN : Int))
          (mn.set i code) (mx.set i (code + (bbN : Int) - 1)) (ptr.set i k) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [hrec.1, hset]
        · rw [hrec.2.1, hsetx]
        · rw [hrec.2.2, hsetp]

theorem jpegBuildHuff_zeroIndex (bits vals : List Nat) :
    (jpegBuildHuff bits vals).1.getD 0 0 = 0 ∧
    (jpegBuildHuff bits vals).2.1.getD 0 0 = 0 ∧
    (jpegBuildHuff bits vals).2.2.getD 0 (-1) = 0 := by
  have h := jpegBuildHuffGo_zeroIndex bits 16 1 0 0
    (List.replicate 17 0) (List.replicate 17 0) (List.replicate 17 0) (by omega)
  simp only [jpegBuildHuff]
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1]
    rfl
  · rw [h.2.1]
    rfl
  · rw [h.2.2]
    rfl

theorem huffTables_eq_built {st : JpegSt} {t : Nat}
    (h : st.haveHuff.getD t false = true) :
    huffTables st t =
      jpegBuildHuff (st.huffBits.getD t []) (st.huffVals.getD t []) := by
  unfold huffTables
  rw [if_pos h]

theorem huffTables_zeroIndex (st : JpegSt) (t : Nat) :
    (huffTables st t).1.getD 0 0 = 0 ∧
    (huffTables st t).2.1.getD 0 0 = 0 ∧
    (huffTables st t).2.2.getD 0 (-1) = 0 := by
  unfold huffTables
  split
  · exact jpegBuildHuff_zeroIndex _ _
  · exact ⟨by rfl, by rfl, by rfl⟩

/-! ### Prefix equality between the 16-step and 17-step builds -/

private theorem bridge_step_prefix (bb code k i : Nat) (mn mx ptr : List Nat) (j : Nat)
    (hji : j ≠ i) :
    (dhtStepArrays bb code k mn mx ptr i).2.2.1.getD j 0 = mn.getD j 0 ∧
    (dhtStepArrays bb code k mn mx ptr i).2.2.2.1.getD j 0 = mx.getD j 0 ∧
    (dhtStepArrays bb code k mn mx ptr i).2.2.2.2.getD j 0 = ptr.getD j 0 := by
  have hij : i ≠ j := Ne.symm hji
  by_cases hbb : bb = 0 <;>
    simp [dhtStepArrays, hbb, List.getD_eq_getElem?_getD, List.getElem?_set, hji, hij]

private theorem bridge_build_succ_prefix (bits : List Nat) :
    ∀ (n i code k : Nat) (mn mx ptr : List Nat),
      mn.length = 17 → mx.length = 17 → ptr.length = 17 → i + n ≤ 17 →
      ∀ j, j < i + n →
        (dhtBuildNat bits n i code k mn mx ptr).1.getD j 0 =
          (dhtBuildNat bits (n + 1) i code k mn mx ptr).1.getD j 0 ∧
        (dhtBuildNat bits n i code k mn mx ptr).2.1.getD j 0 =
          (dhtBuildNat bits (n + 1) i code k mn mx ptr).2.1.getD j 0 ∧
        (dhtBuildNat bits n i code k mn mx ptr).2.2.getD j 0 =
          (dhtBuildNat bits (n + 1) i code k mn mx ptr).2.2.getD j 0 := by
  intro n
  induction n with
  | zero =>
      intro i code k mn mx ptr hmn hmx hpt hib j hj
      let bb := bits.getD (i - 1) 0
      let r := dhtStepArrays bb code k mn mx ptr i
      have hji : j ≠ i := by omega
      have hp := bridge_step_prefix bb code k i mn mx ptr j hji
      simpa [dhtBuildNat, bb, r] using ⟨hp.1.symm, hp.2.1.symm, hp.2.2.symm⟩
  | succ n ih =>
      intro i code k mn mx ptr hmn hmx hpt hib j hj
      let bb := bits.getD (i - 1) 0
      let r := dhtStepArrays bb code k mn mx ptr i
      have hi : i < 17 := by omega
      have hih := ih (i + 1) r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
        (by by_cases hbb : bb = 0 <;> simp [r, dhtStepArrays, hbb, hmn])
        (by by_cases hbb : bb = 0 <;> simp [r, dhtStepArrays, hbb, hmx])
        (by by_cases hbb : bb = 0 <;> simp [r, dhtStepArrays, hbb, hpt])
        (by omega) j (by omega)
      simpa [dhtBuildNat, bb, r, Nat.add_assoc] using hih

theorem dhtBuildNat_17_eq_16 (bits : List Nat) (j : Nat) (hj : j ≤ 16) :
    (dhtBuildNat bits 16 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).1.getD j 0 =
      (dhtBuildNat bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).1.getD j 0 ∧
    (dhtBuildNat bits 16 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).2.1.getD j 0 =
      (dhtBuildNat bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).2.1.getD j 0 ∧
    (dhtBuildNat bits 16 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).2.2.getD j 0 =
      (dhtBuildNat bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).2.2.getD j 0 := by
  have hpref := bridge_build_succ_prefix bits 16 1 0 0
    (List.replicate 17 0) (List.replicate 17 0) (List.replicate 17 0)
    rfl rfl rfl (by omega)
  exact hpref j (by omega)

/-! ### Canonical build versus Nat build -/

private theorem jpegBuildHuffGo_dht_aux (bits : List Nat) :
    ∀ (n i code k : Nat) (mnI mxI ptrI : List Int) (mn mx ptr : List Nat),
      1 ≤ i → i + n ≤ 17 →
      dhtBuildValid bits n i code k →
      0 ≤ code → code ≤ 131070 → k ≤ 256 →
      mnI.length = 17 → mxI.length = 17 → ptrI.length = 17 →
      mn.length = 17 → mx.length = 17 → ptr.length = 17 →
      (∀ j, j < 17 →
        mnI.getD j 0 = (mn.getD j 0 : Int) ∧
        mxI.getD j 0 = (mx.getD j 0 : Int) ∧
        IntTy.wrap (⟨16, true⟩ : IntTy) (ptrI.getD j (-1)) = ptr.getD j 0) →
      let rI := jpegBuildHuffGo bits n i (code : Int) (k : Int) mnI mxI ptrI
      let rN := dhtBuildNat bits n i code k mn mx ptr
      ∀ j, j < 17 →
        rI.1.getD j 0 = (rN.1.getD j 0 : Int) ∧
        rI.2.1.getD j 0 = (rN.2.1.getD j 0 : Int) ∧
        IntTy.wrap (⟨16, true⟩ : IntTy) (rI.2.2.getD j (-1)) = rN.2.2.getD j 0 := by
  intro n
  induction n with
  | zero =>
      intro i code k mnI mxI ptrI mn mx ptr hi1 hin hvalid hcode0 hcode16 hk
        hmnI hmxI hptrI hmn hmx hptr hconv
      rw [jpegBuildHuffGo_zero_eq, dhtBuildNat_zero_eq]
      exact hconv
  | succ n ih =>
      intro i code k mnI mxI ptrI mn mx ptr hi1 hin hvalid hcode0 hcode16 hk
        hmnI hmxI hptrI hmn hmx hptr hconv
      rcases hvalid with ⟨hcode16', hk16', hbb256, hsum16, hmul16, hcode2, hk8, hnext⟩
      let bb : Nat := bits.getD (i - 1) 0
      have hbb256' : bb < 256 := by simpa [bb] using hbb256
      have hi17 : i < 17 := by omega
      have hconv17 : ∀ j, j < 17 →
          mnI.getD j 0 = (mn.getD j 0 : Int) ∧
          mxI.getD j 0 = (mx.getD j 0 : Int) ∧
          IntTy.wrap (⟨16, true⟩ : IntTy) (ptrI.getD j (-1)) = ptr.getD j 0 := hconv
      by_cases hbb0 : bb = 0
      · have hbbInt0 : ((bb : Int) = 0) := by exact_mod_cast hbb0
        have hexpI : jpegBuildHuffGo bits (n + 1) i (code : Int) (k : Int) mnI mxI ptrI =
            jpegBuildHuffGo bits n (i + 1) ((code : Int) * 2) (k : Int)
              (mnI.set i 0) (mxI.set i 0xFFFF) (ptrI.set i (-1)) := by
          rw [jpegBuildHuffGo_succ_eq]
          dsimp only
          have hcond : ((bits.getD (i - 1) 0 : Int) = 0) := by simpa [bb] using hbbInt0
          rw [if_pos hcond]
        have hbb0' : bits.getD (i - 1) 0 = 0 := by simpa [bb] using hbb0
        have hexpN : dhtBuildNat bits (n + 1) i code k mn mx ptr =
            dhtBuildNat bits n (i + 1) (code * 2) k
              (mn.set i 0) (mx.set i 65535) (ptr.set i 65535) := by
          rw [dhtBuildNat_succ_eq]
          dsimp only
          simp only [hbb0', if_pos rfl, dhtStepArrays]
          rfl
        have hvnext : dhtBuildValid bits n (i + 1) (code * 2) k := by
          have hnext' := hnext
          change dhtBuildValid bits n (i + 1)
            (if bb = 0 then code * 2 else (code + bb) * 2)
            (if bb = 0 then k else k + bb) at hnext'
          simp only [if_pos hbb0] at hnext'
          exact hnext'
        have hconv' : ∀ j, j < 17 →
            (mnI.set i 0).getD j 0 = ((mn.set i 0).getD j 0 : Int) ∧
            (mxI.set i 0xFFFF).getD j 0 = ((mx.set i 65535).getD j 0 : Int) ∧
            IntTy.wrap (⟨16, true⟩ : IntTy) ((ptrI.set i (-1)).getD j (-1)) =
              (ptr.set i 65535).getD j 0 := by
          intro j hj
          have hI1 := getD_set_zero mnI i j 0 0 hmnI hi17 hj
          have hIx := getD_set_zero mxI i j 0xFFFF 0 hmxI hi17 hj
          have hIp := getD_set_zero ptrI i j (-1) (-1) hptrI hi17 hj
          have hN1 := getD_set_zero mn i j 0 0 hmn hi17 hj
          have hNx := getD_set_zero mx i j 65535 0 hmx hi17 hj
          have hNp := getD_set_zero ptr i j 65535 0 hptr hi17 hj
          have hc := hconv17 j hj
          rw [hI1, hIx, hIp, hN1, hNx, hNp]
          by_cases hji : j = i
          · subst j
            refine ⟨by simp, by simp, ?_⟩
            simp [wrap_i16_neg_one]
          · simp only [if_neg hji]
            exact hc
        have hres := ih (i + 1) (code * 2) k
          (mnI.set i 0) (mxI.set i 0xFFFF) (ptrI.set i (-1))
          (mn.set i 0) (mx.set i 65535) (ptr.set i 65535)
          (by omega) (by omega) hvnext (by omega) hcode2 hk16'
          (by simp [List.length_set, hmnI]) (by simp [List.length_set, hmxI])
          (by simp [List.length_set, hptrI])
          (by simp [List.length_set, hmn]) (by simp [List.length_set, hmx])
          (by simp [List.length_set, hptr]) hconv'
        rw [hexpI, hexpN]
        exact hres
      · have hbbpos : 0 < bb := Nat.pos_of_ne_zero hbb0
        have hbbIntNe : ((bb : Int) ≠ 0) := by exact_mod_cast hbb0
        have hsumGe : 1 ≤ code + bb := by omega
        have hcastCode : ((code * 2 : Nat) : Int) = (code : Int) * 2 := by omega
        have hcastAdd : (((code + bb) * 2 : Nat) : Int) = ((code : Int) + (bb : Int)) * 2 := by omega
        have hcastK : ((k + bb : Nat) : Int) = (k : Int) + (bb : Int) := by omega
        have hcastSub : ((code + bb - 1 : Nat) : Int) = (code : Int) + (bb : Int) - 1 := by omega
        have hexpI : jpegBuildHuffGo bits (n + 1) i (code : Int) (k : Int) mnI mxI ptrI =
            jpegBuildHuffGo bits n (i + 1) (((code : Int) + (bb : Int)) * 2)
              ((k : Int) + (bb : Int)) (mnI.set i (code : Int))
              (mxI.set i ((code : Int) + (bb : Int) - 1)) (ptrI.set i (k : Int)) := by
          rw [jpegBuildHuffGo_succ_eq]
          dsimp only
          have hcond : ¬ ((bits.getD (i - 1) 0 : Int) = 0) := by simpa [bb] using hbbIntNe
          rw [if_neg hcond]
        have hbb0' : bits.getD (i - 1) 0 ≠ 0 := by simpa [bb] using hbb0
        have hexpN : dhtBuildNat bits (n + 1) i code k mn mx ptr =
            dhtBuildNat bits n (i + 1) ((code + bb) * 2) (k + bb)
              (mn.set i code) (mx.set i (code + bb - 1)) (ptr.set i k) := by
          rw [dhtBuildNat_succ_eq]
          dsimp only
          simp only [hbb0', if_neg, not_false_eq_true, dhtStepArrays]
          rfl
        have hvnext : dhtBuildValid bits n (i + 1) ((code + bb) * 2) (k + bb) := by
          have hnext' := hnext
          change dhtBuildValid bits n (i + 1)
            (if bb = 0 then code * 2 else (code + bb) * 2)
            (if bb = 0 then k else k + bb) at hnext'
          simp only [if_neg hbb0] at hnext'
          exact hnext'
        have hconv' : ∀ j, j < 17 →
            (mnI.set i (code : Int)).getD j 0 =
              ((mn.set i code).getD j 0 : Int) ∧
            (mxI.set i ((code : Int) + (bb : Int) - 1)).getD j 0 =
              ((mx.set i (code + bb - 1)).getD j 0 : Int) ∧
            IntTy.wrap (⟨16, true⟩ : IntTy) ((ptrI.set i (k : Int)).getD j (-1)) =
              (ptr.set i k).getD j 0 := by
          intro j hj
          have hI1 := getD_set_zero mnI i j (code : Int) 0 hmnI hi17 hj
          have hIx := getD_set_zero mxI i j ((code : Int) + (bb : Int) - 1) 0 hmxI hi17 hj
          have hIp := getD_set_zero ptrI i j (k : Int) (-1) hptrI hi17 hj
          have hN1 := getD_set_zero mn i j code 0 hmn hi17 hj
          have hNx := getD_set_zero mx i j (code + bb - 1) 0 hmx hi17 hj
          have hNp := getD_set_zero ptr i j k 0 hptr hi17 hj
          have hc := hconv17 j hj
          rw [hI1, hIx, hIp, hN1, hNx, hNp]
          by_cases hji : j = i
          · subst j
            refine ⟨by simp, by simp [hcastSub], ?_⟩
            simp [wrap_i16_nat k (by omega)]
          · simp only [if_neg hji]
            exact hc
        have hres := ih (i + 1) ((code + bb) * 2) (k + bb)
          (mnI.set i (code : Int))
          (mxI.set i ((code : Int) + (bb : Int) - 1))
          (ptrI.set i (k : Int))
          (mn.set i code) (mx.set i (code + bb - 1)) (ptr.set i k)
          (by omega) (by omega) hvnext (by omega) hmul16 hk8
          (by simp [List.length_set, hmnI]) (by simp [List.length_set, hmxI])
          (by simp [List.length_set, hptrI])
          (by simp [List.length_set, hmn]) (by simp [List.length_set, hmx])
          (by simp [List.length_set, hptr]) hconv'
        rw [hexpI, hexpN]
        exact hres

theorem jpegBuildHuff_dht_16 (bits vals : List Nat)
    (hvalid : dhtBuildValid bits 16 1 0 0) :
    ∀ j, j < 17 →
      (jpegBuildHuff bits vals).1.getD j 0 =
        ((dhtBuildNat bits 16 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
          (List.replicate 17 0)).1.getD j 0 : Int) ∧
      (jpegBuildHuff bits vals).2.1.getD j 0 =
        ((dhtBuildNat bits 16 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
          (List.replicate 17 0)).2.1.getD j 0 : Int) ∧
      IntTy.wrap (⟨16, true⟩ : IntTy) ((jpegBuildHuff bits vals).2.2.getD j (-1)) =
        (dhtBuildNat bits 16 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
          (List.replicate 17 0)).2.2.getD j 0 := by
  have hconv : ∀ j, j < 17 →
      (List.replicate 17 (0 : Int)).getD j 0 =
        ((List.replicate 17 (0 : Nat)).getD j 0 : Int) ∧
      (List.replicate 17 (0 : Int)).getD j 0 =
        ((List.replicate 17 (0 : Nat)).getD j 0 : Int) ∧
      IntTy.wrap (⟨16, true⟩ : IntTy)
          ((List.replicate 17 (0 : Int)).getD j (-1)) =
        (List.replicate 17 (0 : Nat)).getD j 0 := by
    intro j hj
    have hI0 : (List.replicate 17 (0 : Int)).getD j 0 = 0 :=
      getD_replicate_lt 17 j 0 0 hj
    have hN0 : (List.replicate 17 (0 : Nat)).getD j 0 = 0 :=
      getD_replicate_lt 17 j 0 0 hj
    have hIp : (List.replicate 17 (0 : Int)).getD j (-1) = 0 :=
      getD_replicate_lt 17 j 0 (-1) hj
    refine ⟨by rw [hI0, hN0]; rfl, by rw [hI0, hN0]; rfl, ?_⟩
    rw [hIp, hN0]
    decide
  have hcode16 : 0 ≤ (0 : Nat) := by omega
  have hres := jpegBuildHuffGo_dht_aux bits 16 1 0 0
    (List.replicate 17 0) (List.replicate 17 0) (List.replicate 17 0)
    (List.replicate 17 0) (List.replicate 17 0) (List.replicate 17 0)
    (by omega) (by omega) hvalid (by omega) (by omega) (by omega)
    rfl rfl rfl rfl rfl rfl hconv
  rw [jpegBuildHuff]
  exact hres

private theorem dhtBuildNat_bounds_aux (bits : List Nat) :
    ∀ (n i code k : Nat) (mn mx ptr : List Nat),
      1 ≤ i → i + n ≤ 17 →
      dhtBuildValid bits n i code k →
      mn.length = 17 → mx.length = 17 → ptr.length = 17 →
      (∀ j, j < 17 →
        mn.getD j 0 < 65536 ∧ mx.getD j 0 < 65536 ∧ ptr.getD j 0 < 65536) →
      let r := dhtBuildNat bits n i code k mn mx ptr
      ∀ j, j < 17 →
        r.1.getD j 0 < 65536 ∧ r.2.1.getD j 0 < 65536 ∧ r.2.2.getD j 0 < 65536 := by
  intro n
  induction n with
  | zero =>
      intro i code k mn mx ptr hi1 hin hvalid hmn hmx hptr hbounds
      simpa [dhtBuildNat_zero_eq] using hbounds
  | succ n ih =>
      intro i code k mn mx ptr hi1 hin hvalid hmn hmx hptr hbounds
      rcases hvalid with ⟨hcode16, hk16, hbb256, hsum16, hmul16, hcode2, hk8, hnext⟩
      let bb : Nat := bits.getD (i - 1) 0
      have hbb256' : bb < 256 := by simpa [bb] using hbb256
      have hi17 : i < 17 := by omega
      by_cases hbb0 : bb = 0
      · have hbb0' : bits.getD (i - 1) 0 = 0 := by simpa [bb] using hbb0
        have hnext' := hnext
        change dhtBuildValid bits n (i + 1)
          (if bb = 0 then code * 2 else (code + bb) * 2)
          (if bb = 0 then k else k + bb) at hnext'
        simp only [if_pos hbb0] at hnext'
        have hexpN : dhtBuildNat bits (n + 1) i code k mn mx ptr =
            dhtBuildNat bits n (i + 1) (code * 2) k
              (mn.set i 0) (mx.set i 65535) (ptr.set i 65535) := by
          rw [dhtBuildNat_succ_eq]
          dsimp only
          simp only [hbb0', if_pos rfl, dhtStepArrays]
          rfl
        have hbounds' : ∀ j, j < 17 →
            (mn.set i 0).getD j 0 < 65536 ∧
            (mx.set i 65535).getD j 0 < 65536 ∧
            (ptr.set i 65535).getD j 0 < 65536 := by
          intro j hj
          have hI1 := getD_set_zero mn i j 0 0 hmn hi17 hj
          have hIx := getD_set_zero mx i j 65535 0 hmx hi17 hj
          have hIp := getD_set_zero ptr i j 65535 0 hptr hi17 hj
          rw [hI1, hIx, hIp]
          by_cases hji : j = i
          · subst j
            simp only [if_pos rfl, ↓reduceIte]
            simp
          · simp only [if_neg hji]
            exact hbounds j hj
        have hres := ih (i + 1) (code * 2) k
          (mn.set i 0) (mx.set i 65535) (ptr.set i 65535)
          (by omega) (by omega) hnext'
          (by rw [List.length_set]; exact hmn)
          (by rw [List.length_set]; exact hmx)
          (by rw [List.length_set]; exact hptr) hbounds'
        rw [hexpN]
        exact hres
      · have hbbpos : 0 < bb := Nat.pos_of_ne_zero hbb0
        have hbbIntNe : ((bb : Int) ≠ 0) := by exact_mod_cast hbb0
        have hcastSub : ((code + bb - 1 : Nat) : Int) =
            (code : Int) + (bb : Int) - 1 := by omega
        have hbb0' : bits.getD (i - 1) 0 ≠ 0 := by simpa [bb] using hbb0
        have hnext' := hnext
        change dhtBuildValid bits n (i + 1)
          (if bb = 0 then code * 2 else (code + bb) * 2)
          (if bb = 0 then k else k + bb) at hnext'
        simp only [if_neg hbb0] at hnext'
        have hexpN : dhtBuildNat bits (n + 1) i code k mn mx ptr =
            dhtBuildNat bits n (i + 1) ((code + bb) * 2) (k + bb)
              (mn.set i code) (mx.set i (code + bb - 1)) (ptr.set i k) := by
          rw [dhtBuildNat_succ_eq]
          dsimp only
          simp only [hbb0', if_neg, not_false_eq_true, dhtStepArrays]
          rfl
        have hbounds' : ∀ j, j < 17 →
            (mn.set i code).getD j 0 < 65536 ∧
            (mx.set i (code + bb - 1)).getD j 0 < 65536 ∧
            (ptr.set i k).getD j 0 < 65536 := by
          intro j hj
          have hI1 := getD_set_zero mn i j code 0 hmn hi17 hj
          have hIx := getD_set_zero mx i j (code + bb - 1) 0 hmx hi17 hj
          have hIp := getD_set_zero ptr i j k 0 hptr hi17 hj
          rw [hI1, hIx, hIp]
          by_cases hji : j = i
          · subst j
            simp only [if_pos rfl, ↓reduceIte]
            refine ⟨by omega, by omega, by omega⟩
          · simp only [if_neg hji]
            exact hbounds j hj
        have hres := ih (i + 1) ((code + bb) * 2) (k + bb)
          (mn.set i code) (mx.set i (code + bb - 1)) (ptr.set i k)
          (by omega) (by omega) hnext'
          (by rw [List.length_set]; exact hmn)
          (by rw [List.length_set]; exact hmx)
          (by rw [List.length_set]; exact hptr) hbounds'
        rw [hexpN]
        exact hres

theorem dhtBuildNat_bounds_16 (bits : List Nat)
    (hvalid : dhtBuildValid bits 16 1 0 0) (j : Nat) (hj : j < 17) :
    (dhtBuildNat bits 16 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).1.getD j 0 < 65536 ∧
    (dhtBuildNat bits 16 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).2.1.getD j 0 < 65536 ∧
    (dhtBuildNat bits 16 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).2.2.getD j 0 < 65536 := by
  have hb : ∀ i, i < 17 →
      (List.replicate 17 (0 : Nat)).getD i 0 < 65536 ∧
      (List.replicate 17 (0 : Nat)).getD i 0 < 65536 ∧
      (List.replicate 17 (0 : Nat)).getD i 0 < 65536 := by
    intro i hi
    have hz : (List.replicate 17 (0 : Nat)).getD i 0 = 0 :=
      getD_replicate_lt 17 i 0 0 hi
    rw [hz]
    decide
  exact dhtBuildNat_bounds_aux bits 16 1 0 0
    (List.replicate 17 0) (List.replicate 17 0) (List.replicate 17 0)
    (by omega) (by omega) hvalid rfl rfl rfl hb j hj

theorem dhtBuildNat_bounds_17 (bits : List Nat)
    (hvalid : dhtBuildValid bits 16 1 0 0) (j : Nat) (hj : j ≤ 16) :
    (dhtBuildNat bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).1.getD j 0 < 65536 ∧
    (dhtBuildNat bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).2.1.getD j 0 < 65536 ∧
    (dhtBuildNat bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).2.2.getD j 0 < 65536 := by
  have h16 := dhtBuildNat_bounds_16 bits hvalid j (by omega)
  have hp := dhtBuildNat_17_eq_16 bits j hj
  rw [← hp.1, ← hp.2.1, ← hp.2.2]
  exact h16

theorem jpegBuildHuff_dht_17 (bits vals : List Nat)
    (hvalid : dhtBuildValid bits 16 1 0 0) (j : Nat) (hj : j ≤ 16) :
    (jpegBuildHuff bits vals).1.getD j 0 =
      ((dhtBuildNat bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).1.getD j 0 : Int) ∧
    (jpegBuildHuff bits vals).2.1.getD j 0 =
      ((dhtBuildNat bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).2.1.getD j 0 : Int) ∧
    IntTy.wrap (⟨16, true⟩ : IntTy) ((jpegBuildHuff bits vals).2.2.getD j (-1)) =
      (dhtBuildNat bits 17 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
        (List.replicate 17 0)).2.2.getD j 0 := by
  have h16 := jpegBuildHuff_dht_16 bits vals hvalid j (by omega)
  have hp := dhtBuildNat_17_eq_16 bits j hj
  refine ⟨?_, ?_, ?_⟩
  · rw [h16.1, hp.1]
  · rw [h16.2.1, hp.2.1]
  · rw [h16.2.2, hp.2.2]


/-! ### Algebraic properties of the canonical build -/

private def bitsSumFrom (bits : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, p => bits.getD p 0 + bitsSumFrom bits n (p + 1)

private theorem bitsSumFrom_cons_succ (x : Nat) (xs : List Nat) (n p : Nat) :
    bitsSumFrom (x :: xs) n (p + 1) = bitsSumFrom xs n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      show (x :: xs).getD (p + 1) 0 + bitsSumFrom (x :: xs) n ((p + 1) + 1) =
        bitsSumFrom xs (n + 1) p
      rw [List.getD_cons_succ]
      show xs.getD p 0 + bitsSumFrom (x :: xs) n ((p + 1) + 1) =
        xs.getD p 0 + bitsSumFrom xs n (p + 1)
      rw [ih (p + 1)]

private theorem foldl_add_eq_bitsSumFrom (l : List Nat) (acc : Nat) :
    l.foldl (fun a b => a + b) acc = acc + bitsSumFrom l l.length 0 := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      rw [List.foldl_cons, ih]
      have hcs : bitsSumFrom (x :: xs) xs.length 1 = bitsSumFrom xs xs.length 0 := by
        simpa using bitsSumFrom_cons_succ x xs xs.length 0
      have hlen : (x :: xs).length = xs.length + 1 := rfl
      rw [hlen]
      have h0 : bitsSumFrom (x :: xs) (xs.length + 1) 0 =
          (x :: xs).getD 0 0 + bitsSumFrom (x :: xs) xs.length 1 := rfl
      rw [h0, hcs]
      change (acc + x) + bitsSumFrom xs xs.length 0 =
        acc + (x + bitsSumFrom xs xs.length 0)
      rw [Nat.add_assoc]

private theorem dhtBuildNat_props (bits : List Nat) :
    ∀ (n i code k : Nat) (mn mx ptr : List Nat) (total : Nat),
      1 ≤ i → i + n ≤ 17 →
      dhtBuildValid bits n i code k →
      mn.length = 17 → mx.length = 17 → ptr.length = 17 →
      0 < total →
      k + bitsSumFrom bits n (i - 1) ≤ total →
      (∀ j, j < 17 →
        mn.getD j 0 ≤ mx.getD j 0 ∧
        mn.getD j 0 < 65536 ∧ mx.getD j 0 < 65536 ∧
        (ptr.getD j 0 = 65535 ∨
          (ptr.getD j 0 ≤ 256 ∧
            ptr.getD j 0 + (mx.getD j 0 - mn.getD j 0) < total))) →
      let r := dhtBuildNat bits n i code k mn mx ptr
      ∀ j, j < 17 →
        r.1.getD j 0 ≤ r.2.1.getD j 0 ∧
        r.1.getD j 0 < 65536 ∧ r.2.1.getD j 0 < 65536 ∧
        (r.2.2.getD j 0 = 65535 ∨
          (r.2.2.getD j 0 ≤ 256 ∧
            r.2.2.getD j 0 + (r.2.1.getD j 0 - r.1.getD j 0) < total)) := by
  intro n
  induction n with
  | zero =>
      intro i code k mn mx ptr total hi hin hv hmn hmx hptr hpos hbound hcur
      simpa [dhtBuildNat_zero_eq] using hcur
  | succ n ih =>
      intro i code k mn mx ptr total hi hin hv hmn hmx hptr hpos hbound hcur
      rcases hv with ⟨hc16, hk256, hbb256, hcb, hcb2, hc2, hkb, hnext⟩
      let bb : Nat := bits.getD (i - 1) 0
      have hbb256' : bb < 256 := by simpa [bb] using hbb256
      have hi17 : i < 17 := by omega
      have hstep : bitsSumFrom bits (n + 1) (i - 1) =
          bb + bitsSumFrom bits n i := by
        show bits.getD (i - 1) 0 + bitsSumFrom bits n ((i - 1) + 1) =
          bb + bitsSumFrom bits n i
        rw [Nat.sub_add_cancel hi]
      have hbound' : k + bb + bitsSumFrom bits n i ≤ total := by omega
      have hnext' := hnext
      change dhtBuildValid bits n (i + 1)
        (if bb = 0 then code * 2 else (code + bb) * 2)
        (if bb = 0 then k else k + bb) at hnext'
      by_cases hbb0 : bb = 0
      · have hbb0' : bits.getD (i - 1) 0 = 0 := by simpa [bb] using hbb0
        simp only [if_pos hbb0] at hnext'
        have hexpN : dhtBuildNat bits (n + 1) i code k mn mx ptr =
            dhtBuildNat bits n (i + 1) (code * 2) k
              (mn.set i 0) (mx.set i 65535) (ptr.set i 65535) := by
          rw [dhtBuildNat_succ_eq]
          dsimp only
          simp only [hbb0', if_pos rfl, dhtStepArrays]
          rfl
        have hcur' : ∀ j, j < 17 →
            (mn.set i 0).getD j 0 ≤ (mx.set i 65535).getD j 0 ∧
            (mn.set i 0).getD j 0 < 65536 ∧
            (mx.set i 65535).getD j 0 < 65536 ∧
            ((ptr.set i 65535).getD j 0 = 65535 ∨
              ((ptr.set i 65535).getD j 0 ≤ 256 ∧
                (ptr.set i 65535).getD j 0 +
                  ((mx.set i 65535).getD j 0 - (mn.set i 0).getD j 0) < total)) := by
          intro j hj
          have hI1 := getD_set_zero mn i j 0 0 hmn hi17 hj
          have hIx := getD_set_zero mx i j 65535 0 hmx hi17 hj
          have hIp := getD_set_zero ptr i j 65535 0 hptr hi17 hj
          rw [hI1, hIx, hIp]
          by_cases hji : j = i
          · subst j
            simp
          · simp only [if_neg hji]
            exact hcur j hj
        have hbnd' : k + bitsSumFrom bits n ((i + 1) - 1) ≤ total := by
          have h1 : (i + 1) - 1 = i := by omega
          rw [h1]
          omega
        have hres := ih (i + 1) (code * 2) k
          (mn.set i 0) (mx.set i 65535) (ptr.set i 65535) total
          (by omega) (by omega) hnext'
          (by rw [List.length_set]; exact hmn)
          (by rw [List.length_set]; exact hmx)
          (by rw [List.length_set]; exact hptr) hpos hbnd' hcur'
        rw [hexpN]
        exact hres
      · have hbbpos : 0 < bb := Nat.pos_of_ne_zero hbb0
        have hbb0' : bits.getD (i - 1) 0 ≠ 0 := by simpa [bb] using hbb0
        simp only [if_neg hbb0] at hnext'
        have hexpN : dhtBuildNat bits (n + 1) i code k mn mx ptr =
            dhtBuildNat bits n (i + 1) ((code + bb) * 2) (k + bb)
              (mn.set i code) (mx.set i (code + bb - 1)) (ptr.set i k) := by
          rw [dhtBuildNat_succ_eq]
          dsimp only
          simp only [hbb0', if_neg, not_false_eq_true, dhtStepArrays]
          rfl
        have hsub : (code + bb - 1) - code = bb - 1 := by omega
        have hidxlt : k + ((code + bb - 1) - code) < total := by
          rw [hsub]
          omega
        have hcur' : ∀ j, j < 17 →
            (mn.set i code).getD j 0 ≤ (mx.set i (code + bb - 1)).getD j 0 ∧
            (mn.set i code).getD j 0 < 65536 ∧
            (mx.set i (code + bb - 1)).getD j 0 < 65536 ∧
            ((ptr.set i k).getD j 0 = 65535 ∨
              ((ptr.set i k).getD j 0 ≤ 256 ∧
                (ptr.set i k).getD j 0 +
                  ((mx.set i (code + bb - 1)).getD j 0 - (mn.set i code).getD j 0) < total)) := by
          intro j hj
          have hI1 := getD_set_zero mn i j code 0 hmn hi17 hj
          have hIx := getD_set_zero mx i j (code + bb - 1) 0 hmx hi17 hj
          have hIp := getD_set_zero ptr i j k 0 hptr hi17 hj
          rw [hI1, hIx, hIp]
          by_cases hji : j = i
          · subst j
            simp only [if_pos rfl, ↓reduceIte]
            refine ⟨by omega, by omega, by omega, Or.inr ⟨by omega, ?_⟩⟩
            rw [hsub]
            omega
          · simp only [if_neg hji]
            exact hcur j hj
        have hbnd' : (k + bb) + bitsSumFrom bits n ((i + 1) - 1) ≤ total := by
          have h1 : (i + 1) - 1 = i := by omega
          rw [h1]
          omega
        have hres := ih (i + 1) ((code + bb) * 2) (k + bb)
          (mn.set i code) (mx.set i (code + bb - 1)) (ptr.set i k) total
          (by omega) (by omega) hnext'
          (by rw [List.length_set]; exact hmn)
          (by rw [List.length_set]; exact hmx)
          (by rw [List.length_set]; exact hptr) hpos hbnd' hcur'
        rw [hexpN]
        exact hres



private theorem jpegBuildHuffGo_ptr_range (bits : List Nat) :
    ∀ (n i code k : Nat) (mnI mxI ptrI : List Int),
      1 ≤ i → i + n ≤ 17 →
      bitsSumFrom bits n (i - 1) + k ≤ 256 →
      ptrI.length = 17 →
      (∀ j, j < 17 → -1 ≤ ptrI.getD j (-1) ∧ ptrI.getD j (-1) ≤ 256) →
      let r := jpegBuildHuffGo bits n i (code : Int) (k : Int) mnI mxI ptrI
      ∀ j, j < 17 → -1 ≤ r.2.2.getD j (-1) ∧ r.2.2.getD j (-1) ≤ 256 := by
  intro n
  induction n with
  | zero =>
      intro i code k mnI mxI ptrI hi hin hbound hlen hcur
      simpa [jpegBuildHuffGo_zero_eq] using hcur
  | succ n ih =>
      intro i code k mnI mxI ptrI hi hin hbound hlen hcur
      let bb : Nat := bits.getD (i - 1) 0
      have hi17 : i < 17 := by omega
      have hstep : bitsSumFrom bits (n + 1) (i - 1) =
          bb + bitsSumFrom bits n i := by
        show bits.getD (i - 1) 0 + bitsSumFrom bits n ((i - 1) + 1) =
          bb + bitsSumFrom bits n i
        rw [Nat.sub_add_cancel hi]
      have hboundNext : bitsSumFrom bits n i +
          (if bb = 0 then k else k + bb) ≤ 256 := by
        split_ifs <;> omega
      by_cases hbb0 : bb = 0
      · have hbbInt0 : ((bb : Int) = 0) := by exact_mod_cast hbb0
        have hexpI : jpegBuildHuffGo bits (n + 1) i (code : Int) (k : Int) mnI mxI ptrI =
            jpegBuildHuffGo bits n (i + 1) ((code : Int) * 2) (k : Int)
              (mnI.set i 0) (mxI.set i 0xFFFF) (ptrI.set i (-1)) := by
          rw [jpegBuildHuffGo_succ_eq]
          dsimp only
          have hcond : ((bits.getD (i - 1) 0 : Int) = 0) := by simpa [bb] using hbbInt0
          rw [if_pos hcond]
        have hcur' : ∀ j, j < 17 →
            -1 ≤ (ptrI.set i (-1)).getD j (-1) ∧
            (ptrI.set i (-1)).getD j (-1) ≤ 256 := by
          intro j hj
          have hIp := getD_set_zero ptrI i j (-1) (-1) hlen hi17 hj
          rw [hIp]
          by_cases hji : j = i
          · subst j
            simp
          · simp only [if_neg hji]
            exact hcur j hj
        have hbnd' : bitsSumFrom bits n ((i + 1) - 1) + k ≤ 256 := by
          have h1 : (i + 1) - 1 = i := by omega
          rw [h1]
          omega
        have hres := ih (i + 1) (code * 2) k
          (mnI.set i 0) (mxI.set i 0xFFFF) (ptrI.set i (-1))
          (by omega) (by omega) hbnd' (by rw [List.length_set]; exact hlen) hcur'
        rw [hexpI]
        exact hres
      · have hbbpos : 0 < bb := Nat.pos_of_ne_zero hbb0
        have hbbIntNe : ((bb : Int) ≠ 0) := by exact_mod_cast hbb0
        have hcastAdd : (((code + bb) * 2 : Nat) : Int) =
            ((code : Int) + (bb : Int)) * 2 := by omega
        have hcastK : ((k + bb : Nat) : Int) = (k : Int) + (bb : Int) := by omega
        have hcastSub : ((code + bb - 1 : Nat) : Int) =
            (code : Int) + (bb : Int) - 1 := by omega
        have hexpI : jpegBuildHuffGo bits (n + 1) i (code : Int) (k : Int) mnI mxI ptrI =
            jpegBuildHuffGo bits n (i + 1) (((code + bb) * 2 : Nat) : Int)
              ((k + bb : Nat) : Int) (mnI.set i (code : Int))
              (mxI.set i ((code + bb - 1 : Nat) : Int)) (ptrI.set i (k : Int)) := by
          rw [jpegBuildHuffGo_succ_eq]
          dsimp only
          have hcond : ¬ ((bits.getD (i - 1) 0 : Int) = 0) := by simpa [bb] using hbbIntNe
          rw [if_neg hcond, ← hcastAdd, ← hcastK, hcastSub]
        have hk256 : k ≤ 256 := by omega
        have hcur' : ∀ j, j < 17 →
            -1 ≤ (ptrI.set i (k : Int)).getD j (-1) ∧
            (ptrI.set i (k : Int)).getD j (-1) ≤ 256 := by
          intro j hj
          have hIp := getD_set_zero ptrI i j (k : Int) (-1) hlen hi17 hj
          rw [hIp]
          by_cases hji : j = i
          · subst j
            simp only [if_pos rfl, ↓reduceIte]
            constructor <;> omega
          · simp only [if_neg hji]
            exact hcur j hj
        have hbnd' : bitsSumFrom bits n ((i + 1) - 1) + (k + bb) ≤ 256 := by
          have h1 : (i + 1) - 1 = i := by omega
          rw [h1]
          omega
        have hres := ih (i + 1) ((code + bb) * 2) (k + bb)
          (mnI.set i (code : Int)) (mxI.set i ((code + bb - 1 : Nat) : Int))
          (ptrI.set i (k : Int))
          (by omega) (by omega) hbnd'
          (by rw [List.length_set]; exact hlen) hcur'
        rw [hexpI]
        exact hres



private theorem huffWrap_i16_lt (z : Int) :
    IntTy.wrap (⟨16, true⟩ : IntTy) z < 65536 := by
  unfold IntTy.wrap
  change (z % (65536 : Int)).toNat < 65536
  have h1 : 0 ≤ z % (65536 : Int) := Int.emod_nonneg z (by norm_num)
  have h2 : z % (65536 : Int) < 65536 := Int.emod_lt_of_pos z (by norm_num)
  omega

private theorem huffBridge_slice1_of_byteAt (blk : List UInt8) (i v : Nat)
    (hi : i < blk.length) (hv : v < 256) (hb : byteAt blk i = v) :
    (blk.drop i).take 1 = [v.toUInt8] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]
    omega
  · intro j hj hj'
    have hj0 : j = 0 := by
      have hlenR : [v.toUInt8].length = 1 := by simp
      omega
    subst j
    have hget : ((blk.drop i).take 1).getD 0 0 = blk.getD i 0 :=
      getD_drop_take blk i 1 0 (by omega)
    have hlen1 : ((blk.drop i).take 1).length = 1 := by
      simp [List.length_take, List.length_drop]
      omega
    have hElem : ((blk.drop i).take 1)[0] = ((blk.drop i).take 1).getD 0 0 := by
      simp [List.getD_eq_getElem?_getD, hlen1]
    rw [hElem, hget]
    apply UInt8.ext
    unfold byteAt at hb
    simpa [Nat.toUInt8, Nat.mod_eq_of_lt hv] using hb

private theorem huffBridge_load_u8_at (m : Mem) (b off v : Nat) (blk : List UInt8)
    (hm : m b = some blk) (ho : off + 1 ≤ blk.length)
    (hs : (blk.drop off).take 1 = encodeLE 1 v) (hv : v < 256) :
    load m (.int IntTy.u8) (.ptr b off) =
      .ok (.int IntTy.u8 v) := by
  simp only [load]
  change Res.bind (readBytes m b off 1) (fun bs => Res.ok (Val.int (⟨8, false⟩ : IntTy) (decodeLE bs))) =
    Res.ok (Val.int (⟨8, false⟩ : IntTy) v)
  unfold readBytes
  rw [hm]
  change Res.bind (if off + 1 ≤ blk.length then Res.ok ((blk.drop off).take 1) else Res.ub)
    (fun bs => Res.ok (Val.int (⟨8, false⟩ : IntTy) (decodeLE bs))) =
    Res.ok (Val.int (⟨8, false⟩ : IntTy) v)
  rw [if_pos ho]
  simp
  rw [hs]
  simp [decodeLE_encodeLE, Nat.mod_eq_of_lt hv]

private theorem huffBridge_load_u16_ty (m : Mem) (b off v : Nat) (blk : List UInt8)
    (ty : IntTy) (hm : m b = some blk) (ho : off + 2 ≤ blk.length)
    (hs : (blk.drop off).take 2 = encodeLE 2 v) (hv : v < 65536)
    (hty : ty.bytes = 2) :
    load m (.int ty) (.ptr b off) = .ok (Val.int ty v) := by
  simp only [load]
  change Res.bind (readBytes m b off (Ty.int ty).size)
    (fun bs => Res.ok (Val.int ty (decodeLE bs))) = Res.ok (Val.int ty v)
  rw [show (Ty.int ty).size = 2 from hty]
  unfold readBytes
  rw [hm]
  change Res.bind (if off + 2 ≤ blk.length then Res.ok ((blk.drop off).take 2) else Res.ub)
    (fun bs => Res.ok (Val.int ty (decodeLE bs))) = Res.ok (Val.int ty v)
  rw [if_pos ho]
  simp
  rw [hs]
  simp [decodeLE_encodeLE, Nat.mod_eq_of_lt hv]

private theorem jpegBuildHuff_algebra (bits vals : List Nat)
    (hbitsLen : bits.length = 16)
    (hvalid : dhtBuildValid bits 16 1 0 0)
    (hsum : bits.foldl (fun a b => a + b) 0 = vals.length)
    (hvalsLen256 : vals.length ≤ 256)
    (hpos : 0 < vals.length) :
    (∀ j, j ≤ 16 → 0 ≤ (jpegBuildHuff bits vals).1.getD j 0 ∧
      (jpegBuildHuff bits vals).1.getD j 0 < 65536) ∧
    (∀ j, j ≤ 16 → 0 ≤ (jpegBuildHuff bits vals).2.1.getD j 0 ∧
      (jpegBuildHuff bits vals).2.1.getD j 0 < 65536) ∧
    (∀ j, j ≤ 16 → -32768 ≤ (jpegBuildHuff bits vals).2.2.getD j (-1) ∧
      (jpegBuildHuff bits vals).2.2.getD j (-1) ≤ 32767) ∧
    (∀ i, i ≤ 16 → 0 ≤ (jpegBuildHuff bits vals).2.2.getD i (-1) →
      (((jpegBuildHuff bits vals).2.2.getD i (-1) +
        ((jpegBuildHuff bits vals).2.1.getD i 0 -
          (jpegBuildHuff bits vals).1.getD i 0)).toNat) < vals.length) := by
  have hsumSF : bitsSumFrom bits 16 0 = vals.length := by
    have h := foldl_add_eq_bitsSumFrom bits 0
    rw [hbitsLen] at h
    omega
  have hbound : 0 + bitsSumFrom bits 16 (1 - 1) ≤ vals.length := by
    have h : (1 - 1 : Nat) = 0 := by omega
    rw [h]
    omega
  have hlen17 : (List.replicate 17 (0 : Nat)).length = 17 := by simp
  have hinit : ∀ j, j < 17 →
      (List.replicate 17 (0 : Nat)).getD j 0 ≤
        (List.replicate 17 (0 : Nat)).getD j 0 ∧
      (List.replicate 17 (0 : Nat)).getD j 0 < 65536 ∧
      (List.replicate 17 (0 : Nat)).getD j 0 < 65536 ∧
      ((List.replicate 17 (0 : Nat)).getD j 0 = 65535 ∨
        ((List.replicate 17 (0 : Nat)).getD j 0 ≤ 256 ∧
          (List.replicate 17 (0 : Nat)).getD j 0 +
            ((List.replicate 17 (0 : Nat)).getD j 0 -
              (List.replicate 17 (0 : Nat)).getD j 0) < vals.length)) := by
    intro j hj
    have hz : (List.replicate 17 (0 : Nat)).getD j 0 = 0 :=
      getD_replicate_lt 17 j 0 0 hj
    rw [hz]
    exact ⟨by omega, by omega, by omega, Or.inr ⟨by omega, hpos⟩⟩
  have hdht := dhtBuildNat_props bits 16 1 0 0
    (List.replicate 17 0) (List.replicate 17 0) (List.replicate 17 0)
    vals.length (by omega) (by omega) hvalid hlen17 hlen17 hlen17 hpos hbound hinit
  have hptrInit : ∀ j, j < 17 →
      -1 ≤ (List.replicate 17 (0 : Int)).getD j (-1) ∧
        (List.replicate 17 (0 : Int)).getD j (-1) ≤ 256 := by
    intro j hj
    have hz : (List.replicate 17 (0 : Int)).getD j (-1) = 0 :=
      getD_replicate_lt 17 j 0 (-1) hj
    rw [hz]
    decide
  have hptrGo := jpegBuildHuffGo_ptr_range bits 16 1 0 0
    (List.replicate 17 (0 : Int)) (List.replicate 17 (0 : Int))
    (List.replicate 17 (0 : Int)) (by omega) (by omega) (by omega)
    (by simp) hptrInit
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have h16 := jpegBuildHuff_dht_16 bits vals hvalid j (by omega)
    have hd := hdht j (by omega)
    rw [h16.1]
    constructor <;> omega
  · intro j hj
    have h16 := jpegBuildHuff_dht_16 bits vals hvalid j (by omega)
    have hd := hdht j (by omega)
    rw [h16.2.1]
    constructor <;> omega
  · intro j hj
    have hpr := hptrGo j (by omega)
    have hpr' : -1 ≤ (jpegBuildHuff bits vals).2.2.getD j (-1) ∧
        (jpegBuildHuff bits vals).2.2.getD j (-1) ≤ 256 := hpr
    omega
  · intro i hi hp0
    have h16 := jpegBuildHuff_dht_16 bits vals hvalid i (by omega)
    have hd := hdht i (by omega)
    have hpr := hptrGo i (by omega)
    have hpr' : -1 ≤ (jpegBuildHuff bits vals).2.2.getD i (-1) ∧
        (jpegBuildHuff bits vals).2.2.getD i (-1) ≤ 256 := hpr
    have hpLe : (jpegBuildHuff bits vals).2.2.getD i (-1) ≤ 256 := hpr'.2
    have hwrap : IntTy.wrap (⟨16, true⟩ : IntTy)
        ((jpegBuildHuff bits vals).2.2.getD i (-1)) =
        ((jpegBuildHuff bits vals).2.2.getD i (-1)).toNat :=
      wrap_i16_small _ hp0 (by omega)
    have hpNat : ((jpegBuildHuff bits vals).2.2.getD i (-1)).toNat =
        (dhtBuildNat bits 16 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
          (List.replicate 17 0)).2.2.getD i 0 := by
      rw [← hwrap]
      exact h16.2.2
    have hpVal : (jpegBuildHuff bits vals).2.2.getD i (-1) =
        ((dhtBuildNat bits 16 1 0 0 (List.replicate 17 0) (List.replicate 17 0)
          (List.replicate 17 0)).2.2.getD i 0 : Int) := by
      have h1 : (((jpegBuildHuff bits vals).2.2.getD i (-1)).toNat : Int) =
          (jpegBuildHuff bits vals).2.2.getD i (-1) := Int.toNat_of_nonneg hp0
      rw [hpNat] at h1
      exact h1.symm
    rcases hd.2.2.2 with heq | ⟨hle, hlt⟩
    · have hpNle : ((jpegBuildHuff bits vals).2.2.getD i (-1)).toNat ≤ 256 := by
        omega
      omega
    · have hmnle : (dhtBuildNat bits 16 1 0 0 (List.replicate 17 0)
          (List.replicate 17 0) (List.replicate 17 0)).1.getD i 0 ≤
          (dhtBuildNat bits 16 1 0 0 (List.replicate 17 0)
          (List.replicate 17 0) (List.replicate 17 0)).2.1.getD i 0 := hd.1
      rw [h16.1, h16.2.1]
      change ((((jpegBuildHuff bits vals).2.2.getD i (-1) +
        (((dhtBuildNat bits 16 1 0 0 (List.replicate 17 0)
          (List.replicate 17 0) (List.replicate 17 0)).2.1.getD i 0 : Int) -
        ((dhtBuildNat bits 16 1 0 0 (List.replicate 17 0)
          (List.replicate 17 0) (List.replicate 17 0)).1.getD i 0 : Int))).toNat) <
        vals.length)
      rw [hpVal]
      have hsumInt :
          ((dhtBuildNat bits 16 1 0 0 (List.replicate 17 0)
            (List.replicate 17 0) (List.replicate 17 0)).2.2.getD i 0 : Int) +
          (((dhtBuildNat bits 16 1 0 0 (List.replicate 17 0)
            (List.replicate 17 0) (List.replicate 17 0)).2.1.getD i 0 : Int) -
          ((dhtBuildNat bits 16 1 0 0 (List.replicate 17 0)
            (List.replicate 17 0) (List.replicate 17 0)).1.getD i 0 : Int)) =
          (((dhtBuildNat bits 16 1 0 0 (List.replicate 17 0)
            (List.replicate 17 0) (List.replicate 17 0)).2.2.getD i 0 +
           ((dhtBuildNat bits 16 1 0 0 (List.replicate 17 0)
            (List.replicate 17 0) (List.replicate 17 0)).2.1.getD i 0 -
           (dhtBuildNat bits 16 1 0 0 (List.replicate 17 0)
            (List.replicate 17 0) (List.replicate 17 0)).1.getD i 0) : Nat) : Int) := by
        omega
      rw [hsumInt]
      simp only [Int.toNat_natCast]
      exact hlt

theorem huffTables_algebra (st : JpegSt) (tbl : Nat) (htbl : tbl < 8)
    (hvalid : st.haveHuff.getD tbl false = true →
      dhtBuildValid (st.huffBits.getD tbl []) 16 1 0 0)
    (hbitsLen : st.haveHuff.getD tbl false = true →
      (st.huffBits.getD tbl []).length = 16)
    (hsum : st.haveHuff.getD tbl false = true →
      (st.huffBits.getD tbl []).foldl (fun a b => a + b) 0 =
        (st.huffVals.getD tbl []).length)
    (hpos : 0 < (st.huffVals.getD tbl []).length)
    (hlen256 : (st.huffVals.getD tbl []).length ≤ 256) :
    (∀ j, j ≤ 16 → 0 ≤ (huffTables st tbl).1.getD j 0 ∧
      (huffTables st tbl).1.getD j 0 < 65536) ∧
    (∀ j, j ≤ 16 → 0 ≤ (huffTables st tbl).2.1.getD j 0 ∧
      (huffTables st tbl).2.1.getD j 0 < 65536) ∧
    (∀ j, j ≤ 16 → -32768 ≤ (huffTables st tbl).2.2.getD j (-1) ∧
      (huffTables st tbl).2.2.getD j (-1) ≤ 32767) ∧
    (∀ i, i ≤ 16 → 0 ≤ (huffTables st tbl).2.2.getD i (-1) →
      (((huffTables st tbl).2.2.getD i (-1) +
        ((huffTables st tbl).2.1.getD i 0 -
          (huffTables st tbl).1.getD i 0)).toNat) <
        (st.huffVals.getD tbl []).length) := by
  unfold huffTables
  split
  · rename_i hh
    exact jpegBuildHuff_algebra _ _ (hbitsLen hh) (hvalid hh) (hsum hh) hlen256 hpos
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [getD_replicate_lt 17 j 0 0 (by omega)]
      decide
    · intro j hj
      rw [getD_replicate_lt 17 j 0 0 (by omega)]
      decide
    · intro j hj
      rw [getD_replicate_lt 17 j 0 (-1) (by omega)]
      omega
    · intro i hi hp
      have hzp : (List.replicate 17 (0 : Int)).getD i (-1) = 0 :=
        getD_replicate_lt 17 i 0 (-1) (by omega)
      have hz : (List.replicate 17 (0 : Int)).getD i 0 = 0 :=
        getD_replicate_lt 17 i 0 0 (by omega)
      dsimp only
      rw [hzp, hz]
      simpa using hpos

private theorem encodeLE_one_eq (v : Nat) (hv : v < 256) :
    encodeLE 1 v = [v.toUInt8] := by
  simp [encodeLE, Nat.mod_eq_of_lt hv]

/-- The memory loads of the `ni_jpeg_info` fields consumed by the decoder. -/
structure InfoLoads (m : Mem) (ip : Nat) (st : JpegSt) : Prop where
  scanOffset : load m (.int u64) (.ptr ip 0) = .ok (.int u64 st.scanOffset)
  width  : st.width ≠ 0 → load m (.int u32) (.ptr ip 8) = .ok (.int u32 st.width)
  height : st.height ≠ 0 → load m (.int u32) (.ptr ip 12) = .ok (.int u32 st.height)
  restart : load m (.int u16) (.ptr ip 16) = .ok (.int u16 st.restart)
  channels : load m (.int u8) (.ptr ip 18) = .ok (.int u8 st.channels)
  maxH : st.width ≠ 0 → load m (.int u8) (.ptr ip 20) = .ok (.int u8 st.maxH)
  maxV : st.width ≠ 0 → load m (.int u8) (.ptr ip 21) = .ok (.int u8 st.maxV)
  nscan : load m (.int u8) (.ptr ip 3312) = .ok (.int u8 st.nscan)
  haveRestart : load m (.int u8) (.ptr ip 3322) =
    .ok (.int u8 (if st.haveRestart then 1 else 0))
  sofH : ∀ j, j < st.sofIds.length →
    load m (.int u8) (.ptr ip (26 + j)) = .ok (.int u8 (st.sofH.getD j 1))
  sofV : ∀ j, j < st.sofIds.length →
    load m (.int u8) (.ptr ip (29 + j)) = .ok (.int u8 (st.sofV.getD j 1))
  scanComp : ∀ c, c < st.nscan →
    load m (.int u8) (.ptr ip (3313 + c)) = .ok (.int u8 (st.scanComp.getD c 0))
  scanDc : ∀ c, c < st.nscan →
    load m (.int u8) (.ptr ip (3316 + c)) = .ok (.int u8 (st.scanDc.getD c 0))
  scanAc : ∀ c, c < st.nscan →
    load m (.int u8) (.ptr ip (3319 + c)) = .ok (.int u8 (st.scanAc.getD c 0))

/-- `InfoMatches` implies every info-field load used by the JPEG decoder. -/
theorem infoLoad_of_matches (m : Mem) (ip : Nat) (blk : List UInt8)
    (st : JpegSt) (hinfo : m ip = some blk) (hm : StateInv.InfoMatches blk st) :
    InfoLoads m ip st := by
  have hscanOffset : load m (.int u64) (.ptr ip 0) = .ok (.int u64 st.scanOffset) :=
    load_u64_at m ip 0 st.scanOffset blk hinfo (by rw [hm.hlen]; omega)
      hm.scanOffsetSlice hm.scanOffset64
  have hwidth : st.width ≠ 0 →
      load m (.int u32) (.ptr ip 8) = .ok (.int u32 st.width) := by
    intro hw
    exact load_u32_at m ip 8 st.width blk hinfo (by rw [hm.hlen]; omega)
      (hm.widthSlice hw) hm.width32
  have hheight : st.height ≠ 0 →
      load m (.int u32) (.ptr ip 12) = .ok (.int u32 st.height) := by
    intro hh
    exact load_u32_at m ip 12 st.height blk hinfo (by rw [hm.hlen]; omega)
      (hm.heightSlice hh) hm.height32
  have hrestart : load m (.int u16) (.ptr ip 16) = .ok (.int u16 st.restart) :=
    huffBridge_load_u16_ty m ip 16 st.restart blk IntTy.u16 hinfo
      (by rw [hm.hlen]; omega) hm.restartSlice hm.restart16 rfl
  have hchannels : load m (.int u8) (.ptr ip 18) = .ok (.int u8 st.channels) := by
    have hs : (blk.drop 18).take 1 = encodeLE 1 st.channels := by
      rw [encodeLE_one_eq st.channels hm.channels8]
      exact hm.channelsSlice
    exact huffBridge_load_u8_at m ip 18 st.channels blk hinfo
      (by rw [hm.hlen]; omega) hs hm.channels8
  have hmaxH : st.width ≠ 0 →
      load m (.int u8) (.ptr ip 20) = .ok (.int u8 st.maxH) := by
    intro hw
    exact huffBridge_load_u8_at m ip 20 st.maxH blk hinfo
      (by rw [hm.hlen]; omega) (hm.layout.maxHSlice hw) hm.layout.maxH8
  have hmaxV : st.width ≠ 0 →
      load m (.int u8) (.ptr ip 21) = .ok (.int u8 st.maxV) := by
    intro hw
    exact huffBridge_load_u8_at m ip 21 st.maxV blk hinfo
      (by rw [hm.hlen]; omega) (hm.layout.maxVSlice hw) hm.layout.maxV8
  have hnscan256 : st.nscan < 256 := by
    have := hm.layout.nscanEq
    omega
  have hnscan : load m (.int u8) (.ptr ip 3312) = .ok (.int u8 st.nscan) :=
    huffBridge_load_u8_at m ip 3312 st.nscan blk hinfo
      (by rw [hm.hlen]; omega) hm.layout.nscanSlice hnscan256
  have hhr256 : (if st.haveRestart then 1 else 0 : Nat) < 256 := by
    split <;> omega
  have hhaveRestart : load m (.int u8) (.ptr ip 3322) =
      .ok (.int u8 (if st.haveRestart then 1 else 0)) := by
    have hs : (blk.drop 3322).take 1 =
        encodeLE 1 (if st.haveRestart then 1 else 0 : Nat) := by
      rw [encodeLE_one_eq _ hhr256]
      exact hm.haveRestartSlice
    exact huffBridge_load_u8_at m ip 3322 _ blk hinfo
      (by rw [hm.hlen]; omega) hs hhr256
  have hsofH : ∀ j, j < st.sofIds.length →
      load m (.int u8) (.ptr ip (26 + j)) = .ok (.int u8 (st.sofH.getD j 1)) := by
    intro j hj
    have hj256 := hm.ncomp8
    exact huffBridge_load_u8_at m ip (26 + j) (st.sofH.getD j 1) blk hinfo
      (by rw [hm.hlen]; omega) (hm.layout.sofHSlice j hj) (hm.layout.sofHBound j hj)
  have hsofV : ∀ j, j < st.sofIds.length →
      load m (.int u8) (.ptr ip (29 + j)) = .ok (.int u8 (st.sofV.getD j 1)) := by
    intro j hj
    have hj256 := hm.ncomp8
    exact huffBridge_load_u8_at m ip (29 + j) (st.sofV.getD j 1) blk hinfo
      (by rw [hm.hlen]; omega) (hm.layout.sofVSlice j hj) (hm.layout.sofVBound j hj)
  have hscanComp : ∀ c, c < st.nscan →
      load m (.int u8) (.ptr ip (3313 + c)) = .ok (.int u8 (st.scanComp.getD c 0)) := by
    intro c hc
    have hc3 : c < 3 := by have := hm.layout.nscanEq; omega
    exact huffBridge_load_u8_at m ip (3313 + c) (st.scanComp.getD c 0) blk hinfo
      (by rw [hm.hlen]; omega) (hm.layout.scanCompSlice c hc) (hm.layout.scanCompBound c hc)
  have hscanDc : ∀ c, c < st.nscan →
      load m (.int u8) (.ptr ip (3316 + c)) = .ok (.int u8 (st.scanDc.getD c 0)) := by
    intro c hc
    have hc3 : c < 3 := by have := hm.layout.nscanEq; omega
    exact huffBridge_load_u8_at m ip (3316 + c) (st.scanDc.getD c 0) blk hinfo
      (by rw [hm.hlen]; omega) (hm.layout.scanDcSlice c hc)
      (by have := hm.layout.scanDcBound c hc; omega)
  have hscanAc : ∀ c, c < st.nscan →
      load m (.int u8) (.ptr ip (3319 + c)) = .ok (.int u8 (st.scanAc.getD c 0)) := by
    intro c hc
    have hc3 : c < 3 := by have := hm.layout.nscanEq; omega
    exact huffBridge_load_u8_at m ip (3319 + c) (st.scanAc.getD c 0) blk hinfo
      (by rw [hm.hlen]; omega) (hm.layout.scanAcSlice c hc)
      (by have := hm.layout.scanAcBound c hc; omega)
  exact ⟨hscanOffset, hwidth, hheight, hrestart, hchannels, hmaxH, hmaxV, hnscan,
    hhaveRestart, hsofH, hsofV, hscanComp, hscanDc, hscanAc⟩

/-- Canonical-build data constructs the full `HuffInfoHyp` from `InfoMatches`. -/
theorem huffInfoHyp_of_matches (m : Mem) (ip : Nat) (blk : List UInt8)
    (st : JpegSt) (tbl : Nat)
    (hinfo : m ip = some blk) (hm : StateInv.InfoMatches blk st)
    (htbl : tbl < 8) : HuffInfoHyp m ip st tbl := by
  have htbl8 : tbl ≤ 7 := by omega
  have hvalidCond : st.haveHuff.getD tbl false = true →
      dhtBuildValid (st.huffBits.getD tbl []) 16 1 0 0 :=
    fun hh => hm.huff.huffValid tbl htbl hh
  have hbitsLenCond : st.haveHuff.getD tbl false = true →
      (st.huffBits.getD tbl []).length = 16 :=
    fun hh => hm.huff.huffBitsLen tbl htbl hh
  have hsumCond : st.haveHuff.getD tbl false = true →
      (st.huffBits.getD tbl []).foldl (fun a b => a + b) 0 =
        (st.huffVals.getD tbl []).length :=
    fun hh => hm.huff.huffSumEq tbl htbl hh
  have halg := huffTables_algebra st tbl htbl hvalidCond hbitsLenCond hsumCond
    (hm.huff.huffValsLenPos tbl htbl) (hm.huff.huffValsLen256 tbl htbl)
  have hlenBlk : blk.length = 3328 := hm.hlen
  refine ⟨⟨blk, hinfo, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := hm.huff.haveHuffByte tbl htbl
    let hv : Nat := if st.haveHuff.getD tbl false then 1 else 0
    have hvlt : hv < 256 := by dsimp [hv]; split <;> omega
    have hslice : (blk.drop (295 + tbl)).take 1 = encodeLE 1 hv := by
      rw [encodeLE_one_eq hv hvlt]
      exact huffBridge_slice1_of_byteAt blk (295 + tbl) hv (by omega) hvlt (by simpa [hv] using hb)
    exact huffBridge_load_u8_at m ip (295 + tbl) hv blk hinfo (by omega) hslice hvlt
  · intro i hi
    exact halg.2.2.1 i hi
  · intro i hi
    have hs := hm.huff.huff.ptrSlice tbl htbl i hi
    have hs' : (blk.drop (3040 + tbl * 34 + i * 2)).take 2 =
        encodeLE 2 (IntTy.wrap (⟨16, true⟩ : IntTy) ((huffTables st tbl).2.2.getD i (-1))) := by
      simpa [Nat.mul_comm] using hs
    exact huffBridge_load_u16_ty m ip (3040 + tbl * 34 + i * 2)
      (IntTy.wrap (⟨16, true⟩ : IntTy) ((huffTables st tbl).2.2.getD i (-1)))
      blk IntTy.i16 hinfo (by omega) hs' (huffWrap_i16_lt _) rfl
  · intro i hi
    exact (halg.1 i hi).1
  · intro i hi
    exact (halg.1 i hi).2
  · intro i hi
    have hs := hm.huff.huff.minSlice tbl htbl i hi
    have hs' : (blk.drop (2480 + tbl * 34 + i * 2)).take 2 =
        encodeLE 2 ((huffTables st tbl).1.getD i 0).toNat := by
      simpa [Nat.mul_comm] using hs
    have hv : ((huffTables st tbl).1.getD i 0).toNat < 65536 := by
      have := halg.1 i hi; omega
    exact huffBridge_load_u16_ty m ip (2480 + tbl * 34 + i * 2)
      ((huffTables st tbl).1.getD i 0).toNat blk IntTy.u16 hinfo (by omega) hs' hv rfl
  · intro i hi
    exact (halg.2.1 i hi).1
  · intro i hi
    exact (halg.2.1 i hi).2
  · intro i hi
    have hs := hm.huff.huff.maxSlice tbl htbl i hi
    have hs' : (blk.drop (2752 + tbl * 36 + i * 2)).take 2 =
        encodeLE 2 ((huffTables st tbl).2.1.getD i 0).toNat := by
      simpa [Nat.mul_comm] using hs
    have hv : ((huffTables st tbl).2.1.getD i 0).toNat < 65536 := by
      have := halg.2.1 i hi; omega
    exact huffBridge_load_u16_ty m ip (2752 + tbl * 36 + i * 2)
      ((huffTables st tbl).2.1.getD i 0).toNat blk IntTy.u16 hinfo (by omega) hs' hv rfl
  · exact hm.huff.huffValsLen256 tbl htbl
  · intro j hj
    exact hm.huff.huff.valsByteLt tbl htbl j hj
  · intro j hj
    have hj256 : j < 256 := lt_of_lt_of_le hj (hm.huff.huffValsLen256 tbl htbl)
    have hlt := hm.huff.huff.valsByteLt tbl htbl j hj
    have hslice : (blk.drop (431 + tbl * 256 + j)).take 1 =
        encodeLE 1 ((st.huffVals.getD tbl []).getD j 0) := by
      rw [encodeLE_one_eq _ hlt]
      exact huffBridge_slice1_of_byteAt blk (431 + tbl * 256 + j) _ (by omega) hlt
        (hm.huff.huff.valsByte tbl htbl j hj)
    exact huffBridge_load_u8_at m ip (431 + tbl * 256 + j) _ blk hinfo (by omega) hslice hlt
  · intro i hi hp0
    exact halg.2.2.2 i hi hp0

theorem quantLoad_of_matches (m : Mem) (ip : Nat) (blk : List UInt8)
    (st : JpegSt) (hinfo : m ip = some blk) (hm : StateInv.InfoMatches blk st)
    (t : Nat) (ht : t < 4) (j : Nat) (hj : j < 64) :
    load m (.int IntTy.u8) (.ptr ip (39 + t * 64 + j)) =
      .ok (.int IntTy.u8 ((st.quant.getD t []).getD j 0)) := by
  have hoff : 39 + t * 64 + j < blk.length := by rw [hm.hlen]; omega
  have hlt : (st.quant.getD t []).getD j 0 < 256 := by
    have hb := hm.quantMatch t ht j hj
    have := byteAt_lt blk (39 + t * 64 + j)
    omega
  have hslice : (blk.drop (39 + t * 64 + j)).take 1 =
      encodeLE 1 ((st.quant.getD t []).getD j 0) := by
    rw [encodeLE_one_eq _ hlt]
    exact huffBridge_slice1_of_byteAt blk (39 + t * 64 + j) _ hoff hlt
      (hm.quantMatch t ht j hj)
  exact huffBridge_load_u8_at m ip (39 + t * 64 + j) _ blk hinfo hoff hslice hlt

theorem quantVal_lt_of_matches (blk : List UInt8) (st : JpegSt)
    (hm : StateInv.InfoMatches blk st)
    (t : Nat) (ht : t < 4) (j : Nat) (hj : j < 64) :
    (st.quant.getD t []).getD j 0 < 256 := by
  have h := hm.quantMatch t ht j hj
  have := byteAt_lt blk (39 + t * 64 + j)
  omega

end NANO.C.Proofs
