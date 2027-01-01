/-
  Strong DQT segment theorem for the generated JPEG header helper.

  The existing `ni_jpeg_header_dqt_exs_long` only exposes the final info block
  existentially.  Here we add an explicit characterisation of that block as the
  result of the `dqtRunFrom` fold, and prove that the fold transports the
  have-quant / quant-table bytes and preserves `InfoMatches`.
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
import NANO.C.Proofs.NiJpegHeaderDqt
import NANO.C.Proofs.NiJpegHeaderSofFull
import NANO.C.Proofs.NiJpegHeaderSofTop2
import NANO.C.Proofs.NiJpegHeaderStateInv
import NANO.C.Proofs.NiJpegHeaderSuccess
import NANO.C.Mono

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 10000000

namespace NANO.C.Proofs.DqtStrong
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.StateInv

abbrev dsU64MAX : Nat := 18446744073709551616

/-! ## Small helpers -/

private theorem ds_slice1_byteAt {a b : List UInt8} (j : Nat)
    (h : (a.drop j).take 1 = (b.drop j).take 1) : byteAt a j = byteAt b j := by
  unfold byteAt
  have ha := getD_drop_take a j 1 0 (by omega : 0 < 1)
  have hb := getD_drop_take b j 1 0 (by omega : 0 < 1)
  rw [← (by simpa using ha : ((a.drop j).take 1).getD 0 0 = a.getD j 0),
    ← (by simpa using hb : ((b.drop j).take 1).getD 0 0 = b.getD j 0), h]

private theorem ds_byteAt_patch_before (buf bs : List UInt8) (off j : Nat)
    (hoff : off ≤ buf.length) (hj : j < off) :
    byteAt (jbrPatch buf off bs) j = byteAt buf j := by
  unfold byteAt
  rw [jbrPatch_getD buf bs off j hoff]
  simp [hj]

private theorem ds_byteAt_patch_after (buf bs : List UInt8) (off j : Nat)
    (hoe : off + bs.length ≤ buf.length) (hj : off + bs.length ≤ j) :
    byteAt (jbrPatch buf off bs) j = byteAt buf j := by
  unfold byteAt
  rw [jbrPatch_getD buf bs off j (by omega)]
  have hnot1 : ¬ j < off + bs.length := by omega
  have hnot2 : ¬ j < off := by omega
  simp [hnot1, hnot2]

private theorem ds_byteAt_patch_at_u8 (buf : List UInt8) (off v j : Nat)
    (hoff : off ≤ buf.length) (hv : v < 256) (hj : j = off) :
    byteAt (jbrPatch buf off (encodeLE 1 v)) j = v := by
  subst j
  unfold byteAt
  rw [jbrPatch_getD buf (encodeLE 1 v) off off hoff]
  simp [encodeLE, Nat.mod_eq_of_lt hv]

private theorem ds_byteAt_patch_at_bytes (buf bs : List UInt8) (off j k : Nat)
    (hoff : off ≤ buf.length) (hk : k < bs.length) (hj : j = off + k) :
    byteAt (jbrPatch buf off bs) j = (bs.getD k 0).toNat := by
  subst j
  unfold byteAt
  rw [jbrPatch_getD buf bs off (off + k) hoff]
  have hnot : ¬ off + k < off := by omega
  have hin : off + k < off + bs.length := by omega
  simp [hnot, hin]

private theorem ds_set_getD_true (l : List Bool) (i : Nat) (hi : i < l.length) :
    (l.set i true).getD i false = true := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem ds_set_getD_eq {α : Type} (l : List α) (i : Nat) (v d : α)
    (hi : i < l.length) : (l.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ## Byte-level predicates on the info block -/

/-- Forward direction of the have-quant agreement. -/
def dsHaveForward (blk : List UInt8) (st : JpegSt) : Prop :=
  ∀ t, t < 4 → st.haveQuant.getD t false = true → byteAt blk (35 + t) = 1

/-- Full equivalence between the have-quant bytes and the state flags. -/
def dsHaveIff (blk : List UInt8) (st : JpegSt) : Prop :=
  ∀ t, t < 4 → (byteAt blk (35 + t) = 1 ↔ st.haveQuant.getD t false = true)

/-- The 64 quant bytes of table `t` agree with the state. -/
def dsQuantMatch (blk : List UInt8) (st : JpegSt) : Prop :=
  ∀ t, t < 4 → ∀ j, j < 64 →
    byteAt blk (39 + t * 64 + j) = (st.quant.getD t []).getD j 0

/-- Fields a DQT walk never touches. -/
def dsOther (st stF : JpegSt) : Prop :=
  stF.width = st.width ∧ stF.height = st.height ∧ stF.channels = st.channels ∧
  stF.precision = st.precision ∧ stF.maxH = st.maxH ∧ stF.maxV = st.maxV ∧
  stF.haveHuff = st.haveHuff ∧ stF.huffBits = st.huffBits ∧ stF.huffVals = st.huffVals ∧
  stF.restart = st.restart ∧ stF.haveRestart = st.haveRestart ∧
  stF.sofIds = st.sofIds ∧ stF.sofH = st.sofH ∧ stF.sofV = st.sofV ∧ stF.sofQ = st.sofQ ∧
  stF.nscan = st.nscan ∧ stF.scanComp = st.scanComp ∧ stF.scanDc = st.scanDc ∧
  stF.scanAc = st.scanAc ∧ stF.scanOffset = st.scanOffset ∧
  stF.haveQuant.length = st.haveQuant.length ∧ stF.quant.length = st.quant.length

private def ds_state_of_result (r : Except Nat JpegSt) (st : JpegSt) : JpegSt :=
  match r with | .ok s => s | .error _ => st

/-! ## Byte access after one DQT record -/

private theorem ds_inner_len (blk : List UInt8) (d : List UInt8) (off p tid : Nat)
    (hlen : 295 ≤ blk.length) (htid : tid ≤ 3) :
    (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1))).length = blk.length := by
  rw [sfPatch_length]
  rw [dqtBytes_length]
  omega

private theorem ds_have_byte_ne (d : List UInt8) (off p tid t : Nat) (blk : List UInt8)
    (hlen : 295 ≤ blk.length) (htid : tid ≤ 3) (ht : t < 4) (htne : t ≠ tid) :
    byteAt (jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
      (35 + tid) (encodeLE 1 1)) (35 + t) = byteAt blk (35 + t) := by
  have hil := ds_inner_len blk d off p tid hlen htid
  calc
    byteAt (jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
        (35 + tid) (encodeLE 1 1)) (35 + t)
        = byteAt (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1))) (35 + t) := by
            by_cases hlt : t < tid
            · exact ds_byteAt_patch_before _ _ (35 + tid) (35 + t)
                (by rw [hil]; omega) (by omega)
            · exact ds_byteAt_patch_after _ _ (35 + tid) (35 + t)
                (by rw [hil]; simp [encodeLE_length]; omega)
                (by simp [encodeLE_length]; omega)
    _ = byteAt blk (35 + t) :=
        ds_byteAt_patch_before _ _ (39 + tid * 64) (35 + t) (by omega) (by omega)

private theorem ds_have_byte_at (d : List UInt8) (off p tid : Nat) (blk : List UInt8)
    (hlen : 295 ≤ blk.length) (htid : tid ≤ 3) :
    byteAt (jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
      (35 + tid) (encodeLE 1 1)) (35 + tid) = 1 := by
  have hil := ds_inner_len blk d off p tid hlen htid
  exact ds_byteAt_patch_at_u8 (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
    (35 + tid) 1 (35 + tid) (by rw [hil]; omega) (by norm_num) rfl

private theorem ds_quant_byte_ne (d : List UInt8) (off p tid t j : Nat) (blk : List UInt8)
    (hlen : 295 ≤ blk.length) (htid : tid ≤ 3) (ht : t < 4) (hj : j < 64)
    (htne : t ≠ tid) :
    byteAt (jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
      (35 + tid) (encodeLE 1 1)) (39 + t * 64 + j) = byteAt blk (39 + t * 64 + j) := by
  have hil := ds_inner_len blk d off p tid hlen htid
  have houter : byteAt (jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
      (35 + tid) (encodeLE 1 1)) (39 + t * 64 + j)
      = byteAt (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1))) (39 + t * 64 + j) :=
    ds_byteAt_patch_after _ _ (35 + tid) (39 + t * 64 + j)
      (by rw [hil]; simp [encodeLE_length]; omega) (by simp [encodeLE_length]; omega)
  rw [houter]
  by_cases hlt : t < tid
  · exact ds_byteAt_patch_before _ _ (39 + tid * 64) (39 + t * 64 + j) (by omega) (by omega)
  · exact ds_byteAt_patch_after _ _ (39 + tid * 64) (39 + t * 64 + j)
      (by rw [dqtBytes_length]; omega) (by rw [dqtBytes_length]; omega)

private theorem ds_quant_byte_at (d : List UInt8) (off p tid j : Nat) (blk : List UInt8)
    (hlen : 295 ≤ blk.length) (htid : tid ≤ 3) (hj : j < 64) :
    byteAt (jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
      (35 + tid) (encodeLE 1 1)) (39 + tid * 64 + j) = byteAt d (off + p + 1 + j) := by
  have hil := ds_inner_len blk d off p tid hlen htid
  have houter : byteAt (jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
      (35 + tid) (encodeLE 1 1)) (39 + tid * 64 + j)
      = byteAt (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1))) (39 + tid * 64 + j) :=
    ds_byteAt_patch_after _ _ (35 + tid) (39 + tid * 64 + j)
      (by rw [hil]; simp [encodeLE_length]; omega) (by simp [encodeLE_length]; omega)
  rw [houter]
  rw [ds_byteAt_patch_at_bytes blk (dqtBytes d (off + p + 1)) (39 + tid * 64)
    (39 + tid * 64 + j) j (by omega) (by simpa [dqtBytes_length] using hj) rfl]
  rw [dqtBytes_getD d (off + p + 1) j (by simpa [dqtBytes_length] using hj)]
  simp [Nat.mod_eq_of_lt (byteAt_lt d (off + p + 1 + j))]

/-! ## One DQT record transports the byte predicates -/

private theorem ds_step_forward (d : List UInt8) (off p tid : Nat) (st : JpegSt)
    (blk : List UInt8) (htid : tid ≤ 3) (hlen : 295 ≤ blk.length)
    (hf : dsHaveForward blk st) :
    let st' : JpegSt := { st with
      quant := st.quant.set tid (dqtVals d (off + p + 1)),
      haveQuant := st.haveQuant.set tid true }
    let blk' := jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
      (35 + tid) (encodeLE 1 1)
    dsHaveForward blk' st' := by
  dsimp only
  intro t ht hqt
  by_cases hte : t = tid
  · subst t
    rw [ds_have_byte_at d off p tid blk hlen htid]
  · have htne : tid ≠ t := by omega
    have hqt0 : st.haveQuant.getD t false = true := by simpa [htne] using hqt
    rw [ds_have_byte_ne d off p tid t blk hlen htid ht hte]
    exact hf t ht hqt0

private theorem ds_step_iff (d : List UInt8) (off p tid : Nat) (st : JpegSt)
    (blk : List UInt8) (htid : tid ≤ 3) (hlen : 295 ≤ blk.length)
    (hhaveLen : 4 ≤ st.haveQuant.length) (hi : dsHaveIff blk st) :
    let st' : JpegSt := { st with
      quant := st.quant.set tid (dqtVals d (off + p + 1)),
      haveQuant := st.haveQuant.set tid true }
    let blk' := jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
      (35 + tid) (encodeLE 1 1)
    dsHaveIff blk' st' := by
  dsimp only
  intro t ht
  by_cases hte : t = tid
  · subst t
    constructor
    · intro _
      exact ds_set_getD_true st.haveQuant tid (by omega)
    · intro _
      exact ds_have_byte_at d off p tid blk hlen htid
  · have htne : tid ≠ t := by omega
    constructor
    · intro hb
      have hb0 : byteAt blk (35 + t) = 1 := by
        rw [← ds_have_byte_ne d off p tid t blk hlen htid ht hte]
        exact hb
      have hq0 := (hi t ht).1 hb0
      simpa [htne] using hq0
    · intro hq
      have hb0 : byteAt blk (35 + t) = 1 := (hi t ht).2 (by simpa [htne] using hq)
      rw [ds_have_byte_ne d off p tid t blk hlen htid ht hte]
      exact hb0

private theorem ds_step_quant (d : List UInt8) (off p tid : Nat) (st : JpegSt)
    (blk : List UInt8) (htid : tid ≤ 3) (hlen : 295 ≤ blk.length)
    (hquantLen : 4 ≤ st.quant.length) (hq : dsQuantMatch blk st) :
    let st' : JpegSt := { st with
      quant := st.quant.set tid (dqtVals d (off + p + 1)),
      haveQuant := st.haveQuant.set tid true }
    let blk' := jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
      (35 + tid) (encodeLE 1 1)
    dsQuantMatch blk' st' := by
  dsimp only
  intro t ht j hj
  by_cases hte : t = tid
  · subst t
    rw [ds_quant_byte_at d off p tid j blk hlen htid hj]
    rw [ds_set_getD_eq st.quant tid (dqtVals d (off + p + 1)) [] (by omega)]
    rw [dqtVals_getD d (off + p + 1) j hj]
  · have htne : tid ≠ t := by omega
    rw [ds_quant_byte_ne d off p tid t j blk hlen htid ht hj hte]
    simpa [htne] using hq t ht j hj

/-! ## Folding the whole DQT segment -/

theorem ds_dqtRunFrom_forward (d : List UInt8) (sdl off : Nat) :
    ∀ p (st : JpegSt) (blk : List UInt8),
      295 ≤ blk.length → dsHaveForward blk st →
      ∀ stF, (dqtRunFrom d sdl off st blk p).1 = .ok stF →
        dsHaveForward (dqtRunFrom d sdl off st blk p).2 stF := by
  intro p
  induction h : sdl - p using Nat.strong_induction_on generalizing p with
  | h k ih =>
      intro st blk hlen hf stF hres
      rw [dqtRunFrom_step] at hres ⊢
      by_cases hlt : p < sdl
      · simp only [hlt, ↓reduceDIte] at hres ⊢
        by_cases htr1 : p + 1 > sdl
        · simp [htr1] at hres
        · simp only [htr1, ↓reduceDIte] at hres ⊢
          by_cases hbad : 3 < byteAt d (off + p) % 16 ∨ 16 ≤ byteAt d (off + p)
          · simp [hbad] at hres
          · simp [hbad] at hres ⊢
            by_cases htr2 : p + 1 + 64 > sdl
            · simp [htr2] at hres
            · simp only [htr2, ↓reduceDIte] at hres ⊢
              let tid := byteAt d (off + p) % 16
              have htid0 : byteAt d (off + p) % 16 ≤ 3 := by omega
              have htid : tid ≤ 3 := by simpa [tid] using htid0
              have hil := ds_inner_len blk d off p tid hlen htid
              have hlen' : 295 ≤ (jbrPatch (jbrPatch blk (39 + tid * 64)
                  (dqtBytes d (off + p + 1))) (35 + tid) (encodeLE 1 1)).length := by
                rw [sfPatch_length]
                · rw [hil]; omega
                · rw [hil]; simp [encodeLE_length]; omega
              have hstep := ds_step_forward d off p tid st blk htid hlen hf
              dsimp only at hstep
              have hk' : sdl - (p + 1 + 64) < k := by rw [← h]; omega
              simpa [tid] using
                ih (m := sdl - (p + 1 + 64)) hk' (p := p + 1 + 64) rfl
                  (st := { st with quant := st.quant.set tid (dqtVals d (off + p + 1)), haveQuant := st.haveQuant.set tid true })
                  (blk := jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
                    (35 + tid) (encodeLE 1 1)) hlen' hstep stF hres
      · simp [hlt] at hres
        subst stF
        simpa [hlt] using hf

theorem ds_dqtRunFrom_iff (d : List UInt8) (sdl off : Nat) :
    ∀ p (st : JpegSt) (blk : List UInt8),
      295 ≤ blk.length → 4 ≤ st.haveQuant.length → dsHaveIff blk st →
      ∀ stF, (dqtRunFrom d sdl off st blk p).1 = .ok stF →
        dsHaveIff (dqtRunFrom d sdl off st blk p).2 stF := by
  intro p
  induction h : sdl - p using Nat.strong_induction_on generalizing p with
  | h k ih =>
      intro st blk hlen hhLen hi stF hres
      rw [dqtRunFrom_step] at hres ⊢
      by_cases hlt : p < sdl
      · simp only [hlt, ↓reduceDIte] at hres ⊢
        by_cases htr1 : p + 1 > sdl
        · simp [htr1] at hres
        · simp only [htr1, ↓reduceDIte] at hres ⊢
          by_cases hbad : 3 < byteAt d (off + p) % 16 ∨ 16 ≤ byteAt d (off + p)
          · simp [hbad] at hres
          · simp [hbad] at hres ⊢
            by_cases htr2 : p + 1 + 64 > sdl
            · simp [htr2] at hres
            · simp only [htr2, ↓reduceDIte] at hres ⊢
              let tid := byteAt d (off + p) % 16
              have htid0 : byteAt d (off + p) % 16 ≤ 3 := by omega
              have htid : tid ≤ 3 := by simpa [tid] using htid0
              have hil := ds_inner_len blk d off p tid hlen htid
              have hlen' : 295 ≤ (jbrPatch (jbrPatch blk (39 + tid * 64)
                  (dqtBytes d (off + p + 1))) (35 + tid) (encodeLE 1 1)).length := by
                rw [sfPatch_length]
                · rw [hil]; omega
                · rw [hil]; simp [encodeLE_length]; omega
              have hhLen' : 4 ≤ ({ st with haveQuant := st.haveQuant.set tid true }.haveQuant).length := by
                simpa using hhLen
              have hstep := ds_step_iff d off p tid st blk htid hlen hhLen hi
              dsimp only at hstep
              have hk' : sdl - (p + 1 + 64) < k := by rw [← h]; omega
              simpa [tid] using
                ih (m := sdl - (p + 1 + 64)) hk' (p := p + 1 + 64) rfl
                  (st := { st with quant := st.quant.set tid (dqtVals d (off + p + 1)), haveQuant := st.haveQuant.set tid true })
                  (blk := jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
                    (35 + tid) (encodeLE 1 1)) hlen' hhLen' hstep stF hres
      · simp [hlt] at hres
        subst stF
        simpa [hlt] using hi

theorem ds_dqtRunFrom_quant (d : List UInt8) (sdl off : Nat) :
    ∀ p (st : JpegSt) (blk : List UInt8),
      295 ≤ blk.length → 4 ≤ st.quant.length → dsQuantMatch blk st →
      ∀ stF, (dqtRunFrom d sdl off st blk p).1 = .ok stF →
        dsQuantMatch (dqtRunFrom d sdl off st blk p).2 stF := by
  intro p
  induction h : sdl - p using Nat.strong_induction_on generalizing p with
  | h k ih =>
      intro st blk hlen hqLen hq stF hres
      rw [dqtRunFrom_step] at hres ⊢
      by_cases hlt : p < sdl
      · simp only [hlt, ↓reduceDIte] at hres ⊢
        by_cases htr1 : p + 1 > sdl
        · simp [htr1] at hres
        · simp only [htr1, ↓reduceDIte] at hres ⊢
          by_cases hbad : 3 < byteAt d (off + p) % 16 ∨ 16 ≤ byteAt d (off + p)
          · simp [hbad] at hres
          · simp [hbad] at hres ⊢
            by_cases htr2 : p + 1 + 64 > sdl
            · simp [htr2] at hres
            · simp only [htr2, ↓reduceDIte] at hres ⊢
              let tid := byteAt d (off + p) % 16
              have htid0 : byteAt d (off + p) % 16 ≤ 3 := by omega
              have htid : tid ≤ 3 := by simpa [tid] using htid0
              have hil := ds_inner_len blk d off p tid hlen htid
              have hlen' : 295 ≤ (jbrPatch (jbrPatch blk (39 + tid * 64)
                  (dqtBytes d (off + p + 1))) (35 + tid) (encodeLE 1 1)).length := by
                rw [sfPatch_length]
                · rw [hil]; omega
                · rw [hil]; simp [encodeLE_length]; omega
              have hqLen' : 4 ≤ ({ st with quant := st.quant.set tid (dqtVals d (off + p + 1)) }.quant).length := by
                simpa using hqLen
              have hstep := ds_step_quant d off p tid st blk htid hlen hqLen hq
              dsimp only at hstep
              have hk' : sdl - (p + 1 + 64) < k := by rw [← h]; omega
              simpa [tid] using
                ih (m := sdl - (p + 1 + 64)) hk' (p := p + 1 + 64) rfl
                  (st := { st with quant := st.quant.set tid (dqtVals d (off + p + 1)), haveQuant := st.haveQuant.set tid true })
                  (blk := jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
                    (35 + tid) (encodeLE 1 1)) hlen' hqLen' hstep stF hres
      · simp [hlt] at hres
        subst stF
        simpa [hlt] using hq

theorem ds_dqtRunFrom_other (d : List UInt8) (sdl off : Nat) :
    ∀ p (st : JpegSt) (blk : List UInt8) stF,
      (dqtRunFrom d sdl off st blk p).1 = .ok stF → dsOther st stF := by
  intro p
  induction h : sdl - p using Nat.strong_induction_on generalizing p with
  | h k ih =>
      intro st blk stF hres
      rw [dqtRunFrom_step] at hres
      by_cases hlt : p < sdl
      · simp only [hlt, ↓reduceDIte] at hres
        by_cases htr1 : p + 1 > sdl
        · simp [htr1] at hres
        · simp only [htr1, ↓reduceDIte] at hres
          by_cases hbad : 3 < byteAt d (off + p) % 16 ∨ 16 ≤ byteAt d (off + p)
          · simp [hbad] at hres
          · simp [hbad] at hres
            by_cases htr2 : p + 1 + 64 > sdl
            · simp [htr2] at hres
            · simp only [htr2, ↓reduceDIte] at hres
              let tid := byteAt d (off + p) % 16
              have hk' : sdl - (p + 1 + 64) < k := by rw [← h]; omega
              have hstep := ih (m := sdl - (p + 1 + 64)) hk' (p := p + 1 + 64) rfl
                  (st := { st with quant := st.quant.set tid (dqtVals d (off + p + 1)), haveQuant := st.haveQuant.set tid true })
                  (blk := jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
                    (35 + tid) (encodeLE 1 1)) stF hres
              simpa [tid, dsOther] using hstep
      · simp [hlt] at hres
        subst stF
        simp [dsOther]

theorem ds_dqtRunFrom_length (d : List UInt8) (sdl off : Nat) :
    ∀ p (st : JpegSt) (blk : List UInt8),
      295 ≤ blk.length → (dqtRunFrom d sdl off st blk p).2.length = blk.length := by
  intro p
  induction h : sdl - p using Nat.strong_induction_on generalizing p with
  | h k ih =>
      intro st blk hlen
      rw [dqtRunFrom_step]
      by_cases hlt : p < sdl
      · simp only [hlt, ↓reduceDIte]
        by_cases htr1 : p + 1 > sdl
        · simp [htr1]
        · simp only [htr1, ↓reduceDIte]
          by_cases hbad : 3 < byteAt d (off + p) % 16 ∨ 16 ≤ byteAt d (off + p)
          · simp [hbad]
          · simp [hbad]
            by_cases htr2 : p + 1 + 64 > sdl
            · simp [htr2]
            · simp only [htr2, ↓reduceDIte]
              let tid := byteAt d (off + p) % 16
              have htid0 : byteAt d (off + p) % 16 ≤ 3 := by omega
              have htid : tid ≤ 3 := by simpa [tid] using htid0
              have hil := ds_inner_len blk d off p tid hlen htid
              have hlen' : 295 ≤ (jbrPatch (jbrPatch blk (39 + tid * 64)
                  (dqtBytes d (off + p + 1))) (35 + tid) (encodeLE 1 1)).length := by
                rw [sfPatch_length]
                · rw [hil]; omega
                · rw [hil]; simp [encodeLE_length]; omega
              have hk' : sdl - (p + 1 + 64) < k := by rw [← h]; omega
              have hrec := ih (m := sdl - (p + 1 + 64)) hk' (p := p + 1 + 64) rfl
                  (st := { st with quant := st.quant.set tid (dqtVals d (off + p + 1)), haveQuant := st.haveQuant.set tid true })
                  (blk := jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
                    (35 + tid) (encodeLE 1 1)) hlen'
              have hil' : (jbrPatch (jbrPatch blk
                    (39 + (byteAt d (off + p) % 16) * 64) (dqtBytes d (off + p + 1)))
                    (35 + byteAt d (off + p) % 16) (encodeLE 1 1)).length = blk.length := by
                have hil0 : (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1))).length = blk.length := hil
                rw [sfPatch_length]
                · rw [hil0]
                · rw [hil0]
                  simp [encodeLE_length]
                  omega
              rw [hil'] at hrec
              simpa [tid] using hrec
      · simp [hlt]

theorem ds_dqtRunFrom_outside (d : List UInt8) (sdl off : Nat) :
    ∀ p (st : JpegSt) (blk : List UInt8) j,
      295 ≤ blk.length → j < 3328 → (j < 35 ∨ 295 ≤ j) →
      byteAt (dqtRunFrom d sdl off st blk p).2 j = byteAt blk j := by
  intro p
  induction h : sdl - p using Nat.strong_induction_on generalizing p with
  | h k ih =>
      intro st blk j hlen hj hjout
      rw [dqtRunFrom_step]
      by_cases hlt : p < sdl
      · simp only [hlt, ↓reduceDIte]
        by_cases htr1 : p + 1 > sdl
        · simp [htr1]
        · simp only [htr1, ↓reduceDIte]
          by_cases hbad : 3 < byteAt d (off + p) % 16 ∨ 16 ≤ byteAt d (off + p)
          · simp [hbad]
          · simp [hbad]
            by_cases htr2 : p + 1 + 64 > sdl
            · simp [htr2]
            · simp only [htr2, ↓reduceDIte]
              let tid := byteAt d (off + p) % 16
              have htid0 : byteAt d (off + p) % 16 ≤ 3 := by omega
              have htid : tid ≤ 3 := by simpa [tid] using htid0
              have hil := ds_inner_len blk d off p tid hlen htid
              have hlen' : 295 ≤ (jbrPatch (jbrPatch blk (39 + tid * 64)
                  (dqtBytes d (off + p + 1))) (35 + tid) (encodeLE 1 1)).length := by
                rw [sfPatch_length]
                · rw [hil]; omega
                · rw [hil]; simp [encodeLE_length]; omega
              have hstepByte : byteAt (jbrPatch (jbrPatch blk (39 + tid * 64)
                  (dqtBytes d (off + p + 1))) (35 + tid) (encodeLE 1 1)) j = byteAt blk j := by
                calc
                  byteAt (jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
                      (35 + tid) (encodeLE 1 1)) j
                      = byteAt (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1))) j := by
                          rcases hjout with hj35 | hj295
                          · exact ds_byteAt_patch_before _ _ (35 + tid) j
                              (by rw [hil]; omega) (by omega)
                          · exact ds_byteAt_patch_after _ _ (35 + tid) j
                              (by rw [hil]; simp [encodeLE_length]; omega) (by simp [encodeLE_length]; omega)
                  _ = byteAt blk j := by
                          rcases hjout with hj35 | hj295
                          · exact ds_byteAt_patch_before _ _ (39 + tid * 64) j (by omega) (by omega)
                          · exact ds_byteAt_patch_after _ _ (39 + tid * 64) j
                              (by rw [dqtBytes_length]; omega) (by rw [dqtBytes_length]; omega)
              have hk' : sdl - (p + 1 + 64) < k := by rw [← h]; omega
              have hrec := ih (m := sdl - (p + 1 + 64)) hk' (p := p + 1 + 64) rfl
                  (st := { st with quant := st.quant.set tid (dqtVals d (off + p + 1)), haveQuant := st.haveQuant.set tid true })
                  (blk := jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
                    (35 + tid) (encodeLE 1 1)) j hlen' hj hjout
              rw [← hstepByte]
              simpa [tid] using hrec
      · simp [hlt]


private theorem ds_byteAt_of_slice1 (a : List UInt8) (j v : Nat) (hv : v < 256)
    (h : (a.drop j).take 1 = [v.toUInt8]) : byteAt a j = v := by
  unfold byteAt
  have hget : ((a.drop j).take 1).getD 0 0 = a.getD j 0 :=
    getD_drop_take a j 1 0 (by omega)
  have h' := congrArg UInt8.toNat (congrArg (fun l : List UInt8 => l.getD 0 0) h)
  rw [hget] at h'
  simpa [Nat.toUInt8, Nat.mod_eq_of_lt hv] using h'

private theorem ds_slice1_of_byteAt (blk : List UInt8) (i v : Nat)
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

theorem ds_dqtRunFrom_slice_outside (d : List UInt8) (sdl off : Nat) :
    ∀ p (st : JpegSt) (blk : List UInt8) k n,
      295 ≤ blk.length → k + n ≤ 3328 → (k + n ≤ 35 ∨ 295 ≤ k) →
      ((dqtRunFrom d sdl off st blk p).2.drop k).take n = (blk.drop k).take n := by
  intro p
  induction h : sdl - p using Nat.strong_induction_on generalizing p with
  | h k' ih =>
      intro st blk k n hlen hkn hdis
      rw [dqtRunFrom_step]
      by_cases hlt : p < sdl
      · simp only [hlt, ↓reduceDIte]
        by_cases htr1 : p + 1 > sdl
        · simp [htr1]
        · simp only [htr1, ↓reduceDIte]
          by_cases hbad : 3 < byteAt d (off + p) % 16 ∨ 16 ≤ byteAt d (off + p)
          · simp [hbad]
          · simp [hbad]
            by_cases htr2 : p + 1 + 64 > sdl
            · simp [htr2]
            · simp only [htr2, ↓reduceDIte]
              let tid := byteAt d (off + p) % 16
              have htid0 : byteAt d (off + p) % 16 ≤ 3 := by omega
              have htid : tid ≤ 3 := by simpa [tid] using htid0
              have hil := ds_inner_len blk d off p tid hlen htid
              have hlen' : 295 ≤ (jbrPatch (jbrPatch blk (39 + tid * 64)
                  (dqtBytes d (off + p + 1))) (35 + tid) (encodeLE 1 1)).length := by
                rw [sfPatch_length]
                · rw [hil]; omega
                · rw [hil]; simp [encodeLE_length]; omega
              have hstepSlice : ((jbrPatch (jbrPatch blk (39 + tid * 64)
                  (dqtBytes d (off + p + 1))) (35 + tid) (encodeLE 1 1)).drop k).take n =
                  (blk.drop k).take n := by
                rcases hdis with hdisBefore | hdisAfter
                · rw [sfPatch_before
                    (buf := jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
                    (bs := encodeLE 1 1) (off := 35 + tid) (k := k) (n := n)
                    (by rw [hil]; omega) (by omega)]
                  exact sfPatch_before blk (39 + tid * 64) (dqtBytes d (off + p + 1)) k n
                    (by omega) (by omega)
                · rw [sfPatch_after
                    (buf := jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
                    (bs := encodeLE 1 1) (off := 35 + tid) (k := k) (n := n)
                    (by rw [hil]; simp [encodeLE_length]; omega)
                    (by simp [encodeLE_length]; omega)]
                  exact sfPatch_after blk (39 + tid * 64) (dqtBytes d (off + p + 1)) k n
                    (by rw [dqtBytes_length]; omega)
                    (by
                      have hkAfter : 39 + tid * 64 + 64 ≤ k := by omega
                      simpa [tid, dqtBytes_length] using hkAfter)
              have hk' : sdl - (p + 1 + 64) < k' := by rw [← h]; omega
              have hrec := ih (m := sdl - (p + 1 + 64)) hk' (p := p + 1 + 64) rfl
                  (st := { st with quant := st.quant.set tid (dqtVals d (off + p + 1)), haveQuant := st.haveQuant.set tid true })
                  (blk := jbrPatch (jbrPatch blk (39 + tid * 64) (dqtBytes d (off + p + 1)))
                    (35 + tid) (encodeLE 1 1)) k n hlen' hkn hdis
              rw [← hstepSlice]
              simpa [tid] using hrec
      · simp [hlt]

/-- A successful DQT walk preserves the `InfoMatches` invariant. -/
theorem dqt_preserves_info (d : List UInt8) (sdl off : Nat) (st stF : JpegSt)
    (blk blkF : List UInt8)
    (h : InfoMatches blk st)
    (hhaveLen : 4 ≤ st.haveQuant.length) (hquantLen : 4 ≤ st.quant.length)
    (hcomp3 : st.sofIds.length ≤ 3)
    (hhaveIff : dsHaveIff blk st) (hquantMatch : dsQuantMatch blk st)
    (hres : dqtRunFrom d sdl off st blk 0 = (.ok stF, blkF)) :
    InfoMatches blkF stF := by
  have hlen : 295 ≤ blk.length := by rw [h.hlen]; omega
  have hres1 : (dqtRunFrom d sdl off st blk 0).1 = .ok stF := by rw [hres]
  have hlenF : blkF.length = 3328 := by
    have hl := ds_dqtRunFrom_length d sdl off 0 st blk hlen
    rw [hres] at hl
    rw [h.hlen] at hl
    exact hl
  have hother := ds_dqtRunFrom_other d sdl off 0 st blk stF hres1
  rcases hother with ⟨hw, hh, hch, hp, hmh, hmv, hhf, hhb, hhv, hr, hhr,
    hsids, hsh, hsv, hsq, hns, hsc, hsdc, hsa, hso, hlq, hlqt⟩
  have hfwd : dsHaveForward blk st := by
    intro t ht hq
    exact ds_byteAt_of_slice1 blk (35 + t) 1 (by norm_num)
      (h.haveQuantSlice t ht hq)
  have hfwdF := ds_dqtRunFrom_forward d sdl off 0 st blk hlen hfwd stF hres1
  rw [hres] at hfwdF
  have hslice : ∀ k n, k + n ≤ 3328 → (k + n ≤ 35 ∨ 295 ≤ k) →
      ((blkF.drop k).take n) = ((blk.drop k).take n) := by
    intro k n hkn hdis
    have hs := ds_dqtRunFrom_slice_outside d sdl off 0 st blk k n hlen hkn hdis
    rw [hres] at hs
    exact hs
  refine ⟨hlenF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hw] using h.width32
  · simpa [hh] using h.height32
  · simpa [hr] using h.restart16
  · simpa [hch] using h.channels8
  · simpa [hsids] using h.ncomp8
  · rw [hsids]; exact h.comp3
  · intro j
    simpa [hsids] using h.sofId8 j
  · intro j
    simpa [hsq] using h.sofQ8 j
  · intro hw'
    rw [hslice 8 4 (by omega) (Or.inl (by omega))]
    simpa [hw] using h.widthSlice (by simpa [← hw] using hw')
  · intro hh'
    rw [hslice 12 4 (by omega) (Or.inl (by omega))]
    simpa [hh] using h.heightSlice (by simpa [← hh] using hh')
  · rw [hslice 16 2 (by omega) (Or.inl (by omega))]
    simpa [hr] using h.restartSlice
  · rw [hslice 18 1 (by omega) (Or.inl (by omega))]
    simpa [hch] using h.channelsSlice
  · intro hn
    rw [hslice 22 1 (by omega) (Or.inl (by omega))]
    simpa [hsids] using h.ncompSlice (by simpa [← hsids] using hn)
  · intro j hj
    have hj3 : j < 3 := by
      rw [hsids] at hj
      omega
    rw [hslice (23 + j) 1 (by omega) (Or.inl (by omega))]
    simpa [hsids] using h.sofIdSlice j (by simpa [← hsids] using hj)
  · intro j hj
    have hj3 : j < 3 := by
      rw [hsids] at hj
      omega
    rw [hslice (32 + j) 1 (by omega) (Or.inl (by omega))]
    simpa [hsids, hsq] using h.sofQSlice j (by simpa [← hsids] using hj)
  · intro t ht hqt
    have hb := hfwdF t ht hqt
    exact ds_slice1_of_byteAt blkF (35 + t) 1 (by rw [hlenF]; omega) (by norm_num) hb
  · intro t ht hht
    rw [hslice (295 + t) 1 (by omega) (Or.inr (by omega))]
    simpa [hhf] using h.haveHuffSlice t ht (by simpa [← hhf] using hht)
  · rw [hslice 3322 1 (by omega) (Or.inr (by omega))]
    simpa [hhr] using h.haveRestartSlice
  · intro t ht
    simpa [hres] using
      ds_dqtRunFrom_iff d sdl off 0 st blk hlen hhaveLen hhaveIff stF hres1 t ht
  · intro t ht j hj
    simpa [hres] using
      ds_dqtRunFrom_quant d sdl off 0 st blk hlen hquantLen hquantMatch stF hres1 t ht j hj
  · rw [hlq, h.haveQuantLen]
  · rw [hlqt, h.quantLen]
  · intro j hj
    rw [hsq]
    exact h.sofQ3 j (by simpa [hsids] using hj)
  · refine ⟨by simpa [hmh] using h.layout.maxH8, by simpa [hmv] using h.layout.maxV8,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hne
      have hne' : st.width ≠ 0 := by rw [← hw]; exact hne
      rw [hslice 20 1 (by omega) (Or.inl (by omega))]
      simpa [hmh] using h.layout.maxHSlice hne'
    · intro hne
      have hne' : st.width ≠ 0 := by rw [← hw]; exact hne
      rw [hslice 21 1 (by omega) (Or.inl (by omega))]
      simpa [hmv] using h.layout.maxVSlice hne'
    · simpa [hsh, hsids] using h.layout.sofHLength
    · simpa [hsv, hsids] using h.layout.sofVLength
    · intro j hj
      simpa [hsh, hsids] using h.layout.sofHBound j (by simpa [hsids] using hj)
    · intro j hj
      simpa [hsv, hsids] using h.layout.sofVBound j (by simpa [hsids] using hj)
    · intro j hj
      have hj' : j < st.sofIds.length := by simpa [hsids] using hj
      have hj3 : j < 3 := lt_of_lt_of_le hj' h.comp3
      rw [hslice (26 + j) 1 (by omega) (Or.inl (by omega))]
      simpa [hsh, hsids] using h.layout.sofHSlice j hj'
    · intro j hj
      have hj' : j < st.sofIds.length := by simpa [hsids] using hj
      have hj3 : j < 3 := lt_of_lt_of_le hj' h.comp3
      rw [hslice (29 + j) 1 (by omega) (Or.inl (by omega))]
      simpa [hsv, hsids] using h.layout.sofVSlice j hj'
    · rw [hslice 3312 1 (by omega) (Or.inr (by omega))]
      simpa [hns] using h.layout.nscanSlice
    · simpa [hns, hsc] using h.layout.nscanEq
    · simpa [hsdc, hns] using h.layout.scanDcLen
    · simpa [hsa, hns] using h.layout.scanAcLen
    · intro c hc
      simpa [hsc, hns] using h.layout.scanCompBound c (by simpa [hns] using hc)
    · intro c hc
      simpa [hsdc, hns] using h.layout.scanDcBound c (by simpa [hns] using hc)
    · intro c hc
      simpa [hsa, hns] using h.layout.scanAcBound c (by simpa [hns] using hc)
    · intro c hc
      have hc' : c < st.nscan := by simpa [hns] using hc
      have hc3 : c < 3 := by have h1 := h.layout.nscanEq.1; have h2 := h.layout.nscanEq.2; omega
      rw [hslice (3313 + c) 1 (by omega) (Or.inr (by omega))]
      simpa [hsc] using h.layout.scanCompSlice c hc'
    · intro c hc
      have hc' : c < st.nscan := by simpa [hns] using hc
      have hc3 : c < 3 := by have h1 := h.layout.nscanEq.1; have h2 := h.layout.nscanEq.2; omega
      rw [hslice (3316 + c) 1 (by omega) (Or.inr (by omega))]
      simpa [hsdc] using h.layout.scanDcSlice c hc'
    · intro c hc
      have hc' : c < st.nscan := by simpa [hns] using hc
      have hc3 : c < 3 := by have h1 := h.layout.nscanEq.1; have h2 := h.layout.nscanEq.2; omega
      rw [hslice (3319 + c) 1 (by omega) (Or.inr (by omega))]
      simpa [hsa] using h.layout.scanAcSlice c hc'
  · have hht := huffTables_congr (st := st) (st' := stF) hhf hhb hhv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t ht i hi
        rw [hslice (2480 + t * 34 + 2 * i) 2 (by omega) (Or.inr (by omega))]
        rw [hht t]
        exact h.huff.huff.minSlice t ht i hi
      · intro t ht i hi
        rw [hslice (2752 + t * 36 + 2 * i) 2 (by omega) (Or.inr (by omega))]
        rw [hht t]
        exact h.huff.huff.maxSlice t ht i hi
      · intro t ht i hi
        rw [hslice (3040 + t * 34 + 2 * i) 2 (by omega) (Or.inr (by omega))]
        rw [hht t]
        exact h.huff.huff.ptrSlice t ht i hi
      · intro t ht j hj
        have hj' : j < (st.huffVals.getD t []).length := by simpa [hhv] using hj
        have hj256 : j < 256 := lt_of_lt_of_le hj' (h.huff.huffValsLen256 t ht)
        rw [byteAt_of_slice1 (b := blk) (k := 431 + t * 256 + j)
          (hslice (431 + t * 256 + j) 1 (by omega) (Or.inr (by omega)))]
        rw [hhv]
        exact h.huff.huff.valsByte t ht j hj'
      · intro t ht j hj
        have hj' : j < (st.huffVals.getD t []).length := by simpa [hhv] using hj
        simpa [hhv] using h.huff.huff.valsByteLt t ht j hj'
    · intro t ht
      rw [byteAt_of_slice1 (b := blk) (k := 295 + t)
        (hslice (295 + t) 1 (by omega) (Or.inr (by omega)))]
      simpa [hhf] using h.huff.haveHuffByte t ht
    · intro t ht hh
      simpa [hhf, hhb] using h.huff.huffBitsLen t ht (by simpa [hhf] using hh)
    · intro t ht hh
      simpa [hhf, hhb, hhv] using h.huff.huffSumEq t ht (by simpa [hhf] using hh)
    · intro t ht
      simpa [hhv] using h.huff.huffValsLenPos t ht
    · intro t ht
      simpa [hhv] using h.huff.huffValsLen256 t ht
    · intro t ht hh
      simpa [hhf, hhb] using h.huff.huffValid t ht (by simpa [hhf] using hh)
  · simpa [hhf] using h.haveHuffLen8
  · simpa [hhb] using h.huffBitsLen8
  · simpa [hhv] using h.huffValsLen8
  · simpa [hso] using h.scanOffset64
  · rw [hslice 0 8 (by omega) (Or.inl (by omega))]
    simpa [hso] using h.scanOffsetSlice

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


theorem dqt_segment_loop_exs_fold (m : Mem) (bd infoPtr off sdl p : Nat) (L : Nat) (d blk blk' : List UInt8)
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
      blkF = (dqtRunFrom d sdl off st blk' p).2 ∧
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
        refine ⟨s, .ret (some (.int dqI32 18)), blk', ?_, hinfo, hro, hmem, ?_, ?_⟩
        · rw [← dqtLoop1_eq]
          exact ExS.loop_ret (ExS.ite hguardT (truthy_boolVal true) (ExS.seq_ret hg18))
        · rw [dqtRunFrom_step]
          simp [hplt, htr1]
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
          refine ⟨sD, .ret (some (.int dqI32 19)), blk', ?_, hinfo, hro, hmem, ?_, ?_⟩
          · rw [← dqtLoop1_eq]
            exact ExS.loop_ret (ExS.ite hguardT (truthy_boolVal true)
              (ExS.seq hg18F (ExS.seq hs5 (ExS.seq hs4 (ExS.seq hs6 (ExS.seq hs7 (ExS.seq_ret hgBad)))))))
          · rw [dqtRunFrom_step]
            simp only [hplt, htr1, ↓reduceDIte]
            have hbadS : 3 < byteAt d (off + p) % 16 ∨ 16 ≤ byteAt d (off + p) := by
              have hbnd := byteAt_lt d (off + p)
              rcases hbad with hb | hb
              · exact Or.inl (by simpa [tid] using hb)
              · exact Or.inr (by omega)
            simp [hbadS]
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
            refine ⟨sD, .ret (some (.int dqI32 20)), blk', ?_, hinfo, hro, hmem, ?_, ?_⟩
            · rw [← dqtLoop1_eq]
              exact ExS.loop_ret (ExS.ite hguardT (truthy_boolVal true)
                (ExS.seq hg18F (ExS.seq hs5 (ExS.seq hs4 (ExS.seq hs6
                  (ExS.seq hs7 (ExS.seq (ExS.ite hbadE (truthy_boolVal false) ExS.skip)
                    (ExS.seq_ret hgTr))))))))
            · rw [dqtRunFrom_step]
              simp only [hplt, htr1, ↓reduceDIte]
              have hbadS : ¬ (3 < byteAt d (off + p) % 16 ∨ 16 ≤ byteAt d (off + p)) := by
                intro hh
                rcases hh with hb | hb
                · exact hbad (Or.inl (by simpa [tid] using hb))
                · apply hbad
                  right
                  intro hz
                  have hlt16 : byteAt d (off + p) < 16 := by omega
                  omega
              simp [hbadS, htr2]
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
              NANO.C.Proofs.Success.dq_copy_loop_from_long m bd infoPtr off (p+1) tid (39+tid*64) 0 L d blk' blk' hL295
                hm (by omega) (by omega) htid_le sE hro hbdne hdl
                (by simpa [sE, sD, sC, sB, sA] using hl0) hl1E (by simpa [sE] using hl2D)
                (by simpa [sE] using hl4D) hl7E (by simp [sE]) hinfo hlen' (by omega)
                (by intros; rfl) hmem rfl 64 (by omega)
            have hcopySeq : ExS Gen.prog sD dqtCopy .normal sF := ExS.seq hs8 hcopy
            have hblkF : blkF = jbrPatch blk' (39+tid*64) (dqtBytes d (off+p+1)) :=
              NANO.C.Proofs.Success.dqt_bytes_eq_jbrPatch_long L blkF blk' (39+tid*64) (dqtBytes d (off+p+1))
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
            have hlenH : (blkF.set (35+tid) (1 : UInt8)).length = L := by simp [hlenF]
            have houtH : ∀ j, j < L → (j < 35 ∨ L ≤ j) →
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


/-- Strong top-level DQT refinement: the resulting info block is the explicit
    `dqtRunFrom` fold, its have-quant bytes agree with the final spec state, and
    its quant bytes carry the spec table values. -/
theorem ni_jpeg_header_dqt_exs_strong (m : Mem) (bd ip off sdl : Nat) (d blk : List UInt8)
    (st stF : JpegSt)
    (hm : m bd = some d) (hdl : d.length < dsU64MAX)
    (hsdl64 : sdl + 65 < dsU64MAX) (hinst : off + sdl ≤ d.length)
    (hinfo : m ip = some blk) (hlenBlk : blk.length = 3328)
    (hbdne : bd ≠ ip) (ro : Bool) (hro : ro = false)
    (hhaveLen : 4 ≤ st.haveQuant.length) (hquantLen : 4 ≤ st.quant.length)
    (hhaveIff : dsHaveIff blk st) (hquant : dsQuantMatch blk st)
    (hres : dqtRunFrom d sdl off st blk 0 = (.ok stF, (dqtRunFrom d sdl off st blk 0).2)) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3]
        [.ptr bd 0, .ptr ip 0, .int dqU64 off, .int dqU64 sdl], m, ro⟩
      Gen.ni_jpeg_header_dqt.body (.ret (some (.int dqI32 0))) s' ∧
      s'.mem ip = some ((dqtRunFrom d sdl off st blk 0).2) ∧ s'.ro = false ∧
      (∀ j, j ≠ ip → s'.mem j = m j) ∧
      (∀ t, t < 4 →
        (byteAt (dqtRunFrom d sdl off st blk 0).2 (35 + t) = 1 ↔
          stF.haveQuant.getD t false = true)) ∧
      (∀ t, t < 4 → ∀ j, j < 64 →
        byteAt (dqtRunFrom d sdl off st blk 0).2 (39 + t * 64 + j) =
          (stF.quant.getD t []).getD j 0) := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3]
    [.ptr bd 0, .ptr ip 0, .int dqU64 off, .int dqU64 sdl], m, ro⟩
  have hl0 : s0.locals 0 = some (.ptr bd 0) := rfl
  have hl1 : s0.locals 1 = some (.ptr ip 0) := rfl
  have hl2 : s0.locals 2 = some (.int dqU64 off) := rfl
  have hl3 : s0.locals 3 = some (.int dqU64 sdl) := rfl
  have hsetE : EvE Gen.prog s0 (.cast dqU64 (.const (.int dqU32 0))) (.int dqU64 0) :=
    EvE.cast (EvE.const _) (u32_u64_cast 0 (by omega))
  let s1 : State := { s0 with locals := s0.locals.upd 4 (.int dqU64 0) }
  have hset : ExS Gen.prog s0 (.set 4 (.cast dqU64 (.const (.int dqU32 0)))) .normal s1 :=
    ExS.set hsetE
  have hl41 : s1.locals 4 = some (.int dqU64 0) := by simp [s1]
  have hl01 : s1.locals 0 = some (.ptr bd 0) := hl0
  have hl11 : s1.locals 1 = some (.ptr ip 0) := hl1
  have hl21 : s1.locals 2 = some (.int dqU64 off) := hl2
  have hl31 : s1.locals 3 = some (.int dqU64 sdl) := hl3
  have hro1 : s1.ro = false := hro
  have hinfo1 : s1.mem ip = some blk := hinfo
  have hmem1 : ∀ j, j ≠ ip → s1.mem j = m j := by
    intro j hj; rfl
  obtain ⟨sI, oI, blkI, hloop, hinfoI, hroI, hmemI, hblkEq, hresI⟩ :=
    dqt_segment_loop_exs_fold m bd ip off sdl 0 3328 d blk blk (by omega) st s1
      hm (by simpa [dsU64MAX] using hdl)
      (by simpa [dsU64MAX] using hsdl64)
      hinst (by omega) hro1 hbdne hl01 hl11 hl21 hl31 hl41
      hinfo1 hlenBlk (by intros; rfl) hmem1 (by omega)
  have hres1 : (dqtRunFrom d sdl off st blk 0).1 = .ok stF := by rw [hres]
  rcases hresI with hresOk | hresErr
  · rcases hresOk with ⟨stG, hOk, ho⟩
    rw [hres1] at hOk
    subst oI
    refine ⟨sI, ?_, ?_, hroI, hmemI, ?_, ?_⟩
    · exact ExS.seq hset (ExS.seq hloop (ExS.ret (EvE.const _)))
    · simpa [hblkEq] using hinfoI
    · intro t
      intro ht
      exact (ds_dqtRunFrom_iff d sdl off 0 st blk
        (by rw [hlenBlk]; omega) hhaveLen hhaveIff stF hres1) t ht
    · intro t
      intro ht
      intro j
      intro hj
      exact (ds_dqtRunFrom_quant d sdl off 0 st blk
        (by rw [hlenBlk]; omega) hquantLen hquant stF hres1) t ht j hj
  · rcases hresErr with ⟨e, hErr, ho⟩
    rw [hres1] at hErr
    simp at hErr

end NANO.C.Proofs.DqtStrong
