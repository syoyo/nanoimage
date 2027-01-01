import NANO.C.Proofs.NiJpegDecodeOuter
import NANO.C.Proofs.NiJpegBlockBridge

namespace NANO.C.Proofs
open NANO NANO.C

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def JpegPredictors (d : DJ) : Prop :=
  (-32768 ≤ d.pd0 ∧ d.pd0 ≤ 32767) ∧ (-32768 ≤ d.pd1 ∧ d.pd1 ≤ 32767) ∧
    (-32768 ≤ d.pd2 ∧ d.pd2 ≤ 32767)

private theorem ranges {dj : DJ} (p : JpegPredictors dj) (c : Nat) : DcSignedRanges dj c := by
  have h : -32768 ≤ jpegPd dj c ∧ jpegPd dj c ≤ 32767 := by
    unfold jpegPd
    split
    · exact p.1
    split
    · exact p.2.1
    · exact p.2.2
  refine ⟨by omega, by intros; omega, ?_⟩
  intro e he he' q hq hq'
  have lo := mul_le_mul_of_nonneg_right (show -34815 ≤ jpegPd dj c + e by omega) hq
  have hi := mul_le_mul_of_nonneg_right (show jpegPd dj c + e ≤ 34814 by omega) hq
  omega

variable {st : JpegSt} {ent : List UInt8} {sz c base qt dc ac n k : Nat} {d t : DJ}

private theorem pred_dc (p : JpegPredictors d)
    (h : jpegDecodeDc st ent sz d c base qt dc = .ok t) : JpegPredictors t := by
  unfold jpegDecodeDc at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExcept.throw, MonadExceptOf.throw] at h
  cases he : jpegHuffDecode ent sz st dc d.br with
  | none => simp [he] at h
  | some pair =>
    obtain ⟨sym,br⟩ := pair
    simp only [he] at h
    split at h
    · contradiction
    by_cases hz : sym = 0
    · simp only [hz, ite_true] at h
      split_ifs at h <;> first | contradiction | (cases h; exact p)
    simp only [hz, ite_false] at h
    cases hg : jpegGetBits ent sz sym br with
    | none => simp [hg] at h
    | some pair =>
      obtain ⟨v,b⟩ := pair
      simp only [hg] at h
      unfold JpegPredictors at p
      by_cases h0 : c = 0
      · simp only [h0, ite_true] at h
        split at h
        · contradiction
        cases h; simp only [JpegPredictors] at *; omega
      by_cases h1 : c = 1 <;> simp only [h0, h1, ite_true, ite_false] at h <;>
        split_ifs at h <;> first | contradiction | (cases h; simp only [JpegPredictors] at *; omega)

private theorem pred_ac (p : JpegPredictors d)
    (h : jpegAcLoop st ent sz qt base ac n k d = .ok t) : JpegPredictors t := by
  induction n generalizing k d with
  | zero => rw [jpegAcLoop_zero] at h; contradiction
  | succ n ih =>
    rcases jpegAcLoop_ok_inv _ _ _ _ _ _ _ _ _ _ h with
      ⟨_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,h'⟩ |
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h'⟩
    · exact p
    · exact p
    · exact ih (by exact p) h'
    · exact ih (by exact p) h'

private theorem pred_dec (p : JpegPredictors d) (dec : List UInt8) : JpegPredictors {d with dec := dec} := p

attribute [local irreducible] jpegAcLoop jpegDecodeDc jpegDecodeBlock

private theorem pred_block (p : JpegPredictors d)
    (h : jpegDecodeBlock st ent sz d c base qt dc ac = .ok t) : JpegPredictors t := by
  rw [jpegDecodeBlock_eq_stages] at h
  cases ha : jpegDecodeDc st ent sz (jpegZeroDJ d base) c base qt dc with
  | error e => rw [ha] at h; simp at h
  | ok a =>
    have pa := pred_dc (d := jpegZeroDJ d base) p ha
    rw [ha] at h; dsimp only at h
    cases hb : jpegAcLoop st ent sz qt base ac 128 1 a with
    | error e => rw [hb] at h; simp at h
    | ok b =>
      rw [hb] at h; simp only [Except.ok.injEq] at h
      subst t
      have pb := @pred_ac st ent sz base qt ac 128 1 a b pa hb
      exact pred_dec pb _

/-- The signed arithmetic precondition holds up to and including a failing
    block. Only successful blocks need to establish the next predictor. -/
theorem jpeg_block_predictors_safe {bc : Nat} (p : JpegPredictors d) :
    JpegBsDcSafe st ent sz c qt bc dc ac n k d ∧
    ∀ t, jpegMCU.cs.bs st ent sz c qt bc dc ac n k d = .ok t → JpegPredictors t := by
  induction n generalizing k d with
  | zero =>
    rw [jpegMcuBS_zero]
    exact ⟨trivial, fun _ h => by cases h; exact p⟩
  | succ n ih =>
    rw [jpegMcuBS_succ, JpegBsDcSafe]
    by_cases done : k ≥ bc
    · rw [ite_eq_left done, ite_eq_left done]
      exact ⟨trivial, fun _ h => by cases h; exact p⟩
    rw [ite_eq_right done, ite_eq_right done]
    cases he : jpegDecodeBlock st ent sz d c ((c*4+k)*64) qt dc ac with
    | error e => exact ⟨ranges p c, fun _ h => by cases h⟩
    | ok d' =>
      have next := ih (k := k + 1) (pred_block p he)
      exact ⟨⟨ranges p c, next.1⟩, next.2⟩

theorem jpeg_component_predictors_safe (p : JpegPredictors d) :
    JpegCsDcSafe st ent sz n c d ∧
    ∀ t, jpegMCU.cs st ent sz n c d = .ok t → JpegPredictors t := by
  induction n generalizing c d with
  | zero =>
    rw [jpegMcuCS_zero]
    exact ⟨trivial, fun _ h => by cases h; exact p⟩
  | succ n ih =>
    rw [jpegMcuCS_succ, JpegCsDcSafe]
    by_cases done : c ≥ st.nscan
    · rw [ite_eq_left done, ite_eq_left done]
      exact ⟨trivial, fun _ h => by cases h; exact p⟩
    rw [ite_eq_right done, ite_eq_right done]
    dsimp only
    split
    · rename_i e he
      exact ⟨(jpeg_block_predictors_safe p).1, fun _ h => by rw [he] at h; cases h⟩
    next d' he =>
      have next := ih (c := c+1) ((jpeg_block_predictors_safe p).2 _ he)
      exact ⟨⟨(jpeg_block_predictors_safe p).1, next.1⟩, fun _ h => by
        rw [he] at h
        exact next.2 _ h⟩

private theorem pred_go (p : JpegPredictors d) (work : List (Nat × Nat)) (out : List UInt8) :
    JpegGoDcSafe st ent sz n work d out := by
  induction n generalizing work d out with
  | zero => trivial
  | succ n ih =>
    cases work with
    | nil => trivial
    | cons pos rest =>
      obtain ⟨r,c⟩ := pos
      rw [JpegGoDcSafe, jpegMCU_eq_spec]
      have step := jpeg_component_predictors_safe (st := st) (ent := ent) (sz := sz)
        (n := st.nscan + 1) (c := 0) p
      cases he : jpegMcuBlocks st ent sz d with
      | error e =>
        change JpegMcuDcSafe st ent sz d
        unfold JpegMcuDcSafe
        rw [he]
        exact step.1
      | ok d' =>
        refine ⟨?_, ih (step.2 _ he) _ _⟩
        unfold JpegMcuDcSafe
        rw [he]
        exact step.1

theorem jpeg_predictors_safe (st : JpegSt) (ent : List UInt8) (sz : Nat) :
    JpegGoDcSafe st ent sz ((jpegMcuList st).length + 1) (jpegMcuList st)
      (jpegDecodeInitDJ st) (jpegInitOut st) :=
  pred_go (by simp [JpegPredictors, jpegDecodeInitDJ]) _ _

end NANO.C.Proofs
