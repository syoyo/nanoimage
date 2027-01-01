import Mathlib
import NANO.Png

namespace NANO.C.Proofs
open NANO
set_option maxHeartbeats 4000000

private def Dims (s : PngSt) : Prop :=
  s.width ≤ 2147483647 ∧ s.height ≤ 2147483647

private theorem step_dims {s t : PngSt} {d : List UInt8} {c : PngChunk}
    (hs : Dims s) (ht : pngStep d c s = .ok t) : Dims t := by
  unfold pngStep at ht
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure, Except.pure] at ht
  split_ifs at ht <;> try contradiction
  all_goals
    cases ht
    first | exact hs | simp only [Dims]; omega

private theorem loop_dims {n sz off : Nat} {s t : PngSt} {d : List UInt8}
    (hs : Dims s) (ht : pngHeaderLoop n d sz off s = .ok t) : Dims t := by
  induction n generalizing off s with
  | zero => simp [pngHeaderLoop] at ht
  | succ n ih =>
    rw [pngHeaderLoop.eq_2] at ht
    split at ht
    · dsimp only at ht
      split at ht
      · contradiction
      split at ht
      · contradiction
      split at ht
      · contradiction
      next t' he =>
        have hd := step_dims hs he
        split at ht
        · cases ht; exact hd
        · exact ih hd ht
    · cases ht; exact hs

theorem pngHeader_dims {sz : Nat} {d : List UInt8} {h : PngInfo}
    (hspec : pngHeader sz d = .ok h) :
    h.width ≤ 2147483647 ∧ h.height ≤ 2147483647 ∧
      7 * (8 * h.width + 8) * h.height < 2^64 := by
  unfold pngHeader at hspec
  simp only [throw, throwThe, MonadExceptOf.throw, Except.bind, bind, pure, Except.pure] at hspec
  split at hspec
  · contradiction
  cases hl : pngHeaderLoop sz d sz 8 pngStInit with
  | error e => simp [hl] at hspec
  | ok st =>
    have hd := loop_dims (by simp [Dims, pngStInit]) hl
    rw [hl] at hspec
    simp only at hspec
    split at hspec
    · contradiction
    cases hc : pngBaseChannels st.colorType st.bitDepth st.palEntries with
    | error e => simp [hc] at hspec
    | ok bc =>
      simp only [hc] at hspec
      split at hspec
      · contradiction
      cases hspec
      exact ⟨hd.1, hd.2, by dsimp; omega⟩

end NANO.C.Proofs
