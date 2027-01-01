import NANO.Png
namespace NANO.C.Proofs
open NANO
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem pngStepRange (d : List UInt8) (c : PngChunk) (st : PngSt) (e : Nat)
    (err : pngStep d c st = .error e) : 0 < e ∧ e ≤ 99 := by
  simp only [pngStep,Except.bind,bind,throw,throwThe,MonadExceptOf.throw,pure,Except.pure] at err
  repeat' first | contradiction | split at err | (cases err <;> decide)

private theorem pngLoopRange (n : Nat) (d : List UInt8) (size off : Nat) (st : PngSt) (e : Nat)
    (err : pngHeaderLoop n d size off st = .error e) : 0 < e ∧ e ≤ 99 := by
  induction n generalizing off st with
  | zero => cases err; decide
  | succ n ih =>
    rw [pngHeaderLoop] at err
    dsimp only at err
    split at err
    · split at err
      · cases err; decide
      · split at err
        · cases err; decide
        · split at err
          · cases err; apply pngStepRange; assumption
          · split at err
            · contradiction
            · exact ih _ _ err
    · contradiction

theorem png_header_range (d : List UInt8) (size e : Nat)
    (err : pngHeader size d = .error e) : 0 < e ∧ e ≤ 99 := by
  simp only [pngHeader,Except.bind,bind,throw,throwThe,MonadExceptOf.throw,pure,Except.pure] at err
  split at err
  · cases err; decide
  cases hl : pngHeaderLoop size d size 8 pngStInit with
  | error k =>
    rw [hl] at err
    cases err
    exact pngLoopRange _ _ _ _ _ _ hl
  | ok st =>
    rw [hl] at err
    simp only at err
    split at err
    · cases err; decide
    cases hc : pngBaseChannels st.colorType st.bitDepth st.palEntries with
    | error k =>
      rw [hc] at err
      cases err
      unfold pngBaseChannels at hc
      repeat' first | contradiction | split at hc | (cases hc <;> decide)
    | ok bc =>
      rw [hc] at err
      simp only at err
      split at err
      · cases err; decide
      · contradiction

end NANO.C.Proofs
