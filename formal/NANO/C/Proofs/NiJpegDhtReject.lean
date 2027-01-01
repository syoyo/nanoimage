/-
  Spec-side facts about failing DHT segments.

  `jpeg_dht_errors` confines every failure verdict of `jpegDHT` to 25–28.
  `jpeg_dht_error_state` shows the verdict does not depend on the Huffman
  tables already installed by earlier segments, which is what lets a later
  walk-level proof ignore those writes.
-/
import Mathlib
import NANO.Jpeg

namespace NANO.C.Proofs
open NANO
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option linter.unusedTactic false

/-- Every failing DHT payload reports one of the four table gates. -/
theorem jpeg_dht_errors (d : List UInt8) (sdl off : Nat) (st : JpegSt) (e : Nat)
    (bad : jpegDHT d sdl off st = .error e) :
    e = 25 ∨ e = 26 ∨ e = 27 ∨ e = 28 := by
  suffices ∀ n p s, jpegDHT.go d sdl off n p s = .error e →
      e = 25 ∨ e = 26 ∨ e = 27 ∨ e = 28 from
    this (sdl + 1) 0 st bad
  intro n
  induction n with
  | zero => intro p s h; cases h
  | succ n ih =>
    intro p s h
    rw [jpegDHT.go] at h
    split at h
    · try dsimp only at h
      split at h
      · cases h; exact Or.inl rfl
      try dsimp only at h
      split at h
      · cases h; exact Or.inr (Or.inl rfl)
      try dsimp only at h
      split at h
      · cases h; exact Or.inr (Or.inr (Or.inl rfl))
      try dsimp only at h
      split at h
      · cases h; exact Or.inr (Or.inr (Or.inr rfl))
      exact ih _ _ h
    · cases h

/-- The outcome shape of the DHT loop does not depend on the tables that the
    incoming state already holds: only the successful branch writes state. -/
theorem dht_go_tag (d : List UInt8) (n off : Nat) :
    ∀ k p s t, (jpegDHT.go d n off k p s).map (fun _ => ()) =
      (jpegDHT.go d n off k p t).map (fun _ => ()) := by
  intro k
  induction k with
  | zero => intro p s t; rfl
  | succ k ih =>
    intro p s t
    rw [jpegDHT.go, jpegDHT.go]
    split
    · split
      · rfl
      · try simp only []
        split
        · rfl
        · try simp only []
          split
          · rfl
          · try simp only []
            split
            · rfl
            · try simp only []
              exact ih _ _ _
    · rfl

/-- Consequence of `dht_go_tag`: the error code of a failing payload does not
    depend on the Huffman tables earlier segments installed. -/
theorem jpeg_dht_error_state (d : List UInt8) (n off e : Nat) (st other : JpegSt)
    (bad : jpegDHT d n off st = .error e) : jpegDHT d n off other = .error e := by
  have h := dht_go_tag d n off (n + 1) 0 st other
  simp only [jpegDHT] at bad h
  rw [bad] at h
  cases hg : jpegDHT.go d n off (n + 1) 0 other with
  | error e' =>
    have he : e = e' := by simpa [hg, Except.map] using h
    simp only [jpegDHT]
    rw [hg, he]
  | ok v => simp [hg, Except.map] at h

end NANO.C.Proofs
