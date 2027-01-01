import NANO.PngIdat

namespace NANO.C.Proofs
open NANO NANO.PngIdat
set_option maxHeartbeats 1500000

private theorem prepend_len (d : List UInt8) (c : PngChunk) (cs : List PngChunk) :
    (payloads d (spans (c::cs))).flatten.length ≤
      c.clen + (payloads d (spans cs)).flatten.length := by
  unfold spans payloads
  rw [List.filter_cons]
  split
  · simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_take]
    exact Nat.add_le_add_right (Nat.min_le_left ..) _
  · exact Nat.le_add_left _ _

theorem png_payload_bound (d : List UInt8) (fuel off : Nat) (cs : List PngChunk)
    (walk : pngWalkChunks fuel d d.length off = .ok cs) :
    (payloads d (spans cs)).flatten.length ≤ d.length - off := by
  induction fuel generalizing off cs with
  | zero => cases walk
  | succ n ih =>
    rw [pngWalkChunks] at walk
    dsimp only at walk
    split at walk
    · split at walk
      · contradiction
      · split at walk
        · contradiction
        · split at walk
          · cases walk
            apply Nat.le_trans (prepend_len ..)
            change rd32be d off + 0 ≤ _
            omega
          · split at walk
            · cases walk
              apply Nat.le_trans (prepend_len ..)
              apply Nat.le_trans (Nat.add_le_add_left (ih _ _ (by assumption)) _)
              dsimp only
              omega
            · contradiction
    · cases walk
      exact Nat.zero_le _
end NANO.C.Proofs
