import NANO.Gif
import NANO.C.Gen

namespace NANO.C.Proofs

/-- A successful stream consumes at least one length byte in addition to
    every payload byte. This bounds the size accumulator by the input size. -/
theorem gifCollect_bounds (fuel : Nat) (d : List UInt8) (size off : Nat)
    (xs : List UInt8) (stop : Nat)
    (h : gifCollectSubblocks fuel d size off = .ok (xs, stop)) :
    off + xs.length < stop ∧ stop ≤ size := by
  induction fuel generalizing off xs with
  | zero => simp [gifCollectSubblocks] at h
  | succ fuel ih =>
    rw [gifCollectSubblocks] at h
    split at h
    · split at h
      · cases h
        simp
        omega
      · split at h
        · cases he : gifCollectSubblocks fuel d size (off + 1 + byteAt d off) with
          | error e => simp [he] at h
          | ok pair =>
            obtain ⟨ys, endOff⟩ := pair
            rw [he] at h
            cases h
            have := ih _ _ he
            simp only [List.length_append, List.length_take]
            omega
        · contradiction
    · contradiction

/-- Forward traversal with an accumulated payload, using the subtraction
    guard from the C implementation. -/
def collectForward (d : List UInt8) (size : Nat) :
    Nat → Nat → List UInt8 → Except Nat (List UInt8 × Nat)
  | 0, _, _ => .error 12
  | fuel + 1, off, acc =>
    if off < size then
      let n := byteAt d off
      if n = 0 then .ok (acc, off + 1)
      else if n > size - (off + 1) then .error 12
      else collectForward d size fuel (off + 1 + n)
        (acc ++ (d.drop (off + 1)).take n)
    else .error 12

theorem gifCollect_forward (d : List UInt8) (size fuel off : Nat) (acc : List UInt8) :
    collectForward d size fuel off acc =
      match gifCollectSubblocks fuel d size off with
      | .ok (xs, stop) => .ok (acc ++ xs, stop)
      | .error e => .error e := by
  induction fuel generalizing off acc with
  | zero => rfl
  | succ fuel ih =>
    rw [collectForward, gifCollectSubblocks]
    by_cases ho : off < size
    · by_cases hz : byteAt d off = 0
      · simp [ho, hz]
      · by_cases hn : off + 1 + byteAt d off ≤ size
        · have h : ¬ byteAt d off > size - (off + 1) := by omega
          simp only [ho, hz, hn, h, ite_true, ite_false]
          rw [ih]
          cases gifCollectSubblocks fuel d size (off + 1 + byteAt d off) <;>
            simp [List.append_assoc]
        · have h : byteAt d off > size - (off + 1) := by omega
          simp [ho, hz, hn, h]
    · simp [ho]

/-- Observe the generated function's return code, output and size word. -/
def collectRun (d : List UInt8) (off cap : Nat) (countOnly : Bool) :
    Option (Nat × List UInt8 × List UInt8) :=
  let m : Mem := fun b => if b = 0 then some d else if b = 1 then
    some (List.replicate cap 0) else if b = 2 then some (List.replicate 8 0) else none
  let args : List Val := [.ptr 0 0, .int IntTy.u64 d.length, .int IntTy.u64 off]
  let r := if countOnly then
      callFunc Gen.prog 64 Gen.fid_ni_gif_collect_size (args ++ [Val.ptr 2 0]) m
    else callFunc Gen.prog 64 Gen.fid_ni_gif_collect
      (args ++ [Val.ptr 1 0, Val.int IntTy.u64 cap, Val.ptr 2 0]) m
  match r with
  | .ok (some (.int _ code), m') => some (code, (m' 1).getD [], (m' 2).getD [])
  | _ => none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem gifCollect_generated_cases :
    collectRun [99, 1, 7, 1, 8, 0] 1 0 true = some (0, [], [2,0,0,0,0,0,0,0]) ∧
    collectRun [99, 1, 7, 1, 8, 0] 1 2 false = some (0, [7,8], [2,0,0,0,0,0,0,0]) ∧
    collectRun [1, 7, 1, 8, 0] 0 1 false = some (17, [7], List.replicate 8 0) ∧
    collectRun [2, 7] 0 2 false = some (12, [0,0], List.replicate 8 0) ∧
    collectRun [1, 7] 0 0 true = some (12, [], List.replicate 8 0) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end NANO.C.Proofs
