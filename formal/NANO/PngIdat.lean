import NANO.Png

namespace NANO.PngIdat

abbrev Span := Nat × Nat

def spans (cs : List PngChunk) : List Span :=
  (cs.filter fun c => c.kind == cIDAT).map fun c => (c.dataOff, c.clen)

def payloads (d : List UInt8) (xs : List Span) : List (List UInt8) :=
  xs.map fun x => (d.drop x.1).take x.2

/-- The collector follows the header pass. It checks chunk extents but
    deliberately does not recompute CRCs. The prefix survives a failure. -/
def walk (d : List UInt8) (write : Bool) (cap : Nat) :
    Nat → Nat → List Span → Nat × List Span
  | 0, _, acc => (0,acc)
  | fuel+1, off, acc =>
    if off + 12 ≤ d.length then
      let n := rd32be d off
      let next := off + (8+n+4)
      let kind := (d.drop (off+4)).take 4
      if next > d.length then (2,acc)
      else if kind = cIDAT then
        if write && decide (acc.length ≥ cap) then (15,acc)
        else walk d write cap fuel next (acc ++ [(off+8,n)])
      else if kind = cIEND then (0,acc)
      else walk d write cap fuel next acc
    else (0,acc)

/-- On a validated walk, both passes visit precisely the IDAT chunks.
    Capacity counts spans, including zero-length chunks. -/
theorem walk_valid (d : List UInt8) (write : Bool) (cap fuel off : Nat)
    (cs : List PngChunk) (acc : List Span)
    (h : pngWalkChunks fuel d d.length off = .ok cs)
    (hc : write = true → acc.length + (spans cs).length ≤ cap) :
    walk d write cap fuel off acc = (0,acc ++ spans cs) := by
  induction fuel generalizing off cs acc with
  | zero => simp [pngWalkChunks] at h
  | succ fuel ih =>
    rw [pngWalkChunks] at h
    rw [walk]
    dsimp only at h ⊢
    split at h
    case isFalse ho =>
      cases h
      simp [ho,spans]
    case isTrue ho =>
      rw [ite_eq_left ho]
      split at h
      case isTrue => contradiction
      case isFalse hn =>
        rw [ite_eq_right hn]
        split at h
        case isTrue => contradiction
        case isFalse =>
          split at h
          case isTrue he =>
            cases h
            change (d.drop (off+4)).take 4 = cIEND at he
            simp [he,spans,show cIEND ≠ cIDAT by decide]
          case isFalse he =>
            change (d.drop (off+4)).take 4 ≠ cIEND at he
            cases hw : pngWalkChunks fuel d d.length (off + (8+rd32be d off+4)) with
            | error e => simp [hw] at h
            | ok rest =>
              rw [hw] at h
              cases h
              by_cases hk : (d.drop (off+4)).take 4 = cIDAT
              · simp [spans,hk] at hc
                have fits : ¬ (write && decide (acc.length ≥ cap)) = true := by
                  simp
                  intro hw'
                  specialize hc hw'
                  omega
                rw [ite_eq_left hk,ite_eq_right fits]
                rw [ih _ _ _ hw (by simp [spans]; intro h'; specialize hc h'; omega)]
                simp [spans,hk]
              · rw [ite_eq_right hk,ite_eq_right he]
                simp [spans,hk] at hc
                rw [ih _ _ _ hw (by simpa [spans] using hc)]
                simp [spans,hk]

end NANO.PngIdat
