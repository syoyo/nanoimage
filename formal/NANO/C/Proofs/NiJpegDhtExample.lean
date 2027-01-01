import NANO.C.Proofs.NiJpegHeaderTraceBuild
namespace NANO.C.Proofs.Trace
open NANO NANO.C
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

/-- Same one-component JPEG as cdiff.py's minimal fixture, with a
    length-one DC code and a length-one AC end-of-block code. -/
def minimal : List UInt8 :=
  [255,216,255,219,0,67,0] ++ List.replicate 64 1 ++
  [255,192,0,11,8,0,1,0,1,1,1,17,0] ++
  [255,196,0,20,0,1] ++ List.replicate 16 0 ++
  [255,196,0,20,16,1] ++ List.replicate 16 0 ++
  [255,218,0,8,1,1,0,0,63,0,63,255,217]

private theorem oneCode : dhtBuildValid (1 :: List.replicate 15 0) 16 1 0 0 := by
  simp [dhtBuildValid,List.getD,List.replicate_succ]

private theorem both (off : Nat) (h : off = 88 ∨ off = 110) :
    DhtExtract.tablesFit minimal off 18 19 0 := by
  rcases h with rfl | rfl
  all_goals
    apply fun _ => And.intro oneCode ?_
    intro impossible
    exact False.elim ((by decide : ¬ 18 < 18) impossible)

private def advance (off : Nat) (s : JpegSt) : JpegSt × Nat :=
  let marker := jpegSkipFF (minimal.length+1) minimal minimal.length off
  match jpegSeg minimal minimal.length (byteAt minimal marker) (marker+1) s with
  | .ok pair => pair
  | .error _ => (s,0)

private theorem nextStep (n off : Nat) (s : JpegSt)
    (fit : let marker := jpegSkipFF (minimal.length+1) minimal minimal.length off
           let len := rd16be minimal (marker+1) - 2
           byteAt minimal marker = 196 → DhtExtract.tablesFit minimal (marker+3) len (len+1) 0)
    (next : headerTablesFit minimal minimal.length n (advance off s).2 (advance off s).1) :
    headerTablesFit minimal minimal.length (n+1) off s := by
  refine ⟨fit,?_⟩
  intro _ u pos eq
  unfold advance at next
  simp only [eq] at next
  exact next

theorem minimal_tables_fit :
    headerTablesFit minimal minimal.length (minimal.length+1) 2 {} := by
  change headerTablesFit minimal minimal.length 142 2 {}
  apply nextStep
  · exact fun h => False.elim ((by decide : ¬ 219 = 196) h)
  apply nextStep
  · exact fun h => False.elim ((by decide : ¬ 192 = 196) h)
  apply nextStep
  · exact fun _ => both 88 (.inl rfl)
  apply nextStep
  · exact fun _ => both 110 (.inr rfl)
  exact ⟨fun h => False.elim ((by decide : ¬ 218 = 196) h),fun h => False.elim (h rfl)⟩
end NANO.C.Proofs.Trace
