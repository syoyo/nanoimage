import NANO.C.Proofs.NiJpegHeaderFinal
import NANO.C.Proofs.NiJpegLoad
import NANO.C.Proofs.NiInfoSpec

namespace NANO.C.Proofs
open NANO NANO.C StateInv

/-- The same failing parser execution serves both public core bodies. -/
theorem jpeg_rejected_entries (m : Mem) (bd ip o scratch op bp dp tp brp cap : Nat)
    (d blk : Block) (code : Nat) (input : m bd = some d)
    (len : d.length < Final.U64MAX) (parsed : m ip = some blk)
    (bi : bd ≠ ip) (io : ip ≠ o)
    (spec : jpegHeader d.length d = .error code)
    (cases : Final.Covered d.length d blk code) :
    Info.Refines .jpeg m bd d.length ip o scratch (.error code) ∧
    ∃ s', ExS Gen.prog (jpegLoadState bd ip op bp dp tp brp d.length cap m false)
        jpegLoadStmt (.ret (some (.int i32 code))) s' ∧
      (∃ blkF, s'.mem = m.upd ip blkF) ∧ s'.ro = false := by
  obtain ⟨pos,small⟩ := cases.bounds
  obtain ⟨t,b,run,mem,_⟩ := Final.ni_jpeg_header_exs m bd ip _ d false rfl input
    (Nat.le_refl _) len blk parsed bi code spec cases
  exact ⟨Info.reject (k:=.jpeg) (t:=t) io pos small run,
    ni_jpeg_load_short_exs m bd ip op bp dp tp brp d.length cap code false rfl
      (Nat.ne_of_gt pos) small ⟨t,run,b,mem⟩⟩

theorem jpeg_signature_rejected (m : Mem) (bd ip o scratch op bp dp tp brp cap : Nat)
    (d blk : Block) (input : m bd = some d)
    (len : d.length < Final.U64MAX) (parsed : m ip = some blk)
    (bi : bd ≠ ip) (io : ip ≠ o)
    (bad : ¬ Final.SOIok d.length d) :
    Info.Refines .jpeg m bd d.length ip o scratch (.error 1) ∧
    ∃ s', ExS Gen.prog (jpegLoadState bd ip op bp dp tp brp d.length cap m false)
        jpegLoadStmt (.ret (some (.int i32 1))) s' ∧
      (∃ blkF, s'.mem = m.upd ip blkF) ∧ s'.ro = false := by
  have fail : d.length < 4 ∨ byteAt d 0 ≠ 255 ∨ byteAt d 1 ≠ 216 := by
    unfold Final.SOIok at bad
    by_contra h
    simp only [not_or, not_lt, not_not] at h
    exact bad h
  have spec : jpegHeader d.length d = .error 1 := by
    simp only [jpegHeader, jpegHeaderSt, if_pos fail]
    rfl
  exact jpeg_rejected_entries m bd ip o scratch op bp dp tp brp cap d blk 1 input
    len parsed bi io spec (.inl ⟨rfl,bad⟩)

end NANO.C.Proofs
