import NANO.C.Proofs.NiJpegBlockRefine

namespace NANO.C.Proofs
open NANO.C

/-- A failing active block exits the generated loop without running its step.
    The block index may be nonzero, so the reader and predictors can include
    the effects of earlier blocks. -/
theorem jpegBlockLoop_error (st : JpegSt) (ent : List UInt8) (esize : Nat)
    (c base qtbl dcTbl acTbl : Nat)
    (infoPtr blockPtr declkPtr tmpPtr brPtr : Nat)
    (s : State) (dj : DJ)
    (inv : JpegBlockInv st ent esize c base qtbl dcTbl acTbl
      infoPtr blockPtr declkPtr tmpPtr brPtr s dj)
    (bound e : Nat) (hb : bound < 256) (active : inv.stage.bi < bound)
    (hl36 : s.locals 36 = some (.int ⟨8, false⟩ bound))
    (err : jpegDecodeBlock st ent esize dj c base qtbl dcTbl acTbl = .error e) :
    ∃ t, ExS Gen.prog s Gen.ni_jpeg_decode_into_loop2
      (.ret (some (.int ⟨32, true⟩ e))) t := by
  have block := jpeg_block_body_spec st ent esize c base qtbl dcTbl acTbl
    infoPtr blockPtr declkPtr tmpPtr brPtr s dj inv
  rw [err] at block
  obtain ⟨t, ht⟩ := block
  have casesC := inv.stage.hcCases
  have hc := inv.stage.hc256
  have hl := inv.stage.hl21
  rw [inv.hc] at casesC hc hl
  have body := loop2Then_of_block_with c hc (dcStmtOfNat c)
    (dcCongrOfNat c casesC) s t hl ht
  have cond := loop2_cond_of_invariant s inv.stage.bi bound inv.stage.hbi256 hb
    inv.stage.hl27 hl36
  rw [decide_eq_true active] at cond
  refine ⟨t, ?_⟩
  rw [loop2_body_eq]
  apply ExS.loop_ret
  rw [loop2Body_shape]
  exact ExS.ite cond (truthy_boolVal true) body

end NANO.C.Proofs
