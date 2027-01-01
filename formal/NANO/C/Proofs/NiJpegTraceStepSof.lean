/-
  Build the SOF0 walk step directly from a successful SOF `jpegSeg`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.NiJpegHeaderTrace
import NANO.C.Proofs.NiJpegSofData

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace NANO.C.Proofs.Trace
open NANO NANO.C NANO.C.Proofs NANO.C.Proofs.Full NANO.C.Proofs.Success
  NANO.C.Proofs.SuccessFull NANO.C.Proofs.StateInv NANO.C.Proofs.SofData

noncomputable def sof_segment_step_of_spec
    (m : Mem) (bd ip size off segLen : Nat) (d blk : List UInt8) (ro : Bool)
    (hro : ro = false) (hm : m bd = some d) (hsl : size ≤ d.length)
    (hlen : d.length < 18446744073709551616)
    (hsize2 : size + 2 < 18446744073709551616)
    (hinfo : m ip = some blk) (hbdne : bd ≠ ip)
    (hltoff : off + 1 < size) (hmark : byteAt d off = 192)
    (hSegLen : rd16be d (off + 1) = segLen)
    (hspec : jpegSeg d size 192 (off + 1) st = .ok (st', SuccessFull.nextOffOf off segLen))
    (hinfoInv : InfoMatches blk st) :
    WalkSegI bd ip size d ro m off 192 segLen st st' := by
  classical
  obtain ⟨h0, h2, hb⟩ := SegMarker.jpegSeg_gates d size 192 (off + 1) st st'
    (SuccessFull.nextOffOf off segLen) hspec
  have hsize64 : size < 18446744073709551616 := by omega
  have hnotTrunc : ¬ off + 3 > size := by omega
  have hnotBad : ¬ (segLen < 2 ∨ off + 3 + segLen - 2 > size) := by omega
  have hseg2 : 2 ≤ segLen := by omega
  have hoff3 : off + 3 < 18446744073709551616 := by omega
  have hoff4 : off + 4 < 18446744073709551616 := by omega
  have hoffseg : off + 3 + segLen < 18446744073709551616 := by omega
  have hseg16 : segLen < 65536 := by
    simpa [hSegLen] using (rd16be_lt d (off + 1))
  have hdata := SofData.jpegSeg_sof_data d size (off + 1) st st' (SuccessFull.nextOffOf off segLen) hspec
  dsimp only at hdata
  obtain ⟨h6, hprec, hhgtNe', hwidNe', hncompVal', hsdl23', hgood'⟩ := hdata
  have hprec' : byteAt d (off + 1 + 2) = 8 := by
    simpa [Nat.add_assoc] using hprec
  have hhgtNe : rd16be d (off + 1 + 3) ≠ 0 := by
    simpa [show off + 1 + 3 = (off + 1) + 3 by omega] using hhgtNe'
  have hwidNe : rd16be d (off + 1 + 5) ≠ 0 := by
    simpa [show off + 1 + 5 = (off + 1) + 5 by omega] using hwidNe'
  have hncompVal : byteAt d (off + 1 + 7) = 1 ∨ byteAt d (off + 1 + 7) = 3 := by
    simpa [show off + 1 + 7 = (off + 1) + 7 by omega] using hncompVal'
  have hncomp8 : byteAt d (off + 1 + 7) < 256 := byteAt_lt d (off + 1 + 7)
  have h6' : 6 ≤ segLen - 2 := by omega
  have hbound' : off + 3 + segLen - 2 ≤ size := by omega
  have hsdl23 : 6 + 3 * byteAt d (off + 1 + 7) ≤ segLen - 2 := by
    have := hsdl23'
    have heq : byteAt d (off + 1 + 7) = byteAt d ((off + 1) + 7) := by
      congr 1 <;> omega
    omega
  have hcompLen : off + 3 + 6 + 3 * byteAt d (off + 1 + 7) ≤ d.length := by omega
  have hoff6 : off + 3 + 6 ≤ d.length := by omega
  have hgood : ∀ j, j < byteAt d (off + 1 + 7) →
      sfGood (fun j => byteAt d (off + 1 + 2 + 7 + j * 3))
        (fun j => byteAt d (off + 1 + 2 + 8 + j * 3)) j := by
    intro j hj
    have hj' : j < byteAt d (off + 1 + 7) := hj
    have h := hgood' j (by
      have heq : byteAt d ((off + 1) + 7) = byteAt d (off + 1 + 7) := by congr 1 <;> omega
      omega)
    have hfun : (fun i => byteAt d (off + 1 + 2 + 7 + i * 3)) =
        (fun i => byteAt d ((off + 1) + 9 + i * 3)) := by
      funext i; congr 1 <;> omega
    have hfun2 : (fun i => byteAt d (off + 1 + 2 + 8 + i * 3)) =
        (fun i => byteAt d ((off + 1) + 10 + i * 3)) := by
      funext i; congr 1 <;> omega
    rw [hfun, hfun2]
    exact h
  have hID : (d.drop (off + 3)).take 1 = [(byteAt d (off + 1 + 2)).toUInt8] := by
    have hk : off + 3 < d.length := by omega
    have hs := slice1_of_byteAt d (off + 3) hk
    rwa [show byteAt d (off + 3) = byteAt d (off + 1 + 2) by congr 1 <;> omega] at hs
  have hprec8 : byteAt d (off + 1 + 2) < 256 := by omega
  have hhgt : rd16be d (off + 3 + 1) = rd16be d (off + 1 + 3) := by congr 1 <;> omega
  have hhgt32 : rd16be d (off + 1 + 3) < 4294967296 :=
    lt_trans (rd16be_lt d _) (by norm_num)
  have hwid : rd16be d (off + 3 + 3) = rd16be d (off + 1 + 5) := by congr 1 <;> omega
  have hwid32 : rd16be d (off + 1 + 5) < 4294967296 :=
    lt_trans (rd16be_lt d _) (by norm_num)
  have hnc : (d.drop (off + 3 + 5)).take 1 = [(byteAt d (off + 1 + 7)).toUInt8] := by
    have hk : off + 3 + 5 < d.length := by omega
    have hs := slice1_of_byteAt d (off + 3 + 5) hk
    rwa [show off + 3 + 5 = off + 1 + 7 by omega] at hs
  have hId : ∀ j, j < byteAt d (off + 1 + 7) →
      (d.drop (off + 3 + 6 + j * 3)).take 1 =
        [(byteAt d (off + 1 + 2 + 6 + j * 3)).toUInt8] := by
    intro j hj
    have hk : off + 3 + 6 + j * 3 < d.length := by omega
    have hs := slice1_of_byteAt d (off + 3 + 6 + j * 3) hk
    rwa [show off + 3 + 6 + j * 3 = off + 1 + 2 + 6 + j * 3 by omega] at hs
  have hRaw : ∀ j, j < byteAt d (off + 1 + 7) →
      (d.drop (off + 3 + 7 + j * 3)).take 1 =
        [(byteAt d (off + 1 + 2 + 7 + j * 3)).toUInt8] := by
    intro j hj
    have hk : off + 3 + 7 + j * 3 < d.length := by omega
    have hs := slice1_of_byteAt d (off + 3 + 7 + j * 3) hk
    rwa [show off + 3 + 7 + j * 3 = off + 1 + 2 + 7 + j * 3 by omega] at hs
  have hQ : ∀ j, j < byteAt d (off + 1 + 7) →
      (d.drop (off + 3 + 8 + j * 3)).take 1 =
        [(byteAt d (off + 1 + 2 + 8 + j * 3)).toUInt8] := by
    intro j hj
    have hk : off + 3 + 8 + j * 3 < d.length := by omega
    have hs := slice1_of_byteAt d (off + 3 + 8 + j * 3) hk
    rwa [show off + 3 + 8 + j * 3 = off + 1 + 2 + 8 + j * 3 by omega] at hs
  exact sof_segment_ok_info m bd ip size off segLen d blk ro hro hm hsl hlen hinfo
    hbdne (by rw [hinfoInv.hlen]) hltoff hmark hnotTrunc hSegLen hnotBad hseg2 hseg16
    hoff3 hoff4 hoffseg st st' hinfoInv.channelsSlice hinfoInv.channels8 hID
    hprec8 hhgt hhgt32 hwid hwid32 hnc hncomp8 hoff6 hprec' hwidNe hhgtNe hncompVal
    hsdl23 hcompLen hId hRaw hQ hgood hspec hinfoInv

end NANO.C.Proofs.Trace
