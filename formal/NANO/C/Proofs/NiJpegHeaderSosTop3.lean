/-
  Top-level composition of `ni_jpeg_header_sos` (fid 52).

  `NiJpegHeaderSosTop2` already lands every rejecting branch (2/3/4/5/9/10)
  as an exact `ExS` of the generated whole body.  The missing piece is the
  successful path: its scan half is `sos_success_exs` (an `ExS` of `sosRest`)
  and its prologue half is the individual statement chain of
  `sos_to_s3_exs`.  `sos_success_full_exs` composes those two halves into an
  `ExS` of `Gen.ni_jpeg_header_sos.body` itself, using `sos_body_eq` and the
  right-nested `ExS.seq` chain (no `Stmt` equality is assumed).

  `ni_jpeg_header_sos_full_exs` then collects every branch, including the
  success branch, into one top-level statement.  The two remaining generated
  gates (budget overflow 7 and bad in-loop selector 8) are excluded by the
  well-formedness hypotheses of the corresponding disjuncts; Top2 supplies no
  separate branch lemma for them.

  Note on associativity: instead of composing a single `sosPrologueChain`
  statement under an enclosing `.seq` (which would need repeated
  `ExS.seq_assoc_iff` rewriting), the success proof uses the individual
  prologue statements supplied by `sos_to_s3_exs`, so the `ExS.seq` chain
  already has the right-nested shape of `sos_body_eq`.
-/
import Mathlib
import NANO.C.Gen
import NANO.C.Semantics
import NANO.C.Logic
import NANO.C.Lemmas
import NANO.Jpeg
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegHeaderSpec
import NANO.C.Proofs.NiJpegHeaderSos
import NANO.C.Proofs.NiJpegHeaderSosFull
import NANO.C.Proofs.NiJpegHeaderSosLoop
import NANO.C.Proofs.NiJpegHeaderSosTop2
import NANO.C.Mono

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000000
set_option maxHeartbeats 3000000

namespace NANO.C.Proofs
open NANO NANO.C

/-! ### The successful branch as an exact run of the generated body -/

theorem sos_success_full_exs (m : Mem) (bd ip size off segLen nscan sofN : Nat)
    (d blk : List UInt8) (compId sel sofIdx qIdx : Nat → Nat) (sofIds : List Nat)
    (width height channels restart : Nat) (haveRestart : Bool) (ro : Bool)
    (hro : ro = false)
    (hm : m bd = some d) (hsl : size ≤ d.length)
    (hdlen : d.length < 18446744073709551616)
    (hsize64 : size < 18446744073709551616) (hoff64 : off < 18446744073709551616)
    (hoff2 : off + 2 ≤ size) (hseg : rd16be d off = segLen)
    (hseg64 : off + segLen < 18446744073709551616)
    (hseg64plus : off + 2 + segLen < 18446744073709551616)
    (hsegGood : 6 ≤ segLen ∧ off + segLen ≤ size)
    (hinfo : m ip = some blk) (hlen : blk.length = 3328)
    (hwslice : (blk.drop 8).take 4 = encodeLE 4 width) (hw32 : width < 4294967296)
    (hhslice : (blk.drop 12).take 4 = encodeLE 4 height) (hh32 : height < 4294967296)
    (hchslice : (blk.drop 18).take 1 = [channels.toUInt8]) (hch8 : channels < 256)
    (hwne : width ≠ 0) (hhne : height ≠ 0) (hchvalid : channels = 1 ∨ channels = 3)
    (hnsslice : (d.drop (off + 2)).take 1 = [nscan.toUInt8]) (hns8 : nscan < 256)
    (hnsCh : nscan = channels) (hnscan7 : nscan ≤ 7) (hnscan3 : nscan ≤ 3)
    (hgood7 : 1 + nscan * 2 + 3 ≤ segLen - 2)
    (hbdne : bd ≠ ip)
    (hsl1 : ∀ j, j < nscan → (d.drop (off + 2 + 1 + j * 2)).take 1 = [(compId j).toUInt8])
    (hsl2 : ∀ j, j < nscan → (d.drop (off + 2 + 2 + j * 2)).take 1 = [(sel j).toUInt8])
    (hcomp8 : ∀ j, j < nscan → compId j < 256)
    (hsel8 : ∀ j, j < nscan → sel j < 256)
    (haddr1 : ∀ j, j < nscan → off + 2 + 1 + j * 2 < 18446744073709551616)
    (haddr2 : ∀ j, j < nscan → off + 2 + 2 + j * 2 < 18446744073709551616)
    (hlenD : ∀ j, j < nscan → off + 2 + 3 + j * 2 ≤ d.length)
    (hcnt : (blk.drop 22).take 1 = [sofN.toUInt8]) (hsofN8 : sofN < 256)
    (hids : ∀ j, j < sofN → (blk.drop (23 + j)).take 1 = [(sofIds.getD j 0).toUInt8])
    (hids8 : ∀ j, sofIds.getD j 0 < 256)
    (hFindAt : ∀ j, j < nscan → sofIds.getD (sofIdx j) 0 = compId j)
    (hFindBefore : ∀ j t, j < nscan → t < sofIdx j → sofIds.getD t 0 ≠ compId j)
    (hSofIdx : ∀ j, j < nscan → sofIdx j < sofN)
    (hSofIdx255 : ∀ j, j < nscan → sofIdx j ≠ 255)
    (htd3 : ∀ j, j < nscan → sel j / 16 ≤ 3)
    (hta3 : ∀ j, j < nscan → sel j % 16 ≤ 3)
    (hHuffD : ∀ j, j < nscan → (blk.drop (295 + sel j / 16)).take 1 = [(1 : Nat).toUInt8])
    (hHuffA : ∀ j, j < nscan → (blk.drop (295 + 4 + sel j % 16)).take 1 = [(1 : Nat).toUInt8])
    (hQIdx : ∀ j, j < nscan → (blk.drop (32 + sofIdx j)).take 1 = [(qIdx j).toUInt8])
    (hqIdx8 : ∀ j, j < nscan → qIdx j < 256)
    (hQuant : ∀ j, j < nscan → (blk.drop (35 + qIdx j)).take 1 = [(1 : Nat).toUInt8])
    (hsp64 : off + 2 + 1 + nscan * 2 + 2 < 18446744073709551616)
    (hspD : (d.drop (off + 2 + 1 + nscan * 2)).take 1 = [(0 : Nat).toUInt8] ∧
      (d.drop (off + 2 + 2 + nscan * 2)).take 1 = [(63 : Nat).toUInt8] ∧
      (d.drop (off + 2 + 3 + nscan * 2)).take 1 = [(0 : Nat).toUInt8])
    (hspLen : off + 2 + 4 + nscan * 2 ≤ d.length)
    (hrSlice : (blk.drop 16).take 2 = encodeLE 2 restart) (hr16 : restart < 65536)
    (hhrSlice : (blk.drop 3322).take 1 = [((if haveRestart then 1 else 0 : Nat)).toUInt8])
    (hgood10 : haveRestart = false ∨ restart = 0)
    (hscanOff64 : off + 2 + (segLen - 2) < 18446744073709551616) (hseg2 : 2 ≤ segLen) :
    ∃ s', ExS Gen.prog (sosInit bd ip size off m ro) Gen.ni_jpeg_header_sos.body
      (.ret (some (.int sosI32 0))) s' ∧
      SosPost ip m (sosFinalBlock blk (off + 2 + (segLen - 2)) nscan sofIdx sel)
        (.ret (some (.int sosI32 0))) s' := by
  obtain ⟨s1, s2, s2a, s2b, s3, s3c, htrG, hcall, hsetOff, hg3, hg4, hset5, hg5,
    hl03, hl13, hl23, hl33, hl43, hl53, hm3, hro3⟩ :=
    sos_to_s3_exs m bd ip size off segLen nscan width height channels d blk ro
      hro hm hsl hdlen hsize64 hoff64 hoff2 hseg hseg64 hseg64plus hsegGood hinfo hlen
      hwslice hw32 hhslice hh32 hchslice hch8 hwne hhne hchvalid hnsslice hns8 hnsCh
  let off2 := off + 2
  have hmD3 : s3c.mem bd = some d := by rw [hm3, hm]
  have hmI3 : s3c.mem ip = some blk := by rw [hm3, hinfo]
  obtain ⟨s', hrest, hmem', hro', hl2', hl3'⟩ :=
    sos_success_exs s3c bd ip off2 segLen nscan sofN d blk compId sel sofIdx qIdx sofIds
      restart haveRestart hl03 hl23 hl33 hl43 hl53 hmD3 hmI3 hro3 hbdne
      (by rw [← hseg]; exact rd16be_lt d off) hns8 hnscan7 hnscan3 hgood7 hdlen hlen
      (by intro j hj; simpa [off2] using hsl1 j hj)
      (by intro j hj; simpa [off2] using hsl2 j hj)
      hcomp8 hsel8
      (by intro j hj; simpa [off2] using haddr1 j hj)
      (by intro j hj; simpa [off2] using haddr2 j hj)
      (by intro j hj; simpa [off2] using hlenD j hj)
      hcnt hsofN8 hids hids8 hFindAt hFindBefore hSofIdx hSofIdx255
      htd3 hta3 hHuffD hHuffA hQIdx hqIdx8 hQuant
      (by simpa [off2] using hsp64)
      (by simpa [off2] using hspD)
      (by simpa [off2] using hspLen)
      hrSlice hr16 hhrSlice hgood10 (by simpa [off2] using hscanOff64) hseg2
  refine ⟨s', ?_, ?_⟩
  · rw [sos_body_eq]
    exact ExS.seq htrG (ExS.seq hcall (ExS.seq hsetOff (ExS.seq hg3
      (ExS.seq hg4 (ExS.seq hset5 (ExS.seq hg5 hrest))))))
  · refine ⟨?_, ?_, ?_⟩
    · simpa [off2, Mem.upd, hmI3] using congrArg (fun f => f ip) hmem'
    · exact hro'
    · intro j hj
      rw [hmem']
      simp [Mem.upd, hj, hm3]

/-! ### Unified top-level refinement -/

theorem ni_jpeg_header_sos_full_exs (m : Mem) (bd ip size off segLen nscan sofN : Nat)
    (d blk : List UInt8) (compId sel sofIdx qIdx : Nat → Nat) (sofIds : List Nat)
    (width height channels restart : Nat) (haveRestart : Bool)
    (b0 b1 b2 : Nat) (ro : Bool) (hro : ro = false)
    (hm : m bd = some d) (hsl : size ≤ d.length)
    (hdlen : d.length < 18446744073709551616)
    (hsize64 : size < 18446744073709551616) (hoff64 : off < 18446744073709551616)
    (hseg : rd16be d off = segLen) (hseg64 : off + segLen < 18446744073709551616)
    (hinfo : m ip = some blk) (hlen : blk.length = 3328)
    (hwslice : (blk.drop 8).take 4 = encodeLE 4 width) (hw32 : width < 4294967296)
    (hhslice : (blk.drop 12).take 4 = encodeLE 4 height) (hh32 : height < 4294967296)
    (hchslice : (blk.drop 18).take 1 = [channels.toUInt8]) (hch8 : channels < 256)
    (hnsslice : (d.drop (off + 2)).take 1 = [nscan.toUInt8]) (hns8 : nscan < 256)
    (hnsCh : nscan = channels) (hbdne : bd ≠ ip)
    (hcnt : (blk.drop 22).take 1 = [sofN.toUInt8]) (hsofN8 : sofN < 256)
    (hids : ∀ j, j < sofN → (blk.drop (23 + j)).take 1 = [(sofIds.getD j 0).toUInt8])
    (hids8 : ∀ j, sofIds.getD j 0 < 256)
    (hFindAt : ∀ j, j < nscan → sofIds.getD (sofIdx j) 0 = compId j)
    (hFindBefore : ∀ j t, j < nscan → t < sofIdx j → sofIds.getD t 0 ≠ compId j)
    (hSofIdx : ∀ j, j < nscan → sofIdx j < sofN)
    (hSofIdx255 : ∀ j, j < nscan → sofIdx j ≠ 255)
    (htd3 : ∀ j, j < nscan → sel j / 16 ≤ 3)
    (hta3 : ∀ j, j < nscan → sel j % 16 ≤ 3)
    (hHuffD : ∀ j, j < nscan → (blk.drop (295 + sel j / 16)).take 1 = [(1 : Nat).toUInt8])
    (hHuffA : ∀ j, j < nscan → (blk.drop (295 + 4 + sel j % 16)).take 1 = [(1 : Nat).toUInt8])
    (hQIdx : ∀ j, j < nscan → (blk.drop (32 + sofIdx j)).take 1 = [(qIdx j).toUInt8])
    (hqIdx8 : ∀ j, j < nscan → qIdx j < 256)
    (hQuant : ∀ j, j < nscan → (blk.drop (35 + qIdx j)).take 1 = [(1 : Nat).toUInt8])
    (hrSlice : (blk.drop 16).take 2 = encodeLE 2 restart) (hr16 : restart < 65536)
    (hhrSlice : (blk.drop 3322).take 1 = [((if haveRestart then 1 else 0 : Nat)).toUInt8])
    (code : Nat)
    (Hcase :
      (code = 2 ∧ off < size ∧ off + 2 ≤ d.length ∧ off + 2 > size) ∨
      (code = 3 ∧ off + 2 ≤ size ∧ off + 2 + segLen < 18446744073709551616 ∧
        (segLen < 6 ∨ off + segLen > size)) ∨
      (code = 4 ∧ off + 2 ≤ size ∧ off + 2 + segLen < 18446744073709551616 ∧
        (6 ≤ segLen ∧ off + segLen ≤ size) ∧
        (width = 0 ∨ height = 0 ∨ channels ≠ 1 ∧ channels ≠ 3)) ∨
      (code = 5 ∧ off + 2 ≤ size ∧ off + 2 + segLen < 18446744073709551616 ∧
        (6 ≤ segLen ∧ off + segLen ≤ size) ∧ width ≠ 0 ∧ height ≠ 0 ∧
        (channels = 1 ∨ channels = 3) ∧
        (nscan ≠ channels ∨ nscan ≠ 1 ∧ nscan ≠ 3)) ∨
      (code = 9 ∧ off + 2 ≤ size ∧ off + 2 + segLen < 18446744073709551616 ∧
        (6 ≤ segLen ∧ off + segLen ≤ size) ∧ width ≠ 0 ∧ height ≠ 0 ∧
        (channels = 1 ∨ channels = 3) ∧ nscan ≤ 7 ∧
        (1 + nscan * 2 + 3 ≤ segLen - 2) ∧
        (∀ j, j < nscan → (d.drop (off + 2 + 1 + j * 2)).take 1 = [(compId j).toUInt8]) ∧
        (∀ j, j < nscan → (d.drop (off + 2 + 2 + j * 2)).take 1 = [(sel j).toUInt8]) ∧
        (∀ j, j < nscan → compId j < 256) ∧ (∀ j, j < nscan → sel j < 256) ∧
        (∀ j, j < nscan → off + 2 + 1 + j * 2 < 18446744073709551616) ∧
        (∀ j, j < nscan → off + 2 + 2 + j * 2 < 18446744073709551616) ∧
        (∀ j, j < nscan → off + 2 + 3 + j * 2 ≤ d.length) ∧
        (off + 2 + 1 + nscan * 2 + 2 < 18446744073709551616) ∧
        (d.drop (off + 2 + 1 + nscan * 2)).take 1 = [b0.toUInt8] ∧
        (d.drop (off + 2 + 2 + nscan * 2)).take 1 = [b1.toUInt8] ∧
        (d.drop (off + 2 + 3 + nscan * 2)).take 1 = [b2.toUInt8] ∧
        off + 2 + 4 + nscan * 2 ≤ d.length ∧ b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧
        (b0 ≠ 0 ∨ b1 ≠ 63 ∨ b2 ≠ 0)) ∨
      (code = 10 ∧ off + 2 ≤ size ∧ off + 2 + segLen < 18446744073709551616 ∧
        (6 ≤ segLen ∧ off + segLen ≤ size) ∧ width ≠ 0 ∧ height ≠ 0 ∧
        (channels = 1 ∨ channels = 3) ∧ nscan ≤ 7 ∧ nscan ≤ 3 ∧
        (1 + nscan * 2 + 3 ≤ segLen - 2) ∧
        (∀ j, j < nscan → (d.drop (off + 2 + 1 + j * 2)).take 1 = [(compId j).toUInt8]) ∧
        (∀ j, j < nscan → (d.drop (off + 2 + 2 + j * 2)).take 1 = [(sel j).toUInt8]) ∧
        (∀ j, j < nscan → compId j < 256) ∧ (∀ j, j < nscan → sel j < 256) ∧
        (∀ j, j < nscan → off + 2 + 1 + j * 2 < 18446744073709551616) ∧
        (∀ j, j < nscan → off + 2 + 2 + j * 2 < 18446744073709551616) ∧
        (∀ j, j < nscan → off + 2 + 3 + j * 2 ≤ d.length) ∧
        (off + 2 + 1 + nscan * 2 + 2 < 18446744073709551616) ∧
        (d.drop (off + 2 + 1 + nscan * 2)).take 1 = [(0 : Nat).toUInt8] ∧
        (d.drop (off + 2 + 2 + nscan * 2)).take 1 = [(63 : Nat).toUInt8] ∧
        (d.drop (off + 2 + 3 + nscan * 2)).take 1 = [(0 : Nat).toUInt8] ∧
        off + 2 + 4 + nscan * 2 ≤ d.length ∧
        (haveRestart = true ∧ restart ≠ 0) ∧
        off + 2 + (segLen - 2) < 18446744073709551616 ∧ 2 ≤ segLen) ∨
      (code = 0 ∧ off + 2 ≤ size ∧ off + 2 + segLen < 18446744073709551616 ∧
        (6 ≤ segLen ∧ off + segLen ≤ size) ∧ width ≠ 0 ∧ height ≠ 0 ∧
        (channels = 1 ∨ channels = 3) ∧ nscan ≤ 7 ∧ nscan ≤ 3 ∧
        (1 + nscan * 2 + 3 ≤ segLen - 2) ∧
        (∀ j, j < nscan → (d.drop (off + 2 + 1 + j * 2)).take 1 = [(compId j).toUInt8]) ∧
        (∀ j, j < nscan → (d.drop (off + 2 + 2 + j * 2)).take 1 = [(sel j).toUInt8]) ∧
        (∀ j, j < nscan → compId j < 256) ∧ (∀ j, j < nscan → sel j < 256) ∧
        (∀ j, j < nscan → off + 2 + 1 + j * 2 < 18446744073709551616) ∧
        (∀ j, j < nscan → off + 2 + 2 + j * 2 < 18446744073709551616) ∧
        (∀ j, j < nscan → off + 2 + 3 + j * 2 ≤ d.length) ∧
        (off + 2 + 1 + nscan * 2 + 2 < 18446744073709551616) ∧
        (d.drop (off + 2 + 1 + nscan * 2)).take 1 = [(0 : Nat).toUInt8] ∧
        (d.drop (off + 2 + 2 + nscan * 2)).take 1 = [(63 : Nat).toUInt8] ∧
        (d.drop (off + 2 + 3 + nscan * 2)).take 1 = [(0 : Nat).toUInt8] ∧
        off + 2 + 4 + nscan * 2 ≤ d.length ∧
        (haveRestart = false ∨ restart = 0) ∧
        off + 2 + (segLen - 2) < 18446744073709551616 ∧ 2 ≤ segLen)) :
    ∃ s' blkF, ExS Gen.prog (sosInit bd ip size off m ro) Gen.ni_jpeg_header_sos.body
      (.ret (some (.int sosI32 code))) s' ∧ SosPost ip m blkF
        (.ret (some (.int sosI32 code))) s' := by
  rcases Hcase with
    hcase | hcase | hcase | hcase | hcase | hcase | hcase
  · rcases hcase with ⟨rfl, hoff, hoff2d, hbad⟩
    obtain ⟨s', hs⟩ := sos_err2_exs m bd ip size off d blk ro hro hm hsl hdlen hoff hoff2d
      hinfo hbad
    exact ⟨s', blk, hs⟩
  · rcases hcase with ⟨rfl, hoff2, hseg64plus, hbad⟩
    obtain ⟨s', hs⟩ := sos_err3_exs m bd ip size off segLen d blk ro hro hm hsl hdlen
      hsize64 hoff64 hoff2 hseg hseg64 hinfo hseg64plus hbad
    exact ⟨s', blk, hs⟩
  · rcases hcase with ⟨rfl, hoff2, hseg64plus, hsegGood, hbad⟩
    obtain ⟨s', hs⟩ := sos_err4_exs m bd ip size off segLen width height channels d blk ro
      hro hm hsl hdlen hsize64 hoff64 hoff2 hseg hseg64 hseg64plus hsegGood hinfo hlen
      hwslice hw32 hhslice hh32 hchslice hch8 hbad
    exact ⟨s', blk, hs⟩
  · rcases hcase with ⟨rfl, hoff2, hseg64plus, hsegGood, hwne, hhne, hchvalid, hbad⟩
    obtain ⟨s', hs⟩ := sos_err5_exs m bd ip size off segLen nscan width height channels d blk
      ro hro hm hsl hdlen hsize64 hoff64 hoff2 hseg hseg64 hseg64plus hsegGood hinfo hlen
      hwslice hw32 hhslice hh32 hchslice hch8 hwne hhne hchvalid hnsslice hns8 hnsCh hbad
    exact ⟨s', blk, hs⟩
  · rcases hcase with ⟨rfl, hoff2, hseg64plus, hsegGood, hwne, hhne, hchvalid, hnscan7,
      hgood7, hsl1, hsl2, hcomp8, hsel8, haddr1, haddr2, hlenD, hsp64, hslB0, hslB1,
      hslB2, hslenB, hb08, hb18, hb28, hbad9⟩
    obtain ⟨s', hs⟩ := sos_err9_exs m bd ip size off segLen nscan sofN d blk compId sel sofIdx qIdx sofIds
      width height channels ro hro hm hsl hdlen hsize64 hoff64 hoff2 hseg hseg64
      hseg64plus hsegGood hinfo hlen hwslice hw32 hhslice hh32 hchslice hch8 hwne hhne
      hchvalid hnsslice hns8 hnsCh hnscan7 hgood7 hbdne hsl1 hsl2 hcomp8 hsel8 haddr1
      haddr2 hlenD hcnt hsofN8 hids hids8 hFindAt hFindBefore hSofIdx hSofIdx255 htd3 hta3
      hHuffD hHuffA hQIdx hqIdx8 hQuant hsp64 b0 b1 b2 hb08 hb18 hb28 hslB0 hslB1 hslB2
      hslenB hbad9
    exact ⟨s', sosPatchesFrom blk nscan sofIdx sel, hs⟩
  · rcases hcase with ⟨rfl, hoff2, hseg64plus, hsegGood, hwne, hhne, hchvalid, hnscan7,
      hnscan3, hgood7, hsl1, hsl2, hcomp8, hsel8, haddr1, haddr2, hlenD, hsp64, hslB0,
      hslB1, hslB2, hslenB, hbad10, hscanOff64, hseg2⟩
    obtain ⟨s', hs⟩ := sos_err10_exs m bd ip size off segLen nscan sofN d blk compId sel sofIdx qIdx
      sofIds width height channels restart haveRestart ro hro hm hsl hdlen hsize64 hoff64
      hoff2 hseg hseg64 hseg64plus hsegGood hinfo hlen hwslice hw32 hhslice hh32 hchslice
      hch8 hwne hhne hchvalid hnsslice hns8 hnsCh hnscan7 hnscan3 hgood7 hbdne hsl1 hsl2
      hcomp8 hsel8 haddr1 haddr2 hlenD hcnt hsofN8 hids hids8 hFindAt hFindBefore hSofIdx
      hSofIdx255 htd3 hta3 hHuffD hHuffA hQIdx hqIdx8 hQuant hsp64 hslB0 hslB1 hslB2
      hslenB hrSlice hr16 hhrSlice hbad10 hscanOff64 hseg2
    exact ⟨s', sosPatchesFrom blk nscan sofIdx sel, hs⟩
  · rcases hcase with ⟨rfl, hoff2, hseg64plus, hsegGood, hwne, hhne, hchvalid, hnscan7,
      hnscan3, hgood7, hsl1, hsl2, hcomp8, hsel8, haddr1, haddr2, hlenD, hsp64, hslB0,
      hslB1, hslB2, hslenB, hgood10, hscanOff64, hseg2⟩
    obtain ⟨s', hs⟩ := sos_success_full_exs m bd ip size off segLen nscan sofN d blk compId sel sofIdx qIdx
      sofIds width height channels restart haveRestart ro hro hm hsl hdlen hsize64 hoff64
      hoff2 hseg hseg64 hseg64plus hsegGood hinfo hlen hwslice hw32 hhslice hh32 hchslice
      hch8 hwne hhne hchvalid hnsslice hns8 hnsCh hnscan7 hnscan3 hgood7 hbdne hsl1 hsl2
      hcomp8 hsel8 haddr1 haddr2 hlenD hcnt hsofN8 hids hids8 hFindAt hFindBefore hSofIdx
      hSofIdx255 htd3 hta3 hHuffD hHuffA hQIdx hqIdx8 hQuant hsp64
      ⟨hslB0, hslB1, hslB2⟩ hslenB hrSlice hr16 hhrSlice hgood10 hscanOff64 hseg2
    exact ⟨s', sosFinalBlock blk (off + 2 + (segLen - 2)) nscan sofIdx sel, hs⟩

end NANO.C.Proofs
