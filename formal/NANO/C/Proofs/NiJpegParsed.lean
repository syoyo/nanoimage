import NANO.C.Proofs.NiJpegKraft
import NANO.C.Proofs.NiJpegLoadHeader
import NANO.C.Proofs.NiInfoSpec

namespace NANO.C.Proofs
open NANO NANO.C StateInv
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

private theorem scan_in_loop (d : Block) (size : Nat) (sz : size < 2^64)
    (fuel off : Nat) (st final : JpegSt)
    (run : jpegHeaderLoop fuel d size off st = .ok final) : final.scanOffset ≤ size := by
  induction fuel generalizing st off with
  | zero => cases run
  | succ n ih =>
    obtain ⟨off1,_,_,_,_,_,_,_,branch⟩ :=
      SpecOk.loop_step (n+1) size off d st final (by omega) run
    rcases branch with ⟨_,sos⟩ | ⟨_,st',next,_,recur⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,start,_,seg,fit,_⟩ :=
        SosFields.jpegSOS_fields d size (off1+1) st final sz sos
      omega
    · exact ih next st' recur

theorem jpeg_scan_in_input (d : Block) (size : Nat) (st : JpegSt)
    (sz : size < 2^64) (hdr : jpegHeaderSt size d = .ok st) : st.scanOffset ≤ size := by
  simp only [jpegHeaderSt,throw,throwThe,MonadExceptOf.throw,Except.bind,bind] at hdr
  split at hdr
  · contradiction
  exact scan_in_loop d size sz _ _ _ _ hdr

theorem jpeg_zero_coefficients (n : Nat) :
    jpegBlockWordsBytes (List.replicate n 0) = List.replicate (n*2) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,jpegBlockWordsBytes,ih,Nat.succ_mul,
      show n*2+2 = 2+n*2 by omega,List.replicate_add]
    rfl

/-- The LP64 pointer representation in the bit reader packs a 32-bit block
    and a 32-bit offset. This corollary uses a single input-length bound. -/
theorem ni_jpeg_load_parsed (m : Mem) (bd ip op bp dp tp brp cap : Nat)
    (d : Block) (st : JpegSt) (input : m bd = some d) (sz : d.length < 4294967295)
    (info : m ip = some (List.replicate 3328 0))
    (kraft : Trace.headerKraft d d.length (d.length + 1) 2 {})
    (hdr : jpegHeaderSt d.length d = .ok st)
    (distinct : JpegPtrDistinct (jpegPtrsOf bd ip op bp dp tp brp))
    (hbd : bd ≠ 0) (hip : ip ≠ 0) (hop : op ≠ 0) (hbp : bp ≠ 0)
    (hdp : dp ≠ 0) (htp : tp ≠ 0) (hbrp : brp ≠ 0)
    (bid : bd < 4294967296) (capacity : cap < 2^64)
    (tmp : Block) (mt : m tp = some tmp) (lt : tmp.length = 512)
    (out : m op = some (List.replicate (st.width * st.channels * st.height) 0))
    (coeff : m bp = some (List.replicate (st.nscan * 4 * 64 * 2) 0))
    (samples : m dp = some (List.replicate (st.nscan * 4 * 64) 0))
    (reader : m brp = some (jbrBlockVO bd 0 d.length 0 0 0 0 0 0 jpegReaderPadding)) :
    ∃ t, ExS Gen.prog (jpegLoadState bd ip op bp dp tp brp d.length cap m false)
        Gen.ni_jpeg_load_core.body
        (.ret (some (.int i32 (jpegResultCode (jpegDecodeInto st d.length d cap))))) t ∧
      ∀ px, jpegDecodeInto st d.length d cap = .ok px →
        t.mem op = some (jpegDecodeBytes d.length d cap) ∧ t.ro = false := by
  have valid := Trace.header_fit_of_kraft d d.length st kraft hdr
  rw [← jpeg_zero_coefficients] at coeff
  have off := jpeg_scan_in_input _ _ _ (by omega) hdr
  exact ni_jpeg_load_result_of_spec m bd ip op bp dp tp brp d.length cap d st false rfl
    input (Nat.le_refl _) (by omega) (by omega) _ info infoMatches_zero valid hdr distinct
    hbd hip hop hbp hdp htp hbrp bid off (by omega) capacity tmp mt lt
    d.length 0 0 0 0 0 0 (by decide) (by decide) (by decide) out coeff samples reader

namespace Info
def jpegValues (st : JpegSt) : Values :=
  ⟨st.width,st.height,st.channels,8,st.width * st.channels,st.width * st.channels * st.height⟩

theorem jpeg_parsed (m : Mem) (bd ip o scratch : Nat) (d : Block) (st : JpegSt)
    (input : m bd = some d) (sz : d.length + 2 < 2^64)
    (parsed : m ip = some (List.replicate 3328 0))
    (out : m o = some (List.replicate 40 0)) (bi : bd ≠ ip) (io : ip ≠ o)
    (kraft : Trace.headerKraft d d.length (d.length+1) 2 {})
    (hdr : jpegHeaderSt d.length d = .ok st) :
    Refines .jpeg m bd d.length ip o scratch (.ok (jpegValues st)) := by
  have valid := Trace.header_fit_of_kraft d d.length st kraft hdr
  have len : d.length < 18446744073709551616 := by omega
  let h : JpegHdr := ⟨st.width,st.height,st.channels,st.maxH,st.maxV,st.scanOffset⟩
  have spec : jpegHeader d.length d = .ok h := by
    simp [jpegHeader,hdr,h,bind,Except.bind,pure,Except.pure]
  obtain ⟨b,s,⟨t,run,mem⟩,eq,fields⟩ := jpegHeaderOkExs_of_spec m bd ip _ d false rfl
    input (Nat.le_refl _) len sz bi _ parsed infoMatches_zero valid h spec
  rw [hdr] at eq
  cases eq
  have layout := jpegLayout_of_headerSt _ _ _ len hdr
  have w : st.width ≠ 0 := by
    intro z
    have := layout.stride_pos
    simp [z] at this
  have y := Nat.ne_of_gt layout.height_pos
  have read : t.mem ip = some b := by rw [mem,Mem.upd_same]
  apply accept (k := .jpeg) io b (jpegValues st) run _ read
  · rw [fields.hlen]; decide
  · have ch : decodeLE [st.channels.toUInt8] = st.channels := by
      simp [decodeLE,Nat.mod_eq_of_lt fields.channels8]
    simp only [fromBlock,jpegValues,get,show u32.bytes = 4 from rfl,show u8.bytes = 1 from rfl,
      fields.widthSlice w,fields.heightSlice y,fields.channelsSlice,decodeLE_enc4 _ fields.width32,
      decodeLE_enc4 _ fields.height32,ch]
  · exact y
  · intro _
    have fit := (Nat.le_div_iff_mul_le layout.stride_pos).mp layout.height_cap
    change st.width * st.channels * st.height < 2^64
    rw [Nat.mul_comm]
    omega
  · rw [mem,Mem.upd_ne _ _ io.symm,out]

end Info
end NANO.C.Proofs
