import NANO.C.Proofs.NiGifParsed
import NANO.C.Proofs.NiGifLoad

namespace NANO.C.Proofs
open NANO NANO.C
set_option maxHeartbeats 2000000

/-- After collection, the decoder can reject an invalid palette reference
before a later LZW error. This is the remaining error-order alternative. -/
theorem ni_gif_load_collected (m : Mem) (h : GifInfo)
    (bd infoBd dataB outp dpp dsp stp imageBd word stop : Nat)
    (d infoBlk data : List UInt8)
    (hdr : gifHeader d.length d = .ok h)
    (header : GifHeaderOkExs m bd infoBd d.length d infoBlk h false)
    (safe : d.length ≤ (2^64-17)/8)
    (collect : gifCollectSubblocks d.length d d.length h.dataOffset = .ok (data,stop))
    (buf : GifCollectBuffers m word bd infoBd dataB outp dpp dsp stp imageBd data.length)
    (image : m imageBd = some (List.replicate 32 0))
    (bases : GifBasesDistinct bd dataB outp dpp dsp stp)
    (extra : GifLoadBasesDistinct infoBd imageBd bd dataB outp dpp dsp stp)
    (out : m outp = some (List.replicate h.outputSize 0))
    (p : m dpp = some (List.replicate gifPrefixSize 0))
    (s : m dsp = some (List.replicate gifSuffixSize 0))
    (stk : m stp = some (List.replicate gifStackSize 0)) :
    ∃ t code, ExS Gen.prog
      (gifLoadState bd infoBd dataB outp dpp dsp stp imageBd d.length word h.outputSize m false)
      gifLoadStmt (.ret (some (.int i32 code))) t ∧ t.ro = false ∧
      match gifDecodeInto d h data h.outputSize with
      | .ok px => code = 0 ∧ t.mem outp = some px ∧ t.mem imageBd = some (gifImageBlock h outp)
      | .error e => code = e ∨ code = 14 := by
  have sz : d.length < 2^64 := by omega
  have a := gif_header_parsed d _ h sz hdr
  have b := gif_bits_of_collect _ _ _ _ _ safe collect
  have col := Nat.lt_of_le_of_lt a.palette sz
  have init := gif_initial_memory h.minCodeSize
  have z := (gif_initial_memory 0 (by decide)).2.2
  cases eq : gifDecodeInto d h data h.outputSize with
  | ok px =>
    have small : h.minCodeSize ≤ 8 := by
      by_cases bad : h.minCodeSize > 8
      · simp [gifDecodeInto,bad] at eq
      · omega
    obtain ⟨t,run,mem,metadata,ro⟩ := ni_gif_load_exs m h bd infoBd dataB outp dpp dsp stp
      imageBd d infoBlk data _ _ _ px d.length word stop h.outputSize false rfl header rfl
      sz collect buf image bases extra out p s stk (init small).1 (init small).2.1 z
      a.bounds a.width a.output a.interlace a.transparent col a.palette b rfl eq
    exact ⟨t,0,run,ro,rfl,mem,metadata⟩
  | error e =>
    have range := gif_decode_error_range _ _ _ _ _ eq
    rcases ni_gif_load_decode_err_exs m h bd infoBd dataB outp dpp dsp stp imageBd d
      infoBlk data _ _ _ d.length word stop h.outputSize e false rfl (by omega) (by omega)
      header rfl sz collect buf image bases extra out p s stk (fun l => (init l).1)
      (fun l => (init l).2.1) z a.bounds a.width a.output a.interlace a.transparent
      col a.palette b eq with ⟨t,run,ro⟩ | ⟨t,run,ro⟩
    · exact ⟨t,e,run,ro,Or.inl rfl⟩
    · exact ⟨t,14,run,ro,Or.inr rfl⟩

end NANO.C.Proofs
