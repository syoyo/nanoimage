/-
  Axiom audit for the nanoimage refinement top theorems.

  `tools/gate.py` checks that every theorem listed in
  `tools/top_theorems.txt` has a `#print axioms` line below, builds this module,
  runs it through `lake env lean`, and rejects any axiom outside
  `{propext, Classical.choice, Quot.sound}` (in particular `sorryAx`,
  `Lean.ofReduceBool`, and `Lean.trustCompiler`).

  Keep this list in sync with the manifest. Grow it as new top theorems land.
-/
import NANO.C.Proofs.Core
import NANO.C.Proofs.NiCoreBuffers
import NANO.C.Proofs.NiBmpHeader
import NANO.C.Proofs.NiBmpDecodeInto
import NANO.C.Proofs.NiBmpLoad
import NANO.C.Proofs.NiBmpDecodeFail
import NANO.C.Proofs.NiBmpDecodeFail2
import NANO.C.Proofs.NiTgaHeaderExs
import NANO.C.Proofs.NiTgaWritePixel
import NANO.C.Proofs.NiTgaDecode
import NANO.C.Proofs.NiTgaLoadCompose
import NANO.C.Proofs.NiGifHeader
import NANO.C.Proofs.NiGifHeaderOk
import NANO.Gif
import NANO.GifLzw
import NANO.C.Proofs.NiGifDecodeTop
import NANO.C.Proofs.NiGifLoad
import NANO.C.Proofs.NiPngPassSize
import NANO.C.Proofs.NiPngCrc
import NANO.C.Proofs.NiPngUnfilter
import NANO.C.Proofs.NiPngHeaderLoop
import NANO.C.Proofs.NiPngHeaderTop
import NANO.C.Proofs.NiPngHeaderOk
import NANO.C.Proofs.NiPngDecodeRawTop
import NANO.C.Proofs.NiJpegSosFields
import NANO.C.Proofs.NiJpegIdctHelpers
import NANO.C.Proofs.NiJpegIdctFinish
import NANO.C.Proofs.NiJpegIdctBlock
import NANO.C.Proofs.NiJpegBrFill
import NANO.C.Proofs.NiJpegBrGetBits
import NANO.C.Proofs.NiJpegHuffmanTop
import NANO.C.Proofs.NiJpegDecodeMcu
import NANO.C.Proofs.NiJpegHeaderDqt
import NANO.C.Proofs.NiJpegHeaderSosInv
import NANO.C.Proofs.NiJpegHeaderDhtFold
import NANO.C.Proofs.NiJpegHeaderFinal
import NANO.C.Proofs.NiJpegHeaderSuccessFull
import NANO.C.Proofs.NiJpegHeaderOk
import NANO.C.Proofs.NiJpegDecodeSpec
import NANO.C.Proofs.NiJpegLoad
import NANO.C.Proofs.NiJpegLoadHeader

/-! ### Phase 1 helpers -/

#print axioms NANO.C.Proofs.ni_read_u16le_exs
#print axioms NANO.C.Proofs.ni_read_u32le_exs
#print axioms NANO.C.Proofs.ni_read_i32le_exs
#print axioms NANO.C.Proofs.ni_read_u16be_exs
#print axioms NANO.C.Proofs.ni_read_u32be_exs
#print axioms NANO.C.Proofs.ni_size_mul_exs_ok
#print axioms NANO.C.Proofs.ni_size_mul_exs_fail
#print axioms NANO.C.Proofs.ni_size_add_exs_ok
#print axioms NANO.C.Proofs.ni_size_add_exs_fail
#print axioms NANO.C.Proofs.ni_clamp_u8_exs
#print axioms NANO.C.Proofs.ni_scale_to_8bit_exs_ok
#print axioms NANO.C.Proofs.ni_scale_to_8bit_exs_fail
#print axioms NANO.C.Proofs.ni_read_packed_bits_exs
#print axioms NANO.C.Proofs.ni_paeth_exs
#print axioms NANO.C.Proofs.ni_zero_bytes_exs
#print axioms NANO.C.Proofs.ni_copy_bytes_exs
#print axioms NANO.C.Proofs.ni_row_add_u8_scalar_exs

/-! ### BMP -/

#print axioms NANO.C.Proofs.ni_bmp_header_exs
#print axioms NANO.C.Proofs.ni_bmp_decode_into_ok_exs
#print axioms NANO.C.Proofs.ni_bmp_load_exs
#print axioms NANO.C.Proofs.ni_bmp_decode_into_out_cap_exs
#print axioms NANO.C.Proofs.ni_bmp_decode_into_trunc_mulfits_exs
#print axioms NANO.C.Proofs.ni_bmp_decode_into_trunc_pixels_exs
#print axioms NANO.C.Proofs.ni_bmp_decode_into_trunc_palette_exs

/-! ### TGA -/

#print axioms NANO.C.Proofs.ni_tga_header_exs
#print axioms NANO.C.Proofs.ni_tga_write_pixel_exs
#print axioms NANO.C.Proofs.ni_tga_decode_into_ok_exs
#print axioms NANO.C.Proofs.ni_tga_load_exs

/-! ### GIF header -/

#print axioms NANO.C.Proofs.ni_gif_header_short_exs
#print axioms NANO.C.Proofs.ni_gif_header_sig0_exs
#print axioms NANO.C.Proofs.ni_gif_header_sig4_exs
#print axioms NANO.C.Proofs.ni_gif_header_sig5_exs
#print axioms NANO.C.Proofs.ni_gif_header_dims_exs
#print axioms NANO.C.Proofs.ni_gif_header_gct_exs
#print axioms NANO.C.Proofs.ni_gif_header_trailer_exs

/-! ### PNG -/

#print axioms NANO.C.Proofs.ni_png_pass_size_exs
#print axioms NANO.C.Proofs.ni_png_crc32_exs
#print axioms NANO.C.Proofs.ni_png_crc32_at_exs
#print axioms NANO.C.Proofs.ni_png_unfilter_row_exs

/-! ### PNG header loop / top -/

#print axioms NANO.C.Proofs.ni_png_header_loop_exs
#print axioms NANO.C.Proofs.ni_png_header_loop_exs_init
#print axioms NANO.C.Proofs.ni_png_header_exs
#print axioms NANO.C.Proofs.ni_png_header_ok_exs

/-! ### PNG raw decode / load (M5) -/

#print axioms NANO.C.Proofs.ni_png_decode_raw_into_exs
#print axioms NANO.C.Proofs.ni_png_load_concrete_exs
#print axioms NANO.C.Proofs.pdr_row_loop_exs
#print axioms NANO.C.Proofs.pdr_pass_loop_exs
#print axioms NANO.C.Proofs.ni_png_load_exs

/-! ### JPEG -/

#print axioms NANO.C.Proofs.ni_jpeg_idct_acc_i16_exs
#print axioms NANO.C.Proofs.ni_jpeg_idct_acc_i64_exs
#print axioms NANO.C.Proofs.ni_jpeg_idct_finish_exs
#print axioms NANO.C.Proofs.ni_jpeg_idct_pass1_exs
#print axioms NANO.C.Proofs.ni_jpeg_idct_pass2_exs
#print axioms NANO.C.Proofs.ni_jpeg_idct_block_exs
#print axioms NANO.C.Proofs.ni_jpeg_br_fill_exs
#print axioms NANO.C.Proofs.ni_jpeg_br_get_bits_exs
#print axioms NANO.C.Proofs.ni_jpeg_decode_huffman_exs
#print axioms NANO.C.Proofs.ni_jpeg_decode_mcu_exs
#print axioms NANO.C.Proofs.ni_jpeg_header_dqt_exs
#print axioms NANO.C.Proofs.Final.ni_jpeg_header_exs
#print axioms NANO.C.Proofs.SuccessFull.ni_jpeg_header_exs_ok
#print axioms NANO.C.Proofs.SuccessFull.jpegHeaderOkExs_of_spec
#print axioms NANO.C.Proofs.SuccessFull.jpegHeaderOkExs_of_spec_zero
#print axioms NANO.C.Proofs.SosFields.jpegSOS_fields
#print axioms NANO.C.Proofs.Final.ni_jpeg_decode_into_exs
#print axioms NANO.C.Proofs.ni_jpeg_load_exs
#print axioms NANO.C.Proofs.ni_jpeg_load_short_exs
#print axioms NANO.C.Proofs.jpegHeaderOkExs_of_spec
#print axioms NANO.C.Proofs.ni_jpeg_load_exs_of_spec
#print axioms NANO.C.Proofs.SuccessFull.ni_jpeg_header_exs_ok_of_trace

/-! ### JPEG info-block invariant layer -/

#print axioms NANO.C.Proofs.StateInv.dri_preserves
#print axioms NANO.C.Proofs.StateInv.sof_preserves
#print axioms NANO.C.Proofs.sos_preserves_info
#print axioms NANO.C.Proofs.dht_seg_preserves_info
#print axioms NANO.C.Proofs.dhtSpecApply_preserves_info

/-! ### BMP mid-decode palette-index failure -/

#print axioms NANO.C.Proofs.ni_bmp_decode_into_palette_index_exs

/-! ### GIF descriptor spec layer -/

#print axioms NANO.gifFindImage_desc_ok
#print axioms NANO.gifFindImage_desc_fields
#print axioms NANO.C.Proofs.ni_gif_header_loop1_exs
#print axioms NANO.C.Proofs.ni_gif_header_ok_exs

/-! ### GIF decode and load (M7) -/

#print axioms NANO.gifDecode_eq_gifDecodeInto
#print axioms NANO.C.Proofs.ni_gif_decode_into_exs
#print axioms NANO.C.Proofs.ni_gif_decode_into_err_exs
#print axioms NANO.C.Proofs.ni_gif_load_exs
#print axioms NANO.C.Proofs.ni_gif_load_short_exs
#print axioms NANO.C.Proofs.ni_gif_load_decode_err_exs
