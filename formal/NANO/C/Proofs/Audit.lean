import NANO.C.Proofs.NiJpegKraftExact
import NANO.C.Proofs.NiJpegKraft
import NANO.C.Proofs.NiJpegDqtReject
import NANO.C.Proofs.NiJpegNoScan
import NANO.C.Proofs.NiJpegReject
import NANO.C.Proofs.NiPngTotal
import NANO.C.Proofs.NiInflateChains
import NANO.C.Proofs.NiInfoTotal
import NANO.C.Proofs.NiJpegParsed
import NANO.C.Proofs.NiInfoPng
import NANO.C.Proofs.NiGifTotal
import NANO.C.Proofs.NiPngNativeLoad
import NANO.C.Proofs.NiPngNative
import NANO.C.Proofs.NiInflateStream
import NANO.C.Proofs.NiInflateRaw
import NANO.C.Proofs.NiInflateDynamic
import NANO.C.Proofs.NiInflateCodes
import NANO.C.Proofs.NiInflateProgress
import NANO.C.Proofs.NiJpegDhtExample
import NANO.C.Proofs.NiInflateDynamicEnd
import NANO.C.Proofs.NiInflateFixed
import NANO.C.Proofs.NiInflateBuild
import NANO.C.Proofs.NiInflateSymbol
import NANO.C.Proofs.NiZlibReference
import NANO.C.Proofs.NiZlibFrame
import NANO.C.Proofs.NiInfo
import NANO.C.Proofs.NiPngCore
import NANO.C.Proofs.NiGifCore
import NANO.C.Proofs.NiInflateStored
import NANO.C.Proofs.NiInflateCopy
import NANO.C.Proofs.NiInflateTables
import NANO.C.Proofs.NiInflateBits
import NANO.C.Proofs.NiAdler
import NANO.C.Proofs.NiPngParsed
import NANO.C.Proofs.NiGifResult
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
import NANO.C.Proofs.NiBmpTotal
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
import NANO.C.Proofs.NiPngIdatLoad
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
import NANO.C.Proofs.NiGifCollect
import NANO.C.Proofs.NiJpegGuardError
import NANO.C.Proofs.NiJpegBlockError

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
#print axioms NANO.C.Proofs.gifCollect_bounds
#print axioms NANO.C.Proofs.gifCollect_forward
#print axioms NANO.C.Proofs.gifCollect_generated_cases
#print axioms NANO.C.Proofs.Collect.sizeExec
#print axioms NANO.C.Proofs.Collect.copyExec
#print axioms NANO.C.Proofs.Collect.copySpec_ok
#print axioms NANO.C.Proofs.Collect.callsExec
#print axioms NANO.C.Proofs.Collect.copySpec_truncated
#print axioms NANO.C.Proofs.ni_gif_load_collect_err_exs

/-! ### PNG IDAT collection (M11) -/

#print axioms NANO.PngIdat.walk_valid
#print axioms NANO.C.Proofs.Idat.execute
#print axioms NANO.C.Proofs.Idat.validated
#print axioms NANO.C.Proofs.Idat.readTable_exact
#print axioms NANO.C.Proofs.Idat.chunksOfHeader
#print axioms NANO.C.Proofs.Idat.twoPass
#print axioms NANO.C.Proofs.ni_png_load_idat_exs
#print axioms NANO.C.Proofs.jpegGuardError.spec
#print axioms NANO.C.Proofs.ni_jpeg_decode_guard_err_exs
#print axioms NANO.C.Proofs.jpeg_block_body_spec
#print axioms NANO.C.Proofs.jpegDecodeInto_error_cases
#print axioms NANO.C.Proofs.ni_jpeg_decode_into_err_10_11_exs
#print axioms NANO.C.Proofs.dcCongrOfNat
#print axioms NANO.C.Proofs.loop2Then_of_block_with
#print axioms NANO.C.Proofs.jpegBlockLoop_error
#print axioms NANO.C.Proofs.jpeg_block_predictors_safe
#print axioms NANO.C.Proofs.jpegBlockLoop_exact
#print axioms NANO.C.Proofs.jpeg_component_predictors_safe
#print axioms NANO.C.Proofs.jpegComponentLoop_exact
#print axioms NANO.C.Proofs.jpegMcuRun_concrete
#print axioms NANO.C.Proofs.jpegDecodeLoop_spec
#print axioms NANO.C.Proofs.Final.ni_jpeg_decode_into_result_exs
#print axioms NANO.C.Proofs.ni_jpeg_load_result_exs
#print axioms NANO.C.Proofs.ni_jpeg_load_result_of_spec
#print axioms NANO.C.Proofs.bmp_direct_pixel_ok
#print axioms NANO.C.Proofs.bmp_pixel_verdict
#print axioms NANO.C.Proofs.bmp_header_cases
#print axioms NANO.C.Proofs.ni_bmp_load_total
#print axioms NANO.C.Proofs.ni_tga_loop0_raw_error
#print axioms NANO.C.Proofs.ni_tga_l1step_raw_error
#print axioms NANO.C.Proofs.tga_packet_stop
#print axioms NANO.C.Proofs.ni_tga_loop_error
#print axioms NANO.C.Proofs.ni_tga_decode_into_result_exs
#print axioms NANO.C.Proofs.tga_parsed
#print axioms NANO.C.Proofs.gif_header_parsed
#print axioms NANO.C.Proofs.gif_initial_memory
#print axioms NANO.C.Proofs.gif_bits_of_collect
#print axioms NANO.C.Proofs.gif_decode_error_range
#print axioms NANO.C.Proofs.ni_gif_load_collected
#print axioms NANO.C.Proofs.png_header_parsed
#print axioms NANO.C.Proofs.ni_png_load_parsed_exs
#print axioms NANO.C.Proofs.png_loop_no_fuel
#print axioms NANO.C.Proofs.png_header_no_fuel
#print axioms NANO.C.Proofs.NiZlib.niZlibInflateRaw_eq_inflateReference
#print axioms NANO.C.Proofs.Adler.ni_adler32_exs
#print axioms NANO.C.Proofs.Inflate.ni_inflate_bits_exs
#print axioms NANO.C.Proofs.Inflate.ni_inflate_order_exact
#print axioms NANO.C.Proofs.Inflate.ni_inflate_length_extra_exact
#print axioms NANO.C.Proofs.Inflate.ni_inflate_dist_extra_exact
#print axioms NANO.C.Proofs.Inflate.ni_inflate_length_base_exact
#print axioms NANO.C.Proofs.Inflate.ni_inflate_dist_base_exact
#print axioms NANO.C.Proofs.Inflate.copy_loop
#print axioms NANO.C.Proofs.Inflate.ni_inflate_copy_exact
#print axioms NANO.C.Proofs.Inflate.stored_loop
#print axioms NANO.C.Proofs.Inflate.ni_inflate_stored_exs
#print axioms NANO.C.Proofs.ni_tga_load_total
#print axioms NANO.C.Proofs.ni_png_core_result
#print axioms NANO.C.Proofs.ni_gif_core_collected
#print axioms NANO.C.Proofs.Info.execute
#print axioms NANO.C.Proofs.Info.readback
#print axioms NANO.C.Proofs.Adler.ni_adler32_prefix
#print axioms NANO.C.Proofs.Inflate.ni_inflate_zlib_exs
#print axioms NANO.C.Proofs.Inflate.zlib_reference
#print axioms NANO.C.Proofs.Inflate.ni_inflate_decode_exs
#print axioms NANO.C.Proofs.Inflate.Build.ni_inflate_build_exs
#print axioms NANO.C.Proofs.Inflate.Build.ni_inflate_fixed_exs
#print axioms NANO.C.Proofs.Inflate.Build.ni_inflate_dynamic_end
#print axioms NANO.C.Proofs.Trace.minimal_tables_fit
#print axioms NANO.C.Proofs.Info.execute_from_block
#print axioms NANO.C.Proofs.Inflate.read_progress
#print axioms NANO.C.Proofs.Inflate.symbol_progress
#print axioms NANO.C.Proofs.Inflate.Codes.ni_inflate_codes_exs
#print axioms NANO.C.Proofs.Inflate.Dyn.ni_inflate_dynamic_exs
#print axioms NANO.C.Proofs.Inflate.Raw.ni_inflate_raw_exs
#print axioms NANO.C.Proofs.Inflate.ni_inflate_stream_exs
#print axioms NANO.C.Proofs.ni_png_native_exs
#print axioms NANO.C.Proofs.ni_png_native_load
#print axioms NANO.C.Proofs.ni_gif_header_error_exs
#print axioms NANO.C.Proofs.ni_gif_core_bad_header
#print axioms NANO.C.Proofs.ni_gif_core_truncated
#print axioms NANO.C.Proofs.ni_gif_core_total
#print axioms NANO.C.Proofs.jpeg_scan_in_input
#print axioms NANO.C.Proofs.ni_jpeg_load_parsed
#print axioms NANO.C.Proofs.Info.jpeg_parsed
#print axioms NANO.C.Proofs.Info.png_total
#print axioms NANO.C.Proofs.Info.gif_total
#print axioms NANO.C.Proofs.Info.tga_total
#print axioms NANO.C.Proofs.Info.bmp_total
#print axioms NANO.C.Proofs.Inflate.Compare.raw_reference
#print axioms NANO.C.Proofs.Inflate.Compare.stream_reference
#print axioms NANO.C.Proofs.jpeg_reader_size
#print axioms NANO.C.Proofs.png_raw_room
#print axioms NANO.C.Proofs.png_payload_bound
#print axioms NANO.C.Proofs.jpeg_zero_coefficients
#print axioms NANO.C.Proofs.ni_png_load_total
#print axioms NANO.C.Proofs.jpeg_rejected_entries
#print axioms NANO.C.Proofs.jpeg_signature_rejected
#print axioms NANO.C.Proofs.Inflate.Compare.stored_entry_reference
#print axioms NANO.C.Proofs.Trace.missing_scan_entries
#print axioms NANO.C.Proofs.jpeg_dqt_errors
#print axioms NANO.C.Proofs.jpeg_dqt_error_state
#print axioms NANO.C.Proofs.Trace.jpeg_dqt_entries
#print axioms NANO.C.Proofs.DhtExtract.build_of_kraft
#print axioms NANO.C.Proofs.DhtExtract.jpeg_dht_tablesFit
#print axioms NANO.C.Proofs.Trace.header_fit_of_kraft
#print axioms NANO.C.Proofs.Trace.jpeg_kraft_iff
#print axioms NANO.C.Proofs.Trace.minimal_kraft
