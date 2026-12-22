# nanoimage formal verification — status

Scope: loading path only (`ni_load_{png,jpeg,bmp,tga,gif}_from_memory`). Writers,
the row-callback APIs, the allocator shell, SIMD dispatch, and shell-side buffer
collection are out of scope. See `formal/README.md` for the method and
`resume.md` for the ordered remaining-work plan.

## Gates

| Gate | Command | Status |
|---|---|---|
| Lean build | `make lean-check` (`cd formal && lake build` + `c2lean.py --check`) | green; no `sorry` in merged proofs |
| Translator up to date | `python3 formal/tools/c2lean.py --check` | green |
| Three-way differential (C under ASan/UBSan == MiniC == Lean spec) | `make lean-diff` (`formal/tools/cdiff.py --n 300`) | green, 8128 cases, 0 mismatches |
| No-sorry / axiom audit | `make lean-audit` (`Audit.lean` + `formal/tools/gate.py`) | green; 86 top theorems |
| Unit tests | `make test` | green |
| Full run | `make verify` | test + lean-check + lean-diff + lean-audit |

The gate strips Lean comments and strings, rejects `sorry`/`admit`/
`native_decide`/`axiom`/`constant` declarations, checks the manifest
`formal/tools/top_theorems.txt` against `formal/NANO/C/Proofs/Audit.lean`, then
elaborates the audit module and requires every printed axiom set to be a subset
of `{propext, Classical.choice, Quot.sound}`. `sorryAx`, `Lean.ofReduceBool`
(`native_decide`), and `Lean.trustCompiler` are always rejected.

## Status by area

| Area | State |
|---|---|
| Phase 0 (MiniC semantics, translator, cdiff) | done |
| Phase 1 helpers | readers, size math, clamp, scale, packed bits, Paeth proven; `ni_zero_bytes`, `ni_copy_bytes`, `ni_row_add_u8_scalar` proven (`NiCoreBuffers.lean`) and covered by whole-buffer cdiff arms. |
| Phase 2 BMP | header, decode, load, the four **pre-loop** failure theorems (out-cap 12, mul-fits/trunc-pixels 9, trunc-palette 10), and the **mid-decode palette-index (11)** path proven (`ni_bmp_decode_into_palette_index_exs`); other mid-decode codes are covered by cdiff. |
| Phase 3 TGA | **complete** (header, write-pixel, rle/rne loops, decode, load) |
| Phase 4 GIF | **decode and load complete** — header success/error (`ni_gif_header_ok_exs`, `NiGifHeader.lean`), LZW decode into RGBA (`ni_gif_decode_into_exs`), decode error refinement (`ni_gif_decode_into_err_exs`, covering 12/13/14/15/16/17/18/21 and the palette-first 14 case), spec bridge `gifDecode_eq_gifDecodeInto`, and composed load tail (`ni_gif_load_exs`, header-error `ni_gif_load_short_exs`, decode-error `ni_gif_load_decode_err_exs`, `NiGifLoad.lean`; `GifCollectOkExs` collector boundary). |
| Phase 5 PNG | pass-size, CRC-32 (offset-0 and interior-pointer forms), in-place unfilter (filters 0–4), header refinement (M4: `ni_png_header_exs` existing errors and overflow 27 and `ni_png_header_ok_exs` success), raw decode refinement (`ni_png_decode_raw_into_exs`) and hand-written composed load shell (`ni_png_load_exs`, with zlib inflate as declared oracle) proven |
| Phase 6 DEFLATE/zlib | **not started** — zlib inflate is a declared oracle (see Trusted boundary) |
| Phase 7 JPEG | **success path complete** — IDCT, bit reader, Huffman, header error/success, AC/block/MCU/outer decode refinement, unconditional-spec `Final.ni_jpeg_decode_into_exs` (with explicit `JpegDecodeReady` memory and pointer contract), and composed load `ni_jpeg_load_exs_of_spec`; JPEG decode error codes 10–17 remain cdiff-only |
| Phase 8 composition | per-format load theorems for BMP/TGA/JPEG/GIF exist; PNG load shell composed (inflate oracle declared); GIF load tail composed with `GifCollectOkExs` (collector oracle) |
| Phase 9 assurance | local gates done (`make verify`); CI not configured |

## Proven top theorems (audited)

The authoritative list is `formal/tools/top_theorems.txt`; the audit prints each
theorem's axiom set. Highlights:

**Phase 1** — `ni_read_u16le_exs`, `ni_read_u32le_exs`, `ni_read_i32le_exs`,
`ni_read_u16be_exs`, `ni_read_u32be_exs`, `ni_size_mul_exs_{ok,fail}`,
`ni_size_add_exs_{ok,fail}`, `ni_clamp_u8_exs`,
`ni_scale_to_8bit_exs_{ok,fail}`, `ni_read_packed_bits_exs`, `ni_paeth_exs`,
and the whole-buffer helpers `ni_zero_bytes_exs`, `ni_copy_bytes_exs`,
`ni_row_add_u8_scalar_exs` (`NiCoreBuffers.lean`).

**BMP** — `ni_bmp_header_exs`, `ni_bmp_decode_into_ok_exs`, `ni_bmp_load_exs`,
`ni_bmp_decode_into_out_cap_exs`, `ni_bmp_decode_into_trunc_mulfits_exs`,
`ni_bmp_decode_into_trunc_pixels_exs`, `ni_bmp_decode_into_trunc_palette_exs`.
Per-stage header/geometry/palette lemmas and decode loop wrappers live in
`NiBmpLoop*.lean`, `NiBmpHeader*.lean`, `NiGeometry*.lean`, `NiBmpDecode*.lean`.
`ni_bmp_decode_indexed_pixel_err_exs` already proves the per-pixel code-11 path;
`ni_bmp_decode_into_palette_index_exs` proves propagation through both loops.

**TGA** — `ni_tga_header_exs` (`NiTgaHeaderExs.lean`),
`ni_tga_write_pixel_exs` (`NiTgaWritePixel.lean`), `ni_tga_loop1_{rle,rne}` and
`ni_tga_decode_into_ok_exs` (`NiTgaDecode.lean`), `ni_tga_load_exs`
(`NiTgaLoadCompose.lean`). Decode preconditions use `TgaOkW` (fuel-indexed
packet-stream well-formedness).

**GIF header** — `ni_gif_header_short_exs`, `ni_gif_header_sig{0,4,5}_exs`,
`ni_gif_header_dims_exs`, `ni_gif_header_gct_exs`,
`ni_gif_header_trailer_exs` (`NiGifHeader.lean`), plus the full descriptor
success path `ni_gif_header_ok_exs` (`NiGifHeaderOk.lean`).

**GIF decode / load** — `NANO.gifDecode_eq_gifDecodeInto`,
`ni_gif_decode_into_exs` (`NiGifDecodeDefs.lean`, `NiGifDecodeLoops.lean`,
`NiGifDecodeTop.lean`), and the composed load tail `ni_gif_load_exs` /
`ni_gif_load_short_exs` (`NiGifLoad.lean`) with `GifCollectOkExs` as the
collector oracle boundary, `GifHeaderOkExs`/`GifHeaderErrExs`, and the
`ni_image` metadata stores. Success refinement takes `gifDecodeInto = .ok px`;
`ni_gif_decode_into_err_exs` and `ni_gif_load_decode_err_exs` cover errors,
including the palette-first code 14.

**PNG** — `ni_png_pass_size_exs` (`NiPngPassSize.lean`),
`ni_png_crc32_exs` (`NiPngCrc.lean`, inner 8-round + byte loops over
`d.take n`), `ni_png_crc32_at_exs` (same helper called with an interior pointer
`&bytes[off]`, the form the header's CRC gate uses), `ni_png_unfilter_row_exs`
(`NiPngUnfilter.lean`, filters 0–4 including Up/Sub/Average/Paeth with in-place
patching). M4 header refinement is complete: `ni_png_header_loop_exs(_init)`
(`NiPngHeaderLoop.lean`), `ni_png_header_exs` (existing errors and overflow 27,
`NiPngHeaderTop.lean`) and `ni_png_header_ok_exs` (success `.ok h` returns 0 and
writes `pngInfoBlock h`, assuming the chunk offset margin and a zero padding byte in the
64-byte info block; `NiPngHeaderOk.lean`, with the Adam7 loop in
`NiPngHeaderLoop1.lean`, geometry in `NiPngHeaderGeom.lean`, and the 16 stores
in `NiPngHeaderStores.lean`; the success theorem now also exposes
`s'.mem = m.upd ob (pngInfoBlock h)`). M5 raw decode is complete:
`ni_png_decode_raw_into_exs` (`NiPngDecodeRawTop.lean`, built on
`NiPngDecodeRawLoop0/1/2.lean` and the branch/geometry layers
`NiPngDecodeRawBranches.lean`, `NiPngDecodeRawBranchProofs.lean`,
`NiPngDecodeRawHelpers.lean`, `NiPngDecodeRawCopy.lean`,
`NiPngDecodeRawGeom.lean`) refines `pngDecodeRaw` including Adam7 passes,
filtered rows, palette/tRNS/CgBI sample conversion, and errors 28/29. The
hand-written composed load shell `ni_png_load_concrete_exs` / `ni_png_load_exs`
(`NiPngDecodeRawTop.lean`) composes `ni_png_header` → `ni_png_decode_raw_into`
with `PngInflateOk` as the declared zlib-inflate oracle
(`niZlibInflateRawSpans` for CgBI, `niZlibInflateStoredSpans` otherwise) and
zero-initialised output buffer.

**JPEG** — `ni_jpeg_idct_{acc_i16,acc_i64,finish,pass1,pass2,block}_exs`
(`NiJpegIdct*.lean`), `ni_jpeg_br_fill_exs`, `ni_jpeg_br_get_bits_exs`,
`ni_jpeg_decode_huffman_exs`, `ni_jpeg_decode_mcu_exs`,
`ni_jpeg_header_dqt_exs`, `Final.ni_jpeg_header_exs` (error branches),
`SuccessFull.ni_jpeg_header_exs_ok`, `SuccessFull.jpegHeaderOkExs_of_spec`
(unconditional header success from `jpegHeader = .ok`, with the info-block
invariant `InfoMatches`), `Final.ni_jpeg_decode_into_exs` (spec success +
`InfoMatches` + `JpegDecodeReady`: memory and pointer initialization,
with DC arithmetic bounds derived in `NiJpegPredictors.lean`), and
`ni_jpeg_load_exs` / `ni_jpeg_load_short_exs` / `ni_jpeg_load_exs_of_spec`.
All six IDCT tops and the audited JPEG tops use only the standard axioms; the
composed load theorems use `[propext, Classical.choice, Quot.sound]`.

## Remaining gap details

1. **JPEG header success (M2, complete).**
   `SuccessFull.jpegHeaderOkExs_of_spec` (and its zero-entry-block corollary
   `jpegHeaderOkExs_of_spec_zero`) now proves success from
   `jpegHeader size d = .ok hdr`: the generated `ni_jpeg_header` body returns
   0 and leaves a final block satisfying `InfoMatches` at the spec's final
   `JpegSt`. The proof is in `NiJpegHeaderTraceBuild.lean` /
   `NiJpegHeaderOk.lean`, built from the skip-aware trace
   (`NiJpegHeaderTraceSkip.lean`, `NiJpegHeaderTraceLift.lean`), the
   per-marker spec-step wrappers (`NiJpegTraceStep{Sof,Seg,Sos}.lean`), the
   SOS success instantiation (`NiJpegSosCall.lean`), and the pure spec
   extractors (`NiJpegLoopMark.lean`, `NiJpegSofData.lean`,
   `NiJpegSosData.lean`, `NiJpegSosGoC.lean`). Extra hypotheses are the entry
   block invariant (`InfoMatches blk0 {}`), DHT well-formedness
   (`dhtBuildValid` over the input), and the overflow margin
   `size + 2 < 2^64`; these are documented in the theorem signature.
2. **JPEG decode (M3, complete on the success path).**
   `Final.ni_jpeg_decode_into_exs` (`NiJpegDecodeSpec.lean`) takes spec success
   `jpegDecodeInto ... = .ok outBlk`, `InfoMatches`, and `JpegDecodeReady`
   (initial memory blocks, pointer distinctness/non-null, scan and size bounds). The proof uses
   `mkJpegCtx` + `ni_jpeg_decode_into_exs_of_ctx` + the concrete MCU callback
   `jpegMcuRun_concrete`, with no bundle/provider arguments. Error codes 10–17
   are outside the success refinement and covered by differential testing.
3. **JPEG load (M3, complete on the success path).**
   `ni_jpeg_load_exs` and `ni_jpeg_load_exs_of_spec` (`NiJpegLoad.lean`,
   `NiJpegLoadHeader.lean`) compose header `ni_jpeg_header` and decode
   `ni_jpeg_decode_into`; `JpegDecodeOkExs`/`jpegDecodeOkExs_of_*` were
   removed. The header writes only `ip`, so `JpegDecodeReady` survives the
   call by `JpegDecodeReady.upd_info`; `ni_jpeg_load_short_exs` handles header
   errors.
4. **PNG.** Core header and raw-decode refinement are complete (M4/M5),
   including the composed hand-written load shell with `PngInflateOk` as the
   declared zlib oracle. Remaining PNG work is outside the core scope: actual
   inflate verification, allocator/shell IDAT-span collection, and tying the
   concrete shell memory model to the C loader's malloc/free path.
5. **GIF.** The body of this item records the historical descriptor proof
   chain. The spec-side descriptor terminal step
   (`gifFindImage_desc_ok`, `gifFindImage_desc_fields`) and the C descriptor
   prefix (`NiGifHeaderDesc.ni_gif_header_desc_prefix_exs`) and generic 40-byte
   field-store helpers are proven, and the descriptor store chain
   (`ni_gif_header_desc_stores_exs`) and the descriptor gate/local-table
   selection (`ni_gif_header_desc_gates_exs`) are proven and composed as
   `ni_gif_header_desc_tail_exs`, and the full descriptor body is
   `ni_gif_header_desc_body_exs`; the intro-dispatch head
   (`ni_gif_loop_head_exs`), descriptor branch (`ni_gif_loop_branch_exs`), and
   loop-body step (`ni_gif_loop_body_desc_exs`) are proven, with
   `ni_gif_loop_desc_step_exs` instantiating the descriptor body at loop entry;
   the GCE `0xf9` extension step (`ni_gif_gce_exs`); the sub-block extension
   loop, multi-iteration loop, header prologue, LZW dictionary/stack loops,
   RGBA emit/interlace, and `ni_gif_decode_into` are proven and composed as
   `ni_gif_decode_into_exs` (`NiGifDecodeDefs.lean`, `NiGifDecodeLoops.lean`,
   `NiGifDecodeTop.lean`). The load tail `ni_gif_load_exs` and header-error
   companion `ni_gif_load_short_exs` are in `NiGifLoad.lean`; collection is the
   declared oracle boundary `GifCollectOkExs`. Generated bodies:
   `ni_gif_header_loop{0,1}`, `ni_gif_decode_into_loop{0,1,2,3,4}`.
   Decode error refinement is proved as `ni_gif_decode_into_err_exs`: every
   `gifDecodeInto` error is matched by the C body returning that code, or code
   14 when the pixel emitter rejects a palette index first. The load-level
   companion is `ni_gif_load_decode_err_exs`. cdiff exercises the reachable
   codes and checks three-way agreement with C/MiniC/spec.
6. **BMP.** Pre-loop failures and the mid-decode
   `NI_BMP_ERR_PALETTE_INDEX` (11) path are proven. The latter spans the
   spec first-failure lemmas (`mapM_row_error_first`,
   `mapM_rows_error_first`, `bmpPixels_error_of_first`,
   `bmpPixel_8bit_error`), the inner-loop failure induction
   (`ni_bmp_loop0_iter_fail`), the loop1 prologue/steps/induction
   (`ni_bmp_loop1_iter_fail`), and the composed
   `ni_bmp_decode_into_palette_index_exs` (`NiBmpDecodeFail2.lean`). Other
   mid-decode failure codes remain cdiff-only.

## Hypothesis audit

This table groups the manifest by proof family. **Caller** refers to the
immediate caller of a core function. The composed load theorems model a
sequence of calls in MiniC. A buffer precondition on such a theorem still
needs a corresponding guarantee from the hosted wrapper. **Derived** includes
the case under study (a spec result or branch predicate) and facts established
by the preceding stage. **Gap** marks remaining obligations for a proof about
arbitrary input. A success theorem alone gives no guarantee of termination
or defined behaviour on other inputs.

| Manifest family | Caller | Derived or case being proved | Gap |
|---|---|---|---|
| Readers, checked size arithmetic, clamp, scale, packed samples, Paeth | Representable arguments, readable offsets, writable result slots, supported bit depths and sample ranges | Fits or overflow branch, valid or invalid depth | Establish sample and offset bounds at every call site outside the verified compositions |
| Zero, copy, row add | Writable destination, sufficient lengths, specified non-aliasing and memory map | Loop index and byte arithmetic | No claim for overlapping blocks outside these contracts |
| BMP header and load | Input length, 48-byte info storage, writable distinct blocks and output capacity | Signature, layout, geometry, size and palette verdicts, successful pixel spec | Total verdict and direct 24/32-bit decode failures |
| BMP decode and failures | Info bytes agree with parsed fields, input and output storage, valid pointer separation | Field ranges, stride and channel layout, selected capacity, truncation or palette failure, first invalid index | Arbitrary fabricated info blocks excluded |
| TGA header, pixel, decode and load | Input, 32-byte info block, output size, writable separate blocks | Header result, channel layout, orientation, sample and field ranges | Pixel-address bounds, write bounds and fuel-indexed packet validity are explicit premises. Derive or reject malformed streams |
| GIF header branches, descriptor and loop | Input bounds and info storage | Signature bytes, table flags, descriptor fields and branch verdicts | Coverage of arbitrary header errors, loop fuel and table arithmetic margins |
| GIF spec bridge, decode and load | Distinct input, collected data, info, image, output and initialized dictionary/stack buffers | Header and collection results, selected decode result, palette-first error ordering | Collector execution, header-to-info range and palette bounds, output-size agreement, bit-position margin `8 * data.length + 16 < 2^64` and initialization by the shell |
| PNG pass size, CRC, unfilter and header loops | Readable slices, valid row extents, previous-row separation, writable raw data | Pass schedule, filter case, chunk progress, locals and range invariants | General loop entry invariants need an initializing call. Header still assumes room for `size + 4294967308` and excludes fuel error 99 |
| PNG header, raw decode, row/pass loops and load | Separate blocks, info padding byte, exact raw/output lengths, zero output and sufficient capacity | Successful header bounds dimensions and geometry. Row/pass execution uses the configured colour, stride and offset invariants | Establish all `PdrValid` fields, palette and transparency extents, positive dimensions and interlace facts in the composition. IDAT collection and `PngInflateOk` remain external |
| JPEG IDCT arithmetic and passes | Correct block lengths, distinct writable scratch and output, valid row/column indices | Input representation, accumulator ranges, first-pass result and final rounding | Standalone second pass requires a first-pass witness |
| JPEG bit reader, Huffman and MCU | Input and reader storage, table storage and pointer layout | Reader state, symbol tables, bit-count and no-wrap bounds at successful steps | Standalone MCU theorem assumes a component step. The final success path supplies concrete loop proofs. Error propagation remains open |
| JPEG DQT, header, trace, SOS and info preservation | Initial info invariant or zero block, input storage, writable distinct pointers | Marker, segment, selector, table and layout facts from the trace and matching state | Error theorem requires its explicit case disjunction. Trace premises, DHT build validity and `size + 2 < 2^64` require separate justification |
| JPEG decode and load | Distinct non-null buffers, initialized output, coefficients, decoded bytes and reader pointing at the input block, 512-byte temporary, representable capacities | Header success supplies layout and info agreement. DC safety follows by induction from zero predictors and the checked update | Scan offset limits, encoded pointer width, actual shell initialization and failure paths 10–17 |

## Trusted boundary

- **DEFLATE/zlib is an oracle.** `src/nanoimage_zlib.c` wraps the system zlib;
  the PNG and JPEG specs start from already-inflated/entropy-decoded bytes.
  Verified inflate is a separate future project (core inflate, spec, cdiff,
  refinement).
- The trusted base is the Lean kernel, the MiniC semantics
  (`formal/NANO/C/Semantics.lean`), the translator `formal/tools/c2lean.py`,
  clang's AST, and the LP64 little-endian layout.
- Shell allocation/ownership, row callbacks, SIMD dispatch, and writers are out
  of scope. GIF sub-block collection currently lives in the shell and allocates;
  the load theorem therefore treats the collected stream as given through the
  `GifCollectOkExs` oracle boundary. JPEG decode/load theorems assume the
  caller's decoder buffers are initialized as stated (`JpegDecodeReady`:
  zeroed output, coefficients and decoded blocks, a reader pointing at the input block,
  512 bytes of scratch, pairwise distinct non-null pointers). The hosted
  wrapper does not yet establish all of those initial conditions.

## Notes

- **Kernel discipline:** monolithic compositions deep-recursed the kernel even
  at high `maxRecDepth`; the working pattern is per-stage files and standalone
  lemmas (BMP header, TGA/JPEG headers, IDCT passes). Avoid
  `simp [show b ≠ 0 from …]` in `EvE.bin` obligations; use `rw [if_pos hb]`.
  `wsimp` (the MiniC `simp` wrapper) is defined once in
  `NANO.C.Proofs.NiGeometryTail`.
- **Generated code:** `formal/NANO/C/Gen.lean` is produced only by
  `formal/tools/c2lean.py`; loops are lifted to named `Stmt` definitions.
- **Arithmetic:** C wraps `size_t`/`uint32_t`, specs use Nat; refinement
  theorems state explicit no-overflow/no-wrap preconditions.
- **Duplicate helpers:** `bin_u32_gt` and `bin_u32_band` once existed in both
  the TGA and JPEG branches; they now live in `NANO.C.Lemmas` so the whole
  formalization imports into one audit environment. Alternate branch files
  (`NiJpegHeaderDhtTop2` vs `Top3`, `NiJpegDecodeTop4/5` vs `Top6`) still define
  the same global names but are not imported together; do not import both
  variants into one module.
- **BMP module split (kernel budget):** `NANO.C.Proofs.Bmp` (signature/layout,
  mul-fits, geometry dispatch), `NiGeometryTail` (store/field helpers,
  `bmp_stores_exs`, `tail_exs`), `NiGeometryPos` / `NiGeometryNegNormal`
  (sign branches), `NiBmpDecode` (pixel decoders, `mem_upd_*`,
  `splice_enc_*`), `NiBmpLoop*` (field loads and loop inductions),
  `NiBmpHeaderCompose` / `NiBmpHeader` (header stages and composition).
- **Phase 2 C defect fixed while writing the spec:** the BMP header compared
  `pixel_offset < 14u + dib_size` in `uint32_t`, which wraps for `dib_size`
  near `UINT32_MAX`; the core now compares in `size_t`.
- `ni_read_packed_bits` and `ni_scale_to_8bit` are proven under PNG-valid bit
  depths (1, 2, 4, 8 for packed bits; 1..8 for scaling). Other depths are not a
  valid PNG input, so the theorems do not state a result for them.
- The `ni_read_*` theorems take a `d.length < 2^64` hypothesis and in-bounds
  offsets; out-of-bounds reads are UB in C and excluded by the precondition.
