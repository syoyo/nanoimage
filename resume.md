# nanoimage Lean verification: resumption prompt

Repository: `~/work/nanoimage` (branch `main`). This file is the standing hand-off:
current state, remaining work, and how to resume.

- Method: `formal/README.md`. Status table: `formal/VERIFICATION.md`.
- Assurance gate: `make lean-audit` (`Audit.lean` + `formal/tools/gate.py`).
- All work described below is committed at the current HEAD (branch is ahead of
  `origin/main`, not pushed). Baseline gates: `make test`, `make lean-check`
  (`lake build` + `c2lean --check`), `make lean-diff` (8100 cases, 0 mismatches),
  `make lean-audit` (54 top theorems, standard axioms only).

## ⚠ Mathlib setup (required for the JPEG IDCT proofs)

The JPEG IDCT refinement needs nonlinear integer arithmetic, which core Lean
lacks. Mathlib v4.35.0 is a dependency of `formal/` (matching `lean-toolchain`),
but the **root disk `/` is ~99% full**, so Mathlib lives off-root:

- `formal/lakefile.lean` has `require mathlib … @ "v4.35.0"`; `lake-manifest.json`
  is committed.
- Packages dir is a **symlink**: `formal/.lake/packages -> /mnt/data/nanoimage-formal-packages`
  (Mathlib source + built oleans, ~7 GB). `/mnt/data` has ~40 GB free.
- Mathlib olean cache: `/mnt/data/mathlib-cache` (`MATHLIB_CACHE_DIR`).

`make lean-check` works **without** env vars on this machine because the oleans
are already built. On a fresh machine / after `lake clean` you must re-fetch:

```sh
cd formal
MATHLIB_CACHE_DIR=/mnt/data/mathlib-cache lake update      # clones Mathlib + cache get
MATHLIB_CACHE_DIR=/mnt/data/mathlib-cache lake build
```

Only the JPEG modules import Mathlib (for `nlinarith`/`ring`); PNG's unfilter
proof imports it transitively. Other proof files must avoid Mathlib-only tactics.

## Current state (HEAD after the M0 gate work)

**Verified end-to-end (protocol → pixels), axioms
`[propext, Classical.choice, Quot.sound]` unless noted:**

- **Phase 1 helpers** — readers, size math, clamp, scale, packed bits, Paeth,
  plus `ni_zero_bytes`, `ni_copy_bytes`, `ni_row_add_u8_scalar`
  (`NiCoreBuffers.lean`; the new whole-buffer cdiff arms bring the suite to
  8100 cases).
- **BMP** — `ni_bmp_header_exs`, `ni_bmp_decode_into_ok_exs`, `ni_bmp_load_exs`,
  plus the four pre-loop failure theorems (12/9/9/10) in `NiBmpDecodeFail.lean`.
  **Missing:** the mid-loop palette-index failure (code 11).
- **TGA** — complete: header, write-pixel, loop1 rle/rne, decode, composed load
  (`ni_tga_write_pixel_exs` needs only `[propext, Quot.sound]`).
- **JPEG** — IDCT (all helpers + `ni_jpeg_idct_block_exs`), bit reader, Huffman,
  header **error** branches (`Final.ni_jpeg_header_exs`), decode loop stack and
  `Final.ni_jpeg_decode_into_exs`, and `ni_jpeg_load_exs`, but the decode/load
  top theorems are still **conditional** (see gaps).
- **PNG** — `ni_png_pass_size_exs`, `ni_png_crc32_exs`,
  `ni_png_unfilter_row_exs` only (`NiPngUnfilter` covers filters 0–4 in place).
- **GIF** — header **error** branches only (`NiGifHeader.lean`: short/sig/dims/
  gct/trailer).

**Real remaining gaps (not what older notes said):**

1. **JPEG header success branch is not closed.** `Final.ni_jpeg_header_exs` is
   error-only. `SuccessFull.ni_jpeg_header_exs_ok` is conditional on a concrete
   SOS location and does not conclude the info-block invariant `InfoMatches`.
   DQT/SOF preservation lemmas exist; **SOS and DHT preservation are now proven**
   (`NiJpegHeaderSosInv.sos_preserves_info`, `NiJpegHeaderDhtInv.dht_seg_preserves_info`,
   `NiJpegHeaderDhtFold.dhtSpecApply_preserves_info`). **All spec-side
   preservation layers are done.** The remaining work is the C-trace producer:
   `WalkTraceSuccessG` (currently only an assumption of
   `ni_jpeg_header_exs_ok`) must be constructed from `jpegHeaderLoop = .ok`,
   which requires (a) adding an `InfoMatches` field to `WalkSegG`/`WalkSosG`,
   (b) filling it in `dri/sof/dht_segment_ok` (their final blocks are already
   explicit), (c) exposing `blkF = (dqtRunFrom …).2` for the DQT constructor
   (`ni_jpeg_header_dqt_exs_long` currently hides the block existentially), and
   (d) constructing `WalkSosG` from `sos_success_full_exs`; then
   `jpegHeaderOkExs_of_spec`.
2. **JPEG decode is conditional.** `Final.ni_jpeg_decode_into_exs` takes
   `hBlockData`, `hMcuData`, `hSampleData`, `hPixelData`, `hRowData`, `hColData`,
   `hcond3..hcond7`, `hScanAll3`, `localsAt`, `memAt`, … (see
   `NiJpegLoad.lean:102-211`). No file constructs the bundles or instantiates
   the state sequences.
3. **JPEG load is conditional.** `ni_jpeg_load_exs` consumes `JpegHeaderOkExs` /
   `JpegDecodeOkExs`, which have no producers.
4. **PNG header and raw decode are unproven** (`ni_png_header`,
   `ni_png_decode_raw_into`).
5. **GIF image-descriptor success and the whole LZW decode are unproven.**
6. **BMP mid-loop palette-index failure (11) is unproven.** The spec-side
   first-failure lemmas (`mapM_row_error_first`, `mapM_rows_error_first`,
   `bmpPixels_error_of_first`), the spec error equivalence
   (`bmpPixel_8bit_error`), and the one-failing-iteration refinement
   (`ni_bmp_loop0_fail_step_exs`), the extracted successful step
   (`ni_bmp_loop0_step_ok_exs`), and the inner-loop first-failure induction
   (`ni_bmp_loop0_iter_fail`) and the loop1 prologue
   (`ni_bmp_loop1_prologue_exs`, now a continuation frame),
   the loop1 success step (`ni_bmp_loop1_step_ok_exs`), the loop1 failure step
   (`ni_bmp_loop1_step_fail_exs`), and the loop1 first-failure induction
   (`ni_bmp_loop1_iter_fail`) are done. Remaining: compose with the
   `ni_bmp_decode_into` preamble to state the top-level code-11 theorem.
7. **DEFLATE/zlib remains an oracle** (`src/nanoimage_zlib.c` wraps zlib). PNG
   and JPEG enter the core with bytes already inflated.

## Milestones (full details in the approved plan)

Ordered; commit at each checkpoint.

- [x] **M0** — docs truth-up, `Audit.lean` + `top_theorems.txt`, `gate.py`,
  `make lean-audit` / `make verify`, hoist `bin_u32_{gt,band}` into
  `NANO.C.Lemmas` so the whole tree imports into one audit environment.
- [x] **M1** — prove `ni_zero_bytes`, `ni_copy_bytes`,
  `ni_row_add_u8_scalar` (`NiCoreBuffers.lean`) + whole-buffer cdiff arms
  (`zero_bytes`, `copy_bytes`, `row_add`; suite now 8100 cases).
- [ ] **M2** — JPEG header success: `dht_preserves_info`, `sos_preserves_info`,
  `walk_preserves_info`, `InfoMatches` conclusion, `jpegHeaderOkExs_of_spec`.
- [ ] **M3** — JPEG decode instantiation: construct all six bundles and the
  `hcond*`/`hScanAll3` facts, instantiate `localsAt`/`memAt`, replace the load
  contracts with spec-only premises.
- [ ] **M4** — PNG header refinement (`ni_png_header_exs` vs `pngHeader`).
- [ ] **M5** — PNG raw decode + oracle-bounded load (`ni_png_decode_raw_into_exs`,
  `ni_png_load_exs`).
- [ ] **M6** — GIF image-descriptor success + composed header.
- [ ] **M7** — GIF LZW decode + load (optionally add the core sub-block collector
  so `gifDecode` is spec-complete).
- [ ] **M8** — BMP mid-loop palette-index failure.
- [ ] **M9** — final audit coverage, targeted cdiff cases, final docs.

Need a refresher after editing a core C function:
`python3 formal/tools/c2lean.py` (regenerate `Gen.lean`) → `make lean-check` →
`make lean-diff` → `make lean-audit`.

## Key constraints & lessons

- No `sorry`/`admit`/`native_decide`; axioms only `[propext, Classical.choice,
  Quot.sound]`. `make lean-audit` enforces this over the manifest.
- `Gen.lean` only via `python3 formal/tools/c2lean.py`.
- **Kernel deep recursion** was usually a monolithic composition. Factor into
  standalone lemmas/files (BMP header, TGA/JPEG headers all needed this).
- **`simp [show b ≠ 0 from …]` diverging inside an `EvE.bin` obligation** →
  replace with `rw [if_pos hb]`.
- **Multi-line structure literals** `{ s with … }` fail to parse — keep on one
  line or use single-field `let` chains.
- Core (non-Mathlib) files lack `push_neg`/`ring`/`linarith`; only
  `Int.mul_le_mul` and `Int.le_natAbs` exist. Put nonlinear needs in a
  Mathlib-importing file.
- `omega` treats `a*b` and `b*a` as different atoms; `nlinarith` (Mathlib files)
  handles products. `if_pos`/`if_neg` deprecated → `ite_eq_left`/`ite_eq_right`.
- `frameLocals` reduces by plain `rfl` for literal frames.
- Preserve the statement-call pattern (write-calls must be statements, not
  expressions: `ro=true` expression calls make stores UB).
- C wraps `size_t`/`uint32_t` while specs use Nat: add explicit no-overflow
  premises instead of weakening the spec.

## Useful commands

```sh
cd ~/work/nanoimage
make test
make lean-check                                   # lake build + c2lean --check
make lean-diff                                    # cdiff 8100/0
make lean-audit                                   # Audit.lean + gate.py
make verify                                       # all of the above
python3 formal/tools/gate.py --static             # fast no-sorry/decl scan
cd formal && lake build NANO.C.Proofs.<Module>    # fast: one module + deps
```
