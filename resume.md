# nanoimage: resumption prompt

Repository: `~/work/nanoimage`, branch `safe-c-freestanding` (from `main` at
`0073054`). This file is the standing hand-off: current state, remaining work,
and how to resume.

## Latest handoff (2026-12-22)

- **Baseline:** `make verify` is green (about 3.5 min): unit tests pass, cdiff
  **8128 cases, 0 mismatches**, **86 audited theorems**, axioms within
  `{propext, Classical.choice, Quot.sound}`.
- **Committed in `6ace2a0`:** the GIF decode-error work (`ni_gif_decode_into_err_exs`,
  `ni_gif_load_decode_err_exs`, cdiff arms, docs). It is part of that green
  run.
- **Phase 0 complete** in `d7923ba`. Both xmake and Make unit tests passed.
- Phase 1 (`1279979`) adds both guards and eleven shared C and differential regressions.
  Seven failed before the fixes. PNG dimension bounds follow from a successful
  header parse. The standalone raw theorem now requires that parse result.
  JPEG predictor safety follows by induction from the initial zero predictors.
  See the hypothesis inventory in `formal/VERIFICATION.md`.

**Read the manifest, not the prose.** What is proven is
`formal/tools/top_theorems.txt`, mirrored by `#print axioms` lines in
`formal/NANO/C/Proofs/Audit.lean`; `make lean-audit` cross-checks them.
Method: `formal/README.md`. Status table: `formal/VERIFICATION.md`.

## Decisions taken

- zlib is replaced by our own inflate and deflate.
- API becomes two-phase with caller buffers; API and struct breakage is allowed.
- SIMD helpers and the fpng/fpnge bridges stay as optional hosted add-ons.
- Lean order: close load-path gaps first, then verified inflate.

## Remaining tasks

Work in order, with `make verify` green at each commit.

### Phase 0: baseline
- [x] Run `make verify`; create the branch.
- [x] Commit the pending GIF work.
- [x] `formal/VERIFICATION.md`: update the stale counts (84 / 8112 → 86 / 8117).
- [x] `goal.md`: it says no GIF error-refinement theorem exists; it does now.
- [x] `xmake.lua`: add the missing gif, png and jpeg core sources.

### Phase 1: two bugs hidden by theorem preconditions
Runtime probes confirmed wrapped PNG sizes and acceptance of out-of-range
JPEG predictors. The JPEG tests stop short of triggering signed overflow. This ships first because it is a memory-safety fix.

- [x] **PNG size overflow** (`ni_png_header`): `output_size` and `raw_size` could
  wrap `size_t`; codes 26/27 were defined but never returned. The spec computes
  in `Nat`, and the decode theorem assumes a buffer of the unwrapped size.
  Fix: reject dimensions above 2^31−1 (code 5), and require
  `7*(8*width+8) * height` to fit `size_t` via `ni_bmp_mul_fits` (else 27).
- [x] **JPEG DC predictor overflow** (`ni_jpeg_decode_into`): the accumulated
  predictor times the quantizer could overflow `int`. Hidden by `JpegGoDcSafe`.
  Fix: return 13 when the predictor leaves the int16 range, before multiplying.
- [x] Regression tests for both (C tests and `cdiff.py`), failing before the fix.
- [x] Mirror the gates in `NANO/Png.lean` and `NANO/Jpeg.lean`, regenerate
  `Gen.lean`, repair `NiPngHeader{Geom,Top,Ok}.lean` and `NiJpegBlockDc*.lean`.
  `c2lean.py` hard-codes a 46-statement spine for `ni_png_header`
  (`PNG_HEADER_PHASES`); update it.
- [x] Drop the preconditions that become derivable: `hwsafe`, `hhsafe`,
  `hwidthSafe`, `hheightSafe`, `JpegGoDcSafe`.
- [x] Audit every remaining top-theorem hypothesis in `VERIFICATION.md` as
  derived, guaranteed by the caller, or a gap.

### Phase 2: Safe C (`safecc`)
0.5.25 is installed at `/home/linuxbrew/.linuxbrew/bin/safecc` (not on `PATH`).
The six core files pass the syntax and runtime gates with no unsafe escapes.
JPEG callers initialize the reader's data and size to the input span before
every decode. The function narrows that view to the entropy-coded segment.
The annotation-only check left generated MiniC unchanged. Signature changes,
the new JPEG initialization and the BMP input prefix required regeneration.

- [x] `include/nanoimage_safe.h`: annotation macros, empty unless
  `__SAFE_C__`. Annotation-only edits should leave `Gen.lean` unchanged;
  confirm with `c2lean.py --check`.
- [x] Annotate the cores. Expression counts avoid most signature changes, e.g.
  `(off + sdl)` and `(row_off + rowbytes)`.
- [x] Add `bytes_size` to `ni_png_decode_raw_into`, `ni_gif_decode_into` and
  `ni_bmp_decode_indexed_pixel`. Proofs hard-code local numbers, so add a
  `LATE_PARAMS` table to `c2lean.py` that numbers these after the locals.
- [x] `ni_jpeg_bit_reader` becomes a `_View`; `br` must then be non-null, so
  drop its NULL check and fix the proof.
- [x] `make safe-check`: `-fsyntax-only -ferror-limit=0` over
  `src/safe_c_checked.txt` (the list only grows).
- [x] `make test-safe`: unit tests with safecc's runtime checks.
- [x] Comment every `__unsafe` with why it is sound; aim for none in the cores.

### Phase 3: freestanding library and new API
- [x] `src/` uses only `<stddef.h>` and `<stdint.h>`: no allocator, globals,
  stdio or libm. `hosted/` holds the malloc wrappers, SIMD and bridges.
  `make freestanding` checks gcc and clang.
- [ ] Per format: `ni_<fmt>_info_read`, `ni_<fmt>_decode` (caller output and
  scratch), and a shared `ni_strerror(format, code)`. Keep info struct layouts
  and error numbers; the proofs depend on both.
  The public shell API now has all three per format; the core entry points
  (`ni_<fmt>_header`, `ni_<fmt>_decode_into`) keep their names.
- [ ] Move GIF sub-block and PNG IDAT collection into the core
  (`ni_gif_collect`, `ni_png_collect_idat`); zero the JPEG info block there too.
  `ni_gif_collect{,_size}` and `ni_png_{idat_count,collect_idat}` now live in
  the cores (not yet in the translated `FUNCTIONS` list). JPEG info zeroing is
  blocked on `c2lean` not supporting `sizeof(expr)` or initializer lists.
- [x] `src/nanoimage_inflate.c` (raw DEFLATE, zlib framing, Adler-32), written
  in the subset `c2lean.py` accepts, with tables in caller scratch.
  Translated into `Gen.lean`; unit tests compare against zlib. PNG still uses
  `hosted/nanoimage_zlib.c` until the cutover.
- [x] `src/nanoimage_deflate.c`: LZ77 with fixed Huffman codes. Output will be
  larger than zlib's.
  Translated into `Gen.lean`; tests round-trip through both the core inflater
  and zlib. PNG writing still uses `hosted/nanoimage_zlib.c`.
- [ ] JPEG writer: integer DCT instead of `double`/libm. Output bytes change.
- [ ] Port the bridges and drop their hardcoded `/mnt/disk1` path. Their
  sources are not on this machine, so they cannot be built or tested here.
- [ ] `make freestanding` with gcc and clang, failing on undefined symbols.
  `nanoimage_core.o` currently references `memset` via loop optimisation: use
  `-fno-builtin` and, for gcc, `-fno-tree-loop-distribute-patterns`. safecc is
  not used here because its runtime checks call `dprintf`.
- [ ] Update tests, fuzzers, example, benchmark, README and `xmake.lua`.

### Phase 4: Lean load-path gaps
Each lands with its manifest entry, `Audit.lean` line and cdiff arm.

- [ ] GIF: prove `ni_gif_collect`; remove the `GifCollectOkExs` oracle.
- [ ] PNG: prove `ni_png_collect_idat` against the spec's concatenated spans.
- [ ] Translate and prove the real `ni_<fmt>_decode` functions, replacing
  hand-written statements such as `pngLoadStmt`.
- [ ] JPEG decode errors 10–17 (cdiff-only today); follow
  `ni_gif_decode_into_err_exs`.
- [ ] BMP direct 24/32-bit failure path; TGA decode errors.
- [ ] Totality: every loader returns a code on any input, without UB or fuel
  exhaustion. This would have exposed both Phase 1 bugs.

### Phase 5: verified inflate
The largest and least certain phase.

- [ ] Spec: `inflateReference` from `lean-zip` (already used by `NiZlib.lean`);
  confirm the theorems we use stay within the three allowed axioms.
- [ ] Compare C, MiniC, spec and system zlib (test-only), and fuzz, before proving.
- [ ] Prove bit reader, stored blocks, Huffman tables, symbol decode, match
  copy, fixed and dynamic blocks, then zlib framing.
- [ ] Replace the `PngInflateOk` assumption with the theorem.

Not planned for proof: deflate, the writers and hosted code. They get round-trip
tests and fuzzing.

## What is proven today

| Format | Proven | Not proven |
|---|---|---|
| BMP | header, decode, load, pre-loop failures, palette-index failure | direct 24/32-bit failure path |
| TGA | header, decode, load | decode errors |
| GIF | header, LZW decode, decode errors, load tail | sub-block collection (oracle) |
| PNG | header, raw decode, composed load | inflate (oracle), IDAT collection |
| JPEG | header, IDCT, Huffman, decode, load (success paths) | decode errors 10–17 |

## Lean dependencies

- Lean v4.35.0, Mathlib v4.35.0 and `lean-zip` (pinned in `formal/lakefile.lean`).
- Packages are a real directory, `formal/.lake/packages`, already built. The
  old `/mnt/data` symlink and cache no longer exist here.
- `/` has about 15 GB free, so avoid `lake clean`. If packages must be fetched
  again: `cd formal && lake exe cache get && lake build`. Do not run
  `lake update`, which can move the pins.
- Core proof files must avoid Mathlib-only tactics; JPEG and PNG proof files
  may import Mathlib.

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
- Core (non-Mathlib) files lack `push_neg`/`ring`/`linarith`; put nonlinear
  needs in a Mathlib-importing file.
- `omega` treats `a*b` and `b*a` as different atoms; `nlinarith` (Mathlib files)
  handles products. `if_pos`/`if_neg` deprecated → `ite_eq_left`/`ite_eq_right`.
- `frameLocals` reduces by plain `rfl` for literal frames.
- Preserve the statement-call pattern (write-calls must be statements, not
  expressions: `ro=true` expression calls make stores UB).
- C wraps `size_t`/`uint32_t` while specs use Nat: add explicit no-overflow
  premises instead of weakening the spec.
- **Dependent list indices are hostile**: state bridges over `List.getD`
  (which is what `byteAt` is), not `l[i]`. `take4_eq_lit` in
  `NiPngHeaderInv.lean` is the worked example.
- The generated `.call (some d) f [args]` has the destination *first*; `f` is
  the fid. Don't read the pretty-printer's field order as `(fid, dst)`.
- **Loop unfolding:** `rw [pngHeaderLoop]` blows kernel recursion; rewrite with
  the equation lemma `pngHeaderLoop.eq_2` instead.
- Drive spec gate chains with one `by_cases` per gate, not
  `repeat' (first | rfl | split …)`.
- Prove hand-written statement definitions equal to the generated code by `rfl`
  and work through those names; retyped literals caused three real bugs.
- A no-overflow premise needs a C check that guarantees it. Two such premises
  hid the Phase 1 bugs.
- Parse dumps of `Gen.lean` statements with a small paren-aware pretty-printer
  before matching shapes by hand — the one-line literals are unreadable raw.

After editing a core C function: `python3 formal/tools/c2lean.py`, then
`make lean-check`, `make lean-diff`, `make lean-audit`.

## Useful commands

```sh
cd ~/work/nanoimage
make test
make lean-check                                   # lake build + c2lean --check
make lean-diff                                    # cdiff 8128/0
make lean-audit                                   # Audit.lean + gate.py
make verify                                       # all of the above
python3 formal/tools/gate.py --static             # fast no-sorry/decl scan
cd formal && lake build NANO.C.Proofs.<Module>    # fast: one module + deps
```
