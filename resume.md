# nanoimage Lean verification: resumption prompt

Repository: `~/work/nanoimage` (branch `main`). This file is the standing
hand-off: current state, remaining work, and how to resume.

- Method: `formal/README.md`. Status table: `formal/VERIFICATION.md`.
- All work described below is committed at the current HEAD (branch is ahead of
  `origin/main`, not pushed). Gates are green: `make test`, `make lean-check`
  (9105 jobs + `c2lean --check`), and `make lean-diff` (7200 cases, 0 mismatches).

## ⚠ Mathlib setup (required for the JPEG IDCT proofs)

The JPEG IDCT refinement needs nonlinear integer arithmetic, which core Lean
lacks. Mathlib v4.35.0 is now a dependency of `formal/` (matching
`lean-toolchain`), but the **root disk `/` is ~99% full**, so Mathlib lives off-root:

- `formal/lakefile.lean` has `require mathlib … @ "v4.35.0"`; `lake-manifest.json`
  is committed.
- Packages dir is a **symlink**: `formal/.lake/packages -> /mnt/data/nanoimage-formal-packages`
  (Mathlib source + built oleans, ~7 GB). `/mnt/data` has ~40 GB free.
- Mathlib olean cache: `/mnt/data/mathlib-cache` (`MATHLIB_CACHE_DIR`).

`make lean-check` works **without** env vars on this machine because the oleans
are already built. On a fresh machine / after `lake clean` you must re-fetch:

```sh
cd formal
MATHLIB_CACHE_DIR=/mnt/data/mathlib-cache lake update     # clones Mathlib + cache get
MATHLIB_CACHE_DIR=/mnt/data/mathlib-cache lake build
```

The JPEG IDCT proof modules import Mathlib (so `nlinarith`, `ring`, `push_neg`
are available there). Other proof files must still avoid them.

## Baseline gates

- `make test` — pass.
- `make lean-check` — `lake build` (9105 jobs incl. Mathlib) + `c2lean --check` fresh.
- `make lean-diff` — 7200 cases, 0 mismatches (cdiff is unaffected by proofs).

After editing a core C function: `python3 formal/tools/c2lean.py` (regenerate
`Gen.lean`) then `make lean-check` then `make lean-diff`.

## Completed phases

- **Phase 0/1**: MiniC semantics, translator (`formal/tools/c2lean.py`), cdiff harness.
- **Phase 2 BMP**: `ni_bmp_header_exs`, `ni_bmp_decode_into_ok_exs`, `ni_bmp_load_exs`
  + four pre-loop failure theorems (out-cap, mul-fits, trunc-pixels, trunc-palette).
  Deferred: mid-loop palette-index failure (`NI_BMP_ERR_PALETTE_INDEX = 11`).
- **Phase 3 TGA — fully proven** (the only format with a complete refinement):
  `ni_tga_header_exs`, `ni_tga_write_pixel_exs`, loop1 rle0/rne, unified
  `ni_tga_decode_into_ok_exs`, and composed `ni_tga_load_exs`. See the git log
  and `VERIFICATION.md` for the lemma list.
- **GIF**: spec + core + cdiff (`gif_header`, `gif_decode`); header refinement
  theorems proven. Deferred: image-descriptor success, LZW/emit loops, load.
- **PNG (foundation, option 2)**: `NANO/Png.lean` fixture-validated spec
  (`pngHeader`, `pngDecode`), core `ni_png_crc32/header/unfilter_row/decode_raw_into`,
  cdiff `png_header` + `png_decode_raw`, shell rewired. Refinement started:
  `ni_png_pass_size_exs` (`NiPngPassSize.lean`) and `ni_png_crc32_exs`
  (`NiPngCrc.lean`, inner 8-round + byte loops over `d.take n`, memory/ro
  preserved), and `ni_png_unfilter_row_exs` (`NiPngUnfilter.lean`, all filters
  0–4 incl. Up/Sub/Average/Paeth with in-place patching) proven, all three
  axioms `[propext, Quot.sound]`. PNG header/decode refinement deferred.
- **JPEG (foundation + full IDCT refinement)**:
  - Core fids 34–43 (`ni_jpeg_c/cos/idct_block/extend/header/br_*/decode_huffman/zigzag/decode_into`),
    `NANO/Jpeg.lean` header + `jpegDecode` spec, cdiff `jpeg_header` 6300/0,
    `jpeg_idct` 6600/0, `jpeg_decode` 7200/0, shell rewired.
  - **Refinement proven so far** (`formal/NANO/C/Proofs/NiJpegPure.lean`, all
    axiom-clean `[propext, Classical.choice, Quot.sound]` unless noted):
    - Function refinements: `ni_jpeg_c_exs`, `ni_jpeg_extend_exs`,
      `ni_jpeg_zigzag_exs`, `ni_jpeg_cos_exs`.
    - Call/IO/index: `ev_jpeg_c(_var)`, `ev_jpeg_cos(_var)`, `ev_load_i16(_at)`,
      `ev_index_ptr2`, `ev_cast_i64_id`, `cast_i16_i64`, `cast_i64_id`.
    - int64/int32 arithmetic: `bin_i64_add/mul`, `inRange_i64_rng`, `arith_i64_rng`,
      `toInt_wrap_i64`, `wrap_i64_toInt`, `wrap_i64_lt`, `toInt_i64_ofNat`,
      `ev_mul_i64`, `ev_add_i64`, `bin_i32_mul`, `ev_mul_i32_small`,
      `ev_add_i32_small`, `decodeLE_le2_lt`.
    - Bounds: `jpegC_bound`, `jpegCos_bound` (table in [-4096,4096]),
      `i16_toInt_bound` ([-32768,32767]).
    - **IDCT**: `idct_prod_bound` / `idct_sum_bound` (nlinarith),
      `idct_acc_core` (the `s += c(v)*in[·]*cos(v,y)` arithmetic — exact spec
      value as an int64 wrap), `idctSt` (locals frame `[0,3,4,6,7]`) and
      `idct_acc_step` (one concrete iteration of the first pass inner loop).
  - **IDCT refinement completed** in
    `formal/NANO/C/Proofs/NiJpegIdct{Arith,Spec,Acc,Helpers,Finish,Block}.lean`:
    - C was refactored into `ni_jpeg_idct_acc_i16`, `ni_jpeg_idct_acc_i64`,
      `ni_jpeg_idct_finish`, `ni_jpeg_idct_pass1`, and `ni_jpeg_idct_pass2`;
      helper fids 44–48 were appended, and all existing fids stayed stable.
      `ni_jpeg_idct_finish` now calls the already-proven `ni_clamp_u8`.
    - Proven: generic eight-step accumulator induction, both accumulator
      helper refinements, the finish helper, both pass refinements, and
      composed `ni_jpeg_idct_block_exs` (tmp and out blocks exactly match
      `jpegIdctTmpList`/`jpegIdct`, unrelated memory/ro preserved).
    - All six top theorems have axioms `[propext, Classical.choice, Quot.sound]`;
      no `sorry`, `admit`, or `native_decide` in the new files.
  - **JPEG bit reader**: `ni_jpeg_br_fill_exs` proven in
    `formal/NANO/C/Proofs/NiJpegBrFill.lean` — full loop induction covering the
    ordinary byte, `0xFF00` unstuffing, EOF and marker-failure paths, with the
    struct block materialized as `jbrBlock`. Axioms `[propext, Classical.choice,
    Quot.sound]`. Its refinement hypotheses include `hbdne`, `need + 8 ≤ 2^32`,
    and a no-wrap bound on `bitbuf` (C u32 wraps, spec Nat does not).
  - **PNG helpers**: `ni_png_pass_size_exs`,
    `ni_png_crc32_exs`, `ni_png_unfilter_row_exs` proven in
    `formal/NANO/C/Proofs/NiPng{PassSize,Crc,Unfilter}.lean`; all three axioms
    `[propext, Classical.choice, Quot.sound]`.

## Remaining work

### A. `ni_jpeg_idct_block` refinement — done

The former five-loop monolith was split into small extracted helpers. The proof
now lives in `formal/NANO/C/Proofs/NiJpegIdct{Arith,Spec,Acc,Helpers,Finish,Block}.lean`
and establishes `ni_jpeg_idct_block_exs` by composing the two proven pass
refinements. Refresher after editing any helper: `python3 formal/tools/c2lean.py`,
then `make lean-check`, then `make lean-diff`.

### B. `ni_jpeg_decode_into` / header / load refinement (after IDCT)

- Proven: `ni_jpeg_br_fill`, `ni_jpeg_br_get_bits`, full `ni_jpeg_decode_huffman`
  (`NiJpegHuffmanTop.lean`), full `ni_jpeg_header_dqt`, DHT count/value/minmax/
  final-store stages, SOS prologue/lookup/scan/final-store stages, the
  `ni_jpeg_header_of_walk_exs` lift, and the decode prologue/DC/AC/block/MCU/
  generic-loop/loops 8–7–6–5 stack plus `NiJpegColor.lean` arithmetic helpers.
- Still deferred: full SOF component loop, DHT segment outer gate tree, SOS full
  top composition, marker-walk induction, decode loop 4 and a concrete
  `ni_jpeg_decode_into_exs` (current top theorem still has `hprefixEq`/`hRest`),
  and the composed load theorem.
- The header monolith was split into helpers fids 49–53 (`dqt/sof/dht/sos/walk`).
  Two initializer calls had to become separate declaration + assignment
  statements in C; otherwise MiniC runs those helpers under `ro=true` and every
  info-store becomes `UB` (633 cdiff mismatches). After the fix `make lean-diff`
  is back to 7200 cases, 0 mismatches.
- `ni_jpeg_decode_into`: MCU loops (per-MCU `decode_huffman`, `br_get_bits`,
  dequant, `ni_jpeg_zigzag`, `idct_block`, upsample, YCbCr) → `jpegDecode`.
- `ni_jpeg_header`: SOI/marker walk/DQT/SOF0/DHT/DRI/SOS → `jpegHeader`/
  `jpegHeaderSt` (fill `ni_jpeg_info`).
- `ni_jpeg_load_from_memory` composed (header → error check → decode → image).

### C. PNG refinement

- Done: `ni_png_pass_size`, `ni_png_crc32`, `ni_png_unfilter_row`.
- Remaining: `ni_png_header` vs `pngHeader`;
  `ni_png_decode_raw_into` vs `pngDecodeRaw`.

### D. Remaining deferred phases

- GIF image-descriptor + LZW/emit + `ni_gif_load_exs`.
- BMP mid-loop palette-index failure theorem.
- Phase 6 verified DEFLATE/zlib (inflate is currently an oracle).
- Phase 8 composition theorems; Phase 9 CI.

## Key constraints & lessons

- No `sorry`/`admit`/`native_decide`; axioms only `[propext, Classical.choice,
  Quot.sound]`. `#print axioms` new top theorems.
- `Gen.lean` only via `python3 formal/tools/c2lean.py`.
- **"kernel deep recursion" was often `simp [show b ≠ 0 from …]` diverging inside
  an `EvE.bin` proof obligation** — replace with an explicit `rw [if_pos hb]`
  (see `ni_jpeg_extend`). Factor proofs into separate lemmas/files to be safe.
- **Multi-line structure literals** `{ s with … }` fail to parse — keep on one
  line or use single-field `let` chains.
- Core (non-Mathlib) files lack `push_neg`/`ring`/`linarith`; only `Int.mul_le_mul`
  and `Int.le_natAbs` exist. Use them, or put the need in a Mathlib-importing file.
- omega treats `a*b` and `b*a` as different atoms; `nlinarith` (Mathlib files)
  handles products. `if_pos`/`if_neg` deprecated → `ite_eq_left`/`ite_eq_right`.
- `frameLocals` reduces by plain `rfl` for literal frames.
- Preserve the statement-call pattern (write-calls must be statements, not
  expressions: `ro=true` expression calls make stores UB).

## Useful commands

```sh
cd ~/work/nanoimage
make test
make lean-check                                   # lake build + c2lean --check
make lean-diff                                    # cdiff 7200/0
python3 formal/tools/c2lean.py --check
cd formal && lake build NANO.C.Proofs.NiJpegPure  # fast: one module + deps
```

After editing a core C function: `python3 formal/tools/c2lean.py` →
`make lean-check` → `make lean-diff`.
