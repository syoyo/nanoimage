# nanoimage Lean verification: resumption prompt

Repository: `~/work/nanoimage` (branch `main`). This file is the standing
hand-off: current state, remaining work, and how to resume.

- Method: `formal/README.md`. Status table: `formal/VERIFICATION.md`.
- HEAD: `4c98620` (JPEG IDCT accumulate step). Everything below is committed,
  `make test` green, `make lean-check` green, `c2lean --check` fresh.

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

Only `formal/NANO/C/Proofs/NiJpegPure.lean` imports Mathlib (so `nlinarith`,
`ring`, `push_neg` are available **in that file only**). Other proof files must
still avoid them.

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
  cdiff `png_header` + `png_decode_raw`, shell rewired. Refinement deferred.
- **JPEG (foundation + partial refinement)**:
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

## Remaining work

### A. Finish `ni_jpeg_idct_block` refinement (immediate focus)

`Gen.ni_jpeg_idct_block`: `.seq (.seq (.set 3 0) loop2) (.seq (.set 4 0) loop5)`.
Locals: 0=in ptr, 1=out ptr, 2=tmp ptr, 3=u, 4=y, 5=x, 6=v, 7/8=s, 9=smp, 10=sample.
Loops (exact Gen shapes):
- `loop0` (v): `.loop (.ite (v<8) (.set 7 acc) .brk) (.set 6 (v+1))`, where `acc`
  is the `s += (int64)c(v)*in[v*8+u]*cos(v,y)` expression — **this is `idct_acc_step`**.
- `loop1` (y): if y<8: `set 7 0; set 6 0; loop0; store i64 (tmp[u*8+y]) (s>>12)`;
  else brk; step `set 4 (y+1)`.
- `loop2` (u): if u<8: `set 4 0; loop1` else brk; step `set 3 (u+1)`.
- `loop3` (u, 2nd pass): `s += c(u)*tmp[u*8+y]*cos(u,x)`; step `set 3 (u+1)`.
- `loop4` (x): `set 8 0; set 3 0; loop3; smp=(s+1<<37)>>38; sample=(int)smp+128;
  clamp <0→0, >255→255; store u8 (out[y*8+x]) sample`; step `set 5 (x+1)`.
- `loop5` (y, 2nd pass): `set 5 0; loop4`; step `set 4 (y+1)`.

Steps to do, in order:
1. **State-generic restatement of the accumulate step.** Current `idct_acc_step`
   fixes the state to `idctSt …`. For loop threading, prove a version that takes
   pointwise `EvE s (.var i) …` hypotheses (i∈{0,3,4,6,7}) + `s.ro = false`, and
   concludes the `ExS` of `.set 7 …` with `s.locals.upd 7 …`. Track state
   succession with `Locals.upd_same` / `Locals.upd_ne` (`locals_upd_extract`),
   as in the TGA/BMP loop proofs.
2. **`loop0` induction**: invariant "after k steps, local6=k and local7 =
   wrap i64 (accSum k)" where `accSum k = (List.range k).foldl (fun a j =>
   a + jpegC j * toInt i16 (decodeLE ((blk.drop (inoff+(j*8+u)*2)).take 2)) *
   jpegCos j y) 0`. Uses `ExS.loop_next` (v<8 ⇒ normal) writing via the
   accumulate step, and `ExS.loop_brk` at v=8. `|accSum| ≤ 8·549755813888 < 2^63`.
3. **`loop1` / `loop2` inductions**: each `set 0`, loop0, `store`; `tmp[u*8+y]`
   becomes `jpegAshr (accSum 8) 12` (the C uses `>>12` on int64 = `jpegAshr`).
4. **Second pass** `loop3/loop4/loop5`: same accumulate core with `tmp` loads,
   then `(s + 1<<37) >> 38` (int64 arithmetic shift, `jpegAshr`), `(int)smp+128`
   (i64→i32 cast + i32 add), clamp, byte store. Relate to `jpegIdct`'s
   `jpegAshr (s + 2^37) 38`, `+128`, `jpegClamp`.
5. **Composed `ni_jpeg_idct_block_exs`**: input `in`/`out`/`tmp` as pointers in
   locals 0/1/2, conclude `out[0..64) = jpegIdct (map (toInt i16) (in bytes))`.
   Note: the spec `jpegIdct : List Int → List UInt8`; connect `toInt i16 (decodeLE …)`
   to the input Ints.

### B. `ni_jpeg_decode_into` / header / load refinement (after IDCT)

- `ni_jpeg_decode_into`: MCU loops (per-MCU `decode_huffman`, `br_get_bits`,
  dequant, `ni_jpeg_zigzag`, `idct_block`, upsample, YCbCr) → `jpegDecode`.
- `ni_jpeg_header`: SOI/marker walk/DQT/SOF0/DHT/DRI/SOS → `jpegHeader`/
  `jpegHeaderSt` (fill `ni_jpeg_info`).
- `ni_jpeg_load_from_memory` composed (header → error check → decode → image).

### C. PNG refinement

- `ni_png_crc32` vs `pngCrc32`; `ni_png_unfilter_row` vs `pngUnfilterRow`;
  `ni_png_header` vs `pngHeader`; `ni_png_decode_raw_into` vs `pngDecodeRaw`.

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
