# nanoimage Lean verification: resumption prompt

## Latest handoff (2026-12-21)

M2 (JPEG header success) is complete and audited; the composed JPEG load now
discharges its header hypothesis. Verified state: `make verify` green,
manifest **80 audited theorems**, axioms ⊆
`{propext, Classical.choice, Quot.sound}`, clean tree.

Landed since the PNG checkpoint:

- `NiJpegLoopMark.lean` — marker-offset loop step and `0xFF` skip transfer.
- `NiJpegSofData.lean`, `NiJpegSosGoC.lean`, `NiJpegSosData.lean`,
  `NiJpegSosCall.lean` — pure spec extraction from successful SOF0/SOS and
  instantiation of `sos_success_full_exs` from `jpegSOS = .ok`.
- `NiJpegTraceStepSeg.lean`, `NiJpegTraceStepSof.lean`,
  `NiJpegTraceStepSos.lean` — DRI/skip/DQT/DHT/SOF/SOS trace steps from
  successful `jpegSeg`/`jpegSOS`.
- `NiJpegHeaderTraceSkip.lean`, `NiJpegHeaderTraceLift.lean` — skip-aware
  `WalkTraceLoopI` trace and `ExS` lifts to `ni_jpeg_header_walk` /
  `ni_jpeg_header`.
- `NiJpegHeaderTraceBuild.lean`, `NiJpegHeaderOk.lean` —
  `SuccessFull.jpegHeaderOkExs_of_spec` (and `_zero` corollary).
- `NiJpegLoadHeader.lean` — `jpegHeaderOkExs_of_spec` and
  `ni_jpeg_load_exs_of_spec` (header side of the load now unconditional;
  decode side remains conditional on `JpegDecodeOkExs`).
- Strengthened `InfoMatches` with list lengths, unconditional restart slice,
  and `sofQ ≤ 3`.

All of the above are `sorry`-free and in the audit manifest. **Next work:
M3, M7 and final M9.** See the Remaining tasks section below.

Repository: `~/work/nanoimage` (branch `main`). This file is the standing hand-off:
current state, remaining work, and how to resume.

## ⚠ Read the manifest, not the prose

The single source of truth for what is proven is
`formal/tools/top_theorems.txt` (mirrored by `#print axioms` lines in
`formal/NANO/C/Proofs/Audit.lean`). Counts and milestone ticks below can drift;
the manifest cannot. `make lean-audit` cross-checks the two.

- Gates: `make verify` = `make test` + `make lean-check` + `make lean-diff` +
  `make lean-audit`.
- Baseline at the last checkpoint (HEAD `c592802`): `make verify` green,
  `cdiff` 8100 cases 0 mismatches, audit **80 theorems**, axioms ⊆
  `{propext, Classical.choice, Quot.sound}`.
- Method: `formal/README.md`. Status table: `formal/VERIFICATION.md`.

## ⚠ Mathlib setup (required for the JPEG/PNG proof files)

Mathlib v4.35.0 is a dependency of `formal/` (matching `lean-toolchain`), but the
**root disk `/` is ~99% full**, so Mathlib lives off-root:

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

Only the JPEG modules and the PNG proof files import Mathlib. Other proof files
must avoid Mathlib-only tactics.

## Current state

**Verified end-to-end (protocol → pixels), axioms
`[propext, Classical.choice, Quot.sound]` unless noted:**

- **Phase 1 helpers** — readers, size math, clamp, scale, packed bits, Paeth,
  plus `ni_zero_bytes`, `ni_copy_bytes`, `ni_row_add_u8_scalar`
  (`NiCoreBuffers.lean`; whole-buffer cdiff arms bring the suite to 8100 cases).
- **BMP** — complete for the indexed path: header, decode, load, the four
  pre-loop failure theorems, and the mid-loop palette-index failure (code 11)
  end-to-end (`NiBmpDecodeFail2.ni_bmp_decode_into_palette_index_exs`). The
  direct 24/32-bit path still lacks its own failure induction.
- **TGA** — complete: header, write-pixel, loop1 rle/rne, decode, composed load
  (`ni_tga_write_pixel_exs` needs only `[propext, Quot.sound]`).
- **GIF** — **header success refinement complete** (`a688671`, M6):
  `ni_gif_header_loop1_exs` + `ni_gif_header_ok_exs` (`NiGifHeaderOk.lean`),
  on top of the whole descriptor / GCE / sub-block step library in
  `NiGifHeaderDesc.lean`. Error branches too (`NiGifHeader.lean`).
  **Missing:** all of LZW decode / load (M7).
- **PNG** — **M4/M5 complete**: `ni_png_pass_size_exs`, `ni_png_crc32_exs`,
  `ni_png_crc32_at_exs`, `ni_png_unfilter_row_exs`, header refinement
  (`ni_png_header_exs` / `ni_png_header_ok_exs`), raw decode
  (`ni_png_decode_raw_into_exs`), and composed load shell (`ni_png_load_exs`)
  with zlib inflate as a declared oracle. Missing: actual inflate, allocator,
  and shell IDAT-span collection (out of core proof scope).
- **JPEG** — IDCT (all helpers + `ni_jpeg_idct_block_exs`), bit reader, Huffman,
  header **error** branches (`Final.ni_jpeg_header_exs`), and **M2 header
  success complete** (`SuccessFull.jpegHeaderOkExs_of_spec`,
  `SuccessFull.jpegHeaderOkExs_of_spec_zero`, with skip-aware trace and
  `InfoMatches` conclusion). The composed load shell is in `NiJpegLoad.lean`;
  `NiJpegLoadHeader.lean` discharges its header hypothesis. The decode top
  (`Final.ni_jpeg_decode_into_exs`) and composed `ni_jpeg_load_exs` remain
  **conditional on the decode bundle/data providers** (M3; see blocker below).

**Real remaining gaps:**

1. **JPEG header success branch (M2) — complete.** `SuccessFull.jpegHeaderOkExs_of_spec`
   (and `jpegHeaderOkExs_of_spec_zero`) proves the success branch from
   `jpegHeader = .ok`, concluding an `ExS` for `ni_jpeg_header` and
   `InfoMatches blkF stF`. Built from the skip-aware loop trace
   (`NiJpegHeaderTraceSkip.lean` / `NiJpegHeaderTraceLift.lean`), per-marker
   step wrappers, and the `sos_success_full_exs` instantiation.
2. **JPEG decode is conditional** (M3): `Final.ni_jpeg_decode_into_exs` takes
   `hBlockData`, `hMcuData`, `hSampleData`, `hPixelData`, `hRowData`,
   `hColData`, `hcond3..hcond7`, `hScanAll3`, `localsAt`, `memAt`, … No file
   constructs the bundles or the state sequences. **Interface blocker found:**
   several bundle/provider fields are universal over arbitrary states and are
   not inhabitable as stated — e.g. `SampleBundle.hnext : ∀ s4, ∃ h : SampleInv
   (upd s4 21 ...) ...`, `PixelBundle.hnext : ∀ sNext, Nonempty (PixelData
   sNext ...)`, `RowBundle.hnext : ∀ sNext, ...`, `ColBundle.hnext : ∀ sNext,
   ...`, and top-level `hColData : ∀ s' bxCol, ∃ d : ColBundle s' bxCol, ...`
   (which forces `s'.locals 17` and other fields for an arbitrary state), plus
   `hScanAll3 : ∀ s', EvE ...` and `hcond*` without reachability premises.
   These need to be made conditional on the exact reachable post-state or on an
   invariant before the decode bundles can be instantiated. The header side of
   the load is now discharged by `NiJpegLoadHeader.lean`
   (`jpegHeaderOkExs_of_spec`, `ni_jpeg_load_exs_of_spec`).
3. **PNG header (M4), raw decode and load (M5)** — complete in the core model;
   see the historical notes below and trusted-boundary notes above.
4. **GIF LZW decode / load (M7)** — untouched.
5. **DEFLATE/zlib remains an oracle** (`src/nanoimage_zlib.c` wraps zlib). PNG
   and JPEG enter the core with bytes already inflated.

## PNG M4/M5 checkpoint (historical; both milestones complete)

Scope decisions already taken: **do M4 then M5**, and the CRC layer stays
**unified on the offset form** (the offset-0 theorem is a corollary).

Landed so far:

- **Offset CRC** (`cf36d94`): `ni_png_crc32_at_exs` over
  `(d.drop off).take n`, plus `crc_byte_at_evE` / `crc_loop1_at_exs`. This is
  required because `ni_png_header` calls
  `ni_png_crc32(&bytes[off + 4u], clen + 4u)` — an interior pointer.
- **Invariant layer** (`28470cd`, `NiPngHeaderInv.lean`):
  `pngInfoFields` / `pngInfoBytes` (the 64-byte `ni_png_info` layout),
  `PngInfoAgrees` (per-field slice predicate), `PngLocalsMatch` (C locals
  3..19 vs the spec `PngSt`), `PngRanges`, `pngRanges_init`, `jbrPatch_slice`,
  and the chunk-kind bridge `take4_eq_lit`.
- **Chunk expressions** (`28470cd`, `NiPngHeaderChunk.lean`): `EvE` facts for
  the loop guard, `clen`, `total`, the truncation test, the per-byte compare
  `png_byte_eq_evE`, the `land3`/`land4` compositions, and `pngKindTest` /
  `png_kind_evE`.

Key structural fact — **this is why PNG is easier than JPEG**: the chunk loop
`ni_png_header_loop0` writes **no memory**. It only `set`s locals and calls the
pure readers `ni_read_u32be` / `ni_png_crc32`; the `ni_png_info` block is
written once, in the epilogue. So do **not** build a `WalkTraceRelaxed`-style
inductive — use the GIF-style recursion on the spec fuel
(`intro n; induction n`, as `NiGifHeaderOk.lean` does for `gifFindImage`).

Remaining steps:

1. **Per-chunk dispatch** — one lemma per arm (IHDR 4–7, PLTE 8–10, CgBI 11,
   tRNS 12–13, IDAT 14, IEND 16), each an `EvE`/`ExS` pair in both polarities,
   plus the statement that the whole 6-way `ite` returns code `e` exactly when
   `pngStep d chunk st = .error e` and otherwise continues with `st'`
   (locally: set the PngLocalsMatch fields). The generated shape is in
   `Gen.lean:252`; note the IHDR arm's `(.call (some 10) 4 …)` /
   `(.call (some 11) 4 …)` are `ni_read_u32be` reads of width/height at
   `off+8` / `off+12`, not calls to `ni_paeth` (the fid is the *second* field).
2. **Loop induction** on `pngHeaderLoop` fuel, carrying `PngLocalsMatch`,
   `PngRanges`, `s.mem = m`, `s.ro = false`; exits are the guard-false `.ok st`,
   truncation `.error 2`, CRC `.error 3`, IEND `.ok st'`; each recursive step
   advances `off := off + total` with `total ≥ 12` for termination.
3. **Prologue + epilogue** (`NiPngHeaderTop.lean`): null/signature (→1),
   missing (→17), the `pngBaseChannels` matrix (18–25), geometry
   (`bpp`/`bpf`/`out_ch`/`osb`/`output_size`/`row_bytes`), the 7-pass Adam7
   `rawSize` loop via `ni_png_pass_size_exs`, then the 16 stores and
   `pngInfoBlock`. Final theorem mirroring `ni_gif_header_ok_exs`:
   `s'.mem ob = some (pngInfoBlock h)` on the success branch, plus an error
   companion (or a single disjunctive theorem over codes 1–25).
4. **M5**: `ni_png_decode_raw_into_exs` (innermost-out over
   `loop2`/`loop1`/`loop0`, reusing `NiPngUnfilter.lean`'s `patch`/`outPrefix`
   machinery and the `hPixelData`-style bundle device from `NiJpegLoad.lean`),
   then `ni_png_load_exs`. **`src/nanoimage_png.c` is not translated** (not in
   `c2lean.py` `SRC_FILES`), so the load must be a hand-written composed
   statement with the zlib inflate as a declared oracle, exactly like
   `NiJpegLoad.lean`'s `jpegLoadStmt` / `JpegDecodeOkExs`.

`make lean-diff` already has `png_header` and `png_decode_raw` harnesses
(`CDiff.lean:401-458`), so both refinements are differentially backed for free.

### PNG M4 progress (newest checkpoint)

Proven so far (all `sorry`-free, tree green):

- **Chunk-dispatch gate expressions** (`NiPngHeaderGates.lean`): every arm's
  guard as `EvE`, in the exact generated nesting (IHDR 4–7, PLTE 8–10,
  CgBI 11, tRNS 12–13, IDAT 14, IEND 16).
- **`pngStep` per kind** (`NiPngHeaderStep.lean`): `pngStep_XXX` reduces the
  spec on each concrete chunk kind to its gate chain. Proof shape:
  `unfold pngStep`, one `simp only [throw, …, Except.bind, …]` plus the kind
  pairwise-distinctness lemmas, then one `by_cases` per gate. **Do not** drive
  this with `repeat' (first | rfl | split …)` — kernel recursion, and
  `maxRecDepth` does not help.
- **Chunk head**: `png_head_trunc` (`clen`, `total`, truncation→2) and
  `png_crc_gate_evE` (the CRC compare, first consumer of
  `ni_png_crc32_at_exs`).
- **All six arm steps** in generated order: `png_{ihdr,plte,cgbi,trns,idat,iend}_arm_exs`.
  Note the generator *interleaves* the IHDR gates with the loads (gate 4,
  reads 10/11, stores 12/13, gates 5–7, stores 14 + flag); the other five arms
  have their gates grouped before the stores.

**Loop-unfolding obstacle (found the hard way).** `rw [pngHeaderLoop]` /
`conv_lhs => rw [pngHeaderLoop]` blows kernel recursion because the spec's
`pngHeaderLoop` is not structurally recursive in `n` (the `let len/total`
bindings sit in the way). Use the generated equation lemma instead:

```lean
pngHeaderLoop.eq_2 :
  pngHeaderLoop n.succ x x_1 x_2 x_3 =
    if x_2 + 12 ≤ x_1 then
      have len := rd32be x x_2; have total := 8 + len + 4
      if x_2 + total > x_1 then Except.error 2
      else if (pngCrc32 (List.take (len+4) (List.drop (x_2+4) x)) != rd32be x (x_2+8+len)) = true
        then Except.error 3
      else match pngStep ... with
           | .error e => .error e
           | .ok st' => if chunk.kind = [0x49,0x45,0x4e,0x44] then .ok st' else recurse
    else .ok st
```

State the per-iteration lemma with `∀ st', pngStep … = .ok st' →` (generalize
the state *before* rewriting the body) and use `ite_true`/`ite_false` plus
`Bool.false_eq_true` to discharge the `if`s. Rewriting the IEND `cIEND =
[0x49,…]` test needs `by decide` (not `rfl`) — the literal is behind the
`cIEND` definition — and the remaining statement must avoid `pngCrc32` over a
chunk-kind-rewritten list to keep the kernel happy.

## PNG M4: current position

`make verify` green throughout; everything below is proven, `sorry`-free.

**Named layer.** `pngBody` (six pieces `pngB28/29/Trunc/Crc/Dispatch/Adv`),
six arm defs `png{Ihdr,Plte,Cgbi,Trns,Idat,Iend}Arm`, dispatch suffixes
`pngD{Plte,Cgbi,Trns,Idat,Iend}`, all tied to the generated code by `…_eq`
lemmas proved by `rfl`. **Work through these names** — re-typing literals is
what produced the bugs listed below.

**Proven:**
- `pngStep_XXX` (all six kinds); `pngBDispatch_XXX_exS` (all six, the dispatch
  runs the matching arm); `kindtest_{false_of_ne,true_of_eq}`.
- Body pieces `pngB28_29_exS`, `pngBTrunc_exS/_ret`, `pngBCrc_exS`, and the
  factored prefix `pngHead_exS` (returns the four head proofs separately).
- **All six iterations:** `pngBody_{ihdr,plte,cgbi,trns,idat}_exS` (→ `.normal`,
  offset advanced) and `pngBody_iend_exS` (→ `.brk`, `saw_iend`).
  Each carries `PngLocalsMatch` for its spec state.
- Match rebuilders: `png{Ihdr,Plte,Cgbi,Trns,Idat,Iend}Match`, `pngAdvanceMatch`.

**Three real bugs the "arm must equal the generated statement" check caught:**
1. IHDR inner gates were `.skip` where the generator returns 5/6/7.
2. PLTE and tRNS arm literals were left-grouped where the generator emits
   right-nested `seq`s.
3. IHDR gate-4 returned `.skip` where the generator returns `.ret 4`.
All fixed. CgBI/IDAT verified token-identical to their defs.

**Remaining:**
1. **Error-path bodies.** The iterations cover the continue/IEND paths. The
   error paths (`pngBTrunc_ret` → code 2, CRC → code 3, dispatch `.error e`)
   need composing into `pngBody → .ret e` lemmas so the induction can match
   `pngHeaderLoop = .error e`.
2. **Fuel induction.** Compose the six iterations with
   `ExS.loop_next`/`ExS.loop_brk`/`ExS.loop_ret`, picking the path with
   `pngHeaderLoop.{err,cont,iend}`; recurse on `off` increasing by `total ≥ 12`
   (so `size - off` is a decreasing measure).
3. **Prologue/epilogue.** null/sig→1, missing→17, `pngBaseChannels` 18–25,
   geometry, Adam7 word-size loop, and the 16 stores into `pngInfoBlock`.
4. Then `ni_png_header_exs` and its audit-manifest entry.

**Tactic traps:**
- Frame facts must exclude 28/29 when composing from the pre-loop state.
- `PngLocalsMatch` field order is a fixed 17-tuple; `refine ⟨…⟩` args are
  positional — count local indices against the structure, not the arm's
  conjunct order (arm frames list touched locals in their own order).
- `PngRanges` is needed for `palEntries`/`colorType` bounds at tRNS.
- State facts (`s7.mem = s.mem`, `s7.ro = false`) need `show … ; unfold`;
  `.ro` chains through `hro6`, `hro2'`, then the initial `hro`.

## Milestones (full details in the approved plan)

Ordered; commit at each checkpoint.

- [x] **M0** — docs truth-up, `Audit.lean` + `top_theorems.txt`, `gate.py`,
  `make lean-audit` / `make verify`, hoist `bin_u32_{gt,band}` into
  `NANO.C.Lemmas`.
- [x] **M1** — `ni_zero_bytes`, `ni_copy_bytes`, `ni_row_add_u8_scalar` + the
  whole-buffer cdiff arms (suite 8100 cases).
- [x] **M2** — JPEG header success: `SuccessFull.jpegHeaderOkExs_of_spec` + `jpegHeaderOkExs_of_spec_zero` landed, with skip-aware trace and `InfoMatches` conclusion.
- [ ] **M3** — JPEG decode instantiation: refactor the bundle `hnext`/provider
  interface to be invariant/reachable-state conditioned, then construct all six
  bundles, `hcond*`/`hScanAll3` facts, `localsAt`/`memAt`, and remove
  `JpegDecodeOkExs` from the load.
- [x] **M4** — PNG header refinement (`ni_png_header_exs` /
  `ni_png_header_ok_exs`).
- [x] **M5** — PNG raw decode + oracle-bounded load (`ni_png_decode_raw_into_exs`,
  `ni_png_load_exs`; zlib remains an oracle).
- [x] **M6** — GIF header success refinement (`a688671`).
- [ ] **M7** — GIF LZW decode + load: add `gifLzw` spec to `NANO/Gif.lean`,
  prove `gifDecode = gifPixels ∘ gifLzw`, refine the generated decode loops,
  and compose the load (optionally add the core sub-block collector so
  `gifDecode` is spec-complete).
- [x] **M8** — BMP mid-loop palette-index failure.
- [ ] **M9** — final audit coverage (M3/M7 tops), targeted cdiff cases, final
  docs (`VERIFICATION.md`, `resume.md`, `goal.md`).

Need a refresher after editing a core C function:
`python3 formal/tools/c2lean.py` (regenerate `Gen.lean`) → `make lean-check` →
`make lean-diff` → `make lean-audit`.

## Remaining tasks (prioritized, as of 2026-12-21)

1. **M3 — JPEG decode instantiation (next).**
   - First fix the bundle interface in `NiJpegDecodeFinal.lean`: several
     `hnext` fields (`McuBundle`, `SampleBundle`, `PixelBundle`, `RowBundle`,
     `ColBundle`) and top-level `hColData` / `hScanAll3` / `hcond*` quantify
     over arbitrary states without a reachability/invariant premise and are not
     inhabitable as stated. Make them conditional on the exact reachable
     post-state or an explicit invariant (keep the existing loop-step theorems
     working).
   - Then build concrete providers for `BlockBundle`, `McuBundle`,
     `SampleBundle`, `PixelBundle`, `RowBundle`, `ColBundle` from
     `(d.drop st.scanOffset)` plus the spec Huffman tables, using
     `ni_jpeg_decode_huffman_exs`, `ni_jpeg_br_get_bits_exs`, and the existing
     per-loop constructors.
   - Supply `localsAt` / `memAt`, `hLocAt`, `hLoc0`, `hMem0`, `hLoc18State`,
     `hmemFinal`, `hcond3..hcond7`, `hScanAll3`, and the `hColInv`/`hColData`
     correspondence; register the unconditioned `ni_jpeg_decode_into_exs` and
     update the load to drop `JpegDecodeOkExs`.
2. **M7 — GIF LZW decode + load.**
   - `formal/NANO/Gif.lean` currently has `gifPixels` but no `gifLzw`.
   - Mirror `src/nanoimage_gif_core.c:159-313` in a `gifLzw` spec
     (clear/end codes, code-size growth, prefix/suffix dictionary, LIFO stack),
     and prove a `gifDecode = gifPixels ∘ gifLzw`-style composition.
   - Refine `ni_gif_decode_into` loops (`Gen.ni_gif_decode_into_loop0..4`:
     bit reader, stack push/pop, emit/interlace, dictionary update), compose
     the GIF load shell, register tops and update docs.
3. **M9 — final audit and docs.**
   - Add every new M3/M7 top theorem to `formal/NANO/C/Proofs/Audit.lean` and
     `formal/tools/top_theorems.txt`.
   - Add targeted cdiff arms for the new decode/load paths; keep 0 mismatches.
   - Update `formal/VERIFICATION.md`, `resume.md`, `goal.md`, and milestone
     checklist; run `make verify`.

Out of core proof scope: actual DEFLATE/zlib verification, allocator/free path,
and PNG shell IDAT-span collection.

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
- Parse dumps of `Gen.lean` statements with a small paren-aware pretty-printer
  before matching shapes by hand — the one-line literals are unreadable raw.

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

### Additional `NiPngHeaderTop.lean` repair findings (next session)

A partial repair attempt is saved at `/tmp/opencode/NiPngHeaderTop_repair_wip.patch`.
What is wrong at `4252cb1` beyond the items above:

- `def pngColorMatrixStmt` is referenced (`unfold pngColorMatrixStmt`) but has
  **no definition** in the file. It is spine item 21 of the generated
  `Gen.ni_png_header.body`; re-add
  `def pngColorMatrixStmt : Stmt := <spine item 21>`.
- Many `have := EvE.bin ... ?_` sites fail with "don't know how to synthesize
  implicit argument `op`/`t`/`v`" (~70 occurrences across
  `NiPngHeaderTop.lean`, esp. in `ni_png_header_exs` and the color-matrix
  proofs). Replace each with `have hb := EvE.bin ... (bin_i32_eq0 n)` /
  `(bin_u64_eq n k)` / explicit `evalBin` proof, then `simpa [...] using hb`.
- `subst hcN` where `hcN : st.colorType = 0` (projection equation) fails;
  replace with `simp only [hcN] at *`.
- `show ... = true by decide_eq_true hlt8` / `... by decide_eq_false (by omega)`
  are parse/tactic errors; use `from decide_eq_true hlt8` /
  `from decide_eq_false (by omega)`.
- `png_prologue_init_exs` statement must include the three conjuncts
  `s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧ s'.locals 2 = s.locals 2`
  (they are destructed by `ni_png_header_exs`). Give `ExS.set` explicit
  `(i := k)` and `EvE.cast (t := ⟨64,false⟩) (v := .int ⟨64,false⟩ 0)`;
  state the explicit final state in `refine ⟨{s with locals := (...)}, ...⟩`.

### Further repair findings (2026-12-19, second attempt)

WIP patch saved at `/tmp/opencode/NiPngHeaderTop_repair_wip2.patch` (applies on
`4252cb1`). Applying it + inserting `def pngColorMatrixStmt` reduces the compile
errors from cascading to ~40, but the file at HEAD is missing helper lemmas that
are referenced: `png_load_byte_const`, `png_sig_guard_false_evE` (and possibly
others), and has a duplicated `png_color_matrix_err_exs`. Also `EvE.bin ... ?_`
bullet proofs need `refine EvE.bin ...` form; one-line `have := EvE.bin ... ?_;
simpa using this; simp [...]` sites were mostly accepted but the bullet ones
(e.g. `ni_png_header_exs` sig guard, byte compares) must be rewritten with
`refine EvE.bin A B ?_` followed by the merged simp list. Recommend rebuilding
`NiPngHeaderTop.lean` from the known-good earlier revision pieces rather than
patching further, checking `git log --all -p` for missing helper lemmas.

### Third repair pass findings (WIP patch3)

`/tmp/opencode/NiPngHeaderTop_repair_wip3.patch` reduces compile errors further:
- Re-added missing helper lemmas `png_load_byte_const`,
  `png_sig_guard_false_evE` (signature needs an extra `hsl : size ≤ d.length`;
  call sites need updating), plus `def pngColorMatrixStmt` and deduped
  `png_color_matrix_err_exs`.
- Rewrote bullet `have := EvE.bin ... ?_` blocks into
  `refine EvE.bin ... ?_` + merged `simp` lists; fixed `exfalso` sig-byte
  contradiction branch (`hsig` is `Bool`-equality not negation); fixed
  positional `EvE.const _` etc.
- Remaining structural issue: `Gen.ni_png_header.body` is a right-nested
  16-set seq ending in `(seq (set 19) rest)`; `png_prologue_init_exs` gives
  `ExS` for the 16-set seq *without* the continuation, so `ExS.seq hInit (rest)`
  in `ni_png_header_exs` is a shape mismatch. Need a prefix lemma
  `png_init_prefix_exs` that builds `ExS` for
  `.seq set4 (... (.seq set19 rest))` given `ExS` for `rest` from the post-init
  state (use the same explicit-state chain as `png_prologue_init_exs`).
- Still many `have hbN := by refine EvE.bin ... ?_; simp [...]` in the
  color-matrix ok/err lemmas lacking type ascriptions (need explicit EvE type).
