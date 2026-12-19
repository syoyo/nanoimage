# nanoimage Lean verification: resumption prompt

## Latest handoff (2026-12-19)

HEAD is `4252cb1` ("PNG M4: remove broken pngInfoBlock_eq_of_agrees lemma"),
working tree clean.

**Important:** `lake build NANO.C.Proofs.NiPngHeaderTop` currently FAILS at
this commit (exit 1) despite older green logs; earlier green outcomes appear to
have replayed stale oleans. Fix this first:

1. `png_missing_guard_evE` / `png_missing_guard_false_evE` (`NiPngHeaderTop.lean`
   ~lines 60-175): the `have := EvE.bin h4 h0i ?_` pattern fails to synthesize
   `op`/`t`/`v`. Replace with
   `have hb := EvE.bin h4 h0i (bin_i32_eq0 (if st.sawIhdr then 1 else 0))` then
   `simpa [hI, IntTy.toInt] using hb`; use `bin_i32_eq0` for var 4/8 and
   `bin_u64_eq st.idatSize 0` for var 19.
2. `pngInit_match` (~line 120): `all_goals first | simp [...] | simp [...]`
   leaves goals because the first `simp` makes partial progress. Use a single
   `all_goals simp [Locals.upd, Locals.upd_ne, pngStInit, h4, ..., h19]`.
3. `png_prologue_init_exs` (~lines 195-230): `ExS.set (EvE.const _)` cannot
   infer `v`; pass explicit `EvE.const (.int ⟨32, true⟩ 0)` etc. For the u64
   cast sets use
   `ExS.set (i := k) (EvE.cast (t := ⟨64, false⟩) (v := .int ⟨64, false⟩ 0)
   (EvE.const (.int ⟨32, false⟩ 0)) (by simp [...cast...]))`.
   The 16 locals conjuncts need a robust tactic (e.g. `simp only
   [Locals.upd_same, Locals.upd_ne]` plus `decide`/`omega` for `j ≠ i`).
4. Rebuild `lake build NANO.C.Proofs.Audit` (10 GB cap works for the full
   audit build? at least `NANO.C.Proofs.NiPngHeaderTop` does) and run
   `python3 formal/tools/gate.py --static`.

**M4 status:** PNG loop split + fuel induction + `png_color_matrix_err_exs`
and `png_color_matrix_ok_exs` are proven. Audited: `ni_png_header_loop_exs`,
`ni_png_header_loop_exs_init`, `ni_png_header_exs` (errors 1-25 only;
`NiPngHeaderTop.lean`). The manifest has 68 theorems.

Still missing for full M4: a composed `.ok h` success theorem
(`ni_png_header_ok_exs` or extend `ni_png_header_exs`): prologue/loop ok +
missing-guard false + color-matrix ok (`png_color_matrix_ok_exs`) + geometry
locals 21-27 + raw-size (interlace==0 direct; interlace==1 needs a
`ni_png_header_loop1` Adam7 lemma using `ni_png_pass_size_exs`) + the 16
`jhStore*` stores writing `pngInfoBlock h` (use `pngInfoBlock_eq_of_agrees` /
`pngInfoFields`) + return 0, then add to `formal/tools/top_theorems.txt` and
`formal/NANO/C/Proofs/Audit.lean`.

Notes for the 16-store proof (learned the hard way):
- `jbrPatch_length` does not exist; prove
  `(jbrPatch buf off bs).length = buf.length` from `jbrPatch = take ++ bs ++ drop`.
- Avoid monolithic `ExS.seq` chains: elaboration took >15 min at 6 GB. Write
  one generic per-width store lemma (`png_store64_exs`/`png_store32_exs`/
  `png_store8_exs`) as I attempted, with explicit `State` annotations on lets.
- Resources: 2 cores; 10 GB cap suffices for `lake build` of the library
  (full audit build needed 26 GB once, but later a 10 GB full `lake build`
  passed; check with `/tmp/opencode/limit_run.sh 0,1 10485760 ...`).

Repository: `~/work/nanoimage` (branch `main`). This file is the standing hand-off:
current state, remaining work, and how to resume.

## ⚠ Read the manifest, not the prose

The single source of truth for what is proven is
`formal/tools/top_theorems.txt` (mirrored by `#print axioms` lines in
`formal/NANO/C/Proofs/Audit.lean`). Counts and milestone ticks below can drift;
the manifest cannot. `make lean-audit` cross-checks the two.

- Gates: `make verify` = `make test` + `make lean-check` + `make lean-diff` +
  `make lean-audit`.
- Baseline at the last checkpoint: `make lean-check` green, `cdiff` 8100 cases
  0 mismatches, audit **65 theorems**, axioms ⊆
  `{propext, Classical.choice, Quot.sound}`, `make test` green.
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
- **PNG** — `ni_png_pass_size_exs`, `ni_png_crc32_exs`,
  `ni_png_crc32_at_exs` (interior-pointer form the header gate needs),
  `ni_png_unfilter_row_exs`. M4/M5 groundwork landed (see below); the header and
  raw-decode top theorems are **not** proven yet.
- **JPEG** — IDCT (all helpers + `ni_jpeg_idct_block_exs`), bit reader, Huffman,
  header **error** branches (`Final.ni_jpeg_header_exs`), decode loop stack and
  `Final.ni_jpeg_decode_into_exs`, and `ni_jpeg_load_exs`, but the decode/load
  top theorems are still **conditional** (see gaps).

**Real remaining gaps:**

1. **JPEG header success branch is not closed** (M2). `Final.ni_jpeg_header_exs`
   is error-only; `SuccessFull.ni_jpeg_header_exs_ok` is conditional on a
   `WalkTraceSuccessG` that has to be constructed from `jpegHeaderLoop = .ok`.
   All spec-side preservation layers are done (DQT/SOS/DHT/`dhtSpecApply`).
   Remaining: add `InfoMatches` to `WalkSegG`/`WalkSosG`, fill it in
   `dri/sof/dht_segment_ok`, expose `blkF = (dqtRunFrom …).2`, construct
   `WalkSosG`, then `jpegHeaderOkExs_of_spec`.
2. **JPEG decode is conditional** (M3): `Final.ni_jpeg_decode_into_exs` takes
   `hBlockData`, `hMcuData`, `hSampleData`, `hPixelData`, `hRowData`,
   `hColData`, `hcond3..hcond7`, `hScanAll3`, `localsAt`, `memAt`, … No file
   constructs the bundles or the state sequences. `ni_jpeg_load_exs` then
   consumes the still-unproduced `JpegHeaderOkExs`/`JpegDecodeOkExs`.
3. **PNG header (M4) and raw decode + load (M5)** — see the next section.
4. **GIF LZW decode / load (M7)** — untouched.
5. **DEFLATE/zlib remains an oracle** (`src/nanoimage_zlib.c` wraps zlib). PNG
   and JPEG enter the core with bytes already inflated.

## PNG M4/M5 checkpoint (where to resume)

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
- [ ] **M2** — JPEG header success: preservation layers done; remaining is the
  `WalkTraceSuccessG` producer, `InfoMatches` conclusion, `jpegHeaderOkExs_of_spec`.
- [ ] **M3** — JPEG decode instantiation: all six bundles, the
  `hcond*`/`hScanAll3` facts, `localsAt`/`memAt`, spec-only load premises.
- [ ] **M4 (in progress)** — PNG header refinement. Groundwork landed; remaining
  is the dispatch/step lemma, the loop induction, prologue+epilogue,
  `ni_png_header_exs`.
- [ ] **M5** — PNG raw decode + oracle-bounded load.
- [x] **M6** — GIF header success refinement (`a688671`).
- [ ] **M7** — GIF LZW decode + load (optionally add the core sub-block
  collector so `gifDecode` is spec-complete).
- [x] **M8** — BMP mid-loop palette-index failure.
- [ ] **M9** — final audit coverage, targeted cdiff cases, final docs.

Need a refresher after editing a core C function:
`python3 formal/tools/c2lean.py` (regenerate `Gen.lean`) → `make lean-check` →
`make lean-diff` → `make lean-audit`.

## Resuming prompt (copy/paste)

> Continue formalizing/validating nanoimage. Work from the filesystem and
> `formal/tools/top_theorems.txt`, not old summaries. First run `make verify`
> and `git status`.
>
> Goal: finish PNG M4 (header) then M5 (raw decode + oracle-bounded load).
> GIF's header is already done — do not redo it.
>
> Start from `formal/NANO/C/Proofs/NiPngHeaderChunk.lean` and
> `NiPngHeaderInv.lean`. The chunk loop writes no memory (see above), so use a
> fuel recursion with `PngLocalsMatch`, not a trace inductive. The 6-way
> dispatch arms, the `pngStep` correspondence, the loop induction, the
> prologue/epilogue and `ni_png_header_exs` are all still to write. Then M5.
>
> Rules: no `sorry`/`admit`/`native_decide`; axioms limited to `propext`,
> `Classical.choice`, `Quot.sound`; one clean commit per verified layer; run
> `make lean-check`, `make lean-diff`, `make lean-audit`, `make test` before
> committing. Never claim completion unless every remaining milestone is proven
> and `make verify` is green.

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
