# Goal: finish the remaining nanoimage Lean milestones (M2, M3, M7, M9)

Continue the formal verification of the nanoimage loading path in
`~/work/nanoimage`. Work from the filesystem and `formal/tools/top_theorems.txt`,
not from old summaries. Run `git status` and `make verify` first.

## Rules (non-negotiable)

- No `sorry` / `admit` / `native_decide`; axioms must stay within
  `{propext, Classical.choice, Quot.sound}` (`make lean-audit` enforces this
  over `formal/tools/top_theorems.txt`).
- `formal/NANO/C/Gen.lean` is generated: edit `formal/tools/c2lean.py` and
  regenerate (`python3 formal/tools/c2lean.py`, verify `--check`).
- Keep the tree green; commit each verified layer with a descriptive message.
- Every claim must be backed by a command result (build, gate, cdiff).
- Register each new top theorem in `formal/NANO/C/Proofs/Audit.lean` **and**
  `formal/tools/top_theorems.txt`; update `formal/VERIFICATION.md` and
  `resume.md`.

## Current state (manifest 78 theorems)

- PNG: M4/M5 complete (`ni_png_header_exs`, `ni_png_header_ok_exs`,
  `ni_png_decode_raw_into_exs`, `ni_png_load_exs`). Do not redo.
- GIF: M6 header complete (`ni_gif_header_ok_exs`).
- JPEG: IDCT, bit reader, Huffman, header error branches, decode loop stack
  and composed decode/load exist but are conditional. M2 groundwork landed:
  - `NiJpegHeaderInfo.lean`: `InfoMatches` now also carries
    `haveIff : byteAt blk (35+t) = 1 ↔ st.haveQuant.getD t false = true` and
    `quantMatch : byteAt blk (39+t*64+j) = (st.quant.getD t []).getD j 0`.
  - `NiJpegDhtExtract.lean`: `dhtSegs_of_ok` extracts `dhtSegsGood` segments
    from a successful `jpegDHT` (needs the `dhtBuildValid` well-formedness
    hypothesis, which the spec does not check).
  - `NiJpegHeaderLoopEq.lean`: `jpegHeaderLoop_succ` unfolding lemma.
  - `NiJpegSegMarker.lean`: per-marker extraction of the spec state from a
    successful `jpegSeg` (DQT, DHT, DRI, SOF0, skip markers).

## M2 — JPEG header success branch (complete)

Landed `SuccessFull.jpegHeaderOkExs_of_spec` / `jpegHeaderOkExs_of_spec_zero` via the skip-aware trace and SOS/DHT/DQT/SOF spec-step modules.

Goal: `jpegHeaderOkExs_of_spec`, i.e. from `jpegHeader size d = .ok hdr`
derive a `WalkTraceSuccessG` and then
`∃ s' blkF, ExS Gen.prog entry Gen.ni_jpeg_header.body (.ret 0) s' ∧
 s'.mem = m.upd ip blkF ∧ InfoMatches blkF stF`.

Suggested approach (avoid the earlier import cycle):
1. In a new downstream file `NiJpegHeaderTrace.lean` (imports
   `NiJpegHeaderSuccessFull`, `NiJpegHeaderStateInv`, `NiJpegSegMarker`,
   `NiJpegDhtExtract`, `NiJpegHeaderLoopEq`), define
   `WalkSegI` = `WalkSegG` plus `hinfoF : InfoMatches w.blkF st'`, and
   `WalkSosI` likewise, with erasure functions to the existing structures.
2. Define `WalkTraceInfo` mirroring `WalkTraceSuccessG`; prove erasure to
   `WalkTraceSuccessG` and a pure `InfoMatches`-threading lemma (no `ExS`).
3. Build the trace by recursion on `jpegHeaderLoop` fuel using
   `SpecOk.loop_step`. For each marker use the corresponding
   `*_segment_ok` plus:
   - `StateInv.dri_preserves`,
   - `StateInv.sof_preserves` (via `jpegSeg_sof_ok`),
   - `StateInv.dhtSpecApply_preserves_info` (via `jpegSeg_dht_ok` +
     `dhtSegs_of_ok`),
   - DQT: `DqtStrong.dqt_preserves_info`; the block is
     `(dqtRunFrom … 0).2` (use `DqtStrong.ni_jpeg_header_dqt_exs_strong`,
     which needs only `InfoMatches`' new `haveIff`/`quantMatch`).
4. SOS step: instantiate `SuccessFull.ni_jpeg_header_sos_success_exs` (or
   `sos_success_full_exs`) from `InfoMatches` at the SOS state; the
   `WalkSosG` conclusion is `InfoMatches (sosFinalBlock …) stF` via
   `StateInv.sos_preserves_info`.
5. Final lift through `ni_jpeg_header_exs_ok_of_trace` (extend it with the
   `InfoMatches` conclusion if needed), then register
   `NANO.C.Proofs.SuccessFull.jpegHeaderOkExs_of_spec` (or a better name).

Extra hypotheses that are legitimately needed: `InfoMatches blk ({} : JpegSt)`
for the entry block (satisfied by `infoMatches_zero` for a zeroed block), and
a DHT well-formedness hypothesis such as
`∀ segs, dhtSegsGood d off sdl 0 segs → ∀ seg ∈ segs, dhtBuildValid seg.bits 16 1 0 0`.

## M3 — JPEG decode instantiation

Goal: close the bundle hypotheses of `Final.ni_jpeg_decode_into_exs`
(`BlockBundle`, `McuBundle`, `SampleBundle`, `PixelBundle`, `RowBundle`,
`ColBundle`, the `hcond*`/`hScanAll3` facts, `localsAt`/`memAt`).

Note (discovered): several `McuBundle`/`SampleBundle`/`PixelBundle`/
`RowBundle`/`ColBundle` `hnext` fields and top-level `hColData`/`hScanAll3`/
`hcond*` hypotheses quantify over arbitrary states (no reachability invariant)
and are not inhabitable as stated; the bundle interface needs a
post-state/invariant-conditioned refactor first.

- Start from `NiJpegDecodeFinal.lean` and the constructors in
  `NiJpegDecodeAc*.lean`, `NiJpegDecodeMcu.lean`, `NiJpegDecodeLoop*.lean`,
  `NiJpegDecodeRowExact.lean`.
- Produce each bundle from concrete input data: the entropy byte slice
  `(d.drop st.scanOffset)` and the spec's Huffman tables, using
  `ni_jpeg_decode_huffman_exs` / `ni_jpeg_br_get_bits_exs`.
- Assemble `localsAt`/`memAt` from the decode prologue
  (`NiJpegDecodeEntry.lean`) and the known spec fields.
- Register the unconditioned `ni_jpeg_decode_into_exs` in the manifest and
  update the load theorem to stop taking `JpegDecodeOkExs` as a hypothesis.

## M7 — GIF LZW decode + load

Goal: `ni_gif_decode_into` and the composed `ni_gif_load`.

- The GIF spec (`formal/NANO/Gif.lean`) currently has `gifPixels` but no LZW
  expansion. First add a spec `gifLzw` (clear/end codes, code-size growth,
  dictionary prefix/suffix, LIFO output stack) mirroring
  `src/nanoimage_gif_core.c:159-313`, and prove
  `gifDecode = gifPixels ∘ gifLzw`-style composition.
- Prove the generated `ni_gif_decode_into_loop{0,1,2,3,4}` refinements
  (bit reader, stack push/pop, emit/interlace, dictionary update).
- Add the core sub-block collector if desired so `gifDecode` is
  spec-complete; then compose the load shell.
- Register the top theorems and update docs.

## M9 — final audit coverage and docs

After M2/M3/M7 land (or as they land):
- Add every remaining top theorem (JPEG decode/load, GIF decode/load) to
  `Audit.lean` + `top_theorems.txt`.
- Add targeted cdiff cases for the newly proven arms; keep 0 mismatches.
- Update `formal/VERIFICATION.md`, `resume.md` and the milestone checklist.

## Verification commands

```sh
cd ~/work/nanoimage
make test
make lean-check       # lake build + c2lean --check
make lean-diff        # cdiff
make lean-audit       # Audit.lean + gate.py
make verify           # all of the above
```

Resource notes: host has ~28 GB RAM; use serialized Lake builds (the toolchain
`lean` wrapper with `flock /tmp/opencode/lean.lock`) and
`/tmp/opencode/limit_run.sh <cpus> <mem_kb> <cmd>` when resource-limited.

## Progress log (latest)

M2 COMPLETE (all `sorry`-free, `make verify` green, manifest 78):
`SuccessFull.jpegHeaderOkExs_of_spec` (+ zero-entry corollary) proves header
success from `jpegHeader size d = .ok hdr` with an `ExS` run of
`ni_jpeg_header` and `InfoMatches` on the final block.  New modules:
`NiJpegLoopMark`, `NiJpegSofData`, `NiJpegSosGoC`, `NiJpegSosData`,
`NiJpegSosCall`, `NiJpegTraceStep{Sos,Seg,Sof}`, `NiJpegHeaderTraceSkip`,
`NiJpegHeaderTraceLift`, `NiJpegHeaderTraceBuild`, `NiJpegHeaderOk`.
`NiJpegLoadHeader` discharges the header hypothesis of `ni_jpeg_load_exs`
(leaving only the conditional decode side).

Earlier M2 interface work committed (all `sorry`-free, gate green):

- `5b0a780` InfoMatches + have-quant/quant agreement, all preservation layers.
- `91e314e` DHT segment-list extraction (`dhtSegs_of_ok`).
- `234e13d`, `73ef7f6` per-marker `jpegSeg` spec-state extraction.
- `9484a5a` `WalkTraceInfo` infrastructure (erasure + invariant threading).
- `d93bef8`, `12a8bd4`, `523da79`, `4408476`, `95061d3` `WalkSegI`
  constructors (DRI, skip, DQT, DHT, SOF).
- `6f95687` `WalkSosI` bridge.
- `2692059`, `2ec3e62`, `a3504cf`, `643cf48`, `38d24fe`, `14c2d0d`,
  `7a1cb1e`, `e8788fc`, `516ec70` SOS spec/data facts
  (`jpegSOS_fields`, length gates, scan tail, component list, findIdx?).

Remaining M2 sub-problems (in order):

1. Apply `sos_success_full_exs` with the facts above to obtain the SOS
   callee body, final-block characterization and `SosPost`; feed them to
   `sos_segment_ok_info`.
2. Induct over `jpegHeaderLoop` using `SpecOk.loop_step` and the
   `WalkSegI`/`WalkSosI` constructors to build `WalkTraceInfo`.
3. Erase to `WalkTraceSuccessG`, lift with `walk_body_success_exs_from`
   and `ni_jpeg_header_exs_ok_of_trace`; register `jpegHeaderOkExs_of_spec`.

Then M3 (JPEG decode bundles), M7 (GIF LZW spec + decode/load) and the final
M9 coverage/docs.
