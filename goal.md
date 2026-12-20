# Goal: finish the remaining nanoimage Lean milestones (M3, M7, M9)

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

## Current state (manifest 80 theorems)

Verified baseline at `35527f7`: `make verify` green, cdiff 8100 cases
0 mismatches, manifest 80 audited theorems
(`grep -c '^NANO' formal/tools/top_theorems.txt`; re-check this and
`make lean-audit` after each milestone), axioms ⊆
`{propext, Classical.choice, Quot.sound}`, clean tree.

- **M2 (JPEG header success) — complete.** `SuccessFull.jpegHeaderOkExs_of_spec`
  and `_zero`; `NiJpegLoadHeader.lean` discharges the header side of
  `ni_jpeg_load_exs`.
- **M4/M5 (PNG header, raw decode, load) — complete.**
- **M6 (GIF header success) — complete** (`ni_gif_header_ok_exs`).
- **M8 (BMP palette-index failure) — complete.** The direct 24/32-bit BMP
  path and the BMP error branches stay outside these milestones.
- **M3 (JPEG decode instantiation), M7 (GIF LZW decode + load), M9 (audit
  coverage and docs) — open.**

Already present for the open milestones:

- `formal/NANO/GifLzw.lean` (commits `710f02b`, `e7c0d17`) defines `GifLzwSt`,
  `gifReadCode`, `gifWalk`, `gifLzwLoop`, `gifLzw`, `gifDecode`, `gifPixels`;
  `formal/CDiff.lean` already has `gif_header` and `gif_decode` arms, and
  `formal/tools/cdiff.py` calls both. M7 therefore starts at proof
  refinement, not spec authoring.
- JPEG decode loop stack lives in `NiJpegDecodeExactLoops.lean` /
  `NiJpegDecodeFinal.lean`, but the bundle/provider interface still has
  unreachable universal quantifiers and `InfoMatches` lacks the SOF/SOS/Huffman
  fields the decoder needs (see M3-A/B below).

## M3 — JPEG decode instantiation

**Scope:** success refinement takes
`hDec : jpegDecodeInto st sz d outCap = .ok outBlk`; JPEG decode error
branches (codes 10–17) are not part of M3.

- [ ] **M3-A — interface repair.** Make the invariant/provider interface
  inhabitable.
  1. `Logic.lean`: add `EvE.unique` and `ExS.unique` (fuel max), no new axioms.
  2. `NiJpegDecodeExactLoops.lean`: change the `hcond` argument of
     `loop3_exact` .. `loop8_exact` and `ni_jpeg_decode_mcu_exact` to take
     `Inv kk s'` plus the counter-local fact; pass `hInvkk`/`hInv` at internal
     calls; update all callers (`NiJpegDecodeFinal.lean`,
     `NiJpegDecodeTop4.lean`, `NiJpegDecodeTop6.lean`,
     `NiJpegDecodeLoop7Final.lean`, and any other hits).
  3. `NiJpegDecodeFinal.lean`: replace the bundle post-state fields by
     result-conditioned ones (`BlockBundle.hnext` takes the `ExS` of
     `jpegBlockBodyWith ...`, `McuBundle.hnext` takes the `ExS` of
     `mcuCompBody`, `SampleBundle.hnext` takes the `ExS` of `loop4Body`,
     `PixelBundle.hnext` takes `loop5Body` + `loop5Step`, `RowBundle.hnext`
     takes `loop6Body` + `loop6Step`, `ColBundle.hnext` takes `loop7Then` +
     `loop7Step` with the nine field equalities). Update the
     `*_step_from_bundle` lemmas to pass the actual `ExS` premise.
  4. Delete `hScanAll3`; condition the top-level facts: `hcond3` carries
     `Nonempty (McuInv s' kk nscan)`, `hcond4` carries
     `∃ h : SampleInv s' cc, h.nscan = nscan'`, `hcond5` carries
     `∃ d : PixelData s' kk, d.mcuW = mcuW`, `hcond6` carries
     `∃ r : RowData s' kk, r.mcuW = mcuW ∧ r.mcuH = mcuH`, `hcond7` carries
     `∃ c : ColData s' kk, c.mcuX = (st.height + st.maxV*8 - 1) / (st.maxV*8)`.
     `hColData` becomes `∀ s' bxCol kk, Nonempty (ColData s' kk) → ...`
     (pass `Nonempty.intro hInv'` at the call site). Replace `hLoc18State` by
     `hLoc18At : ∀ kk, localsAt kk 18 = some (.int ⟨64,false⟩ mcuY)`; update
     `NiJpegDecodeTop6.lean` and the `hcond8` proof accordingly. Update
     `NiJpegLoad.lean` and `NiJpegLoadHeader.lean` wherever they mirror the
     changed `Final` parameter list.
- [ ] **M3-B — `InfoMatches` extension.** Extend `InfoMatches blk st`
  (`NiJpegHeaderInfo.lean`) with the decode-ready fields: `maxHSlice`/
  `maxVSlice` (offsets 20/21, `encodeLE 1 st.maxH`/`st.maxV`; `maxH8`/
  `maxV8` bounds), `sofHSlice`/`sofVSlice` (offsets `26+j`/`29+j` for
  `j < st.sofIds.length`), `sofHLength`/`sofVLength`, `sofHBound`/`sofVBound`,
  `nscanSlice` (offset 3312), `nscanEq` (`st.nscan = st.scanComp.length ≤ 3`),
  `scanCompSlice` (`3313+c`), `scanDcSlice` (`3316+c`), `scanAcSlice`
  (`3319+c`) for `c < st.nscan`, with bounds `< 256`, `< 16`, `< 16`; and a
  nested `HuffTablesMatch blk st` with per-table `minSlice`/`maxSlice`/
  `ptrSlice`/`valsByte`/`valsByteLt` at the offsets in
  `NiJpegHeaderDhtMinMax.lean`, `NiJpegDhtSlices.lean`, `NiJpegHuffman.lean`.
  Prove preservation by extending the existing segment lemmas
  (`infoMatches_zero`, DQT/DRI/SOF/skip/DHT/SOS). Add
  `NiJpegHeaderHuffBridge.lean` with `huffInfoHyp_of_matches`,
  `quantLoad_of_matches`, `infoLoad_of_matches`. Build
  `NANO.C.Proofs.NiJpegLoadHeader`.
- [ ] **M3-C — AC/block refinement.**
  1. Extract `jpegAcLoop` in `formal/NANO/Jpeg.lean` (EOB, ZRL, normal,
     error 15/16/17) and prove the refactor by `rfl`; `make lean-diff` must
     stay at 0 mismatches with the same case count.
  2. Add `NiJpegAcSpec.lean`: `jpegAcLoop_zero`/`_succ`, `jpegAcLoop_ok_inv`
     and `.error e` inversion (`e ∈ {15,16,17}`), `jpegBlockWordsBytes` and
     its length/`getD`/patch lemmas.
  3. Add `NiJpegAcRefine.lean`: `AcDoneInv`, the EOB/ZRL/huff-fail/invalid/
     getBits-fail branch lemmas, reuse `ac_step_from_data` for normal symbols,
     prove `ni_jpeg_decode_ac_loop_spec` by induction on the `jpegAcLoop`
     fuel.
  4. Add `NiJpegBlockRefine.lean`: `jpeg_block_body_spec` via DC step,
     `ni_jpeg_decode_ac_loop_spec`, and `ni_jpeg_idct_block_exs`.
- [ ] **M3-D — outer decode refinement and load cutover.**
  1. Add `NiJpegMcuRefine.lean`: `JpegRowInv`, `JpegPixelInv`,
     `JpegSampleInv`, `JpegBlockLoopInv` and concrete per-iteration proofs
     for loops 3/4/5/6/7; `jpegMCU_ok_inv` spec split lemma.
  2. Add `NiJpegDecodeSpec.lean`: `JpegDecodeInv kk s` for loop 8,
     `jpegDecodeInto_ok_inv`, start from
     `ni_jpeg_decode_into_prologue_nobx_left_exs`, close the concrete top
     `NANO.C.Proofs.Final.ni_jpeg_decode_into_exs` with `hDec`/`hinfoF` and
     no bundle/provider hypotheses.
  3. Cut over `NiJpegLoad.lean` and `NiJpegLoadHeader.lean`: replace
     `JpegDecodeOkExs` by `hDec : jpegDecodeInto st size d outCap = .ok outBlk`
     and `hinfoF`; derive `jpegDecodeBytes = outBlk`; the final
     `ni_jpeg_load_exs_of_spec` has no `JpegDecodeOkExs`, `BlockBundle`,
     `BlockInv`, `McuInv`, `SampleInv`, `PixelData`, `RowData`, `ColData`,
     `hcond*`, `hScanAll3`, `localsAt` or `memAt` parameters. Delete the old
     bundle structures and `*_from_bundle` lemmas. Build
     `NiJpegDecodeFinal`, `NiJpegLoad`, `NiJpegLoadHeader`; `make lean-diff`
     0 mismatches.

## M7 — GIF LZW decode + load

- [ ] **M7-A — spec bridges and `gifDecodeInto`.**
  Define `gifDecodeInto` (mcs range → 18, capacity → 21, then
  `gifLzw`/`gifPixels`), `gifReadCode` equations and C `loop0` correspondence,
  `gifWalk` equations and the dictionary-chain index invariant, `gifLzwLoop`
  branch lemmas (clear/end/invalid/stack/dict/output/growth), and
  `gifCollectSubblocks` equation lemmas.
- [ ] **M7-B — `ni_gif_decode_into` refinement.**
  Add `NiGifDecodeDefs.lean` (bodies via `rfl`), `GifDecodeInv`, and loop
  refinements for loops 0–4 plus the top `ni_gif_decode_into_exs` (mirror
  `NiGifHeaderDesc.lean`/`NiGifHeaderOk.lean` style). Split into
  `NiGifDecodeLoops.lean`/`NiGifDecodeTop.lean` if kernel recursion hits.
- [ ] **M7-C — GIF load tail.**
  Add `NiGifLoad.lean`: `GifHeaderOkExs`, the header→decode→metadata tail with
  `GifCollectOkExs` as the collector oracle boundary, `ni_gif_load_exs` and
  its error companion. Do not add `ni_collect_gif_subblocks` to `c2lean.py`.

## M9 — final audit coverage and docs

- [ ] Register `ni_gif_decode_into_exs`, `ni_gif_load_exs`, and the new GIF spec
  top lemmas in `Audit.lean` + `top_theorems.txt`; keep the strengthened JPEG
  tops under their existing names. Register only user-facing top theorems.
- [ ] Extend `formal/tools/cdiff.py` with deterministic GIF decode cases
  (1x1, 2x2, interlaced, transparent, growth, truncated→12, early end→13,
  invalid→14, stack/dict→15/16, palette overflow→17) and deterministic JPEG
  decode cases (EOB-only, ZRL+EOB, truncated entropy) using a minimal Python
  JPEG builder; keep the existing fixtures.
- [ ] Update `formal/VERIFICATION.md`, `resume.md`, `goal.md` with exact
  theorem names, scope boundaries, manifest count and verification output.
- [ ] Run `make verify` (`test`, `c2lean --check`, `cdiff` 0 mismatches,
  `lean-audit` clean, axioms ⊆ `{propext, Classical.choice, Quot.sound}`) and
  `python3 formal/tools/gate.py --static`.

## Completed milestone log

- **M2 — JPEG header success branch (complete).** `SuccessFull.jpegHeaderOkExs_of_spec`
  / `_zero` and `NiJpegLoadHeader.lean` discharge the header hypothesis of the
  JPEG load. Current work plans are the M3-A/B/C/D, M7-A/B/C and M9 checklists
  above.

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
