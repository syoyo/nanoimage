# Goal: nanoimage Lean verification (M3, M7, M9 landed)

Continue the formal verification of the nanoimage loading path in
`~/work/nanoimage`. The source of truth is the filesystem and
`formal/tools/top_theorems.txt`, not old summaries.

## Rules (non-negotiable)

- No `sorry` / `admit` / `native_decide`; axioms must stay within
  `{propext, Classical.choice, Quot.sound}` (`make lean-audit` enforces this
  over `formal/tools/top_theorems.txt`).
- `formal/NANO/C/Gen.lean` is generated: edit `formal/tools/c2lean.py` and
  regenerate (`python3 formal/tools/c2lean.py`, verify `--check`).
- Keep the tree green; every claim must be backed by a command result.
- Register each new top theorem in `formal/NANO/C/Proofs/Audit.lean` **and**
  `formal/tools/top_theorems.txt`; update `formal/VERIFICATION.md` and
  `resume.md`.

## Current state (manifest 86 theorems)

Verified state: `make verify` green (unit tests, Lean build + `c2lean.py
--check`, cdiff **8117 cases, 0 mismatches**, audit **86 top theorems**),
axioms ⊆ `{propext, Classical.choice, Quot.sound}`.

- **M2 (JPEG header success) — complete.** `SuccessFull.jpegHeaderOkExs_of_spec`
  and `_zero`; `NiJpegLoadHeader.lean` supplies the header side of the load.
- **M3 (JPEG decode / load) — complete on the success path.**
  - Spec/invariant layer: `InfoMatches` extended with SOF/SOS/Huffman/quant
    fields (`NiJpegHeaderInfo.lean`); `NiJpegHeaderHuffBridge.lean` provides
    `huffInfoHyp_of_matches`, `infoLoad_of_matches`, `quantLoad_of_matches`.
  - AC/block: `jpegAcLoop` extraction in `NANO/Jpeg.lean`;
    `NiJpegAcSpec.lean`, `NiJpegAcRefine.lean`, `NiJpegBlockRefine.lean`
    (with block DC/IDCT/word helpers) prove `jpeg_block_body_spec`.
  - MCU/outer/load: `NiJpegMcuRefine.lean`, `NiJpegDecodeOuter.lean`,
    `NiJpegDecodeConcrete.lean`, and `NiJpegDecodeSpec.lean`
    (`Final.ni_jpeg_decode_into_exs`) replace the bundle/provider interface.
    The theorem takes spec success `jpegDecodeInto ... = .ok outBlk`,
    `InfoMatches`, and `JpegDecodeReady` (initial buffer blocks, distinct
    non-null pointers, scan/size bounds, and `JpegGoDcSafe`; C signed overflow
    is modelled as UB, so the no-i32-overflow bound is explicit and not
    derivable from spec success alone).
  - `NiJpegLoad.lean` / `NiJpegLoadHeader.lean` compose header and decode;
    `JpegDecodeOkExs` / `jpegDecodeOkExs_of_final` were removed. JPEG decode
    error codes 10–17 remain cdiff-only.
- **M4/M5 (PNG header, raw decode, load) — complete.**
- **M6 (GIF header success) — complete** (`ni_gif_header_ok_exs`).
- **M7 (GIF LZW decode / load) — complete on the success path.**
  - `NANO/GifLzw.lean` fixes the clear-code dictionary truncation, defines
    `gifDecodeInto`, and proves `gifDecode_eq_gifDecodeInto`.
  - `NiGifDecodeDefs.lean`, `NiGifDecodeLoops.lean`, `NiGifDecodeTop.lean`
    prove `ni_gif_decode_into_exs` for loops 0–4.
  - `NiGifLoad.lean` proves `ni_gif_load_exs` (header → collector oracle →
    decode → `ni_image` metadata), decode-error `ni_gif_decode_into_err_exs`,
    load decode-error `ni_gif_load_decode_err_exs`, and header-error
    `ni_gif_load_short_exs`.
    Collection stays the `GifCollectOkExs` oracle boundary. Decode error
    returns (12/13/14/17/18/21) are checked by cdiff; no separate error
    refinement theorem is proved.
- **M8 (BMP palette-index failure) — complete.**
- **M9 (audit/diff/docs) — complete.** Deterministic GIF (9) and JPEG (3)
  cases added to `cdiff.py`; manifest/Audit synchronized at 86 tops; docs
  updated.

## Scope boundaries

- DEFLATE/zlib inflate remains an oracle; PNG/JPEG enter the core with
  inflated/entropy bytes.
- Shell allocation/ownership, row callbacks, SIMD dispatch, and writers are out
  of scope. GIF sub-block collection is the `GifCollectOkExs` oracle.
- JPEG decode/load contract explicitly requires initialized decoder buffers and
  `JpegGoDcSafe`; error paths outside success refinement are differential-only.

## Commands

```sh
cd ~/work/nanoimage
make test
make lean-check                                   # lake build + c2lean --check
make lean-diff                                    # cdiff 8117/0
make lean-audit                                   # Audit.lean + gate.py
make verify                                       # all of the above
python3 formal/tools/gate.py --static             # fast no-sorry/decl scan
cd formal && lake build NANO.C.Proofs.<Module>    # fast: one module + deps
```
