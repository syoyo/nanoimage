# nanoimage — formal verification of the loading path

Lean 4 (v4.35.0; Mathlib is used for nonlinear integer arithmetic in the JPEG
IDCT proofs) formalization of the nanoimage image loaders.
The method follows `tinygltf/formal`: the C is translated mechanically into a
MiniC deep embedding, the translated code is proven to refine a Lean
specification, and a three-way differential test checks the translator and
the semantics against the real compiled C.

Status and the list of proven theorems: [VERIFICATION.md](VERIFICATION.md).
Remaining work plan: [`../resume.md`](../resume.md).

## Layout

| Path | Contents |
|---|---|
| `NANO/Basic.lean` | byte-string readers (LE/BE 16/32/64) |
| `NANO/Spec.lean` | specifications of the Phase 1 helpers |
| `NANO/C/Semantics.lean` | MiniC: values, byte-addressed memory, executable big-step semantics with explicit UB |
| `NANO/C/Logic.lean`, `Hoare.lean`, `Lemmas.lean`, `Mono.lean` | proof rules (`EvE`, `ExS`, triples) and shared arithmetic/byte lemmas (including `bin_u32_gt`/`bin_u32_band`) |
| `NANO/C/Gen.lean` | **generated** from `src/nanoimage_*_core.c` by `tools/c2lean.py` — do not edit |
| `NANO/C/Proofs/Core.lean` | refinement proofs for the Phase 1 helpers |
| `NANO/C/Proofs/NiCoreBuffers.lean` | whole-buffer helpers `ni_zero_bytes`, `ni_copy_bytes`, `ni_row_add_u8_scalar` |
| `NANO/C/Proofs/Audit.lean`, `tools/top_theorems.txt`, `tools/gate.py` | axiom/no-sorry audit over the top theorems (`make lean-audit`) |
| `NANO/C/Proofs/Bmp.lean`, `NiGeometry*.lean`, `NiBmpHeader*.lean`, `NiBmpDecode*.lean`, `NiBmpLoop*.lean`, `NiBmpLoad.lean` | BMP checks, geometry/header stages, per-pixel decoders, loop inductions, and the composed load; `NiBmpDecodeFail.lean` covers the pre-loop failures |
| `NANO/C/Proofs/NiTga*.lean` | TGA header, write-pixel, packet-loop and composed-load refinements (complete) |
| `NANO/C/Proofs/NiGifHeader.lean` | GIF header rejection paths |
| `NANO/C/Proofs/NiGifCollect*.lean` | GIF size and copy loops, spec correspondence and memory effects |
| `NANO/C/Proofs/NiGifLoad.lean` | GIF header, collection, LZW decode and metadata composition |
| `NANO/PngIdat.lean`, `NANO/C/Proofs/NiPngIdat.lean`, `NiPngIdatLoad.lean` | PNG span specification, both generated passes, table readback and load composition |
| `NANO/C/Proofs/NiPngPassSize.lean`, `NiPngCrc.lean`, `NiPngUnfilter.lean` | PNG Adam7 pass-size, CRC-32 (inner 8-round + byte loops), and in-place row unfiltering (filters 0–4) |
| `NANO/C/Proofs/NiJpegIdct*.lean` | JPEG integer-IDCT arithmetic, bounds, accumulator loops, helper refinements, both passes, and the composed block |
| `NANO/C/Proofs/NiJpegBr*.lean`, `NiJpegHuffman*.lean` | JPEG bit reader, bit extraction, and Huffman decode |
| `NANO/C/Proofs/NiJpegDecode*.lean`, `NiJpegColor.lean` | JPEG decode prologue, DC/AC steps and loops, block/MCU composition, generic u64 loop induction, concrete loops 4–8, and YCbCr arithmetic |
| `NANO/C/Proofs/NiJpegHeader*.lean` | JPEG header SOI/EOI gates, DQT/DHT/SOF/SOS segment and loop refinements, info-block invariant helpers (`NiJpegHeaderStateInv`, `NiJpegHeaderSosInv`, `NiJpegHeaderDhtInv`, `NiJpegHeaderDhtFold`), top-level walk lift |
| `NANO/C/Proofs/NiJpegLoad.lean` | composed JPEG header → decode load (still conditional; see VERIFICATION.md) |
| `CDiff.lean`, `tools/cdiff_c.c`, `tools/cdiff.py` | three-way differential driver |
| `tools/c2lean.py` | clang-AST → MiniC translator (rejects anything outside the subset) |

## Workflow

```sh
make lean-check   # lake build + c2lean --check
make lean-diff    # C (ASan/UBSan) == MiniC == Lean spec on random inputs
make lean-audit   # build Audit.lean + gate.py (no sorry, standard axioms only)
make verify       # test + lean-check + lean-diff + lean-audit
```

After changing a function in a core C file:

1. `python3 formal/tools/c2lean.py` (regenerates `NANO/C/Gen.lean`);
2. `cd formal && lake build` — proofs fail where the generated code changed;
3. `make lean-diff`;
4. `make lean-audit`.

## Rules

* The verified core is `src/nanoimage_core.c` (and the per-format core files as
  they are split out). It must not use allocation, varargs, function pointers,
  or floating point. The translator rejects these.
* Specs live in `NANO/`, MiniC in `NANO/C/`, and generated code is never edited
  by hand.
* No `sorry`, no `native_decide`, and no axioms beyond `propext`,
  `Classical.choice`, and `Quot.sound`. `make lean-audit` enforces this over
  `tools/top_theorems.txt`; grow the manifest when a new top theorem lands.
* The whole formalization now imports into one environment for the audit. Two
  pairs of alternate branch files (`NiJpegHeaderDhtTop2`/`Top3`,
  `NiJpegDecodeTop4/5` vs `Top6`) still define identical global names; do not
  import both variants into the same module.
