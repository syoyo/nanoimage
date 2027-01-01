# Goal: verify nanoimage decoding in Lean

Continue work in `~/work/nanoimage`. Prove that the generated MiniC for
JPEG, BMP, TGA, GIF and PNG agrees with the Lean specifications on pixels,
metadata and error codes. For every input byte string under the public
memory and size contracts, establish termination without undefined behavior
or fuel exhaustion. Validate the C implementation against both models.

**Resume at the latest checkpoint at the end of this file.** Read the plan
below and inspect the current sources and `formal/tools/top_theorems.txt`.
Before implementing each step, update this file with the selected obligation
and its validation plan. Work through the milestones in order. After each
step, record the results, remaining assumptions and next concrete task.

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

- Preserve C error precedence and check malformed inputs as well as successful
  output. Add reproducible differential cases with independently expected
  results. Run `make verify` and the separate Safe C and freestanding gates.
- Keep hosted allocation and ownership, row callbacks, SIMD dispatch and
  writers outside the proof scope. State caller storage obligations explicitly.
  The current PNG inflate oracle is temporary and must be removed in M19.

## Phase 1 — Decoder errors and per-format contracts (M12–M16)

- [ ] **M12 JPEG.** In `NiJpegMcuConcrete.lean`, lift `jpegBlockLoop_exact`
  through the six setup statements and component loop. Extend `JpegCsDcSafe`
  to failing components. Propagate codes 12–17 through MCU columns, rows,
  decoder entry and load. Resolve header trace, Huffman table, offset and
  initialization premises. Test later components and MCUs, subsampling,
  clipped edges, predictor overflow and entropy truncation.
- [x] **M13 BMP.** Prove the direct 24/32-bit pixel helper cannot fail on
  valid parsed geometry. Derive address bounds and compose all verdicts.
  Test row padding, both orientations, truncated rows, dimension limits
  and exact versus one-byte-short capacities.
- [x] **M14 TGA.** Prove RLE header, packet length, repeated-pixel and raw
  truncation errors. Prove or exclude the channel error. Derive packet
  progress and pixel/write bounds. Test packet boundaries, 128-pixel runs,
  row crossings, image overruns, channel layouts and all four origins.
- [x] **M15 GIF.** Complete malformed-header coverage and derive palette,
  table, bit-position, storage and initialization bounds. Prove termination
  and compose collection and LZW verdicts. Test dictionary growth, clear/end
  codes, invalid references, transparency, interlace and fragmented sub-blocks.
- [x] **M16 PNG.** Derive `PdrValid`, palette, transparency, interlace and
  row/pass invariants from the header and buffer contracts. Close header
  arithmetic and fuel gaps and compose malformed raw-data errors. Test
  Adam7, packed samples, filters, palette limits and fragmented IDAT chunks.

**Phase exit.** Audit success and error refinements for each format under
documented contracts. Identify any still-external premises explicitly.
PNG may rely on `PngInflateOk` through this phase.

## Phase 2 — Verified PNG inflation (M17–M19)

- [ ] **M17 Reference and validation.** Connect the translated native inflater
  to `lean-zip`'s `inflateReference` and check its axiom dependencies. Compare
  C, MiniC, Lean and test-only system zlib on valid and malformed streams.
  Compare output and rejection behavior, account for API differences and
  retain minimized fuzz regressions.
- [x] **M18 DEFLATE and zlib.** Prove the bit reader, stored blocks, fixed
  and dynamic Huffman tables, symbol decoding, overlapping length/distance
  copies, output bounds, termination, error paths, framing and Adler-32.
  Test invalid codes, distances, truncation, checksums and capacity limits.
- [x] **M19 PNG composition.** Replace `PngInflateOk` with the audited
  inflater theorem. Connect IDAT collection, native inflate and raw decode
  in the actual PNG path. Validate the cutover with PNGSuite and differential
  tests, including malformed and multi-IDAT images.

**Phase exit.** The PNG load theorem reaches pixels or a specified error
from compressed input without an inflate oracle. System zlib serves only
as a test reference for decoding.

## Phase 3 — Public entry points, Safe C and CI (M20–M21)

- [ ] **M20 All-format totality.** Translate and prove the actual core
  info/decode entry points. Replace hand-written composition statements
  such as `pngLoadStmt`. Derive internal invariants from public contracts.
  Prove each loader returns a specified outcome on every input under those
  contracts. Check 32-bit and 64-bit arithmetic and document the target
  model of each theorem.
- [x] **M21 Safe C and CI.** Recheck limitations with the installed Safe C
  compiler, including PNG span views. Extend proven bounds coverage beyond
  the GIF and PNG collectors. Record remaining runtime checks and unchecked
  pointers. Validate hosted and freestanding builds with GCC and Clang.
  Automate Lean audits, translation checks, sanitizer differential tests,
  regression corpora and Safe C checks in CI.

**Phase exit.** Publish a per-format table of audited entry points, caller
requirements, target widths and Safe C coverage. Verify the CI commands
from a clean checkout and document any remaining trusted boundaries.

## M14 TGA work plan

Derive packet progress and destination bounds. Prove errors 8–11 at packet
boundaries and show valid header channels exclude error 12. Check all four
origins, raw and repeated packets, late truncation and 128-pixel runs.

## M13 BMP work plan

Check that the indexed failure proof permits an invalid index. Derive direct
pixel success and addresses from header geometry. Test padded rows, both
orientations, truncation and capacity boundaries through the C and Lean harnesses.

## M12 checkpoint (2027-01-01)

Active run: generalize component and MCU error propagation and prove predictor
safety through failure. Check later-component and later-MCU errors against
C, MiniC and Lean, then rebuild and audit the decoder proofs.

Unit tests, Lean checks, both Safe C gates and the 112-theorem audit passed.
The ASan/UBSan differential run passed 8,776 cases with zero mismatches,
including 17 deterministic JPEG error cases.

`ni_jpeg_decode_into_err_10_11_exs` proves that every direct Lean decode
failure with code 10 or 11 returns the same code in generated MiniC and
leaves memory unchanged. It assumes non-null pointer values, matching info
with encoded dimensions and a capacity below 2^64. Zero stride, overflow
and short capacity precede restart rejection. The traversal proof rules
out fuel exhaustion and confines entropy errors to 12–17.

`dcCongrOfNat` now preserves every MiniC outcome. Given the block invariant
and an active index, `jpegBlockLoop_error` lifts `jpeg_block_body_spec` to
the generated loop. A failing block returns its exact code before the
increment. This applies at any index where the invariant holds.

`jpegBlockLoop_exact` now starts at block zero and proves normal completion
or the first error for the entire component block sequence. Given bounded
initial predictors, `jpeg_block_predictors_safe` establishes signed arithmetic
bounds through the failing block. Six new cases trigger DC and AC failures
at each of blocks two through four in a single 2×2 component.

## M11 PNG IDAT collection (2027-01-01)

All four `make verify` components passed individually. The audit covered
102 theorems and the ASan/UBSan differential suite passed 8,759 cases
with zero mismatches, including a rerun outside tracing with leak checks.
Make and Xmake unit tests, Safe C gates and gcc/clang freestanding builds
passed. A QEMU i386 smoke test checked maximum and zero chunk lengths.

The count and collection passes (IDs 85 and 86) preserve IDAT order, include
empty chunks and stop at IEND. `ni_png_load_idat_exs` ties the generated
table to the inflate assumption. Inflate remains an oracle. Hosted allocation is outside the proof scope.

Safe C 0.5.32 checks 11 core sources in runtime mode. Both GIF and PNG
collectors pass `make safe-proven`. The PNG span pointer remains unchecked
because this compiler rejects arrays of `_View` records.

## M10 GIF collection (2027-01-01)

`ASAN_OPTIONS=detect_leaks=0 make verify` passed all 8,435 differential
cases with zero mismatches and audited 95 theorems. LeakSanitizer was
disabled under tracing. ASan and UBSan remained enabled. Safe C runtime,
GIF proven-mode, and gcc/clang freestanding gates passed.

Both generated MiniC passes run in the GIF load proof. The size pass
computes the length from the input. The copy pass fills caller storage
of that length, starting with arbitrary contents. Empty streams skip the
copy. The load proof still assumes a successful header result, valid
disjoint storage and the specified decode outcome on the relevant paths.
Allocation and ownership remain external.

## M9 baseline (manifest 86 theorems)

Verified state: `make verify` green (unit tests, Lean build + `c2lean.py
--check`, cdiff **8128 cases, 0 mismatches**, audit **86 top theorems**),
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
    non-null pointers, and scan/size bounds). The predictor guard and induction over
    successful blocks establish the signed arithmetic bounds.
  - `NiJpegLoad.lean` / `NiJpegLoadHeader.lean` compose header and decode;
    `JpegDecodeOkExs` / `jpegDecodeOkExs_of_final` were removed. JPEG decode
    errors 10 and 11 are proved in M12. Codes 12–17 still need loop propagation.
- **M4/M5 (PNG header, raw decode, load) — complete.**
- **M6 (GIF header success) — complete** (`ni_gif_header_ok_exs`).
- **M7 (GIF LZW decode / load) — complete on the success path.**
  - `NANO/GifLzw.lean` fixes the clear-code dictionary truncation, defines
    `gifDecodeInto`, and proves `gifDecode_eq_gifDecodeInto`.
  - `NiGifDecodeDefs.lean`, `NiGifDecodeLoops.lean`, `NiGifDecodeTop.lean`
    prove `ni_gif_decode_into_exs` for loops 0–4.
  - `NiGifLoad.lean` proves `ni_gif_load_exs` (header → collection →
    decode → `ni_image` metadata), decode-error `ni_gif_decode_into_err_exs`,
    load decode-error `ni_gif_load_decode_err_exs`, and header-error
    `ni_gif_load_short_exs`.
    The decode error proofs cover
    12/13/14/15/16/17/18/21, including the palette-first code 14.
- **M8 (BMP palette-index failure) — complete.**
- **M9 (audit/diff/docs) — complete.** Deterministic GIF (14) and JPEG (3)
  cases added to `cdiff.py`; manifest/Audit synchronized at 86 tops; docs
  updated.

## Commands

```sh
cd ~/work/nanoimage
make test
make safe-check safe-proven test-safe freestanding
make lean-check                                   # lake build + c2lean --check
make lean-diff                                    # C under ASan/UBSan, MiniC and Lean spec
make lean-audit                                   # Audit.lean + gate.py
make verify                                       # test, lean-check, lean-diff and lean-audit
python3 formal/tools/gate.py --static             # fast no-sorry/decl scan
cd formal && lake build NANO.C.Proofs.<Module>    # fast: one module + deps
```

### M14 result and M15 plan

Lean checked the TGA packet errors, whole loop and decoder entry. The composed
load now returns the decoder verdict after header success. Header acceptance
derives the geometry and excludes channel code 12. The input cursor advances
by at most five bytes per pixel. The differential run passed 9,250 cases,
including 372 new TGA cases. The combined audit is pending.

For M15 derive GIF header bounds from the parser, inspect exact info-block
stores and frame preservation, and connect available collection and decode
verdicts. Validate with Lean, the axiom gate and deterministic GIF cases.

### M15 checkpoint and M16 plan

The M14 audit passed 129 declarations. M15 now derives parsed GIF field
bounds, zeroed dictionary memory, compressed bit positions under a size
contract and decoder error ranges. The collected load proof still requires
exact header stores and allows earlier palette rejection. Full malformed
header coverage remains open. The extended GIF differential run is pending.

For M16 derive PNG geometry, palette and transparency bounds from a successful
header, then remove those premises from the IDAT composition. Build the
affected modules and audit the new declarations. Check the raw verdict
theorems and the coverage of packed samples and Adam7 in the corpus.

### M16 checkpoint and M17 plan

Lean built png_header_parsed and ni_png_load_parsed_exs. The latter derives
PdrValid, both 64-bit allocation bounds, interlace and both lookup ranges
from pngHeader. The raw success and inflate premises, pointer encoding
limits and header arithmetic margin remain. Check rejection of fuel code 99.

For M17 add raw and RFC1950 cases to the C, generated MiniC and Lean driver.
Compare decompressed bytes and normalized rejection with system zlib,
including exact and short capacity, checksums and malformed data. Audit the
lean-zip adapter and record any differences before runtime changes.

M17 found a translation mismatch. Native C and zlib agreed on 45 vectors,
but MiniC executed mutating inflater helpers as read-only expression calls.
Use explicit C assignments for these calls, preserve short-circuit evaluation,
regenerate Gen, then repeat the four-way check and rebuild the proof tree.

### M17 results and M18 plan

After explicit assignments and regeneration the 45 inflater cases agree
across all four implementations. GIF rerun passed 9,321 cases. make test,
safe-check, safe-proven, test-safe and freestanding passed. Full audit rebuilding.
M18 starts with an execution proof for Adler-32 against lean-zip, followed by
bit input, block and symbol handling. Validate helper behavior against
independent byte-level expectations and check the audited dependencies.

### M18 checkpoint and M19 runtime validation

The rebuilt audit passed 148 declarations, including Adler-32, bit input,
all five lookup helpers and overlapping copies against lean-zip. Lean has
also checked the stored-block body on both success and rejection. Huffman
construction, dynamic parsing, code execution and framing composition remain
open. Validate the native inflater in the actual PNG path now so runtime
differences are visible before extending these proofs. Preserve the single
IDAT allocation limit, support fragmented IDAT and raw CgBI, check scratch
arithmetic and run PNGSuite, tests and the differential harness. Retain
PngInflateOk until an audited implementation theorem discharges it.

### M19 runtime and M20 entry points

Native PNG decoding passed make test and PNGSuite (244 valid decodes, 14
expected rejections). A single IDAT aliases the input. Multiple IDATs use
checked scratch for an aligned span table, raw bytes and a contiguous copy.
Zlib wrappers now use the native inflater. The compressed-to-raw proof is
still open. Next expose the allocation-free load paths to c2lean, use their
generated bodies in the composition proofs, check native callers, then run
the full audit, translation check, sanitizer suite and Safe C gates.

M20/M21 integration check before regeneration. Probe Safe C 0.5.32 on
the span record and every currently checked source in proven mode. Keep
generated function numbers stable by appending new entries. Add the
allocation-free metadata and decode interfaces to both build systems and
the two Safe C modes where the probes pass.

Safe C 0.5.32 still reports SC0015 for arrays of views and SC0033 on
field updates. Replace the internal PNG pointer with a checked input
offset, remove MiniC pointer packing limits from IDAT readback and test the
new representation. Move the PNG-only packed sample helper into the PNG
module. Keep that helper in runtime mode and check all remaining shared
scalars in proven mode.

### M21 reproducible gates and M20 proof integration

Build the PNGSuite executable from the current objects, rerun both hosted
compilers from clean source copies, reject empty corpora and distinguish
timeouts or signals from expected failures. Run these checks in CI with
pinned PNGSuite and Safe C inputs, plus the Lean and differential gates.
Recheck generated loader proofs after the span layout change. The earlier
PNGSuite run reused an xmake executable and needs fresh confirmation.

M19 differential follow-up. Exercise the generated PNG header, offset
collector and compressed load core together. Check fixed, dynamic and
stored streams, fragmented IDAT, incorrect sizes, filters and checksums
against explicit expected outputs, the Lean decoder and compiled C.

M20 GIF. Prove the generated load body calls header, copy and LZW in
order with the correct data length, including zero-byte streams. Reuse the
collector memory result and existing success/error refinements. Track
exact header readback and error precedence separately.

M15 exact GIF header. Strengthen the descriptor stores and propagate
the final 40 bytes and memory frame through extensions to the header.
Discharge GifHeaderOkExs in the generated load proof and audit both.

M19/M20 PNG core composition. Prove CgBI dispatch, native error mapping,
length mismatch, filter and palette failures and pixel success in the
generated compressed load body. State the native execution and memory
premises explicitly until the stream proof supplies them.

M20 generated core checkpoint. Direct Lean checks accepted the generated
TGA all-input theorem, generated GIF collection-to-result proof and the
conditional PNG native status/length/pixel theorem. Next prove the common
metadata store sequence and check the mapping of all five generated info
bodies to the respective field layouts. Retain separate arithmetic and
header premises where needed. Validate via audit and metadata differential.

M12 DHT correction. The old universal 16-byte premise even applies to
the JPEG signature and cannot be met by a JPEG file. Restrict it to
the segments and tables reached by the successful parser. The last
left shift writes an int discarded at loop exit. Keep 16-bit bounds
on stored entries and allow a 17-bit final accumulator. Check a normal
length-one code, rebuild affected modules and rerun the audit.

M18 framing. Extend the Adler execution lemma to an initialized output
prefix, then prove RFC1950 length and header guards, the raw call at byte
two, error propagation, trailer loads and checksum comparison. Check
against lean-zip's reference adapter and the existing zlib regressions.

M18 Huffman symbol step. Prove the generated 15-iteration canonical
decoder, including failed refills, out-of-capacity symbol indices, misses
and successful writes back into scratch. Use table subranges of the real
scratch block and prove signed accumulator bounds. Audit the result.

M20/M21 width check. Probe 32-bit Linux with GCC and Clang. Exercise
32-bit overflow decisions with a standalone caller and the actual C
entry points when supported. Distinguish these tests from LP64 proofs.

M18 table construction. Prove the generated histogram, the oversubscribed
tree guard, cumulative offsets and symbol insertion loop. Use explicit
scratch ranges and count invariants, then connect to caller tables.

ILP32 validation plan. The system has multilib compilers but no 32-bit
zlib development library. Link a decoder-only width test using the shared
cores. Cover BMP padding, GIF output multiplication and bit counts, PNG
chunk extents and pass sizes, TGA and JPEG size products. Keep the LP64
translation unchanged and rerun the translator check.

M18 progress. Lean checked the generated table builder, including the
early oversubscription return, frequency counts and placement of every
nonzero symbol. Next prove preservation outside the three written regions
and validate the fixed literal and distance tables through the generated
calls. Register and audit both results.

Lean accepted the fixed table proof including both successful builder calls,
the frame on scratch bytes 0–31, counts and symbol locations. Next cover
the dynamic table suffix for the full 257–288 and 1–32 ranges. Include
missing EOB, oversubscription and preservation of adjacent length bytes.

Lean checked the generated dynamic suffix after loop 3, with exact table
counts, placement and failure verdicts. Next generalize bit and symbol
reads to an input slice within a larger block, including zlib's two-byte
prefix and four-byte trailer. Rebuild the dependent proofs before audit.

Extend the same input-slice contract to stored blocks, including length
and complement loads and byte-by-byte copying. Recheck both input modes.

Third audit passed with 162 top theorems including the fixed builder,
dynamic suffix and slice-aware bits, symbol and stored-block proofs.
Trace.minimal_tables_fit checks the revised header condition on the entire
minimal JPEG with two actual length-one DHTs. Include it in the next audit.

Update the status and trust boundaries. Check the current generated GIF,
PNG and metadata contracts, clean build and 32-bit results against the
handoff and CI. Then extend M18 with symbol and bit-call postconditions,
including position, buffer, and returned-symbol bounds.

M20 metadata. Combine Info.execute and Info.readback into a single result
from the actual parsed block and header execution. Keep success-only
requirements off the error branch. Run the manifest audit.

M18 codes. Audit exact bit consumption and positive symbol progress.
Strengthen the overlap-copy postcondition with preserved argument locals
and read-only mode. Use this in generated literal, length/distance and
end-of-block branches and run the audit and differential gate.

M18 codes result. Lean built NiInflateCodes. The generated codes loop
returns 0 or 1 from arbitrary table bytes, assuming live bit state and
capacity plus 258 below 2^64. Every successful symbol strictly decreases
the remaining bit count. The numeric tables and overlap copies use
lean-zip, while the loop result is still a local model.

M18 dynamic header and expansion. Prove the generated header reads, the
19-entry code-length permutation, the repeat cases and rejection branches.
Link the expansion to ni_inflate_dynamic_end. Check preservation of input,
output cursor and scratch layout before the outer raw-stream proof.

M18 dynamic result. Lean accepted the entire generated dynamic table
function with live bit state and a 1,064-byte scratch suffix. The result
preserves output position and unrelated blocks. Input and table bytes
determine the verdict and scratch result.

M18 raw stream. Compose reads of BFINAL/BTYPE, stored, fixed, dynamic and
codes calls, loop progress and final size write. Cover nonzero offsets
for zlib. Use the existing scratch representation and make explicit any
padding, aliasing and width conditions. Reaudit before zlib composition.

Raw entry proved. Raw.ni_inflate_raw_exs covers arbitrary initial 1,088-byte
scratch, explicit input subranges, output, and count storage, under the
stated LP64 bounds. It gives exact local status and successful output.
Next carry a successful memory postcondition through framing, discharge
the raw execution premise, and connect both modes to the generated PNG
core. Keep independent reference equivalence separate and audit the chain.

Lean accepted ni_png_native_exs from the parsed header and native compressed
block. Next compose the generated header, both IDAT passes and native PNG
core, representing hosted input aliasing or concatenation by a distinct
logical source block with the exact collected payload. Include the failure
cases of the native stream and raw decoder. Audit this theorem separately
from agreement with the independent lean-zip model.

Fifth audit passed, 172 theorems. ni_png_native_load links successful
header parsing, IDAT count and table readback, the logical source view,
native inflate and pixel or error results without PngInflateOk.
Independent lean-zip equivalence remains a separate obligation.

M15 remaining malformed GIF header work. Prove descriptor failures 8–11,
extension errors 5 and 7, unknown introducer 19, no image 20, and all
signature and logical-screen failures. Reuse successful extension steps
and prove fuel sufficiency from offset progress. Compose with the generated
core and rerun the Lean audit and differential gates.

M15 generated load plan. Include header failures for arbitrary output and
scratch state. For a malformed image sub-block chain, use a writable data
block the size of the input so error 12 precedes any capacity failure.
Unify both cases with exact-size successful collection and the LZW result
under a staged allocation contract. Check this against the generated body.

M15 audit passed at 176 theorems. ni_gif_core_total covers every input
under gifCoreSizes and zero-initialized output and dictionaries. It retains
the documented palette-first code 14 alternative for LZW failures.
M20 next. Derive parsed metadata from actual header executions, starting
with GIF and PNG and then TGA, BMP and JPEG. Connect PNG error execution
to the no-fuel proof. Audit the resulting per-format contracts.

M20 PNG metadata proof checks from pngHeader, including all failures
with the no-fuel lemma. M12/M20 JPEG follow-up. Derive the scan offset
bound from SOS through the successful marker walk and specialize the load
contract to a zeroed 3328-byte record and a representable input extent.
Use the header readback and layout theorem to derive JPEG metadata. Keep
the exact bit reader and Huffman storage conditions visible in the audit.

M12 scan offset and zero parser initialization and JPEG metadata now
compile. M17 next. Inspect the upstream axiom dependencies of stored
DEFLATE correctness. Prove native and independent reference agreement on
an entire parameterized stored-block family, including trailing bytes,
then expand agreement where the audit permits.

Full verify passed with 183 audited theorems and 9,483 differential
cases. Fresh GCC and Clang tests and both PNGSuite runs passed, including
all 14 expected corrupt-input rejections. M12 storage correction next.
The previous JPEG bit-reader invariant used the entire input as the
unused trailing bytes of the reader. Give that invariant its actual seven
LP64 padding bytes. Rebuild the MCU, decode and load proofs and check
the reader has length 48. Keep input storage separate from the reader.

Resumed after reboot. The stored chain proof now compiles through
inflateReference. Audit both raw and zlib forms. Match the specialized
JPEG reader size field to the hosted input length and state coefficient
and sample initialization in terms of zero-filled active bytes. Check
both hosted call sites and their unit tests before recording the contract.

M16/M20 next. Remove the two arithmetic assumptions on NativeBuffers.
Use the tighter per-row upper bound of 8*width+1 and the parser geometry
guard to prove rawSize+65536 fits. Prove the IDAT payload total is bounded
by input length using chunk progress. Combine the successful pipeline with
the no-fuel rejection theorem and audit both paths.

M20 PNG totality checked in Lean. ni_png_load_total uses caller-owned
PngStorage before the header and derives raw and compressed arithmetic
bounds. Header rejection needs no allocation. M12 next. Lift the JPEG
header error cases to both generated entry bodies, retaining the exact
supported subset. Extend error coverage to missing scan markers after
valid segments when the existing marker-step proofs permit.

The 190-theorem audit passed. While checking JPEG first-marker errors,
connect stored-chain reference agreement directly to both generated stream
bodies, including the output memory witness on reference success.

For JPEG missing scans, first cover any sequence of successful non-SOS
segments ending with fewer than two bytes left. Derive error 32 in the
specification and the generated marker loop. Reuse the existing DHT
condition and check the header and public callers with the audit.

The missing-scan loop, header and both callers compile for the short-input
case. Include a terminating EOI, even at the last byte after fill bytes,
by relaxing the marker read bound to require just the byte read. Recheck
both previous success proofs. Share the header shell and segment dispatch
between failure and success to avoid maintaining duplicate proofs.

Full verify passed at 193 theorems with 9,483 comparisons. Add the final
missing-scan stopping case where FF fill bytes reach the input end, and
check all three ways to return error 32 after successful segments.

Add a native regression for both core entry points. Use prefixes of an
APP segment followed by a comment, FF fill and EOI. Check error 32 and
preservation of metadata and pixels in normal and Safe C unit builds.

Run the same four missing-scan prefixes through the differential drivers
for header, info and decode with independent expected status 32. Keep
the original seeded sample order and report the added cases separately.

### Three-hour checkpoint (2027-01-01)

Full verification at 193 audited theorems passed 9,483 comparisons with
zero mismatches. The later JPEG proof and shared segment and header
refactoring passed make lean-check and make lean-audit at 194 theorems.
The new unit regression passed fresh GCC and Clang builds and test-safe.
Both Safe C bounds modes and freestanding builds passed. Width tests cover
ILP32 and LP64 core arithmetic. The remote workflow and full hosted
ILP32 build remain unverified. See formal/VERIFICATION.md for contracts.

- M12 remains open. Trace.missing_scan_entries derives error 32 after
  complete segments ending in EOF, FF fill or EOI. Next remove the
  295-byte specialization in the first-marker DQT proofs, then propagate
  malformed segment verdicts through the same walk. Derive reached DHT
  bounds or revise the representation and address arbitrary output bytes.
- M17 remains open. Inflate.Compare.stored_entry_reference proves
  independent agreement for stored chains only. Next relate the fixed
  literal and distance tables to lean-zip, then cover dynamic tables.
- M20 remains open. Finish JPEG totality and exact GIF palette versus
  LZW error precedence. PNG uses an explicit logical source update after
  reading the span table. Hosted allocation and copying remain outside
  the core theorem. Keep the storage assumptions visible.

Focused ASan/UBSan C, MiniC and Lean comparison passed all 41 cases in
jpeg_error_cases(), including 12 new header, info and decode cases with
expected status 32. The full differential suite predates those additions.

### M12 resumed after the timed checkpoint

Use the existing length-parametric DQT execution proof for errors 18–20.
Remove the unused reverse import so the first-marker proof can reuse it.
Check the expanded 295 ≤ length contract with the actual 3328-byte record,
add concrete DQT error comparisons, then rebuild and run the full audit
and sanitizer differential suite including the missing-scan additions.

The spec checks p < sdl before p + 1 > sdl, making code 18
unreachable. Prove all DQT failures are 19 or 20 by induction. Derive
the first-segment header verdict from a failing DQT without assuming a
header error. Exercise invalid precision, invalid ID and short payload
both before and after a complete table.

The first proof covers marker byte 219 at offset 2. Extend it to the
standard FF DB form with arbitrary fill by sharing a DQT failure tail
that accepts the state after skipping fill. Check the old direct case
and the general case against the same native decoder.

The direct and FF-prefixed DQT theorem compiled and the extended
differential run passed 9,531 cases. Generalize to DQT after any complete
segments. Extract one shared successful segment transition from the
missing-scan proof. Prove DQT errors independent of the prior JPEG state,
then propagate them through that transition and both callers. Check later
segments with independent expected code 19 or 20 and rerun the audit.

DQT audit passed at 197 theorems. M12 DHT next. Derive dhtBuildValid
from the 16 code-length counts, a symbol count of at most 256 and a
strict integer Kraft bound (reserve the all-ones code). Derive the count
limit from successful parsing. Keep the strict Kraft condition explicit
since jpegDHT itself does not reject oversubscription. Audit the bridge
and check the equality boundary.

DQT follow-up passed 9,549 comparisons. Connect the DHT weight lemma to
the header walk on parsed inputs, then use that contract at metadata and
load. Retain the general execution theorems for other callers.

Check the converse bound to ensure the encoded-count condition preserves
coverage. Derive the Kraft inequality from dhtBuildValid and lift through
DHT and marker walks. Audit equivalence for successful header inputs and
instantiate headerKraft on the existing minimal JPEG witness.

### M12 DQT and DHT checkpoint

The DQT proof now uses the length-parametric callee for records of at
least 295 bytes. Trace.jpeg_dqt_entries instantiates the full zeroed
3328-byte record. It covers errors 19 and 20 after complete segments
with marker fill and earlier DQT writes. jpeg_dqt_errors rules out 18.
The generated metadata and load callers return the same error.

Info.jpeg_parsed and ni_jpeg_load_parsed now take Trace.headerKraft.
Trace.jpeg_kraft_iff proves this condition equivalent to the previous
builder bounds for parsed inputs. The parser supplies the symbol count
limit. The strict weighted count bound is still external. The minimal
JPEG satisfies it, and two Lean examples check 65535 and 65536.

Passed make lean-audit (202 theorems), make lean-check (including
translation), make lean-diff (9,549 cases, zero mismatches), make test,
safe-check, safe-proven, test-safe, freestanding and git diff --check.
No decoder behavior changed in this checkpoint.

Next M12 obligation. Use Trace.segment_transition to lift DHT errors
25–28 after earlier successful segments. Preserve malformed-input
precedence. Constrain the Kraft sum only for tables actually built
before rejection. Keep the existing parser behavior while resolving
how to model tables outside the strict bound. M17 and M20 remain open.

### M12 DHT error lifting plan (selected obligation)

Selected obligation: lift DHT errors 25–28 after earlier successful segments,
mirroring `Trace.DqtFailure` / `Trace.jpeg_dqt_entries`.

Validation plan, in order, each step with `lake build` on the new module:

1. Spec lemmas about `jpegDHT`: every failure verdict is 25, 26, 27 or 28
   (`jpeg_dht_errors`) and the verdict does not depend on the incoming
   `JpegSt` (`jpeg_dht_error_state`). New file `NiJpegDhtReject.lean`.
2. A spec-side failure trace `DhtSegFail` for a DHT payload: successful
   tables followed by one failing table at payload offset `p`, with the
   first failing gate recorded, plus the equivalence
   `DhtSegFail d off sdl 0 e ↔ jpegDHT d sdl off st = .error e`.
3. Generated-code lift of that trace: per-gate section-body theorems at an
   arbitrary payload offset `p` (the DHT callee witness), then the segment
   loop and the callee entry, giving `ni_jpeg_header_dht_exs_err`.
4. Walk-level `Trace.DhtFailure` with `dht_loop` over
   `Trace.segment_transition`, plus `dht_tail` (marker 196 branch of
   `dispatchChain`) and `jpeg_dht_entries` for the parse/metadata/load
   callers, mirroring `jpeg_dqt_entries`.
5. Differential and native regressions with independent expected codes 25–28
   after a complete segment, pre-marker and mid-payload failures.
