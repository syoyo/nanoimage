CC ?= cc
CXX ?= c++
CFLAGS ?= -std=c11 -O2 -Wall -Wextra -Werror -pedantic
CXXFLAGS ?= -std=c++17 -O2 -Wall -Wextra -fno-strict-aliasing
CPPFLAGS ?= -Iinclude -Isrc -Ihosted
SIMD ?= 0
CUSTOM_PNG_CODEC ?= 0

CORE_SRC = src/nanoimage_core.c src/nanoimage_bmp_core.c src/nanoimage_tga_core.c src/nanoimage_gif_core.c src/nanoimage_png_core.c src/nanoimage_jpeg_core.c src/nanoimage_inflate.c src/nanoimage_deflate.c
HOSTED_SRC = hosted/nanoimage_alloc.c hosted/nanoimage_write.c hosted/nanoimage_simd.c hosted/nanoimage_zlib.c hosted/nanoimage_strerror.c hosted/nanoimage_png.c hosted/nanoimage_png_write.c hosted/nanoimage_jpeg.c hosted/nanoimage_jpeg_write.c hosted/nanoimage_bmp.c hosted/nanoimage_bmp_write.c hosted/nanoimage_tga.c hosted/nanoimage_tga_write.c hosted/nanoimage_gif.c hosted/nanoimage_gif_write.c
SRC = $(CORE_SRC) $(HOSTED_SRC)
SIMD_SRC = hosted/nanoimage_simd_sse2.c hosted/nanoimage_simd_sse41.c hosted/nanoimage_simd_avx.c hosted/nanoimage_simd_avx2.c
CUSTOM_CODEC_SRC = hosted/nanoimage_fpnge_bridge.cc hosted/nanoimage_fpng_bridge.cc
TEST_SRC = tests/test_nanoimage.c
BENCH_SRC = benchmarks/png_benchmark.c
TEST_BIN = tests/test_nanoimage
BENCH_BIN = build/nanoimage_png_benchmark
EXAMPLE_BIN = build/linux/x86_64/release/nanoimage_example

OBJ = $(SRC:.c=.o)
TEST_OBJ = $(TEST_SRC:.c=.o)
BENCH_OBJ = $(BENCH_SRC:.c=.o)
LINKER = $(CC)

ifneq ($(filter 1,$(SIMD) $(CUSTOM_PNG_CODEC)),)
CPPFLAGS += -DNANOIMAGE_ENABLE_SIMD
OBJ += $(SIMD_SRC:.c=.o)
endif
ifeq ($(CUSTOM_PNG_CODEC),1)
CPPFLAGS += -DNANOIMAGE_ENABLE_CUSTOM_PNG_CODEC
OBJ += $(CUSTOM_CODEC_SRC:.cc=.o)
LINKER = $(CXX)
endif

PNGSUITE_DIR ?= /home/syoyo/work/stb/tests/pngsuite

.PHONY: all test benchmark pngsuite clean lean-check lean-diff lean-audit verify freestanding

all: test

test: $(TEST_BIN)
	./$(TEST_BIN)

$(OBJ) $(TEST_OBJ): src/nanoimage_core.h include/nanoimage_safe.h
$(TEST_OBJ): tests/geometry_cases.inc

$(TEST_BIN): $(OBJ) $(TEST_OBJ)
	$(LINKER) $(OBJ) $(TEST_OBJ) -lm -lz -o $(TEST_BIN)

benchmark: $(BENCH_BIN)
	./$(BENCH_BIN)

$(BENCH_BIN): $(OBJ) $(BENCH_OBJ) | build
	$(LINKER) $(OBJ) $(BENCH_OBJ) -lm -lz -o $(BENCH_BIN)

build:
	mkdir -p build

%.o: %.c
	$(CC) $(CFLAGS) $(CPPFLAGS) -c $< -o $@

%.o: %.cc
	$(CXX) $(CXXFLAGS) $(CPPFLAGS) -msse4.1 -mpclmul -c $< -o $@

hosted/nanoimage_simd_sse2.o: hosted/nanoimage_simd_sse2.c
	$(CC) $(CFLAGS) $(CPPFLAGS) -msse2 -c $< -o $@

hosted/nanoimage_simd_sse41.o: hosted/nanoimage_simd_sse41.c
	$(CC) $(CFLAGS) $(CPPFLAGS) -msse4.1 -c $< -o $@

hosted/nanoimage_simd_avx.o: hosted/nanoimage_simd_avx.c
	$(CC) $(CFLAGS) $(CPPFLAGS) -mavx -c $< -o $@

hosted/nanoimage_simd_avx2.o: hosted/nanoimage_simd_avx2.c
	$(CC) $(CFLAGS) $(CPPFLAGS) -mavx2 -c $< -o $@

# Lean verification of the loader core (see formal/README.md).
lean-check:
	cd formal && lake build
	python3 formal/tools/c2lean.py --check

lean-diff:
	python3 formal/tools/cdiff.py --n 300

# No-sorry / axiom audit over the refinement top theorems.
lean-audit:
	cd formal && lake build NANO.C.Proofs.Audit
	python3 formal/tools/gate.py

# Full assurance run.
verify: test lean-check lean-diff lean-audit

# Run pngsuite sweep:
#   PASS  - valid file decoded successfully
#   FAIL  - valid file failed to decode         (counts toward exit failure)
#   XFAIL - corrupt file rejected as expected   (excluded from fail count)
#   XPASS - corrupt file decoded unexpectedly   (counts toward exit failure)
pngsuite: $(EXAMPLE_BIN)
	@pass=0; fail=0; xfail=0; xpass=0; \
	for f in $$(find $(PNGSUITE_DIR) -name "*.png" ! -path "*/corrupt/*"); do \
	  if timeout 8s $(EXAMPLE_BIN) "$$f" >/dev/null 2>&1; then pass=$$((pass+1)); \
	  else echo "FAIL: $$f"; fail=$$((fail+1)); fi; \
	done; \
	for f in $(PNGSUITE_DIR)/corrupt/*.png; do \
	  if timeout 8s $(EXAMPLE_BIN) "$$f" >/dev/null 2>&1; then \
	    echo "XPASS: $$f"; xpass=$$((xpass+1)); \
	  else xfail=$$((xfail+1)); fi; \
	done; \
	echo "$$pass passed, $$fail failed, $$xfail xfailed, $$xpass xpassed"; \
	if [ $$fail -ne 0 ] || [ $$xpass -ne 0 ]; then exit 1; fi

clean:
	rm -f $(SAFE_OBJ) build/safe/test_nanoimage $(TEST_BIN) $(BENCH_BIN) $(OBJ) $(TEST_OBJ) $(BENCH_OBJ) $(SIMD_SRC:.c=.o) $(CUSTOM_CODEC_SRC:.cc=.o)
	rm -rf build/freestanding

SAFECC ?= $(or $(shell command -v safecc),/home/linuxbrew/.linuxbrew/bin/safecc)
SAFE_SRC := $(shell cat src/safe_c_checked.txt)
SAFE_OBJ := $(patsubst src/%.c,build/safe/%.o,$(SAFE_SRC))

.PHONY: safe-check test-safe
safe-check:
	$(SAFECC) -std=c11 $(CPPFLAGS) -fsyntax-only -ferror-limit=0 $(SAFE_SRC)

build/safe/%.o: src/%.c src/nanoimage_core.h include/nanoimage_safe.h
	mkdir -p build/safe
	$(SAFECC) -std=c11 -O2 $(CPPFLAGS) -c $< -o $@

test-safe: $(SAFE_OBJ) $(filter-out $(SAFE_SRC:.c=.o),$(OBJ)) $(TEST_OBJ)
	$(LINKER) $^ -lm -lz -o build/safe/test_nanoimage
	./build/safe/test_nanoimage

FREESTANDING_CCS ?= gcc clang

freestanding:
	@set -e; \
	if grep -rn '^#include <' src --include='*.c' --include='*.h' | grep -v -E '<(stddef|stdint)\.h>'; then \
	  echo "freestanding: non-freestanding include in src/" >&2; exit 1; \
	fi; \
	for cc in $(FREESTANDING_CCS); do \
	  d=build/freestanding/$$cc; \
	  rm -rf $$d; mkdir -p $$d; \
	  extra=; \
	  case $$cc in gcc*) extra=-fno-tree-loop-distribute-patterns;; esac; \
	  objs=; \
	  for f in $(CORE_SRC); do \
	    o=$$d/$$(basename $$f .c).o; \
	    $$cc -std=c11 -O2 -Wall -Wextra -Werror -pedantic \
	      -ffreestanding -fno-builtin -fno-stack-protector -fno-pie -fno-pic \
	      $$extra -Iinclude -Isrc -c $$f -o $$o; \
	    objs="$$objs $$o"; \
	  done; \
	  $$cc -r $$objs -o $$d/core.o; \
	  if nm -u $$d/core.o | grep .; then \
	    echo "freestanding: undefined symbols with $$cc" >&2; exit 1; \
	  fi; \
	  if nm $$d/core.o | grep -E ' [BbDdGgSs] '; then \
	    echo "freestanding: writable global with $$cc" >&2; exit 1; \
	  fi; \
	  echo "freestanding: $$cc OK"; \
	done
