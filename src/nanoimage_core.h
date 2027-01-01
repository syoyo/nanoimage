#ifndef NANOIMAGE_CORE_INTERNAL_H_
#define NANOIMAGE_CORE_INTERNAL_H_

#include "../include/nanoimage_safe.h"
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Shared scalar helpers used by the nanoimage format loaders. This file is
 * also the translation unit set for the Lean verified core (see
 * formal/README.md); keep the bodies free of allocation, varargs, function
 * pointers and floating point. */

uint16_t ni_read_u16le(const uint8_t *NI_COUNT(2) p);
uint32_t ni_read_u32le(const uint8_t *NI_COUNT(4) p);
int32_t ni_read_i32le(const uint8_t *NI_COUNT(4) p);
uint16_t ni_read_u16be(const uint8_t *NI_COUNT(2) p);
uint32_t ni_read_u32be(const uint8_t *NI_COUNT(4) p);

int ni_size_mul(size_t a, size_t b, size_t *out);
int ni_size_add(size_t a, size_t b, size_t *out);

uint8_t ni_clamp_u8(int v);
int ni_scale_to_8bit(uint32_t v, uint8_t bit_depth, uint8_t *NI_NULLABLE out);
uint32_t ni_read_packed_bits(const uint8_t *NI_COUNT(((pixel_index * bit_depth) >> 3) + 1) row,
                             size_t pixel_index, uint8_t bit_depth);
uint8_t ni_paeth(uint8_t a, uint8_t b, uint8_t c);

/* Translate-able stand-ins for memset/memcpy, so the verified cores never call
 * libc (the Lean translator rejects calls to untranslated functions). */
void ni_zero_bytes(uint8_t *NI_COUNT(n) dst, size_t n);
void ni_copy_bytes(uint8_t *NI_COUNT(n) dst, const uint8_t *NI_COUNT(n) src, size_t n);
/* Scalar PNG filter-2 helper; lives here so the PNG core calls it directly
 * instead of through the SIMD dispatch function pointer. */
void ni_row_add_u8_scalar(uint8_t *NI_COUNT(n) dst, const uint8_t *NI_COUNT(n) src,
                          const uint8_t *NI_COUNT(n) prev, size_t n);

/* BMP verified core (src/nanoimage_bmp_core.c). The struct has no padding:
 * offsets are pinned by _Static_assert in the core, and the Lean differential
 * harness relies on them. */
typedef struct ni_bmp_info {
  size_t row_stride;
  size_t output_size;
  size_t palette_offset;
  uint32_t width;
  uint32_t height;
  uint32_t pixel_offset;
  uint32_t palette_entries;
  uint16_t bit_count;
  uint8_t channels;
  uint8_t top_down;
} ni_bmp_info;

#define NI_BMP_OK 0
#define NI_BMP_ERR_SIGNATURE 1
#define NI_BMP_ERR_LAYOUT 2
#define NI_BMP_ERR_DIMENSIONS 3
#define NI_BMP_ERR_HEIGHT 4
#define NI_BMP_ERR_COMPRESSION 5
#define NI_BMP_ERR_BIT_DEPTH 6
#define NI_BMP_ERR_ROW_OVERFLOW 7
#define NI_BMP_ERR_OUTPUT_OVERFLOW 8
#define NI_BMP_ERR_TRUNCATED 9
#define NI_BMP_ERR_PALETTE 10
#define NI_BMP_ERR_PALETTE_INDEX 11
#define NI_BMP_ERR_OUT_CAPACITY 12

int ni_bmp_mul_fits(size_t a, size_t b);
int ni_bmp_sig_ok(const uint8_t *NI_COUNT(size) bytes, size_t size);
int ni_bmp_layout_ok(const uint8_t *NI_COUNT(size) bytes, size_t size);
int ni_bmp_geometry(const uint8_t *NI_COUNT(size) bytes, size_t size, ni_bmp_info *info);
int ni_bmp_header(const uint8_t *NI_COUNT(size) bytes, size_t size, ni_bmp_info *info);
int ni_bmp_decode_into(const uint8_t *NI_COUNT(size) bytes, size_t size,
                       const ni_bmp_info *info, uint8_t *NI_COUNT(out_cap) out, size_t out_cap);

/* TGA verified core (src/nanoimage_tga_core.c). The struct has no padding;
 * offsets are probed by the Lean translator (formal/tools/c2lean.py). */
typedef struct ni_tga_info {
  size_t output_size;
  size_t data_offset;
  uint32_t width;
  uint32_t height;
  uint8_t channels;
  uint8_t rle;
  uint8_t top_origin;
  uint8_t right_origin;
} ni_tga_info;

#define NI_TGA_OK 0
#define NI_TGA_ERR_TRUNCATED_HEADER 1
#define NI_TGA_ERR_DIMENSIONS 2
#define NI_TGA_ERR_COLOR_MAP 3
#define NI_TGA_ERR_IMAGE_TYPE 4
#define NI_TGA_ERR_DEPTH 5
#define NI_TGA_ERR_ID_TRUNCATED 6
#define NI_TGA_ERR_OUTPUT_OVERFLOW 7
#define NI_TGA_ERR_TRUNCATED_RLE 8
#define NI_TGA_ERR_PACKET_LENGTH 9
#define NI_TGA_ERR_TRUNCATED_PIXEL 10
#define NI_TGA_ERR_TRUNCATED_RAW 11
#define NI_TGA_ERR_CHANNELS 12

int ni_tga_header(const uint8_t *NI_COUNT(size) bytes, size_t size, ni_tga_info *info);
int ni_tga_write_pixel(uint8_t *NI_COUNT(base + channels) out, size_t base, uint8_t channels,
                       uint8_t s0, uint8_t s1, uint8_t s2, uint8_t s3);
int ni_tga_decode_into(const uint8_t *NI_COUNT(size) bytes, size_t size,
                       const ni_tga_info *info, uint8_t *NI_COUNT(out_cap) out, size_t out_cap);

/* GIF verified core (src/nanoimage_gif_core.c). The struct has no padding and
 * offsets are probed by the Lean translator. */
typedef struct ni_gif_info {
  size_t output_size;
  size_t color_offset;
  size_t color_entries;
  size_t data_offset;
  uint16_t width;
  uint16_t height;
  uint8_t min_code_size;
  uint8_t transparent_index;
  uint8_t has_transparent;
  uint8_t interlaced;
} ni_gif_info;

#define NI_GIF_OK 0
#define NI_GIF_ERR_SIGNATURE 1
#define NI_GIF_ERR_DIMENSIONS 2
#define NI_GIF_ERR_GLOBAL_TABLE 3
#define NI_GIF_ERR_EXTENSION 5
#define NI_GIF_ERR_GCE 7
#define NI_GIF_ERR_IMAGE_DESC 8
#define NI_GIF_ERR_LOCAL_TABLE 9
#define NI_GIF_ERR_NO_TABLE 10
#define NI_GIF_ERR_LZW_HEADER 11
#define NI_GIF_ERR_TRUNCATED_STREAM 12
#define NI_GIF_ERR_ENDED_EARLY 13
#define NI_GIF_ERR_CODE 14
#define NI_GIF_ERR_DICT 15
#define NI_GIF_ERR_STACK 16
#define NI_GIF_ERR_OUTPUT_OVERFLOW 17
#define NI_GIF_ERR_PARAMS 18
#define NI_GIF_ERR_INTRODUCER 19
#define NI_GIF_ERR_NO_IMAGE 20
#define NI_GIF_ERR_OUT_CAPACITY 21

int ni_gif_header(const uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(size) bytes, size_t size,
                  ni_gif_info *NI_NULLABLE info);
int ni_gif_decode_into(const uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(bytes_size) bytes,
                       const uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(data_size) data,
                       size_t data_size, const ni_gif_info *NI_NULLABLE info,
                       uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(out_cap) out, size_t out_cap,
                       uint16_t *NI_NULLABLE NI_COUNT_OR_NULL(4096) dict_prefix,
                       uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(4096) dict_suffix,
                       uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(4096) stack, size_t bytes_size);
int ni_gif_collect_size(const uint8_t *NI_COUNT(size) bytes, size_t size,
                        size_t off, size_t *out_size);
int ni_gif_collect(const uint8_t *NI_COUNT(size) bytes, size_t size, size_t off,
                   uint8_t *NI_COUNT(out_cap) out, size_t out_cap,
                   size_t *out_size);

/* Inflater state and tables; the caller owns one scratch block. */
typedef struct ni_inflate_scratch {
  uint32_t bitbuf;
  uint32_t value;
  int symbol;
  unsigned bitcount;
  size_t input_pos;
  size_t output_pos;
  uint16_t offsets[16];
  uint16_t lit_counts[16];
  uint16_t dist_counts[16];
  uint16_t lit_symbols[288];
  uint16_t dist_symbols[32];
  uint8_t lengths[320];
} ni_inflate_scratch;

#define NI_INFLATE_OK 0
#define NI_INFLATE_ERR_TRUNCATED 1
#define NI_INFLATE_ERR_BLOCK_TYPE 2
#define NI_INFLATE_ERR_DATA 3
#define NI_INFLATE_ERR_ADLER 4

/* Fixed-Huffman LZ77 encoder state; the caller owns one scratch block. */
typedef struct ni_deflate_scratch {
  uint32_t bitbuf;
  unsigned bitcount;
  size_t out_pos;
  size_t raw_written;
  uint32_t hash_head[4096];
  uint32_t hash_prev[32768];
} ni_deflate_scratch;

#define NI_DEFLATE_OK 0
#define NI_DEFLATE_ERR_OUTPUT 1

/* Integer JPEG cosine helpers and FDCT (Q8 samples in and out). */
int64_t ni_jpeg_c(int f);
int64_t ni_jpeg_cos(int f, int p);
void ni_fdct8x8(const int32_t *NI_COUNT(64) in, int32_t *NI_COUNT(64) out,
                int64_t *NI_COUNT(64) tmp);

/* A checked byte range relative to the beginning of the PNG input. */
typedef struct ni_span {
  size_t offset;
  size_t size;
} ni_span;

/* PNG verified core (src/nanoimage_png_core.c). The struct has no padding and
 * offsets are probed by the Lean translator. `inflate` stays in the shell. */
typedef struct ni_png_info {
  size_t output_size;
  size_t row_bytes;
  size_t raw_size;
  size_t palette_offset;
  size_t trns_offset;
  uint32_t width;
  uint32_t height;
  uint32_t palette_entries;
  uint32_t trns_entries;
  uint8_t bit_depth;
  uint8_t color_type;
  uint8_t interlace;
  uint8_t cgbi;
  uint8_t out_channels;
  uint8_t out_sample_bytes;
  uint8_t bytes_per_pixel;
} ni_png_info;

#define NI_PNG_OK 0
#define NI_PNG_ERR_SIGNATURE 1
#define NI_PNG_ERR_TRUNCATED 2
#define NI_PNG_ERR_CRC 3
#define NI_PNG_ERR_IHDR 4
#define NI_PNG_ERR_DIMENSIONS 5
#define NI_PNG_ERR_METHOD 6
#define NI_PNG_ERR_INTERLACE 7
#define NI_PNG_ERR_PLTE 8
#define NI_PNG_ERR_PLTE_TYPE 9
#define NI_PNG_ERR_PLTE_SIZE 10
#define NI_PNG_ERR_CGBI_ORDER 11
#define NI_PNG_ERR_TRNS_ORDER 12
#define NI_PNG_ERR_TRNS 13
#define NI_PNG_ERR_IDAT_ORDER 14
#define NI_PNG_ERR_IDAT_SIZE 15
#define NI_PNG_ERR_IEND 16
#define NI_PNG_ERR_MISSING 17
#define NI_PNG_ERR_GRAY_DEPTH 18
#define NI_PNG_ERR_TRUE_DEPTH 19
#define NI_PNG_ERR_INDEXED_DEPTH 20
#define NI_PNG_ERR_INDEXED_PLTE 21
#define NI_PNG_ERR_INDEXED_EXCEED 22
#define NI_PNG_ERR_GRAYA_DEPTH 23
#define NI_PNG_ERR_RGBA_DEPTH 24
#define NI_PNG_ERR_COLOR_TYPE 25
#define NI_PNG_ERR_PIXEL_OVERFLOW 26
#define NI_PNG_ERR_OUTPUT_OVERFLOW 27
#define NI_PNG_ERR_FILTER 28
#define NI_PNG_ERR_PALETTE_INDEX 29
#define NI_PNG_ERR_OUT_CAPACITY 30

/* JPEG verified core (src/nanoimage_jpeg_core.c). Carries the parsed tables so
 * the shell can stay allocation/varargs only. */
typedef struct ni_jpeg_info {
  size_t scan_offset;
  uint32_t width;
  uint32_t height;
  uint16_t restart;
  uint8_t channels;
  uint8_t precision;
  uint8_t max_h;
  uint8_t max_v;
  uint8_t ncomp;
  uint8_t sof_id[3];
  uint8_t sof_h[3];
  uint8_t sof_v[3];
  uint8_t sof_q[3];
  uint8_t have_quant[4];
  uint8_t quant[4][64];
  uint8_t have_huff[8];
  uint8_t huff_bits[8][16];
  uint8_t huff_vals[8][256];
  uint16_t huff_min[8][17];
  uint16_t huff_max[8][18];
  int16_t huff_ptr[8][17];
  uint8_t nscan;
  uint8_t scan_comp[3];
  uint8_t scan_dc[3];
  uint8_t scan_ac[3];
  uint8_t have_restart;
} ni_jpeg_info;

#define NI_JPEG_OK 0
#define NI_JPEG_ERR_SOI 1
#define NI_JPEG_ERR_TRUNCATED 2
#define NI_JPEG_ERR_SEG_LENGTH 3
#define NI_JPEG_ERR_SOF_LAYOUT 4
#define NI_JPEG_ERR_SCAN_COUNT 5
#define NI_JPEG_ERR_COMP_COUNT 6
#define NI_JPEG_ERR_SOS_HEADER 7
#define NI_JPEG_ERR_SELECTORS 8
#define NI_JPEG_ERR_SPECTRAL 9
#define NI_JPEG_ERR_RESTART 10
#define NI_JPEG_ERR_PIXEL_OVERFLOW 11
#define NI_JPEG_ERR_DC_SYMBOL 12
#define NI_JPEG_ERR_DC_CATEGORY 13
#define NI_JPEG_ERR_TRUNC_DC 14
#define NI_JPEG_ERR_AC_SYMBOL 15
#define NI_JPEG_ERR_AC_RUNSIZE 16
#define NI_JPEG_ERR_TRUNC_AC 17
#define NI_JPEG_ERR_TRUNC_DQT 18
#define NI_JPEG_ERR_QUANT_PRECISION 19
#define NI_JPEG_ERR_TRUNC_DQT_VALUES 20
#define NI_JPEG_ERR_TRUNC_SOF 21
#define NI_JPEG_ERR_SOF_PRECISION 22
#define NI_JPEG_ERR_TRUNC_SOF_COMP 23
#define NI_JPEG_ERR_SAMPLING 24
#define NI_JPEG_ERR_TRUNC_DHT 25
#define NI_JPEG_ERR_DHT_CLASS 26
#define NI_JPEG_ERR_DHT_COUNT 27
#define NI_JPEG_ERR_TRUNC_DHT_VALUES 28
#define NI_JPEG_ERR_DHT_TABLE 29
#define NI_JPEG_ERR_DRI_LENGTH 30
#define NI_JPEG_ERR_ENCODING 31
#define NI_JPEG_ERR_NO_SCAN 32

typedef struct NI_VIEW ni_jpeg_bit_reader {
  const uint8_t *NI_COUNT(size) data;
  size_t size;
  size_t byte_pos;
  uint32_t bitbuf;
  unsigned bitcount;
  int saw_marker;
  uint32_t value;
  uint8_t sym;
} ni_jpeg_bit_reader;

int ni_jpeg_br_fill(ni_jpeg_bit_reader *br, unsigned need);
int ni_jpeg_br_get_bits(ni_jpeg_bit_reader *br, unsigned bits);
int ni_jpeg_decode_huffman(ni_jpeg_bit_reader *br, const ni_jpeg_info *info, int tbl_idx);
void ni_jpeg_idct_block(const int16_t *NI_COUNT(64) in, uint8_t *NI_COUNT(64) out,
                        int64_t *NI_COUNT(64) tmp);
int ni_jpeg_extend(uint32_t v, unsigned bits);
int ni_jpeg_header(const uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(size) bytes, size_t size,
                   ni_jpeg_info *NI_NULLABLE info);
int ni_jpeg_zigzag(int k);
/* Initialize br->data and br->size to the input span before each call.
 * The decoder narrows that view to the entropy-coded segment. */
int ni_jpeg_decode_into(const uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(size) bytes, size_t size,
                        const ni_jpeg_info *NI_NULLABLE info,
                        uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(out_cap) out, size_t out_cap,
                        int16_t *NI_NULLABLE NI_COUNT_OR_NULL(768) block,
                        uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(768) decoded,
                        int64_t *NI_NULLABLE NI_COUNT_OR_NULL(64) idct_tmp,
                        ni_jpeg_bit_reader *br);
uint32_t ni_png_crc32(const uint8_t *NI_COUNT(n) data, size_t n);
int ni_png_header(const uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(size) bytes, size_t size,
                  ni_png_info *NI_NULLABLE info);
int ni_png_unfilter_row(uint8_t *NI_COUNT(row_off + rowbytes) raw, size_t row_off,
                        size_t prev_off, int has_prev, size_t rowbytes, size_t bpp,
                        uint8_t filter);
int ni_png_decode_raw_into(const uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(bytes_size) bytes,
                           uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(raw_len) raw, size_t raw_len,
                           const ni_png_info *NI_NULLABLE info,
                           uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(out_cap) out, size_t out_cap,
                           size_t bytes_size);
int ni_png_idat_count(const uint8_t *NI_COUNT(size) bytes, size_t size,
                      size_t *count);
int ni_png_collect_idat(const uint8_t *NI_COUNT(size) bytes, size_t size,
                        ni_span *NI_COUNT(span_cap) spans, size_t span_cap,
                        size_t *span_count);

int ni_inflate_bits(ni_inflate_scratch *s,
                    const uint8_t *NI_COUNT(input_size) input,
                    size_t input_size, unsigned need, uint32_t *out);
int ni_inflate_build(ni_inflate_scratch *s,
                     uint16_t *NI_COUNT(16) counts,
                     uint16_t *NI_COUNT(n) symbols, size_t start, size_t n);
int ni_inflate_decode(ni_inflate_scratch *s,
                      const uint8_t *NI_COUNT(input_size) input,
                      size_t input_size, const uint16_t *NI_COUNT(16) counts,
                      const uint16_t *NI_COUNT(symbol_cap) symbols,
                      size_t symbol_cap, int *sym);
int ni_inflate_raw(const uint8_t *NI_COUNT(input_size) input, size_t input_size,
                   uint8_t *NI_COUNT(out_cap) out, size_t out_cap,
                   size_t *out_written, ni_inflate_scratch *s);
uint32_t ni_adler32(const uint8_t *NI_COUNT(size) data, size_t size);
int ni_inflate_zlib(const uint8_t *NI_COUNT(input_size) input, size_t input_size,
                    uint8_t *NI_COUNT(out_cap) out, size_t out_cap,
                    size_t *out_written, ni_inflate_scratch *s);

int ni_deflate_put_bits(ni_deflate_scratch *s, uint8_t *NI_COUNT(out_cap) out,
                        size_t out_cap, uint32_t value, unsigned count);
int ni_deflate_put_code(ni_deflate_scratch *s, uint8_t *NI_COUNT(out_cap) out,
                        size_t out_cap, uint32_t code, unsigned len);
int ni_deflate_literal(ni_deflate_scratch *s, uint8_t *NI_COUNT(out_cap) out,
                       size_t out_cap, int sym);
int ni_deflate_match(ni_deflate_scratch *s, uint8_t *NI_COUNT(out_cap) out,
                     size_t out_cap, int len, int dist);
int ni_deflate_raw(const uint8_t *NI_COUNT(n) in, size_t n,
                   uint8_t *NI_COUNT(out_cap) out, size_t out_cap,
                   size_t *out_written, ni_deflate_scratch *s);
int ni_deflate_zlib(const uint8_t *NI_COUNT(n) in, size_t n,
                    uint8_t *NI_COUNT(out_cap) out, size_t out_cap,
                    size_t *out_written, ni_deflate_scratch *s);

#ifdef __cplusplus
}
#endif

#endif
