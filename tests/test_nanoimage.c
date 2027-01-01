#include "nanoimage_bmp.h"
#include "nanoimage_gif.h"
#include "nanoimage_jpeg.h"
#include "nanoimage_png.h"
#include "nanoimage_tga.h"
#include "nanoimage_zlib.h"

#include "../src/nanoimage_core.h"
#include "../src/nanoimage_load_core.h"

#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <zlib.h>

#define CHECK(cond, msg)                                           \
  do {                                                             \
    if (!(cond)) {                                                 \
      fprintf(stderr, "FAIL: %s (line %d)\\n", msg, __LINE__); \
      return 1;                                                    \
    }                                                              \
  } while (0)

static int test_zlib_stored(void) {
  static const unsigned char compressed[] = {
      0x78, 0x01, 0x01, 0x05, 0x00, 0xfa, 0xff, 0x68,
      0x65, 0x6c, 0x6c, 0x6f, 0x06, 0x2c, 0x02, 0x15};
  unsigned char out[16];
  size_t written = 0;
  char err[128] = {0};

  CHECK(ni_zlib_inflate_stored(compressed, sizeof(compressed), out, sizeof(out),
                               &written, err, sizeof(err)),
        err);
  CHECK(written == 5u, "zlib output size");
  CHECK(memcmp(out, "hello", 5u) == 0, "zlib output content");
  return 0;
}

static int test_zlib_rejects_oversized_lengths(void) {
  static const unsigned char compressed[] = {
      0x78, 0x01, 0x01, 0x05, 0x00, 0xfa, 0xff, 0x68,
      0x65, 0x6c, 0x6c, 0x6f, 0x06, 0x2c, 0x02, 0x15};
  unsigned char out[16];
  size_t written = 123u;
  char err[128] = {0};

  CHECK(!ni_zlib_inflate_stored(compressed, (size_t)UINT_MAX + 1u, out,
                                sizeof(out), &written, err, sizeof(err)),
        "zlib must reject oversized input length");
  CHECK(strstr(err, "32-bit limit") != NULL, "oversized input error");
  CHECK(written == 0u, "oversized input must not report output");

  written = 123u;
  err[0] = '\0';
  CHECK(!ni_zlib_inflate_stored(compressed, sizeof(compressed), out,
                                (size_t)UINT_MAX + 1u, &written, err,
                                sizeof(err)),
        "zlib must reject oversized output length");
  CHECK(strstr(err, "32-bit limit") != NULL, "oversized output error");
  CHECK(written == 0u, "oversized output must not report output");
  return 0;
}

static int test_bmp_rgb24(void) {
  static const unsigned char bmp[] = {
      0x42, 0x4d, 0x3a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x36, 0x00,
      0x00, 0x00, 0x28, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00,
      0x00, 0x00, 0x01, 0x00, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0x00};
  ni_image image;
  char err[128] = {0};

  CHECK(ni_load_bmp_from_memory(bmp, sizeof(bmp), &image, err, sizeof(err)), err);
  CHECK(image.width == 1u && image.height == 1u, "bmp dimensions");
  CHECK(image.channels == 3u && image.bit_depth == 8u, "bmp format");
  CHECK(image.data[0] == 255u && image.data[1] == 0u && image.data[2] == 0u,
        "bmp pixel");
  ni_image_free(&image);
  return 0;
}

static int test_tga_rgb24(void) {
  static const unsigned char tga[] = {
      0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x01, 0x00, 0x01, 0x00, 0x18, 0x00, 0x00, 0x00, 0xff};
  ni_image image;
  char err[128] = {0};

  CHECK(ni_load_tga_from_memory(tga, sizeof(tga), &image, err, sizeof(err)), err);
  CHECK(image.width == 1u && image.height == 1u, "tga dimensions");
  CHECK(image.channels == 3u && image.bit_depth == 8u, "tga format");
  CHECK(image.data[0] == 255u && image.data[1] == 0u && image.data[2] == 0u,
        "tga pixel");
  ni_image_free(&image);
  return 0;
}

static int test_gif_indexed(void) {
  static const unsigned char gif[] = {
      0x47, 0x49, 0x46, 0x38, 0x39, 0x61, 0x01, 0x00, 0x01, 0x00, 0x80, 0x00,
      0x00, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x2c, 0x00, 0x00, 0x00, 0x00,
      0x01, 0x00, 0x01, 0x00, 0x00, 0x02, 0x02, 0x44, 0x01, 0x00, 0x3b};
  ni_image image;
  char err[128] = {0};

  CHECK(ni_load_gif_from_memory(gif, sizeof(gif), &image, err, sizeof(err)), err);
  CHECK(image.width == 1u && image.height == 1u, "gif dimensions");
  CHECK(image.channels == 4u && image.bit_depth == 8u, "gif format");
  CHECK(image.data[0] == 255u && image.data[1] == 0u && image.data[2] == 0u &&
            image.data[3] == 255u,
        "gif pixel");
  ni_image_free(&image);
  return 0;
}

static int test_png_rgba8(void) {
  static const unsigned char png[] = {
      0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00,
      0x0d, 0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
      0x00, 0x01, 0x08, 0x06, 0x00, 0x00, 0x00, 0x1f, 0x15, 0xc4, 0x89,
      0x00, 0x00, 0x00, 0x10, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01, 0x01,
      0x05, 0x00, 0xfa, 0xff, 0x00, 0xff, 0x00, 0x00, 0xff, 0x05, 0x00,
      0x01, 0xff, 0xfa, 0x5c, 0x88, 0xd1, 0x00, 0x00, 0x00, 0x00, 0x49,
      0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82};
  ni_image image;
  char err[128] = {0};

  CHECK(ni_load_png_from_memory(png, sizeof(png), &image, err, sizeof(err)), err);
  CHECK(image.width == 1u, "png width");
  CHECK(image.height == 1u, "png height");
  CHECK(image.channels == 4u, "png channels");
  CHECK(image.bit_depth == 8u, "png bit depth");
  CHECK(image.data_size == 4u, "png pixel size");
  CHECK(image.data[0] == 255u && image.data[1] == 0u && image.data[2] == 0u &&
            image.data[3] == 255u,
        "png pixel value");
  ni_image_free(&image);
  return 0;
}

static int test_png_split_idat(void) {
  static const unsigned char png[] = {
      0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00,
      0x0d, 0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
      0x00, 0x01, 0x08, 0x06, 0x00, 0x00, 0x00, 0x1f, 0x15, 0xc4, 0x89,
      0x00, 0x00, 0x00, 0x08, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01, 0x01,
      0x05, 0x00, 0xfa, 0xff, 0x00, 0x1f, 0x41, 0x8b, 0xb7, 0x00, 0x00,
      0x00, 0x08, 0x49, 0x44, 0x41, 0x54, 0xff, 0x00, 0x00, 0xff, 0x05,
      0x00, 0x01, 0xff, 0x01, 0xa0, 0xb2, 0x13, 0x00, 0x00, 0x00, 0x00,
      0x49, 0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82};
  ni_image image;
  char err[128] = {0};

  CHECK(ni_load_png_from_memory(png, sizeof(png), &image, err, sizeof(err)), err);
  CHECK(image.width == 1u && image.height == 1u, "split-idat png dimensions");
  CHECK(image.channels == 4u && image.bit_depth == 8u, "split-idat png format");
  CHECK(image.data_size == 4u, "split-idat png pixel size");
  CHECK(image.data[0] == 255u && image.data[1] == 0u && image.data[2] == 0u &&
            image.data[3] == 255u,
        "split-idat png pixel value");
  ni_image_free(&image);
  {
    ni_image_info info;
    uint8_t storage[257];
    uint8_t out[4];
    CHECK(ni_png_info_read(png, sizeof(png), &info) == NI_PNG_OK,
          "split-idat scratch query");
    CHECK(info.scratch_size > 0u && info.scratch_size < sizeof(storage),
          "split-idat scratch size");
    CHECK(ni_png_decode(png, sizeof(png), &info, out, sizeof(out), storage + 1,
                        info.scratch_size - 1u) == NI_ERR_SCRATCH_TOO_SMALL,
          "split-idat short scratch");
    CHECK(ni_png_decode(png, sizeof(png), &info, out, sizeof(out), storage + 1,
                        info.scratch_size) == NI_PNG_OK,
          "split-idat exact unaligned scratch");
    CHECK(out[0] == 255u && out[1] == 0u && out[2] == 0u && out[3] == 255u,
          "split-idat two-phase pixel");
  }
  return 0;
}

static int test_write_png_roundtrip(void) {
  static uint8_t pixel[] = {255u, 0u, 0u, 255u};
  ni_image src = {1u, 1u, 4u, 8u, sizeof(pixel), pixel};
  ni_buffer out;
  ni_image image;
  char err[128] = {0};

  CHECK(ni_write_png_to_memory(&src, &out, err, sizeof(err)), err);
  CHECK(ni_load_png_from_memory(out.data, out.size, &image, err, sizeof(err)), err);
  CHECK(image.width == 1u && image.height == 1u, "written png dimensions");
  CHECK(image.channels == 4u && image.bit_depth == 8u, "written png format");
  CHECK(image.data[0] == 255u && image.data[1] == 0u && image.data[2] == 0u &&
            image.data[3] == 255u,
        "written png pixel");
  ni_image_free(&image);
  ni_buffer_free(&out);
  return 0;
}

typedef struct {
  uint8_t *data;
  size_t size;
  size_t capacity;
} test_write_buffer;

static int test_write_callback(const uint8_t *data, size_t size, void *user_data) {
  test_write_buffer *buffer = (test_write_buffer *)user_data;
  uint8_t *new_data;
  size_t new_capacity = buffer->capacity;

  while (new_capacity < (buffer->size + size)) {
    new_capacity = (new_capacity == 0u) ? 256u : new_capacity * 2u;
  }

  new_data = (uint8_t *)realloc(buffer->data, new_capacity);
  if (new_data == NULL) {
    return 0;
  }
  buffer->data = new_data;
  buffer->capacity = new_capacity;
  memcpy(buffer->data + buffer->size, data, size);
  buffer->size += size;
  return 1;
}

static int test_write_png_callback_roundtrip(void) {
  static uint8_t pixel[] = {255u, 0u, 0u, 255u};
  ni_image src = {1u, 1u, 4u, 8u, sizeof(pixel), pixel};
  test_write_buffer out = {NULL, 0u, 0u};
  ni_image image;
  char err[128] = {0};

  CHECK(ni_write_png(&src, test_write_callback, &out, err, sizeof(err)), err);
  CHECK(ni_load_png_from_memory(out.data, out.size, &image, err, sizeof(err)), err);
  CHECK(image.width == 1u && image.height == 1u, "callback png dimensions");
  CHECK(image.channels == 4u && image.bit_depth == 8u, "callback png format");
  CHECK(image.data[0] == 255u && image.data[1] == 0u && image.data[2] == 0u &&
            image.data[3] == 255u,
        "callback png pixel");
  ni_image_free(&image);
  free(out.data);
  return 0;
}

typedef struct {
  const uint8_t *rows;
  size_t row_stride;
  int fail_at_row;
} test_row_source;

static int test_png_row_source(uint32_t y, uint8_t *dst, size_t dst_size,
                               void *user_data) {
  const test_row_source *source = (const test_row_source *)user_data;
  if ((source->fail_at_row >= 0) && ((uint32_t)source->fail_at_row == y)) {
    return 0;
  }
  memcpy(dst, source->rows + (size_t)y * source->row_stride, dst_size);
  return 1;
}

typedef struct {
  uint8_t rows[16];
  size_t row_stride;
  uint32_t rows_seen;
} test_row_sink;

static int test_png_row_sink(const ni_image_info *info, uint32_t y,
                             const uint8_t *src, size_t src_size,
                             void *user_data) {
  test_row_sink *sink = (test_row_sink *)user_data;
  if ((info->width != 2u) || (info->height != 2u) ||
      (info->channels != 4u) || (info->bit_depth != 8u) ||
      (src_size != sink->row_stride)) {
    return 0;
  }
  memcpy(sink->rows + (size_t)y * sink->row_stride, src, src_size);
  sink->rows_seen++;
  return 1;
}

static int test_write_png_rows_roundtrip(void) {
  static const uint8_t pixels[] = {
      255u, 0u,   0u,   255u, 0u,   255u, 0u,   255u,
      0u,   0u,   255u, 255u, 255u, 255u, 255u, 255u};
  ni_image_info info = {2u, 2u, 4u, 8u, 8u, 16u, 0u};
  test_row_source source = {pixels, 8u, -1};
  ni_buffer out;
  ni_image image;
  char err[128] = {0};

  CHECK(ni_write_png_rows_to_memory(&info, test_png_row_source, &source, NULL,
                                    &out, err, sizeof(err)),
        err);
  CHECK(ni_load_png_from_memory(out.data, out.size, &image, err, sizeof(err)),
        err);
  CHECK(image.width == 2u && image.height == 2u, "row png dimensions");
  CHECK(image.channels == 4u && image.bit_depth == 8u, "row png format");
  CHECK(memcmp(image.data, pixels, sizeof(pixels)) == 0, "row png pixels");
  ni_image_free(&image);
  ni_buffer_free(&out);
  return 0;
}

static int test_png_rows_callback_decode(void) {
  static const uint8_t pixels[] = {
      255u, 0u,   0u,   255u, 0u,   255u, 0u,   255u,
      0u,   0u,   255u, 255u, 255u, 255u, 255u, 255u};
  ni_image src = {2u, 2u, 4u, 8u, sizeof(pixels), (uint8_t *)pixels};
  ni_buffer out;
  test_row_sink sink;
  char err[128] = {0};

  memset(&sink, 0, sizeof(sink));
  sink.row_stride = 8u;
  CHECK(ni_write_png_to_memory(&src, &out, err, sizeof(err)), err);
  CHECK(ni_load_png_rows_from_memory(out.data, out.size, test_png_row_sink,
                                    &sink, err, sizeof(err)),
        err);
  CHECK(sink.rows_seen == 2u, "row decode count");
  CHECK(memcmp(sink.rows, pixels, sizeof(pixels)) == 0, "row decode pixels");
  ni_buffer_free(&out);
  return 0;
}

static int test_write_png_fast_roundtrip(void) {
  static uint8_t pixels[] = {
      10u,  20u,  30u,  255u, 40u,  50u,  60u,  255u,
      20u,  25u,  35u,  255u, 45u,  65u,  75u,  255u};
  ni_png_write_options options = {NI_PNG_WRITE_FAST | NI_PNG_WRITE_REQUIRE_FAST,
                                  -1};
  ni_image src = {2u, 2u, 4u, 8u, sizeof(pixels), pixels};
  ni_buffer out;
  ni_image image;
  char err[128] = {0};

  CHECK(ni_write_png_to_memory_ex(&src, &options, &out, err, sizeof(err)), err);
  CHECK(ni_load_png_from_memory(out.data, out.size, &image, err, sizeof(err)),
        err);
  CHECK(image.width == 2u && image.height == 2u, "fast png dimensions");
  CHECK(image.channels == 4u && image.bit_depth == 8u, "fast png format");
  CHECK(memcmp(image.data, pixels, sizeof(pixels)) == 0, "fast png pixels");
  ni_image_free(&image);
  ni_buffer_free(&out);
  return 0;
}

static int test_write_png_rows_failure(void) {
  static const uint8_t pixels[] = {
      255u, 0u, 0u, 255u, 0u, 255u, 0u, 255u,
      0u, 0u, 255u, 255u, 255u, 255u, 255u, 255u};
  ni_image_info info = {2u, 2u, 4u, 8u, 8u, 16u, 0u};
  test_row_source source = {pixels, 8u, 1};
  ni_buffer out;
  char err[128] = {0};

  CHECK(!ni_write_png_rows_to_memory(&info, test_png_row_source, &source, NULL,
                                     &out, err, sizeof(err)),
        "row callback failure must fail");
  CHECK(strstr(err, "row callback failed") != NULL, "row failure error");
  return 0;
}

static int test_write_bmp_roundtrip(void) {
  static uint8_t pixel[] = {255u, 0u, 0u};
  ni_image src = {1u, 1u, 3u, 8u, sizeof(pixel), pixel};
  ni_buffer out;
  ni_image image;
  char err[128] = {0};

  CHECK(ni_write_bmp_to_memory(&src, &out, err, sizeof(err)), err);
  CHECK(ni_load_bmp_from_memory(out.data, out.size, &image, err, sizeof(err)), err);
  CHECK(image.width == 1u && image.height == 1u, "written bmp dimensions");
  CHECK(image.channels == 3u && image.bit_depth == 8u, "written bmp format");
  CHECK(image.data[0] == 255u && image.data[1] == 0u && image.data[2] == 0u,
        "written bmp pixel");
  ni_image_free(&image);
  ni_buffer_free(&out);
  return 0;
}

static int test_write_tga_roundtrip(void) {
  static uint8_t pixel[] = {255u, 0u, 0u, 255u};
  ni_image src = {1u, 1u, 4u, 8u, sizeof(pixel), pixel};
  ni_buffer out;
  ni_image image;
  char err[128] = {0};

  CHECK(ni_write_tga_to_memory(&src, &out, err, sizeof(err)), err);
  CHECK(ni_load_tga_from_memory(out.data, out.size, &image, err, sizeof(err)), err);
  CHECK(image.width == 1u && image.height == 1u, "written tga dimensions");
  CHECK(image.channels == 4u && image.bit_depth == 8u, "written tga format");
  CHECK(image.data[0] == 255u && image.data[1] == 0u && image.data[2] == 0u &&
            image.data[3] == 255u,
        "written tga pixel");
  ni_image_free(&image);
  ni_buffer_free(&out);
  return 0;
}

static int test_write_gif_roundtrip(void) {
  static uint8_t pixel[] = {255u, 0u, 0u, 255u};
  ni_image src = {1u, 1u, 4u, 8u, sizeof(pixel), pixel};
  ni_buffer out;
  ni_image image;
  char err[128] = {0};

  CHECK(ni_write_gif_to_memory(&src, &out, err, sizeof(err)), err);
  CHECK(ni_load_gif_from_memory(out.data, out.size, &image, err, sizeof(err)), err);
  CHECK(image.width == 1u && image.height == 1u, "written gif dimensions");
  CHECK(image.channels == 4u && image.bit_depth == 8u, "written gif format");
  CHECK(image.data[0] == 255u && image.data[1] == 0u && image.data[2] == 0u &&
            image.data[3] == 255u,
        "written gif pixel");
  ni_image_free(&image);
  ni_buffer_free(&out);
  return 0;
}

static int test_write_jpeg_roundtrip(void) {
  static uint8_t pixels[8u * 8u * 3u];
  ni_image src = {8u, 8u, 3u, 8u, sizeof(pixels), pixels};
  ni_jpeg_write_options options = {95};
  ni_buffer out;
  ni_image image;
  char err[128] = {0};
  size_t i;

  for (i = 0u; i < sizeof(pixels); i += 3u) {
    pixels[i + 0u] = 255u;
    pixels[i + 1u] = 0u;
    pixels[i + 2u] = 0u;
  }

  CHECK(ni_write_jpeg_to_memory(&src, &options, &out, err, sizeof(err)), err);
  CHECK(ni_load_jpeg_from_memory(out.data, out.size, &image, err, sizeof(err)), err);
  CHECK(image.width == 8u && image.height == 8u, "written jpeg dimensions");
  CHECK(image.channels == 3u && image.bit_depth == 8u, "written jpeg format");
  CHECK(image.data[0] >= 180u && image.data[1] <= 80u && image.data[2] <= 80u,
        "written jpeg pixel range");
  ni_image_free(&image);
  ni_buffer_free(&out);
  return 0;
}

static int test_write_jpeg_rejects_invalid_quality(void) {
  static uint8_t pixel[] = {255u, 0u, 0u};
  ni_image src = {1u, 1u, 3u, 8u, sizeof(pixel), pixel};
  ni_jpeg_write_options options = {0};
  ni_buffer out;
  char err[128] = {0};

  CHECK(!ni_write_jpeg_to_memory(&src, &options, &out, err, sizeof(err)),
        "jpeg writer must reject invalid quality");
  return 0;
}

static int test_png_rejects_bad_crc(void) {
  static const unsigned char png_bad_crc[] = {
      0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00,
      0x0d, 0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
      0x00, 0x01, 0x08, 0x06, 0x00, 0x00, 0x00, 0x1f, 0x15, 0xc4, 0x88,
      0x00, 0x00, 0x00, 0x10, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01, 0x01,
      0x05, 0x00, 0xfa, 0xff, 0x00, 0xff, 0x00, 0x00, 0xff, 0x05, 0x00,
      0x01, 0xff, 0xfa, 0x5c, 0x88, 0xd1, 0x00, 0x00, 0x00, 0x00, 0x49,
      0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82};
  ni_image image;
  char err[128] = {0};

  CHECK(!ni_load_png_from_memory(png_bad_crc, sizeof(png_bad_crc), &image, err,
                                 sizeof(err)),
        "png bad crc must fail");
  return 0;
}

static int test_png_rejects_duplicate_plte(void) {
  static const unsigned char png[] = {
      0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d,
      0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01,
      0x08, 0x03, 0x00, 0x00, 0x00, 0x28, 0xcb, 0x34, 0xbb, 0x00, 0x00, 0x00,
      0x03, 0x50, 0x4c, 0x54, 0x45, 0x00, 0x00, 0x00, 0xa7, 0x7a, 0x3d, 0xda,
      0x00, 0x00, 0x00, 0x03, 0x50, 0x4c, 0x54, 0x45, 0x00, 0x00, 0x00, 0xa7,
      0x7a, 0x3d, 0xda, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x44, 0x41, 0x54, 0x78,
      0x01, 0x01, 0x02, 0x00, 0xfd, 0xff, 0x00, 0x00, 0x00, 0x02, 0x00, 0x01,
      0x7e, 0x05, 0x0d, 0xd2, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44,
      0xae, 0x42, 0x60, 0x82};
  ni_image image;
  char err[128] = {0};

  CHECK(!ni_load_png_from_memory(png, sizeof(png), &image, err, sizeof(err)),
        "png duplicate PLTE must fail");
  CHECK(strstr(err, "invalid PLTE chunk") != NULL, "png duplicate PLTE error");
  return 0;
}

static int test_png_rejects_plte_after_idat(void) {
  static const unsigned char png[] = {
      0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d,
      0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01,
      0x08, 0x03, 0x00, 0x00, 0x00, 0x28, 0xcb, 0x34, 0xbb, 0x00, 0x00, 0x00,
      0x0d, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01, 0x01, 0x02, 0x00, 0xfd, 0xff,
      0x00, 0x00, 0x00, 0x02, 0x00, 0x01, 0x7e, 0x05, 0x0d, 0xd2, 0x00, 0x00,
      0x00, 0x03, 0x50, 0x4c, 0x54, 0x45, 0x00, 0x00, 0x00, 0xa7, 0x7a, 0x3d,
      0xda, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae, 0x42, 0x60,
      0x82};
  ni_image image;
  char err[128] = {0};

  CHECK(!ni_load_png_from_memory(png, sizeof(png), &image, err, sizeof(err)),
        "png PLTE after IDAT must fail");
  CHECK(strstr(err, "invalid PLTE chunk") != NULL,
        "png PLTE-after-IDAT error");
  return 0;
}

static int test_png_rejects_palette_exceeding_bit_depth(void) {
  static const unsigned char png[] = {
      0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d,
      0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01,
      0x01, 0x03, 0x00, 0x00, 0x00, 0x25, 0xdb, 0x56, 0xca, 0x00, 0x00, 0x00,
      0x09, 0x50, 0x4c, 0x54, 0x45, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0x80,
      0x80, 0x80, 0x44, 0xc8, 0x83, 0x9a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x44,
      0x41, 0x54, 0x78, 0x01, 0x01, 0x02, 0x00, 0xfd, 0xff, 0x00, 0x00, 0x00,
      0x02, 0x00, 0x01, 0x7e, 0x05, 0x0d, 0xd2, 0x00, 0x00, 0x00, 0x00, 0x49,
      0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82};
  ni_image image;
  char err[128] = {0};

  CHECK(!ni_load_png_from_memory(png, sizeof(png), &image, err, sizeof(err)),
        "png oversized indexed palette must fail");
  CHECK(strstr(err, "palette exceeds bit depth") != NULL,
        "png indexed palette depth error");
  return 0;
}

static int test_jpeg_grayscale(void) {
  static const unsigned char jpeg[] = {
      0xff, 0xd8, 0xff, 0xdb, 0x00, 0x43, 0x00, 0x01, 0x01, 0x01, 0x01,
      0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
      0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
      0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
      0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
      0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
      0x01, 0x01, 0x01, 0x01, 0x01, 0xff, 0xc0, 0x00, 0x0b, 0x08, 0x00,
      0x01, 0x00, 0x01, 0x01, 0x01, 0x11, 0x00, 0xff, 0xc4, 0x00, 0x14,
      0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0xc4, 0x00, 0x14,
      0x10, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0xda, 0x00, 0x08,
      0x01, 0x01, 0x00, 0x00, 0x3f, 0x00, 0x3f, 0xff, 0xd9};
  ni_image image;
  char err[128] = {0};

  CHECK(ni_load_jpeg_from_memory(jpeg, sizeof(jpeg), &image, err, sizeof(err)),
        err);
  CHECK(image.width == 1u, "jpeg width");
  CHECK(image.height == 1u, "jpeg height");
  CHECK(image.channels == 1u, "jpeg channels");
  CHECK(image.bit_depth == 8u, "jpeg bit depth");
  CHECK(image.data_size == 1u, "jpeg pixel size");
  CHECK(image.data[0] >= 120u && image.data[0] <= 136u,
        "jpeg grayscale pixel range");
  ni_image_free(&image);
  return 0;
}

static int test_jpeg_color_420(void) {
  static const unsigned char jpeg[] = {
      0xff, 0xd8, 0xff, 0xe0, 0x00, 0x10, 0x4a, 0x46, 0x49, 0x46, 0x00, 0x01,
      0x01, 0x00, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0xff, 0xdb, 0x00, 0x43,
      0x00, 0x03, 0x02, 0x02, 0x03, 0x02, 0x02, 0x03, 0x03, 0x03, 0x03, 0x04,
      0x03, 0x03, 0x04, 0x05, 0x08, 0x05, 0x05, 0x04, 0x04, 0x05, 0x0a, 0x07,
      0x07, 0x06, 0x08, 0x0c, 0x0a, 0x0c, 0x0c, 0x0b, 0x0a, 0x0b, 0x0b, 0x0d,
      0x0e, 0x12, 0x10, 0x0d, 0x0e, 0x11, 0x0e, 0x0b, 0x0b, 0x10, 0x16, 0x10,
      0x11, 0x13, 0x14, 0x15, 0x15, 0x15, 0x0c, 0x0f, 0x17, 0x18, 0x16, 0x14,
      0x18, 0x12, 0x14, 0x15, 0x14, 0xff, 0xdb, 0x00, 0x43, 0x01, 0x03, 0x04,
      0x04, 0x05, 0x04, 0x05, 0x09, 0x05, 0x05, 0x09, 0x14, 0x0d, 0x0b, 0x0d,
      0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14,
      0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14,
      0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14,
      0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14, 0x14,
      0x14, 0x14, 0xff, 0xc0, 0x00, 0x11, 0x08, 0x00, 0x04, 0x00, 0x04, 0x03,
      0x01, 0x22, 0x00, 0x02, 0x11, 0x01, 0x03, 0x11, 0x01, 0xff, 0xc4, 0x00,
      0x1f, 0x00, 0x00, 0x01, 0x05, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x02, 0x03, 0x04, 0x05,
      0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0xff, 0xc4, 0x00, 0xb5, 0x10, 0x00,
      0x02, 0x01, 0x03, 0x03, 0x02, 0x04, 0x03, 0x05, 0x05, 0x04, 0x04, 0x00,
      0x00, 0x01, 0x7d, 0x01, 0x02, 0x03, 0x00, 0x04, 0x11, 0x05, 0x12, 0x21,
      0x31, 0x41, 0x06, 0x13, 0x51, 0x61, 0x07, 0x22, 0x71, 0x14, 0x32, 0x81,
      0x91, 0xa1, 0x08, 0x23, 0x42, 0xb1, 0xc1, 0x15, 0x52, 0xd1, 0xf0, 0x24,
      0x33, 0x62, 0x72, 0x82, 0x09, 0x0a, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x25,
      0x26, 0x27, 0x28, 0x29, 0x2a, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a,
      0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x53, 0x54, 0x55, 0x56,
      0x57, 0x58, 0x59, 0x5a, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6a,
      0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a, 0x83, 0x84, 0x85, 0x86,
      0x87, 0x88, 0x89, 0x8a, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99,
      0x9a, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xb2, 0xb3,
      0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6,
      0xc7, 0xc8, 0xc9, 0xca, 0xd2, 0xd3, 0xd4, 0xd5, 0xd6, 0xd7, 0xd8, 0xd9,
      0xda, 0xe1, 0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea, 0xf1,
      0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9, 0xfa, 0xff, 0xc4, 0x00,
      0x1f, 0x01, 0x00, 0x03, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
      0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x02, 0x03, 0x04, 0x05,
      0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0xff, 0xc4, 0x00, 0xb5, 0x11, 0x00,
      0x02, 0x01, 0x02, 0x04, 0x04, 0x03, 0x04, 0x07, 0x05, 0x04, 0x04, 0x00,
      0x01, 0x02, 0x77, 0x00, 0x01, 0x02, 0x03, 0x11, 0x04, 0x05, 0x21, 0x31,
      0x06, 0x12, 0x41, 0x51, 0x07, 0x61, 0x71, 0x13, 0x22, 0x32, 0x81, 0x08,
      0x14, 0x42, 0x91, 0xa1, 0xb1, 0xc1, 0x09, 0x23, 0x33, 0x52, 0xf0, 0x15,
      0x62, 0x72, 0xd1, 0x0a, 0x16, 0x24, 0x34, 0xe1, 0x25, 0xf1, 0x17, 0x18,
      0x19, 0x1a, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x35, 0x36, 0x37, 0x38, 0x39,
      0x3a, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x53, 0x54, 0x55,
      0x56, 0x57, 0x58, 0x59, 0x5a, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69,
      0x6a, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a, 0x82, 0x83, 0x84,
      0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97,
      0x98, 0x99, 0x9a, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa,
      0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba, 0xc2, 0xc3, 0xc4,
      0xc5, 0xc6, 0xc7, 0xc8, 0xc9, 0xca, 0xd2, 0xd3, 0xd4, 0xd5, 0xd6, 0xd7,
      0xd8, 0xd9, 0xda, 0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea,
      0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9, 0xfa, 0xff, 0xda, 0x00,
      0x0c, 0x03, 0x01, 0x00, 0x02, 0x11, 0x03, 0x11, 0x00, 0x3f, 0x00, 0xc2,
      0xfd, 0x9d, 0x3f, 0x68, 0xad, 0x7b, 0x43, 0xf8, 0x65, 0x65, 0x1f, 0xf6,
      0x5e, 0x97, 0x75, 0x73, 0x2b, 0x07, 0x9e, 0xef, 0x7d, 0xdd, 0xab, 0xce,
      0xcb, 0x1a, 0x46, 0xac, 0xeb, 0x6f, 0x3c, 0x51, 0x96, 0x09, 0x1a, 0x2e,
      0x42, 0x03, 0x84, 0x19, 0xce, 0x28, 0xa2, 0x8a, 0xe3, 0xc4, 0x70, 0xfe,
      0x4f, 0x8b, 0xab, 0x2a, 0xf8, 0x8c, 0x1d, 0x39, 0xce, 0x5a, 0xb6, 0xe9,
      0xc1, 0xb7, 0xea, 0xdc, 0x7c, 0x92, 0xf4, 0x49, 0x6c, 0x92, 0x08, 0x66,
      0x18, 0xba, 0x71, 0xe5, 0x85, 0x59, 0x25, 0xeb, 0xdd, 0xb6, 0xfa, 0x77,
      0x6d, 0xfa, 0xb7, 0xdc, 0xff, 0xd9};
  ni_image image;
  char err[128] = {0};

  CHECK(ni_load_jpeg_from_memory(jpeg, sizeof(jpeg), &image, err, sizeof(err)),
        err);
  CHECK(image.width == 4u, "jpeg color width");
  CHECK(image.height == 4u, "jpeg color height");
  CHECK(image.channels == 3u, "jpeg color channels");
  CHECK(image.bit_depth == 8u, "jpeg color bit depth");
  CHECK(image.data_size == 48u, "jpeg color pixel size");
  ni_image_free(&image);
  return 0;
}

static int test_jpeg_missing_scan(void) {
  /* APP1, COM, fill and EOI. Each prefix ends before a scan. */
  static const uint8_t data[] = {0xff, 0xd8, 0xff, 0xe1, 0, 3, 42,
                                 0xff, 0xfe, 0, 2, 0xff, 0xff, 0xd9};
  size_t n;
  for (n = 11; n <= sizeof(data); ++n) {
    ni_jpeg_info meta = {0}, load = {0};
    ni_image_info info;
    ni_jpeg_bit_reader br = {0};
    int16_t block[768] = {0};
    int64_t tmp[64];
    uint8_t decoded[768] = {0}, out[1] = {77};
    unsigned char before[sizeof(info)];
    memset(&info, 0, sizeof(info));
    memcpy(before, &info, sizeof(info));
    br.data = data;
    br.size = n;
    CHECK(ni_jpeg_info_core(data, n, &meta, &info, 0) == NI_JPEG_ERR_NO_SCAN,
          "JPEG info missing scan");
    CHECK(memcmp(before, &info, sizeof(info)) == 0, "JPEG metadata unchanged");
    CHECK(ni_jpeg_load_core(data, n, &load, out, sizeof(out), block, decoded,
                            tmp, &br) == NI_JPEG_ERR_NO_SCAN,
          "JPEG load missing scan");
    CHECK(out[0] == 77, "JPEG pixels unchanged");
  }
  return 0;
}

static int test_jpeg_rejects_oversized_dht(void) {
  static const unsigned char jpeg[] = {
      0xff, 0xd8, 0xff, 0xc4, 0x01, 0x14, 0x00, 0xff, 0x02, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0xff, 0xd9};
  ni_image image;
  char err[128] = {0};

  CHECK(!ni_load_jpeg_from_memory(jpeg, sizeof(jpeg), &image, err, sizeof(err)),
        "jpeg must reject oversized DHT symbol count");
  return 0;
}

static void *test_malloc(size_t size, void *user_data) {
  if (user_data != NULL) {
    size_t *alloc_count = (size_t *)user_data;
    (*alloc_count)++;
  }
  return malloc(size);
}

static void *test_realloc(void *ptr, size_t size, void *user_data) {
  if (user_data != NULL) {
    size_t *alloc_count = (size_t *)user_data;
    (*alloc_count)++;
  }
  return realloc(ptr, size);
}

static void test_free(void *ptr, void *user_data) {
  if (user_data != NULL) {
    size_t *free_count = (size_t *)user_data;
    (*free_count)++;
  }
  free(ptr);
}

static int test_allocator_callbacks(void) {
  static const unsigned char png[] = {
      0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00,
      0x0d, 0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
      0x00, 0x01, 0x08, 0x06, 0x00, 0x00, 0x00, 0x1f, 0x15, 0xc4, 0x89,
      0x00, 0x00, 0x00, 0x10, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01, 0x01,
      0x05, 0x00, 0xfa, 0xff, 0x00, 0xff, 0x00, 0x00, 0xff, 0x05, 0x00,
      0x01, 0xff, 0xfa, 0x5c, 0x88, 0xd1, 0x00, 0x00, 0x00, 0x00, 0x49,
      0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82};
  ni_image image;
  char err[128] = {0};
  size_t alloc_count = 0;
  size_t free_count = 0;
  ni_allocator allocator = {test_malloc, test_realloc, test_free, &alloc_count,
                            SIZE_MAX, SIZE_MAX};

  ni_set_allocator(&allocator);
  CHECK(ni_load_png_from_memory(png, sizeof(png), &image, err, sizeof(err)), err);
  CHECK(alloc_count > 0u, "allocator callbacks must be used");

  allocator.user_data = &free_count;
  ni_set_allocator(&allocator);
  ni_image_free(&image);
  CHECK(free_count > 0u, "free callback must be used by ni_image_free");

  ni_reset_allocator();
  return 0;
}

static int test_allocator_max_bound(void) {
  static const unsigned char png[] = {
      0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00,
      0x0d, 0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
      0x00, 0x01, 0x08, 0x06, 0x00, 0x00, 0x00, 0x1f, 0x15, 0xc4, 0x89,
      0x00, 0x00, 0x00, 0x10, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01, 0x01,
      0x05, 0x00, 0xfa, 0xff, 0x00, 0xff, 0x00, 0x00, 0xff, 0x05, 0x00,
      0x01, 0xff, 0xfa, 0x5c, 0x88, 0xd1, 0x00, 0x00, 0x00, 0x00, 0x49,
      0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82};
  ni_image image;
  char err[128] = {0};
  ni_allocator allocator = {test_malloc, test_realloc, test_free, NULL, 3u,
                            SIZE_MAX};

  ni_set_allocator(&allocator);
  CHECK(!ni_load_png_from_memory(png, sizeof(png), &image, err, sizeof(err)),
        "bounded allocator must reject oversized decode allocations");
  ni_reset_allocator();
  return 0;
}

static int test_allocator_total_bound(void) {
  static const unsigned char png[] = {
      0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00,
      0x0d, 0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
      0x00, 0x01, 0x08, 0x06, 0x00, 0x00, 0x00, 0x1f, 0x15, 0xc4, 0x89,
      0x00, 0x00, 0x00, 0x10, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01, 0x01,
      0x05, 0x00, 0xfa, 0xff, 0x00, 0xff, 0x00, 0x00, 0xff, 0x05, 0x00,
      0x01, 0xff, 0xfa, 0x5c, 0x88, 0xd1, 0x00, 0x00, 0x00, 0x00, 0x49,
      0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82};
  ni_image image;
  char err[128] = {0};
  ni_allocator allocator = {test_malloc, test_realloc, test_free, NULL,
                            SIZE_MAX, 24u};

  ni_set_allocator(&allocator);
  CHECK(!ni_load_png_from_memory(png, sizeof(png), &image, err, sizeof(err)),
        "total allocator bound must reject oversized active footprint");

  allocator.max_total_allocation = 25u;
  ni_set_allocator(&allocator);
  CHECK(ni_load_png_from_memory(png, sizeof(png), &image, err, sizeof(err)), err);
  ni_image_free(&image);
  ni_reset_allocator();
  return 0;
}

static int test_gif_allocator_total_bound(void) {
  static const unsigned char gif[] = {
      0x47, 0x49, 0x46, 0x38, 0x39, 0x61, 0x01, 0x00, 0x01, 0x00, 0x80, 0x00,
      0x00, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x2c, 0x00, 0x00, 0x00, 0x00,
      0x01, 0x00, 0x01, 0x00, 0x00, 0x02, 0x02, 0x44, 0x01, 0x00, 0x3b};
  ni_image image;
  char err[128] = {0};
  ni_allocator allocator = {test_malloc, test_realloc, test_free, NULL,
                            SIZE_MAX, 5u};

  ni_set_allocator(&allocator);
  CHECK(!ni_load_gif_from_memory(gif, sizeof(gif), &image, err, sizeof(err)),
        "total allocator bound must reject oversized GIF active footprint");

  allocator.max_total_allocation = 6u;
  ni_set_allocator(&allocator);
  CHECK(ni_load_gif_from_memory(gif, sizeof(gif), &image, err, sizeof(err)), err);
  ni_image_free(&image);
  ni_reset_allocator();
  return 0;
}

static int test_two_phase_png(void) {
  static const unsigned char png[] = {
      0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00,
      0x0d, 0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
      0x00, 0x01, 0x08, 0x06, 0x00, 0x00, 0x00, 0x1f, 0x15, 0xc4, 0x89,
      0x00, 0x00, 0x00, 0x10, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01, 0x01,
      0x05, 0x00, 0xfa, 0xff, 0x00, 0xff, 0x00, 0x00, 0xff, 0x05, 0x00,
      0x01, 0xff, 0xfa, 0x5c, 0x88, 0xd1, 0x00, 0x00, 0x00, 0x00, 0x49,
      0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82};
  ni_image_info info;
  uint8_t out[4];
  uint8_t scratch[256];
  int code;

  code = ni_png_info_read(png, sizeof(png), &info);
  CHECK(code == NI_PNG_OK, ni_strerror(NI_FORMAT_PNG, code));
  CHECK(info.width == 1u && info.height == 1u, "two-phase png dimensions");
  CHECK(info.channels == 4u && info.bit_depth == 8u, "two-phase png format");
  CHECK(info.data_size == 4u, "two-phase png data size");
  CHECK(info.scratch_size > 0u && info.scratch_size <= sizeof(scratch),
        "two-phase png scratch size");

  code = ni_png_decode(png, sizeof(png), &info, out, sizeof(out), scratch,
                       sizeof(scratch));
  CHECK(code == NI_PNG_OK, ni_strerror(NI_FORMAT_PNG, code));
  CHECK(out[0] == 255u && out[1] == 0u && out[2] == 0u && out[3] == 255u,
        "two-phase png pixel");

  code = ni_png_decode(png, sizeof(png), &info, out, 1u, scratch,
                       sizeof(scratch));
  CHECK(code == NI_ERR_OUT_TOO_SMALL, "two-phase png out capacity");
  code = ni_png_decode(png, sizeof(png), &info, out, sizeof(out), scratch, 1u);
  CHECK(code == NI_ERR_SCRATCH_TOO_SMALL, "two-phase png scratch capacity");

  CHECK(strcmp(ni_strerror(NI_FORMAT_PNG, NI_PNG_ERR_CRC), "PNG CRC mismatch") == 0,
        "png strerror");
  CHECK(strcmp(ni_strerror(NI_FORMAT_BMP, NI_ERR_OUT_OF_MEMORY), "out of memory") == 0,
        "shared strerror");
  return 0;
}

static int test_two_phase_roundtrips(void) {
  static uint8_t pixel[] = {255u, 0u, 0u, 255u};
  ni_image src = {1u, 1u, 4u, 8u, sizeof(pixel), pixel};
  ni_image_info info;
  ni_buffer buf;
  uint8_t out[4];
  uint8_t jpeg_scratch[4096];
  char err[128] = {0};
  int code;

  CHECK(ni_write_bmp_to_memory(&src, &buf, err, sizeof(err)), err);
  code = ni_bmp_info_read(buf.data, buf.size, &info);
  CHECK(code == NI_BMP_OK, ni_strerror(NI_FORMAT_BMP, code));
  CHECK(info.data_size == 4u && info.scratch_size == 0u, "two-phase bmp info");
  code = ni_bmp_decode(buf.data, buf.size, &info, out, sizeof(out));
  CHECK(code == NI_BMP_OK, ni_strerror(NI_FORMAT_BMP, code));
  CHECK(memcmp(out, pixel, sizeof(pixel)) == 0, "two-phase bmp pixel");
  ni_buffer_free(&buf);

  CHECK(ni_write_tga_to_memory(&src, &buf, err, sizeof(err)), err);
  code = ni_tga_info_read(buf.data, buf.size, &info);
  CHECK(code == NI_TGA_OK, ni_strerror(NI_FORMAT_TGA, code));
  code = ni_tga_decode(buf.data, buf.size, &info, out, sizeof(out));
  CHECK(code == NI_TGA_OK, ni_strerror(NI_FORMAT_TGA, code));
  CHECK(memcmp(out, pixel, sizeof(pixel)) == 0, "two-phase tga pixel");
  ni_buffer_free(&buf);

  {
    ni_jpeg_write_options options = {90};
    CHECK(ni_write_jpeg_to_memory(&src, &options, &buf, err, sizeof(err)), err);
  }
  code = ni_jpeg_info_read(buf.data, buf.size, &info);
  CHECK(code == NI_JPEG_OK, ni_strerror(NI_FORMAT_JPEG, code));
  CHECK(info.data_size ==
            (size_t)info.width * (size_t)info.channels * (size_t)info.height,
        "two-phase jpeg data size");
  CHECK(info.scratch_size == sizeof(jpeg_scratch), "two-phase jpeg scratch size");
  code = ni_jpeg_decode(buf.data, buf.size, &info, out, info.data_size,
                        jpeg_scratch, sizeof(jpeg_scratch));
  CHECK(code == NI_JPEG_OK, ni_strerror(NI_FORMAT_JPEG, code));
  ni_buffer_free(&buf);

  return 0;
}

static int test_core_inflate(void) {
  static const char sample[] =
      "the quick brown fox jumps over the lazy dog; "
      "the quick brown fox jumps over the lazy dog; "
      "pack my box with five dozen liquor jugs";
  uint8_t compressed[512];
  uint8_t out[512];
  uLongf clen;
  size_t written = 0u;
  ni_inflate_scratch scratch;
  int code;
  int level;

  for (level = 1; level <= 9; level += 4) {
    clen = sizeof(compressed);
    CHECK(compress2(compressed, &clen, (const Bytef *)sample,
                    sizeof(sample) - 1u, level) == Z_OK,
          "zlib compress");
    code = ni_inflate_zlib(compressed, (size_t)clen, out, sizeof(out),
                           &written, &scratch);
    CHECK(code == NI_INFLATE_OK, "core inflate zlib");
    CHECK(written == sizeof(sample) - 1u, "core inflate size");
    CHECK(memcmp(out, sample, written) == 0, "core inflate content");
  }
  CHECK(ni_adler32((const uint8_t *)sample, sizeof(sample) - 1u) ==
            adler32(1L, (const Bytef *)sample, sizeof(sample) - 1u),
        "core adler32");

  {
    z_stream zs;
    memset(&zs, 0, sizeof(zs));
    CHECK(deflateInit2(&zs, 6, Z_DEFLATED, -15, 8, Z_DEFAULT_STRATEGY) == Z_OK,
          "raw deflate init");
    zs.next_in = (Bytef *)sample;
    zs.avail_in = sizeof(sample) - 1u;
    zs.next_out = compressed;
    zs.avail_out = sizeof(compressed);
    CHECK(deflate(&zs, Z_FINISH) == Z_STREAM_END, "raw deflate");
    clen = zs.total_out;
    deflateEnd(&zs);
    code = ni_inflate_raw(compressed, (size_t)clen, out, sizeof(out), &written,
                          &scratch);
    CHECK(code == NI_INFLATE_OK, "core inflate raw");
    CHECK(written == sizeof(sample) - 1u && memcmp(out, sample, written) == 0,
          "core inflate raw content");
  }

  clen = sizeof(compressed);
  CHECK(compress2(compressed, &clen, (const Bytef *)sample,
                  sizeof(sample) - 1u, 6) == Z_OK,
        "zlib compress for rejects");
  code = ni_inflate_zlib(compressed, (size_t)clen - 2u, out, sizeof(out),
                         &written, &scratch);
  CHECK(code != NI_INFLATE_OK, "core inflate rejects truncated");
  code = ni_inflate_zlib(compressed, (size_t)clen, out, 4u, &written, &scratch);
  CHECK(code != NI_INFLATE_OK, "core inflate rejects small output");
  return 0;
}

static int test_core_deflate(void) {
  static const char sample[] =
      "abcabcabcabcabcabcabcabcabcabcabcabcabcabcabcabcabcabc; "
      "the quick brown fox jumps over the lazy dog; "
      "the quick brown fox jumps over the lazy dog";
  uint8_t compressed[1024];
  uint8_t out[512];
  size_t clen = 0u;
  size_t written = 0u;
  ni_deflate_scratch ds;
  ni_inflate_scratch is;
  int code;

  code = ni_deflate_raw((const uint8_t *)sample, sizeof(sample) - 1u, compressed,
                        sizeof(compressed), &clen, &ds);
  CHECK(code == NI_DEFLATE_OK, "core deflate raw");
  CHECK(clen < sizeof(sample) - 1u, "core deflate shrinks");
  code = ni_inflate_raw(compressed, clen, out, sizeof(out), &written, &is);
  CHECK(code == NI_INFLATE_OK, "core deflate re-inflates");
  CHECK(written == sizeof(sample) - 1u && memcmp(out, sample, written) == 0,
        "core deflate roundtrip");

  code = ni_deflate_zlib((const uint8_t *)sample, sizeof(sample) - 1u, compressed,
                         sizeof(compressed), &clen, &ds);
  CHECK(code == NI_DEFLATE_OK, "core deflate zlib");
  {
    uLongf zlen = sizeof(out);
    CHECK(uncompress(out, &zlen, compressed, (uLong)clen) == Z_OK,
          "zlib accepts core deflate");
    CHECK(zlen == sizeof(sample) - 1u && memcmp(out, sample, zlen) == 0,
          "zlib roundtrip");
  }
  return 0;
}

static int test_rejects_non_image_magic(void) {
  static const unsigned char not_image[] = {'n', 'o', 't', 'i', 'm', 'g'};
  ni_image image;
  char err[128] = {0};

  CHECK(!ni_load_png_from_memory(not_image, sizeof(not_image), &image, err,
                                 sizeof(err)),
        "png must reject non-png signature");
  CHECK(!ni_load_jpeg_from_memory(not_image, sizeof(not_image), &image, err,
                                  sizeof(err)),
        "jpeg must reject non-jpeg signature");
  CHECK(!ni_load_bmp_from_memory(not_image, sizeof(not_image), &image, err,
                                 sizeof(err)),
        "bmp must reject non-bmp signature");
  CHECK(!ni_load_gif_from_memory(not_image, sizeof(not_image), &image, err,
                                 sizeof(err)),
        "gif must reject non-gif signature");
  CHECK(!ni_load_tga_from_memory(not_image, sizeof(not_image), &image, err,
                                 sizeof(err)),
        "tga must reject truncated header");
  return 0;
}

/* Corrupt PNG tests -- each fixture exercises one class of intentional
   corruption from the pngsuite corrupt/ set. */

/* color_type=1 is illegal (valid values: 0,2,3,4,6). Exercises xc1n0g08. */
static int test_png_rejects_invalid_color_type(void) {
  static const unsigned char k_png_invalid_color_type[] = {
      0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d,
      0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01,
      0x08, 0x01, 0x00, 0x00, 0x00, 0x82, 0xc2, 0xfc, 0x30, 0x00, 0x00, 0x00,
      0x10, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01, 0x01, 0x05, 0x00, 0xfa, 0xff,
      0x00, 0xff, 0x00, 0x00, 0xff, 0x05, 0x00, 0x01, 0xff, 0xfa, 0x5c, 0x88,
      0xd1, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae, 0x42, 0x60,
      0x82};
  ni_image image;
  char err[128] = {0};

  CHECK(!ni_load_png_from_memory(k_png_invalid_color_type,
                                 sizeof(k_png_invalid_color_type), &image, err,
                                 sizeof(err)),
        "png must reject invalid color type");
  return 0;
}

/* bit_depth=0 for truecolor is illegal. Exercises xd0n2c08 / xd3n2c08 /
   xd9n2c08. */
static int test_png_rejects_invalid_bit_depth(void) {
  static const unsigned char k_png_invalid_bit_depth[] = {
      0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d,
      0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01,
      0x00, 0x02, 0x00, 0x00, 0x00, 0xa0, 0x07, 0x18, 0x1f, 0x00, 0x00, 0x00,
      0x10, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01, 0x01, 0x05, 0x00, 0xfa, 0xff,
      0x00, 0xff, 0x00, 0x00, 0xff, 0x05, 0x00, 0x01, 0xff, 0xfa, 0x5c, 0x88,
      0xd1, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae, 0x42, 0x60,
      0x82};
  ni_image image;
  char err[128] = {0};

  CHECK(!ni_load_png_from_memory(k_png_invalid_bit_depth,
                                 sizeof(k_png_invalid_bit_depth), &image, err,
                                 sizeof(err)),
        "png must reject invalid bit depth");
  return 0;
}

/* Truncated file: valid signature + partial IHDR length only. Exercises
   xdtn0g01. */
static int test_png_rejects_truncated(void) {
  static const unsigned char k_png_truncated[] = {
      0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d};
  ni_image image;
  char err[128] = {0};

  CHECK(!ni_load_png_from_memory(k_png_truncated, sizeof(k_png_truncated),
                                 &image, err, sizeof(err)),
        "png must reject truncated file");
  return 0;
}

/* Corrupted PNG signature (first byte 0x09 instead of 0x89). Exercises the
   xs1/xs2/xs4/xs7/xcr/xlf family of pngsuite corrupt files. */
static int test_png_rejects_bad_signature(void) {
  static const unsigned char k_png_bad_signature[] = {
      0x09, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d,
      0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01,
      0x08, 0x06, 0x00, 0x00, 0x00, 0x1f, 0x15, 0xc4, 0x89, 0x00, 0x00, 0x00,
      0x10, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01, 0x01, 0x05, 0x00, 0xfa, 0xff,
      0x00, 0xff, 0x00, 0x00, 0xff, 0x05, 0x00, 0x01, 0xff, 0xfa, 0x5c, 0x88,
      0xd1, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae, 0x42, 0x60,
      0x82};
  ni_image image;
  char err[128] = {0};

  CHECK(!ni_load_png_from_memory(k_png_bad_signature,
                                 sizeof(k_png_bad_signature), &image, err,
                                 sizeof(err)),
        "png must reject bad signature");
  return 0;
}

static int check_png_header(const uint8_t *data, size_t len) {
  ni_png_info info = {0};
  return ni_png_header(data, len, &info);
}

static int check_jpeg_decode(const uint8_t *data, size_t len) {
  ni_jpeg_info info = {0};
  ni_jpeg_bit_reader br = {0};
  int16_t block[768];
  uint8_t decoded[768], out[136];
  int64_t tmp[64];
  int code = ni_jpeg_header(data, len, &info);
  if (code != NI_JPEG_OK) return -1;
  br.data = data;
  br.size = len;
  return ni_jpeg_decode_into(data, len, &info, out, sizeof(out), block,
                             decoded, tmp, &br);
}

static int test_geometry_limits(void) {
  int failed = 0;
#define NI_CASE(kind, expected, ...) do {                                 \
    static const uint8_t data[] = {__VA_ARGS__};                          \
    int code = check_##kind(data, sizeof(data));                           \
    if (code != (expected)) {                                             \
      fprintf(stderr, "%s:%d " #kind " expected %d, got %d\n",             \
              __FILE__, __LINE__, (expected), code);                      \
      failed = 1;                                                         \
    }                                                                     \
  } while (0);
#include "geometry_cases.inc"
#undef NI_CASE
  return failed;
}

static int test_gif_collect(void) {
  const uint8_t d[] = {99, 2, 1, 2, 1, 3, 0};
  uint8_t out[4] = {0, 0, 0, 42};
  size_t n = 99;
  CHECK(ni_gif_collect_size(d, sizeof(d), 1, &n) == 0 && n == 3, "GIF size");
  CHECK(ni_gif_collect(d, sizeof(d), 1, out, 2, &n) == NI_GIF_ERR_OUTPUT_OVERFLOW &&
        n == 3 && out[2] == 0, "GIF short output");
  CHECK(ni_gif_collect(d, sizeof(d), 1, out, 3, &n) == 0 &&
        n == 3 && out[0] == 1 && out[1] == 2 && out[2] == 3 && out[3] == 42, "GIF copy");
  CHECK(ni_gif_collect(d, 5, 1, out, 3, &n) == NI_GIF_ERR_TRUNCATED_STREAM, "GIF truncated");
  CHECK(ni_gif_collect_size(d, 6, 1, &n) == NI_GIF_ERR_TRUNCATED_STREAM, "GIF missing terminator");
  CHECK(ni_gif_collect(d, sizeof(d), 6, out, 0, &n) == 0 && !n, "GIF empty");
  return 0;
}

/* Collection follows header validation. CRC fields are ignored here. */
static int test_png_collect(void) {
  const uint8_t d[] = {
    137,80,78,71,13,10,26,10,
    0,0,0,1,'I','D','A','T',42,0,0,0,0,
    0,0,0,0,'t','E','X','t',0,0,0,0,
    0,0,0,0,'I','D','A','T',0,0,0,0,
    0,0,0,0,'I','E','N','D',0,0,0,0,
    0,0,0,0,'I','D','A','T',0,0,0,0
  };
  const uint8_t huge[20] = {0,0,0,0,0,0,0,0,255,255,255,255,'I','D','A','T'};
  ni_span spans[3] = {{0, 0}, {0, 0}, {0, 77}};
  size_t n = 99;
  CHECK(ni_png_idat_count(huge, sizeof(huge), &n) == NI_PNG_ERR_TRUNCATED &&
        ni_png_collect_idat(huge, sizeof(huge), spans, 3, &n) == NI_PNG_ERR_TRUNCATED &&
        n == 99, "PNG IDAT length plus framing must not wrap");
  CHECK(ni_png_idat_count(d, sizeof(d), &n) == 0 && n == 2, "PNG IDAT count");
  n = 99;
  CHECK(ni_png_collect_idat(d, sizeof(d), spans, 1, &n) == NI_PNG_ERR_IDAT_SIZE &&
        n == 99 && spans[0].offset == 16 && !spans[1].offset, "PNG short span array");
  CHECK(ni_png_collect_idat(d, sizeof(d), spans, 3, &n) == 0 && n == 2 &&
        spans[0].size == 1 && d[spans[0].offset] == 42 &&
        spans[1].offset == 41 && spans[1].size == 0 &&
        spans[2].size == 77, "PNG IDAT spans and IEND");
  CHECK(ni_png_idat_count(d, 20, &n) == NI_PNG_ERR_TRUNCATED && n == 2,
        "PNG truncated IDAT count");
  CHECK(ni_png_collect_idat(d, 20, spans, 0, &n) == NI_PNG_ERR_TRUNCATED && n == 2,
        "PNG truncation before capacity");
  return 0;
}

int main(void) {
  CHECK(test_png_collect() == 0, "PNG collection");
  CHECK(test_gif_collect() == 0, "GIF collection");
  if (test_geometry_limits() != 0) return 1;
  if (test_zlib_stored() != 0) {
    return 1;
  }
  if (test_zlib_rejects_oversized_lengths() != 0) {
    return 1;
  }
  if (test_bmp_rgb24() != 0) {
    return 1;
  }
  if (test_tga_rgb24() != 0) {
    return 1;
  }
  if (test_gif_indexed() != 0) {
    return 1;
  }
  if (test_png_rgba8() != 0) {
    return 1;
  }
  if (test_png_split_idat() != 0) {
    return 1;
  }
  if (test_write_png_roundtrip() != 0) {
    return 1;
  }
  if (test_write_png_callback_roundtrip() != 0) {
    return 1;
  }
  if (test_write_png_rows_roundtrip() != 0) {
    return 1;
  }
  if (test_png_rows_callback_decode() != 0) {
    return 1;
  }
  if (test_write_png_fast_roundtrip() != 0) {
    return 1;
  }
  if (test_write_png_rows_failure() != 0) {
    return 1;
  }
  if (test_write_bmp_roundtrip() != 0) {
    return 1;
  }
  if (test_write_tga_roundtrip() != 0) {
    return 1;
  }
  if (test_write_gif_roundtrip() != 0) {
    return 1;
  }
  if (test_write_jpeg_roundtrip() != 0) {
    return 1;
  }
  if (test_write_jpeg_rejects_invalid_quality() != 0) {
    return 1;
  }
  if (test_png_rejects_bad_crc() != 0) {
    return 1;
  }
  if (test_png_rejects_duplicate_plte() != 0) {
    return 1;
  }
  if (test_png_rejects_plte_after_idat() != 0) {
    return 1;
  }
  if (test_png_rejects_palette_exceeding_bit_depth() != 0) {
    return 1;
  }
  if (test_jpeg_grayscale() != 0) {
    return 1;
  }
  if (test_jpeg_color_420() != 0) {
    return 1;
  }
  if (test_jpeg_missing_scan() != 0) return 1;
  if (test_jpeg_rejects_oversized_dht() != 0) {
    return 1;
  }
  if (test_allocator_callbacks() != 0) {
    return 1;
  }
  if (test_allocator_max_bound() != 0) {
    return 1;
  }
  if (test_allocator_total_bound() != 0) {
    return 1;
  }
  if (test_gif_allocator_total_bound() != 0) {
    return 1;
  }
  if (test_two_phase_png() != 0) {
    return 1;
  }
  if (test_two_phase_roundtrips() != 0) {
    return 1;
  }
  if (test_core_inflate() != 0) {
    return 1;
  }
  if (test_core_deflate() != 0) {
    return 1;
  }
  if (test_rejects_non_image_magic() != 0) {
    return 1;
  }
  if (test_png_rejects_invalid_color_type() != 0) {
    return 1;
  }
  if (test_png_rejects_invalid_bit_depth() != 0) {
    return 1;
  }
  if (test_png_rejects_truncated() != 0) {
    return 1;
  }
  if (test_png_rejects_bad_signature() != 0) {
    return 1;
  }

  fprintf(stdout, "All nanoimage tests passed.\n");
  return 0;
}
