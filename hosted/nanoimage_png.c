#include "nanoimage_png.h"
#include "nanoimage_core.h"

#include "nanoimage_alloc_internal.h"
#include "nanoimage_png_custom_internal.h"
#include "nanoimage_zlib.h"
#include "nanoimage_zlib_internal.h"

#include <stdarg.h>
#include <stdio.h>
#include <string.h>

static void ni_set_error(char *err, size_t cap, const char *fmt, ...) {
  va_list args;
  if ((err == NULL) || (cap == 0u)) {
    return;
  }
  va_start(args, fmt);
  (void)vsnprintf(err, cap, fmt, args);
  va_end(args);
}

/* Number of IDAT chunks; the header has already validated the chunk walk. */
static size_t ni_png_count_idat(const uint8_t *bytes, size_t size) {
  size_t count = 0u;
  size_t off = 8u;

  while (off + 12u <= size) {
    uint32_t clen = ni_read_u32be(&bytes[off]);
    size_t total = 8u + (size_t)clen + 4u;
    if (off + total > size) {
      break;
    }
    if ((bytes[off + 4u] == 0x49u) && (bytes[off + 5u] == 0x44u) &&
        (bytes[off + 6u] == 0x41u) && (bytes[off + 7u] == 0x54u)) {
      count += 1u;
    } else if ((bytes[off + 4u] == 0x49u) && (bytes[off + 5u] == 0x45u) &&
               (bytes[off + 6u] == 0x4eu) && (bytes[off + 7u] == 0x44u)) {
      break;
    }
    off += total;
  }
  return count;
}

static size_t ni_png_scratch_size(const uint8_t *bytes, size_t size,
                                  size_t raw_size) {
  return ni_png_count_idat(bytes, size) * sizeof(ni_zlib_span) + raw_size;
}

int ni_png_info_read(const uint8_t *bytes, size_t size, ni_image_info *info) {
  ni_png_info png;
  int code;

  if ((bytes == NULL) || (info == NULL)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  code = ni_png_header(bytes, size, &png);
  if (code != NI_PNG_OK) {
    return code;
  }
  info->width = png.width;
  info->height = png.height;
  info->channels = png.out_channels;
  info->bit_depth = (png.color_type == 3u) ? 8u : png.bit_depth;
  info->row_stride = (png.height != 0u) ? png.output_size / png.height : 0u;
  info->data_size = png.output_size;
  info->scratch_size = ni_png_scratch_size(bytes, size, png.raw_size);
  return NI_PNG_OK;
}

int ni_png_decode(const uint8_t *bytes, size_t size, const ni_image_info *info,
                  uint8_t *out, size_t out_cap, void *scratch,
                  size_t scratch_size) {
  ni_png_info png;
  ni_zlib_span *spans;
  uint8_t *raw;
  size_t span_cap;
  size_t span_count = 0u;
  size_t off;
  size_t inflated = 0u;
  int inflated_ok;
  int code;

  if ((bytes == NULL) || (info == NULL) || (out == NULL) ||
      (scratch == NULL)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  code = ni_png_header(bytes, size, &png);
  if (code != NI_PNG_OK) {
    return code;
  }
  if ((info->width != png.width) || (info->height != png.height) ||
      (info->channels != png.out_channels) ||
      (info->data_size != png.output_size)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  if (out_cap < png.output_size) {
    return NI_ERR_OUT_TOO_SMALL;
  }
  span_cap = ni_png_count_idat(bytes, size);
  if (scratch_size < ni_png_scratch_size(bytes, size, png.raw_size)) {
    return NI_ERR_SCRATCH_TOO_SMALL;
  }
  spans = (ni_zlib_span *)scratch;
  raw = (uint8_t *)scratch + span_cap * sizeof(ni_zlib_span);

  /* Collect contiguous IDAT data spans (the header already validated the
   * chunk structure and CRCs). */
  off = 8u;
  while (off + 12u <= size) {
    uint32_t clen = ni_read_u32be(&bytes[off]);
    size_t total = 8u + (size_t)clen + 4u;
    if (off + total > size) {
      break;
    }
    if ((bytes[off + 4u] == 0x49u) && (bytes[off + 5u] == 0x44u) &&
        (bytes[off + 6u] == 0x41u) && (bytes[off + 7u] == 0x54u)) {
      spans[span_count].data = bytes + off + 8u;
      spans[span_count].size = (size_t)clen;
      span_count += 1u;
    } else if ((bytes[off + 4u] == 0x49u) && (bytes[off + 5u] == 0x45u) &&
               (bytes[off + 6u] == 0x4eu) && (bytes[off + 7u] == 0x44u)) {
      break;
    }
    off += total;
  }

  memset(out, 0, png.output_size);
  inflated_ok =
      (png.cgbi != 0u)
          ? ni_zlib_inflate_raw_spans(spans, span_count, raw, png.raw_size,
                                      &inflated, NULL, 0u)
          : ni_zlib_inflate_stored_spans(spans, span_count, raw, png.raw_size,
                                         &inflated, NULL, 0u);
  if (!inflated_ok) {
    return NI_ERR_INFLATE;
  }
  if (inflated != png.raw_size) {
    return NI_PNG_ERR_IDAT_SIZE;
  }
  return ni_png_decode_raw_into(bytes, raw, png.raw_size, &png, out, out_cap,
                                size);
}

int ni_load_png_from_memory(const uint8_t *bytes, size_t size, ni_image *out,
                            char *err, size_t err_capacity) {
  ni_image_info info;
  uint8_t *pixels = NULL;
  uint8_t *scratch = NULL;
  int code;

  if ((bytes == NULL) || (out == NULL)) {
    ni_set_error(err, err_capacity, "invalid argument");
    return 0;
  }
  memset(out, 0, sizeof(*out));

  if (ni_png_custom_codec_available() &&
      ni_fpng_load_png_from_memory(bytes, size, out, err, err_capacity)) {
    return 1;
  }

  code = ni_png_info_read(bytes, size, &info);
  if (code != NI_PNG_OK) {
    ni_set_error(err, err_capacity, "%s", ni_strerror(NI_FORMAT_PNG, code));
    return 0;
  }

  pixels = (uint8_t *)ni_stbi_malloc(info.data_size ? info.data_size : 1u);
  scratch = (uint8_t *)ni_stbi_malloc(info.scratch_size ? info.scratch_size : 1u);
  if ((pixels == NULL) || (scratch == NULL)) {
    ni_stbi_free(pixels);
    ni_stbi_free(scratch);
    ni_set_error(err, err_capacity, "%s",
                 ni_strerror(NI_FORMAT_PNG, NI_ERR_OUT_OF_MEMORY));
    return 0;
  }

  code = ni_png_decode(bytes, size, &info, pixels, info.data_size, scratch,
                       info.scratch_size);
  ni_stbi_free(scratch);
  if (code != NI_PNG_OK) {
    ni_stbi_free(pixels);
    ni_set_error(err, err_capacity, "%s", ni_strerror(NI_FORMAT_PNG, code));
    return 0;
  }

  out->width = info.width;
  out->height = info.height;
  out->channels = info.channels;
  out->bit_depth = info.bit_depth;
  out->data_size = info.data_size;
  out->data = pixels;
  return 1;
}

int ni_load_png_rows_from_memory(const uint8_t *bytes, size_t size,
                                 ni_row_sink_callback row_fn, void *user_data,
                                 char *err, size_t err_capacity) {
  ni_image image;
  ni_image_info info;
  size_t row_stride;
  uint32_t y;

  if (row_fn == NULL) {
    ni_set_error(err, err_capacity, "invalid row callback");
    return 0;
  }
  if (!ni_load_png_from_memory(bytes, size, &image, err, err_capacity)) {
    return 0;
  }

  row_stride = image.data_size / (size_t)image.height;
  info.width = image.width;
  info.height = image.height;
  info.channels = image.channels;
  info.bit_depth = image.bit_depth;
  info.row_stride = row_stride;
  info.data_size = image.data_size;
  info.scratch_size = 0u;

  for (y = 0u; y < image.height; y++) {
    const uint8_t *row = image.data + (size_t)y * row_stride;
    if (!row_fn(&info, y, row, row_stride, user_data)) {
      ni_set_error(err, err_capacity, "row callback failed");
      ni_image_free(&image);
      return 0;
    }
  }

  ni_image_free(&image);
  return 1;
}
