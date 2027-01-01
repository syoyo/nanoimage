#include "nanoimage_png.h"
#include "nanoimage_load_core.h"

#include "nanoimage_alloc_internal.h"
#include "nanoimage_png_custom_internal.h"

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

/* The native inflater takes contiguous input. A single IDAT aliases the
 * original buffer. For fragmented streams, reserve space to join payloads
 * and to align the span table inside arbitrary caller-provided storage. */
static int ni_png_scratch_size(size_t size, size_t count, size_t raw_size,
                               size_t *required) {
  size_t extra = 0u;
  if (count > 1u) {
    const size_t pad = _Alignof(ni_span) - 1u;
    if (size > SIZE_MAX - pad) {
      return NI_PNG_ERR_OUTPUT_OVERFLOW;
    }
    extra = size + pad;
  }
  if (count > (SIZE_MAX - extra) / sizeof(ni_span)) {
    return NI_PNG_ERR_OUTPUT_OVERFLOW;
  }
  extra += count * sizeof(ni_span);
  if (raw_size > SIZE_MAX - extra) {
    return NI_PNG_ERR_OUTPUT_OVERFLOW;
  }
  *required = extra + raw_size;
  return NI_PNG_OK;
}

int ni_png_info_read(const uint8_t *bytes, size_t size, ni_image_info *info) {
  ni_png_info png;
  size_t span_count;
  int code;

  if ((bytes == NULL) || (info == NULL)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  code = ni_png_info_core(bytes, size, &png, info, 0u);
  if (code != NI_PNG_OK) {
    return code;
  }
  code = ni_png_idat_count(bytes, size, &span_count);
  if (code != NI_PNG_OK) {
    return code;
  }
  return ni_png_scratch_size(size, span_count, png.raw_size, &info->scratch_size);
}

int ni_png_decode(const uint8_t *bytes, size_t size, const ni_image_info *info,
                  uint8_t *out, size_t out_cap, void *scratch,
                  size_t scratch_size) {
  ni_png_info png;
  ni_span *spans;
  uint8_t *raw;
  size_t span_count;
  size_t collected = 0u;
  size_t inflated = 0u;
  ni_inflate_scratch state;
  ni_span single;
  const uint8_t *compressed;
  size_t compressed_size;
  size_t required;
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
  code = ni_png_idat_count(bytes, size, &span_count);
  if (code != NI_PNG_OK) {
    return code;
  }
  code = ni_png_scratch_size(size, span_count, png.raw_size, &required);
  if (code != NI_PNG_OK) {
    return code;
  }
  if (scratch_size < required) {
    return NI_ERR_SCRATCH_TOO_SMALL;
  }
  if (span_count == 0u) {
    return NI_PNG_ERR_IDAT_SIZE;
  }
  raw = (uint8_t *)scratch;
  spans = &single;
  if (span_count > 1u) {
    const size_t alignment = _Alignof(ni_span);
    size_t pad = (alignment - (uintptr_t)raw % alignment) % alignment;
    spans = (ni_span *)(void *)(raw + pad);
    raw += pad + span_count * sizeof(ni_span);
  }

  /* Collect contiguous IDAT data spans (the header already validated the
   * chunk structure and CRCs). */
  code = ni_png_collect_idat(bytes, size, spans, span_count, &collected);
  if (code != NI_PNG_OK) {
    return code;
  }
  if (collected != span_count) {
    return NI_PNG_ERR_IDAT_SIZE;
  }

  if (span_count == 1u) {
    compressed = bytes + single.offset;
    compressed_size = single.size;
  } else {
    uint8_t *joined = raw + png.raw_size;
    size_t i;
    compressed_size = 0u;
    for (i = 0u; i < span_count; ++i) {
      if (spans[i].size > size - compressed_size) {
        return NI_PNG_ERR_IDAT_SIZE;
      }
      memcpy(joined + compressed_size, bytes + spans[i].offset, spans[i].size);
      compressed_size += spans[i].size;
    }
    compressed = joined;
  }

  memset(out, 0, png.output_size);
  return ni_png_load_core(bytes, size, &png, compressed, compressed_size, raw,
                          png.raw_size, out, out_cap, &state, &inflated);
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
