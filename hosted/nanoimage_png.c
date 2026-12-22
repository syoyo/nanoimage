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

static const char *ni_png_error_message(int code) {
  switch (code) {
    case NI_PNG_ERR_SIGNATURE:
      return "invalid PNG signature";
    case NI_PNG_ERR_TRUNCATED:
      return "truncated PNG chunk";
    case NI_PNG_ERR_CRC:
      return "PNG CRC mismatch";
    case NI_PNG_ERR_IHDR:
      return "invalid IHDR chunk";
    case NI_PNG_ERR_DIMENSIONS:
      return "PNG dimensions must be between 1 and 2147483647";
    case NI_PNG_ERR_METHOD:
      return "unsupported PNG compression/filter method";
    case NI_PNG_ERR_INTERLACE:
      return "unsupported PNG interlace method";
    case NI_PNG_ERR_PLTE:
      return "invalid PLTE chunk";
    case NI_PNG_ERR_PLTE_TYPE:
      return "PLTE is not allowed for this PNG color type";
    case NI_PNG_ERR_PLTE_SIZE:
      return "PLTE has too many entries";
    case NI_PNG_ERR_CGBI_ORDER:
      return "invalid CgBI chunk order";
    case NI_PNG_ERR_TRNS_ORDER:
      return "invalid tRNS chunk order";
    case NI_PNG_ERR_TRNS:
      return "invalid tRNS chunk";
    case NI_PNG_ERR_IDAT_ORDER:
      return "IDAT appears before IHDR";
    case NI_PNG_ERR_IEND:
      return "invalid IEND chunk";
    case NI_PNG_ERR_MISSING:
      return "missing required PNG chunks";
    case NI_PNG_ERR_FILTER:
      return "unsupported PNG filter type";
    case NI_PNG_ERR_PALETTE_INDEX:
      return "palette index out of range";
    case NI_PNG_ERR_OUT_CAPACITY:
      return "PNG output buffer too small";
    case NI_PNG_ERR_GRAY_DEPTH:
      return "unsupported grayscale PNG bit depth";
    case NI_PNG_ERR_TRUE_DEPTH:
      return "unsupported truecolor PNG bit depth";
    case NI_PNG_ERR_INDEXED_DEPTH:
      return "unsupported indexed PNG bit depth";
    case NI_PNG_ERR_INDEXED_PLTE:
      return "indexed PNG requires PLTE";
    case NI_PNG_ERR_INDEXED_EXCEED:
      return "indexed PNG palette exceeds bit depth";
    case NI_PNG_ERR_GRAYA_DEPTH:
      return "unsupported gray+alpha PNG bit depth";
    case NI_PNG_ERR_RGBA_DEPTH:
      return "unsupported RGBA PNG bit depth";
    case NI_PNG_ERR_COLOR_TYPE:
      return "unsupported PNG color type";
    case NI_PNG_ERR_PIXEL_OVERFLOW:
      return "PNG pixel size overflow";
    case NI_PNG_ERR_OUTPUT_OVERFLOW:
      return "PNG output buffer size overflow";
    default:
      return "unsupported PNG format";
  }
}

int ni_load_png_from_memory(const uint8_t *bytes, size_t size, ni_image *out,
                            char *err, size_t err_capacity) {
  ni_png_info info;
  uint8_t *pixels = NULL;
  uint8_t *raw = NULL;
  ni_zlib_span *spans = NULL;
  size_t span_count = 0u;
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

  code = ni_png_header(bytes, size, &info);
  if (code != NI_PNG_OK) {
    ni_set_error(err, err_capacity, "%s", ni_png_error_message(code));
    return 0;
  }

  /* Collect contiguous IDAT data spans (the header already validated the chunk
   * structure and CRCs). */
  {
    size_t off = 8u;
    while (off + 12u <= size) {
      uint32_t clen = ni_read_u32be(&bytes[off]);
      size_t total = 8u + (size_t)clen + 4u;
      if (off + total > size) {
        break;
      }
      if ((bytes[off + 4u] == 0x49u) && (bytes[off + 5u] == 0x44u) &&
          (bytes[off + 6u] == 0x41u) && (bytes[off + 7u] == 0x54u)) {
        ni_zlib_span *ns = (ni_zlib_span *)ni_stbi_realloc(
            spans, (span_count + 1u) * sizeof(ni_zlib_span));
        if (ns == NULL) {
          ni_stbi_free(spans);
          ni_set_error(err, err_capacity, "out of memory collecting IDAT spans");
          return 0;
        }
        spans = ns;
        spans[span_count].data = bytes + off + 8u;
        spans[span_count].size = (size_t)clen;
        span_count += 1u;
      } else if ((bytes[off + 4u] == 0x49u) && (bytes[off + 5u] == 0x45u) &&
                 (bytes[off + 6u] == 0x4eu) && (bytes[off + 7u] == 0x44u)) {
        break;
      }
      off += total;
    }
  }

  raw = (uint8_t *)ni_stbi_malloc(info.raw_size ? info.raw_size : 1u);
  pixels = (uint8_t *)ni_stbi_malloc(info.output_size ? info.output_size : 1u);
  if ((raw == NULL) || (pixels == NULL)) {
    ni_stbi_free(raw);
    ni_stbi_free(pixels);
    ni_stbi_free(spans);
    ni_set_error(err, err_capacity, "out of memory for PNG buffers");
    return 0;
  }
  memset(pixels, 0, info.output_size);

  {
    size_t inflated = 0u;
    int ok = (info.cgbi != 0u)
                 ? ni_zlib_inflate_raw_spans(spans, span_count, raw, info.raw_size,
                                             &inflated, err, err_capacity)
                 : ni_zlib_inflate_stored_spans(spans, span_count, raw, info.raw_size,
                                                &inflated, err, err_capacity);
    if (!ok) {
      ni_stbi_free(raw);
      ni_stbi_free(pixels);
      ni_stbi_free(spans);
      return 0;
    }
    if (inflated != info.raw_size) {
      ni_stbi_free(raw);
      ni_stbi_free(pixels);
      ni_stbi_free(spans);
      ni_set_error(err, err_capacity, "unexpected PNG inflated size");
      return 0;
    }
  }
  ni_stbi_free(spans);
  spans = NULL;

  code = ni_png_decode_raw_into(bytes, raw, info.raw_size, &info, pixels,
                                info.output_size, size);
  ni_stbi_free(raw);
  if (code != NI_PNG_OK) {
    ni_stbi_free(pixels);
    ni_set_error(err, err_capacity, "%s", ni_png_error_message(code));
    return 0;
  }

  out->width = info.width;
  out->height = info.height;
  out->channels = info.out_channels;
  out->bit_depth = (info.color_type == 3u) ? 8u : info.bit_depth;
  out->data_size = info.output_size;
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
