#include "nanoimage_jpeg.h"
#include "nanoimage_core.h"

#include "nanoimage_alloc_internal.h"
#include <math.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void ni_set_error(char *err, size_t cap, const char *fmt, ...) {
  va_list args;

  if ((err == NULL) || (cap == 0)) {
    return;
  }

  va_start(args, fmt);
  (void)vsnprintf(err, cap, fmt, args);
  va_end(args);
}

static const char *ni_jpeg_error_text(int code) {
  switch (code) {
    case NI_JPEG_ERR_SOI: return "invalid JPEG SOI";
    case NI_JPEG_ERR_TRUNCATED: return "truncated JPEG segment";
    case NI_JPEG_ERR_SEG_LENGTH: return "invalid JPEG segment length";
    case NI_JPEG_ERR_SOF_LAYOUT: return "unsupported JPEG SOF component layout";
    case NI_JPEG_ERR_SCAN_COUNT: return "unsupported JPEG scan component count";
    case NI_JPEG_ERR_COMP_COUNT: return "unsupported JPEG component count";
    case NI_JPEG_ERR_SOS_HEADER: return "truncated SOS header";
    case NI_JPEG_ERR_SELECTORS: return "invalid SOS selectors";
    case NI_JPEG_ERR_SPECTRAL: return "unsupported JPEG spectral selection";
    case NI_JPEG_ERR_RESTART: return "unsupported JPEG restart interval";
    case NI_JPEG_ERR_PIXEL_OVERFLOW: return "JPEG image too large";
    case NI_JPEG_ERR_ENCODING: return "unsupported JPEG encoding (progressive/lossless)";
    case NI_JPEG_ERR_NO_SCAN: return "no JPEG scan data found";
    default: return "invalid JPEG data";
  }
}

int ni_load_jpeg_from_memory(const uint8_t *bytes, size_t size, ni_image *out,
                             char *err, size_t err_capacity) {
  ni_jpeg_info info;
  int16_t block[3u * 4u * 64u];
  uint8_t decoded[3u * 4u * 64u];
  int64_t idct_tmp[64];
  ni_jpeg_bit_reader br;
  uint8_t *pixels = NULL;
  size_t pixel_stride;
  size_t out_cap;
  int code;

  if ((bytes == NULL) || (out == NULL)) {
    ni_set_error(err, err_capacity, "invalid argument");
    return 0;
  }

  memset(out, 0, sizeof(*out));
  memset(&info, 0, sizeof(info));

  code = ni_jpeg_header(bytes, size, &info);
  if (code != NI_JPEG_OK) {
    ni_set_error(err, err_capacity, "%s", ni_jpeg_error_text(code));
    return 0;
  }

  pixel_stride = (size_t)info.width * (size_t)info.channels;
  out_cap = pixel_stride * (size_t)info.height;
  pixels = (uint8_t *)ni_stbi_malloc(out_cap);
  if (pixels == NULL) {
    ni_set_error(err, err_capacity, "out of memory");
    return 0;
  }

  br.data = bytes;
  br.size = size;
  code = ni_jpeg_decode_into(bytes, size, &info, pixels, out_cap, block, decoded,
                             idct_tmp, &br);
  if (code != NI_JPEG_OK) {
    ni_set_error(err, err_capacity, "%s", ni_jpeg_error_text(code));
    ni_stbi_free(pixels);
    return 0;
  }

  out->width = info.width;
  out->height = info.height;
  out->channels = info.channels;
  out->bit_depth = 8u;
  out->data_size = out_cap;
  out->data = pixels;
  return 1;
}
