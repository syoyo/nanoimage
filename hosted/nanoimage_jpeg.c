#include "nanoimage_jpeg.h"
#include "nanoimage_core.h"

#include "nanoimage_alloc_internal.h"
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* idct_tmp (64 * 8) + block (768 * 2) + decoded (768) + bit reader, with
 * headroom for alignment changes to the reader struct. */
#define NI_JPEG_SCRATCH_HEADER 4096u

static void ni_set_error(char *err, size_t cap, const char *fmt, ...) {
  va_list args;

  if ((err == NULL) || (cap == 0)) {
    return;
  }

  va_start(args, fmt);
  (void)vsnprintf(err, cap, fmt, args);
  va_end(args);
}

int ni_jpeg_info_read(const uint8_t *bytes, size_t size, ni_image_info *info) {
  ni_jpeg_info jpeg;
  size_t data_size;
  int code;

  if ((bytes == NULL) || (info == NULL)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  memset(&jpeg, 0, sizeof(jpeg));
  code = ni_jpeg_header(bytes, size, &jpeg);
  if (code != NI_JPEG_OK) {
    return code;
  }
  data_size = (size_t)jpeg.width * (size_t)jpeg.channels * (size_t)jpeg.height;
  info->width = jpeg.width;
  info->height = jpeg.height;
  info->channels = jpeg.channels;
  info->bit_depth = 8u;
  info->row_stride = (size_t)jpeg.width * (size_t)jpeg.channels;
  info->data_size = data_size;
  info->scratch_size = NI_JPEG_SCRATCH_HEADER;
  return NI_JPEG_OK;
}

int ni_jpeg_decode(const uint8_t *bytes, size_t size, const ni_image_info *info,
                   uint8_t *out, size_t out_cap, void *scratch,
                   size_t scratch_size) {
  ni_jpeg_info jpeg;
  ni_jpeg_bit_reader *br;
  int16_t *block;
  uint8_t *decoded;
  int64_t *idct_tmp;
  uint8_t *base = (uint8_t *)scratch;
  size_t data_size;
  int code;

  if ((bytes == NULL) || (info == NULL) || (out == NULL) ||
      (scratch == NULL)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  memset(&jpeg, 0, sizeof(jpeg));
  code = ni_jpeg_header(bytes, size, &jpeg);
  if (code != NI_JPEG_OK) {
    return code;
  }
  data_size = (size_t)jpeg.width * (size_t)jpeg.channels * (size_t)jpeg.height;
  if ((info->width != jpeg.width) || (info->height != jpeg.height) ||
      (info->channels != jpeg.channels) || (info->data_size != data_size)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  if (out_cap < data_size) {
    return NI_ERR_OUT_TOO_SMALL;
  }
  if (scratch_size < NI_JPEG_SCRATCH_HEADER) {
    return NI_ERR_SCRATCH_TOO_SMALL;
  }

  idct_tmp = (int64_t *)(void *)base;
  block = (int16_t *)(void *)(base + 64u * sizeof(int64_t));
  decoded = base + 64u * sizeof(int64_t) + 768u * sizeof(int16_t);
  br = (ni_jpeg_bit_reader *)(void *)(decoded + 768u);

  br->data = bytes;
  br->size = size;
  return ni_jpeg_decode_into(bytes, size, &jpeg, out, out_cap, block, decoded,
                             idct_tmp, br);
}

int ni_load_jpeg_from_memory(const uint8_t *bytes, size_t size, ni_image *out,
                             char *err, size_t err_capacity) {
  ni_image_info info;
  _Alignas(8) uint8_t scratch[NI_JPEG_SCRATCH_HEADER];
  uint8_t *pixels = NULL;
  int code;

  if ((bytes == NULL) || (out == NULL)) {
    ni_set_error(err, err_capacity, "invalid argument");
    return 0;
  }

  memset(out, 0, sizeof(*out));

  code = ni_jpeg_info_read(bytes, size, &info);
  if (code != NI_JPEG_OK) {
    ni_set_error(err, err_capacity, "%s", ni_strerror(NI_FORMAT_JPEG, code));
    return 0;
  }

  pixels = (uint8_t *)ni_stbi_malloc(info.data_size);
  if (pixels == NULL) {
    ni_set_error(err, err_capacity, "%s",
                 ni_strerror(NI_FORMAT_JPEG, NI_ERR_OUT_OF_MEMORY));
    return 0;
  }

  code = ni_jpeg_decode(bytes, size, &info, pixels, info.data_size, scratch,
                        sizeof(scratch));
  if (code != NI_JPEG_OK) {
    ni_set_error(err, err_capacity, "%s", ni_strerror(NI_FORMAT_JPEG, code));
    ni_stbi_free(pixels);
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
