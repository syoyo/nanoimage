#include "nanoimage_bmp.h"
#include "nanoimage_core.h"

#include "nanoimage_alloc_internal.h"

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

int ni_bmp_info_read(const uint8_t *bytes, size_t size, ni_image_info *info) {
  ni_bmp_info bmp;
  int code;

  if ((bytes == NULL) || (info == NULL)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  code = ni_bmp_header(bytes, size, &bmp);
  if (code != NI_BMP_OK) {
    return code;
  }
  info->width = bmp.width;
  info->height = bmp.height;
  info->channels = bmp.channels;
  info->bit_depth = 8u;
  info->row_stride = (bmp.height != 0u) ? bmp.output_size / bmp.height : 0u;
  info->data_size = bmp.output_size;
  info->scratch_size = 0u;
  return NI_BMP_OK;
}

int ni_bmp_decode(const uint8_t *bytes, size_t size, const ni_image_info *info,
                  uint8_t *out, size_t out_cap) {
  ni_bmp_info bmp;
  int code;

  if ((bytes == NULL) || (info == NULL) || (out == NULL)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  code = ni_bmp_header(bytes, size, &bmp);
  if (code != NI_BMP_OK) {
    return code;
  }
  if ((info->width != bmp.width) || (info->height != bmp.height) ||
      (info->channels != bmp.channels) || (info->data_size != bmp.output_size)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  if (out_cap < bmp.output_size) {
    return NI_ERR_OUT_TOO_SMALL;
  }
  return ni_bmp_decode_into(bytes, size, &bmp, out, out_cap);
}

int ni_load_bmp_from_memory(const uint8_t *bytes, size_t size, ni_image *out,
                            char *err, size_t err_capacity) {
  ni_image_info info;
  uint8_t *pixels;
  int code;

  if ((bytes == NULL) || (out == NULL)) {
    ni_set_error(err, err_capacity, "invalid argument");
    return 0;
  }
  memset(out, 0, sizeof(*out));

  code = ni_bmp_info_read(bytes, size, &info);
  if (code != NI_BMP_OK) {
    ni_set_error(err, err_capacity, "%s", ni_strerror(NI_FORMAT_BMP, code));
    return 0;
  }

  pixels = (uint8_t *)ni_stbi_malloc(info.data_size);
  if (pixels == NULL) {
    ni_set_error(err, err_capacity, "%s",
                 ni_strerror(NI_FORMAT_BMP, NI_ERR_OUT_OF_MEMORY));
    return 0;
  }

  code = ni_bmp_decode(bytes, size, &info, pixels, info.data_size);
  if (code != NI_BMP_OK) {
    ni_stbi_free(pixels);
    ni_set_error(err, err_capacity, "%s", ni_strerror(NI_FORMAT_BMP, code));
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
