#include "nanoimage_tga.h"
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

int ni_tga_info_read(const uint8_t *bytes, size_t size, ni_image_info *info) {
  ni_tga_info tga;
  int code;

  if ((bytes == NULL) || (info == NULL)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  code = ni_tga_header(bytes, size, &tga);
  if (code != NI_TGA_OK) {
    return code;
  }
  info->width = tga.width;
  info->height = tga.height;
  info->channels = tga.channels;
  info->bit_depth = 8u;
  info->row_stride = (tga.height != 0u) ? tga.output_size / tga.height : 0u;
  info->data_size = tga.output_size;
  info->scratch_size = 0u;
  return NI_TGA_OK;
}

int ni_tga_decode(const uint8_t *bytes, size_t size, const ni_image_info *info,
                  uint8_t *out, size_t out_cap) {
  ni_tga_info tga;
  int code;

  if ((bytes == NULL) || (info == NULL) || (out == NULL)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  code = ni_tga_header(bytes, size, &tga);
  if (code != NI_TGA_OK) {
    return code;
  }
  if ((info->width != tga.width) || (info->height != tga.height) ||
      (info->channels != tga.channels) || (info->data_size != tga.output_size)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  if (out_cap < tga.output_size) {
    return NI_ERR_OUT_TOO_SMALL;
  }
  return ni_tga_decode_into(bytes, size, &tga, out, out_cap);
}

int ni_load_tga_from_memory(const uint8_t *bytes, size_t size, ni_image *out,
                            char *err, size_t err_capacity) {
  ni_image_info info;
  uint8_t *pixels;
  int code;

  if ((bytes == NULL) || (out == NULL)) {
    ni_set_error(err, err_capacity, "invalid argument");
    return 0;
  }
  memset(out, 0, sizeof(*out));

  code = ni_tga_info_read(bytes, size, &info);
  if (code != NI_TGA_OK) {
    ni_set_error(err, err_capacity, "%s", ni_strerror(NI_FORMAT_TGA, code));
    return 0;
  }

  pixels = (uint8_t *)ni_stbi_malloc(info.data_size);
  if (pixels == NULL) {
    ni_set_error(err, err_capacity, "%s",
                 ni_strerror(NI_FORMAT_TGA, NI_ERR_OUT_OF_MEMORY));
    return 0;
  }

  code = ni_tga_decode(bytes, size, &info, pixels, info.data_size);
  if (code != NI_TGA_OK) {
    ni_stbi_free(pixels);
    ni_set_error(err, err_capacity, "%s", ni_strerror(NI_FORMAT_TGA, code));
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
