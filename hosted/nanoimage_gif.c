#include "nanoimage_gif.h"
#include "nanoimage_core.h"

#include "nanoimage_alloc_internal.h"

#include <stdarg.h>
#include <stdio.h>
#include <string.h>

#define NI_GIF_DICT_SIZE 4096u
#define NI_GIF_SCRATCH_SIZE (NI_GIF_DICT_SIZE * 4u)

static void ni_set_error(char *err, size_t cap, const char *fmt, ...) {
  va_list args;

  if ((err == NULL) || (cap == 0u)) {
    return;
  }

  va_start(args, fmt);
  (void)vsnprintf(err, cap, fmt, args);
  va_end(args);
}

int ni_gif_info_read(const uint8_t *bytes, size_t size, ni_image_info *info) {
  ni_gif_info gif;
  int code;

  if ((bytes == NULL) || (info == NULL)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  code = ni_gif_header(bytes, size, &gif);
  if (code != NI_GIF_OK) {
    return code;
  }
  info->width = gif.width;
  info->height = gif.height;
  info->channels = 4u;
  info->bit_depth = 8u;
  info->row_stride = (gif.height != 0u) ? gif.output_size / gif.height : 0u;
  info->data_size = gif.output_size;
  info->scratch_size = NI_GIF_SCRATCH_SIZE;
  return NI_GIF_OK;
}

int ni_gif_decode(const uint8_t *bytes, size_t size, const uint8_t *data,
                  size_t data_size, const ni_image_info *info, uint8_t *out,
                  size_t out_cap, void *scratch, size_t scratch_size) {
  ni_gif_info gif;
  uint16_t *dict_prefix;
  uint8_t *dict_suffix;
  uint8_t *stack;
  int code;

  if ((bytes == NULL) || (info == NULL) || (out == NULL) ||
      (scratch == NULL) || ((data == NULL) && (data_size != 0u))) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  code = ni_gif_header(bytes, size, &gif);
  if (code != NI_GIF_OK) {
    return code;
  }
  if ((info->width != gif.width) || (info->height != gif.height) ||
      (info->data_size != gif.output_size)) {
    return NI_ERR_INVALID_ARGUMENT;
  }
  if (out_cap < gif.output_size) {
    return NI_ERR_OUT_TOO_SMALL;
  }
  if (scratch_size < NI_GIF_SCRATCH_SIZE) {
    return NI_ERR_SCRATCH_TOO_SMALL;
  }

  dict_prefix = (uint16_t *)(void *)scratch;
  dict_suffix = (uint8_t *)(void *)scratch + NI_GIF_DICT_SIZE * 2u;
  stack = dict_suffix + NI_GIF_DICT_SIZE;

  return ni_gif_decode_into(bytes, data, data_size, &gif, out, out_cap,
                            dict_prefix, dict_suffix, stack, size);
}

int ni_load_gif_from_memory(const uint8_t *bytes, size_t size, ni_image *out,
                            char *err, size_t err_capacity) {
  ni_image_info info;
  ni_gif_info gif;
  uint8_t *pixels;
  uint8_t *compressed = NULL;
  size_t compressed_size = 0u;
  int code;
  /* LZW scratch lives on the stack so the allocator footprint is unchanged. */
  uint16_t scratch[NI_GIF_SCRATCH_SIZE / 2u];

  if ((bytes == NULL) || (out == NULL)) {
    ni_set_error(err, err_capacity, "invalid argument");
    return 0;
  }
  memset(out, 0, sizeof(*out));

  code = ni_gif_info_read(bytes, size, &info);
  if (code != NI_GIF_OK) {
    ni_set_error(err, err_capacity, "%s", ni_strerror(NI_FORMAT_GIF, code));
    return 0;
  }

  code = ni_gif_header(bytes, size, &gif);
  if (code != NI_GIF_OK) {
    ni_set_error(err, err_capacity, "%s", ni_strerror(NI_FORMAT_GIF, code));
    return 0;
  }
  code = ni_gif_collect_size(bytes, size, gif.data_offset, &compressed_size);
  if (code != NI_GIF_OK) {
    ni_set_error(err, err_capacity, "%s", ni_strerror(NI_FORMAT_GIF, code));
    return 0;
  }
  if (compressed_size != 0u) {
    compressed = (uint8_t *)ni_stbi_malloc(compressed_size);
    if (compressed == NULL) {
      ni_set_error(err, err_capacity, "%s",
                   ni_strerror(NI_FORMAT_GIF, NI_ERR_OUT_OF_MEMORY));
      return 0;
    }
    code = ni_gif_collect(bytes, size, gif.data_offset, compressed,
                          compressed_size, &compressed_size);
    if (code != NI_GIF_OK) {
      ni_stbi_free(compressed);
      ni_set_error(err, err_capacity, "%s", ni_strerror(NI_FORMAT_GIF, code));
      return 0;
    }
  }

  pixels = (uint8_t *)ni_stbi_malloc(info.data_size);
  if (pixels == NULL) {
    ni_stbi_free(compressed);
    ni_set_error(err, err_capacity, "%s",
                 ni_strerror(NI_FORMAT_GIF, NI_ERR_OUT_OF_MEMORY));
    return 0;
  }

  code = ni_gif_decode(bytes, size, compressed, compressed_size, &info, pixels,
                       info.data_size, scratch, sizeof(scratch));
  ni_stbi_free(compressed);
  if (code != NI_GIF_OK) {
    ni_stbi_free(pixels);
    ni_set_error(err, err_capacity, "%s", ni_strerror(NI_FORMAT_GIF, code));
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
