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

static int ni_collect_gif_subblocks(const uint8_t *bytes, size_t size,
                                    size_t *off, uint8_t **out_data,
                                    size_t *out_size, char *err,
                                    size_t err_capacity) {
  uint8_t *data = NULL;
  size_t total = 0u;

  while (*off < size) {
    uint8_t block_len = bytes[*off];
    *off += 1u;
    if (block_len == 0u) {
      *out_data = data;
      *out_size = total;
      return 1;
    }
    if (*off + (size_t)block_len > size) {
      ni_stbi_free(data);
      ni_set_error(err, err_capacity, "truncated GIF image data");
      return 0;
    }
    if (!ni_size_add(total, (size_t)block_len, &total)) {
      ni_stbi_free(data);
      ni_set_error(err, err_capacity, "GIF image data too large");
      return 0;
    }
    {
      uint8_t *new_data = (uint8_t *)ni_stbi_realloc(data, total);
      if (new_data == NULL) {
        ni_stbi_free(data);
        ni_set_error(err, err_capacity, "out of memory for GIF image data");
        return 0;
      }
      data = new_data;
    }
    memcpy(data + total - (size_t)block_len, bytes + *off, (size_t)block_len);
    *off += (size_t)block_len;
  }

  ni_stbi_free(data);
  ni_set_error(err, err_capacity, "truncated GIF image data stream");
  return 0;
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
  uint8_t *pixels;
  uint8_t *compressed = NULL;
  size_t compressed_size = 0u;
  size_t off;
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

  {
    ni_gif_info gif;

    code = ni_gif_header(bytes, size, &gif);
    if (code != NI_GIF_OK) {
      ni_set_error(err, err_capacity, "%s", ni_strerror(NI_FORMAT_GIF, code));
      return 0;
    }
    off = gif.data_offset;
  }
  if (!ni_collect_gif_subblocks(bytes, size, &off, &compressed, &compressed_size,
                                err, err_capacity)) {
    return 0;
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
