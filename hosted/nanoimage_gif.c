#include "nanoimage_gif.h"
#include "nanoimage_core.h"

#include "nanoimage_alloc_internal.h"

#include <stdarg.h>
#include <stdio.h>
#include <string.h>

#define NI_GIF_DICT_SIZE 4096u

static void ni_set_error(char *err, size_t cap, const char *fmt, ...) {
  va_list args;

  if ((err == NULL) || (cap == 0u)) {
    return;
  }

  va_start(args, fmt);
  (void)vsnprintf(err, cap, fmt, args);
  va_end(args);
}

static const char *ni_gif_error_message(int code) {
  switch (code) {
    case NI_GIF_ERR_SIGNATURE:
      return "invalid GIF signature";
    case NI_GIF_ERR_DIMENSIONS:
      return "GIF dimensions must be non-zero";
    case NI_GIF_ERR_GLOBAL_TABLE:
      return "truncated GIF global color table";
    case NI_GIF_ERR_EXTENSION:
      return "truncated GIF extension";
    case NI_GIF_ERR_GCE:
      return "invalid GIF graphic control extension";
    case NI_GIF_ERR_IMAGE_DESC:
      return "invalid GIF image descriptor";
    case NI_GIF_ERR_LOCAL_TABLE:
      return "truncated GIF local color table";
    case NI_GIF_ERR_NO_TABLE:
      return "GIF image is missing a color table";
    case NI_GIF_ERR_LZW_HEADER:
      return "truncated GIF LZW header";
    case NI_GIF_ERR_TRUNCATED_STREAM:
      return "truncated GIF LZW stream";
    case NI_GIF_ERR_ENDED_EARLY:
      return "GIF image data ended early";
    case NI_GIF_ERR_CODE:
      return "invalid GIF LZW code";
    case NI_GIF_ERR_DICT:
      return "invalid GIF LZW dictionary chain";
    case NI_GIF_ERR_STACK:
      return "GIF LZW stack overflow";
    case NI_GIF_ERR_OUTPUT_OVERFLOW:
      return "GIF image data overflow";
    case NI_GIF_ERR_PARAMS:
      return "invalid GIF parameters";
    case NI_GIF_ERR_INTRODUCER:
      return "invalid GIF block introducer";
    case NI_GIF_ERR_NO_IMAGE:
      return "no GIF image descriptor found";
    case NI_GIF_ERR_OUT_CAPACITY:
      return "GIF output buffer too small";
    default:
      return "invalid GIF";
  }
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

int ni_load_gif_from_memory(const uint8_t *bytes, size_t size, ni_image *out,
                            char *err, size_t err_capacity) {
  ni_gif_info info;
  uint8_t *pixels;
  uint8_t *compressed = NULL;
  size_t compressed_size = 0u;
  size_t off;
  int code;
  /* LZW scratch lives on the stack so the allocator footprint is unchanged. */
  uint16_t dict_prefix[NI_GIF_DICT_SIZE];
  uint8_t dict_suffix[NI_GIF_DICT_SIZE];
  uint8_t stack[NI_GIF_DICT_SIZE];

  if ((bytes == NULL) || (out == NULL)) {
    ni_set_error(err, err_capacity, "invalid argument");
    return 0;
  }
  memset(out, 0, sizeof(*out));

  code = ni_gif_header(bytes, size, &info);
  if (code != NI_GIF_OK) {
    ni_set_error(err, err_capacity, "%s", ni_gif_error_message(code));
    return 0;
  }

  off = info.data_offset;
  if (!ni_collect_gif_subblocks(bytes, size, &off, &compressed, &compressed_size,
                                err, err_capacity)) {
    return 0;
  }

  pixels = (uint8_t *)ni_stbi_malloc(info.output_size);
  if (pixels == NULL) {
    ni_stbi_free(compressed);
    ni_set_error(err, err_capacity, "out of memory for GIF pixels");
    return 0;
  }

  code = ni_gif_decode_into(bytes, compressed, compressed_size, &info, pixels,
                            info.output_size, dict_prefix, dict_suffix, stack, size);
  ni_stbi_free(compressed);
  if (code != NI_GIF_OK) {
    ni_stbi_free(pixels);
    ni_set_error(err, err_capacity, "%s", ni_gif_error_message(code));
    return 0;
  }

  out->width = info.width;
  out->height = info.height;
  out->channels = 4u;
  out->bit_depth = 8u;
  out->data_size = info.output_size;
  out->data = pixels;
  return 1;
}
