#include "nanoimage_load_core.h"

/* The hosted layer owns the parsed record, scratch and output storage.
 * Keep all calls that mutate these objects in statement position. */

int ni_bmp_info_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_bmp_info *parsed, ni_image_info *info, size_t scratch_size) {
  int code;
  size_t row;
  code = ni_bmp_header(bytes, size, parsed);
  if (code != 0) {
    return code;
  }
  row = parsed->output_size / (size_t)parsed->height;
  info->width = parsed->width;
  info->height = parsed->height;
  info->channels = parsed->channels;
  info->bit_depth = 8u;
  info->row_stride = row;
  info->data_size = parsed->output_size;
  info->scratch_size = scratch_size;
  return 0;
}

int ni_tga_info_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_tga_info *parsed, ni_image_info *info, size_t scratch_size) {
  int code;
  size_t row;
  code = ni_tga_header(bytes, size, parsed);
  if (code != 0) {
    return code;
  }
  row = parsed->output_size / (size_t)parsed->height;
  info->width = parsed->width;
  info->height = parsed->height;
  info->channels = parsed->channels;
  info->bit_depth = 8u;
  info->row_stride = row;
  info->data_size = parsed->output_size;
  info->scratch_size = scratch_size;
  return 0;
}

int ni_gif_info_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_gif_info *parsed, ni_image_info *info, size_t scratch_size) {
  int code;
  size_t row;
  code = ni_gif_header(bytes, size, parsed);
  if (code != 0) {
    return code;
  }
  row = parsed->output_size / (size_t)parsed->height;
  info->width = parsed->width;
  info->height = parsed->height;
  info->channels = 4u;
  info->bit_depth = 8u;
  info->row_stride = row;
  info->data_size = parsed->output_size;
  info->scratch_size = scratch_size;
  return 0;
}

int ni_jpeg_info_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_jpeg_info *parsed, ni_image_info *info, size_t scratch_size) {
  int code;
  size_t row;
  code = ni_jpeg_header(bytes, size, parsed);
  if (code != 0) {
    return code;
  }
  row = (size_t)parsed->width * (size_t)parsed->channels;
#if SIZE_MAX <= UINT32_MAX
  if (row > SIZE_MAX / (size_t)parsed->height) {
    return NI_JPEG_ERR_PIXEL_OVERFLOW;
  }
#endif
  info->width = parsed->width;
  info->height = parsed->height;
  info->channels = parsed->channels;
  info->bit_depth = 8u;
  info->row_stride = row;
  info->data_size = row * (size_t)parsed->height;
  info->scratch_size = scratch_size;
  return 0;
}

int ni_png_info_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_png_info *parsed, ni_image_info *info, size_t scratch_size) {
  int code;
  size_t row;
  code = ni_png_header(bytes, size, parsed);
  if (code != 0) {
    return code;
  }
  row = parsed->output_size / (size_t)parsed->height;
  info->width = parsed->width;
  info->height = parsed->height;
  info->channels = parsed->out_channels;
  info->bit_depth = (parsed->color_type == 3u) ? 8u : parsed->bit_depth;
  info->row_stride = row;
  info->data_size = parsed->output_size;
  info->scratch_size = scratch_size;
  return 0;
}

int ni_bmp_load_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_bmp_info *parsed, uint8_t *NI_COUNT(out_cap) out,
                     size_t out_cap) {
  int code;
  code = ni_bmp_header(bytes, size, parsed);
  if (code != 0) {
    return code;
  }
  code = ni_bmp_decode_into(bytes, size, parsed, out, out_cap);
  return code;
}

int ni_tga_load_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_tga_info *parsed, uint8_t *NI_COUNT(out_cap) out,
                     size_t out_cap) {
  int code;
  code = ni_tga_header(bytes, size, parsed);
  if (code != 0) {
    return code;
  }
  if (out_cap < parsed->output_size) {
    return NI_ERR_OUT_TOO_SMALL;
  }
  code = ni_tga_decode_into(bytes, size, parsed, out, out_cap);
  return code;
}

int ni_jpeg_load_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                      ni_jpeg_info *parsed, uint8_t *NI_COUNT(out_cap) out,
                      size_t out_cap, int16_t *NI_COUNT(768) block,
                      uint8_t *NI_COUNT(768) decoded, int64_t *NI_COUNT(64) tmp,
                      ni_jpeg_bit_reader *br) {
  int code;
  code = ni_jpeg_header(bytes, size, parsed);
  if (code != 0) {
    return code;
  }
  code = ni_jpeg_decode_into(bytes, size, parsed, out, out_cap, block, decoded,
                             tmp, br);
  return code;
}

int ni_gif_load_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_gif_info *parsed, uint8_t *NI_COUNT(data_cap) data,
                     size_t data_cap, uint8_t *NI_COUNT(out_cap) out,
                     size_t out_cap, uint16_t *NI_COUNT(4096) prefix,
                     uint8_t *NI_COUNT(4096) suffix, uint8_t *NI_COUNT(4096) stack,
                     size_t *written) {
  int code;
  size_t data_size;
  code = ni_gif_header(bytes, size, parsed);
  if (code != 0) {
    return code;
  }
  code = ni_gif_collect(bytes, size, parsed->data_offset, data, data_cap, written);
  if (code != 0) {
    return code;
  }
  data_size = *written;
  if (data_size > data_cap) {
    return NI_GIF_ERR_TRUNCATED_STREAM;
  }
  code = ni_gif_decode_into(bytes, data, data_size, parsed, out, out_cap,
                            prefix, suffix, stack, size);
  return code;
}

/* Header and IDAT collection precede this call. raw_len is the exact
 * checked raw_size, including the per-row filter bytes. */
int ni_png_load_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     const ni_png_info *parsed,
                     const uint8_t *NI_COUNT(compressed_size) compressed,
                     size_t compressed_size, uint8_t *NI_COUNT(raw_len) raw,
                     size_t raw_len, uint8_t *NI_COUNT(out_cap) out,
                     size_t out_cap, ni_inflate_scratch *state, size_t *written) {
  int code;
  if (parsed->cgbi != 0u) {
    code = ni_inflate_raw(compressed, compressed_size, raw, raw_len, written, state);
  } else {
    code = ni_inflate_zlib(compressed, compressed_size, raw, raw_len, written, state);
  }
  if (code != NI_INFLATE_OK) {
    return NI_ERR_INFLATE;
  }
  if (*written != raw_len) {
    return NI_PNG_ERR_IDAT_SIZE;
  }
  code = ni_png_decode_raw_into(bytes, raw, raw_len, parsed, out, out_cap, size);
  return code;
}
