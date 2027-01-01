#ifndef NANOIMAGE_LOAD_CORE_H_
#define NANOIMAGE_LOAD_CORE_H_

#include "nanoimage_core.h"
#include "../include/nanoimage_info.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Internal allocation-free entry points. The caller provides disjoint
 * storage and keeps the input constant from sizing through decoding. */
int ni_bmp_info_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_bmp_info *parsed, ni_image_info *info, size_t scratch_size);
int ni_tga_info_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_tga_info *parsed, ni_image_info *info, size_t scratch_size);
int ni_gif_info_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_gif_info *parsed, ni_image_info *info, size_t scratch_size);
int ni_jpeg_info_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_jpeg_info *parsed, ni_image_info *info, size_t scratch_size);
int ni_png_info_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_png_info *parsed, ni_image_info *info, size_t scratch_size);
int ni_bmp_load_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_bmp_info *parsed, uint8_t *NI_COUNT(out_cap) out,
                     size_t out_cap);
int ni_tga_load_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_tga_info *parsed, uint8_t *NI_COUNT(out_cap) out,
                     size_t out_cap);
int ni_jpeg_load_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                      ni_jpeg_info *parsed, uint8_t *NI_COUNT(out_cap) out,
                      size_t out_cap, int16_t *NI_COUNT(768) block,
                      uint8_t *NI_COUNT(768) decoded, int64_t *NI_COUNT(64) tmp,
                      ni_jpeg_bit_reader *br);
int ni_gif_load_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     ni_gif_info *parsed, uint8_t *NI_COUNT(data_cap) data,
                     size_t data_cap, uint8_t *NI_COUNT(out_cap) out,
                     size_t out_cap, uint16_t *NI_COUNT(4096) prefix,
                     uint8_t *NI_COUNT(4096) suffix, uint8_t *NI_COUNT(4096) stack,
                     size_t *written);
int ni_png_load_core(const uint8_t *NI_COUNT(size) bytes, size_t size,
                     const ni_png_info *parsed,
                     const uint8_t *NI_COUNT(compressed_size) compressed,
                     size_t compressed_size, uint8_t *NI_COUNT(raw_len) raw,
                     size_t raw_len, uint8_t *NI_COUNT(out_cap) out,
                     size_t out_cap, ni_inflate_scratch *state, size_t *written);

#ifdef __cplusplus
}
#endif
#endif
