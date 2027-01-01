#ifndef NANOIMAGE_BMP_H_
#define NANOIMAGE_BMP_H_

#include <stddef.h>
#include <stdint.h>

#include "nanoimage.h"

/* Two-phase decode: read the metadata, then decode into caller buffers.
 * Returns 0 on success or a format error code (see ni_strerror). */
int ni_bmp_info_read(const uint8_t *bytes, size_t size, ni_image_info *info);
int ni_bmp_decode(const uint8_t *bytes, size_t size, const ni_image_info *info,
                  uint8_t *out, size_t out_cap);
int ni_load_bmp_from_memory(const uint8_t *bytes, size_t size, ni_image *out,
                            char *err, size_t err_capacity);
int ni_write_bmp(const ni_image *image, ni_write_callback write_fn,
                 void *user_data, char *err, size_t err_capacity);
int ni_write_bmp_to_memory(const ni_image *image, ni_buffer *out, char *err,
                           size_t err_capacity);

#endif
