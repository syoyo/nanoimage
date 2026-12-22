#ifndef NANOIMAGE_JPEG_H_
#define NANOIMAGE_JPEG_H_

#include <stddef.h>
#include <stdint.h>

#include "nanoimage.h"

typedef struct {
  int quality;
} ni_jpeg_write_options;

/* Two-phase decode: read the metadata, then decode into caller buffers.
 * `scratch` must hold at least info->scratch_size bytes. Returns 0 on success
 * or a format error code (see ni_strerror). */
int ni_jpeg_info_read(const uint8_t *bytes, size_t size, ni_image_info *info);
int ni_jpeg_decode(const uint8_t *bytes, size_t size, const ni_image_info *info,
                   uint8_t *out, size_t out_cap, void *scratch,
                   size_t scratch_size);
int ni_load_jpeg_from_memory(const uint8_t *bytes, size_t size, ni_image *out,
                             char *err, size_t err_capacity);
int ni_write_jpeg(const ni_image *image, const ni_jpeg_write_options *options,
                  ni_write_callback write_fn, void *user_data, char *err,
                  size_t err_capacity);
int ni_write_jpeg_to_memory(const ni_image *image,
                            const ni_jpeg_write_options *options,
                            ni_buffer *out, char *err, size_t err_capacity);

#endif
