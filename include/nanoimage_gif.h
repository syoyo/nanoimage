#ifndef NANOIMAGE_GIF_H_
#define NANOIMAGE_GIF_H_

#include <stddef.h>
#include <stdint.h>

#include "nanoimage.h"

/* Two-phase decode: read the metadata, then decode into caller buffers.
 * `data` is the concatenated image-data sub-block stream. `scratch` must hold
 * at least info->scratch_size bytes. Returns 0 on success or a format error
 * code (see ni_strerror). */
int ni_gif_info_read(const uint8_t *bytes, size_t size, ni_image_info *info);
int ni_gif_decode(const uint8_t *bytes, size_t size, const uint8_t *data,
                  size_t data_size, const ni_image_info *info, uint8_t *out,
                  size_t out_cap, void *scratch, size_t scratch_size);
int ni_load_gif_from_memory(const uint8_t *bytes, size_t size, ni_image *out,
                            char *err, size_t err_capacity);
int ni_write_gif(const ni_image *image, ni_write_callback write_fn,
                 void *user_data, char *err, size_t err_capacity);
int ni_write_gif_to_memory(const ni_image *image, ni_buffer *out, char *err,
                           size_t err_capacity);

#endif
