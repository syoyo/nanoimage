#include "nanoimage_core.h"

/* Length of the concatenated image-data sub-block stream. */
int ni_gif_collect_size(const uint8_t *NI_COUNT(size) bytes, size_t size,
                        size_t off, size_t *out_size) {
  size_t total = 0u;
  while (off < size) {
    uint8_t n = bytes[off];
    off += 1u;
    if (n == 0u) {
      *out_size = total;
      return NI_GIF_OK;
    }
    if ((size_t)n > size - off) {
      return NI_GIF_ERR_TRUNCATED_STREAM;
    }
    /* Payload length never exceeds the consumed input span. */
    total += (size_t)n;
    off += (size_t)n;
  }
  return NI_GIF_ERR_TRUNCATED_STREAM;
}

/* Copy the image-data sub-blocks into a caller buffer. */
int ni_gif_collect(const uint8_t *NI_COUNT(size) bytes, size_t size, size_t off,
                   uint8_t *NI_COUNT(out_cap) out, size_t out_cap,
                   size_t *out_size) {
  size_t total = 0u;
  while (off < size) {
    uint8_t n = bytes[off];
    size_t i;
    off += 1u;
    if (n == 0u) {
      *out_size = total;
      return NI_GIF_OK;
    }
    if ((size_t)n > size - off) {
      return NI_GIF_ERR_TRUNCATED_STREAM;
    }
    if ((out_cap - total) < (size_t)n) {
      return NI_GIF_ERR_OUTPUT_OVERFLOW;
    }
    for (i = 0u; i < (size_t)n; i++) {
      if (total >= out_cap) {
        return NI_GIF_ERR_OUTPUT_OVERFLOW;
      }
      out[total] = bytes[off + i];
      total += 1u;
    }
    off += (size_t)n;
  }
  return NI_GIF_ERR_TRUNCATED_STREAM;
}
