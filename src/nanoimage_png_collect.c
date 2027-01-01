#include "nanoimage_core.h"

/* Number of IDAT chunks in a PNG stream. */
int ni_png_idat_count(const uint8_t *NI_COUNT(size) bytes, size_t size,
                      size_t *count) {
  size_t off = 8u;
  size_t n = 0u;
  while ((off <= size) && (size - off >= 12u)) {
    uint32_t clen = ni_read_u32be(&bytes[off]);
#if SIZE_MAX <= UINT32_MAX
    /* Reject before adding the framing bytes on narrow size_t targets. */
    if (clen > size - off - 12u) {
      return NI_PNG_ERR_TRUNCATED;
    }
#endif
    size_t total = 8u + (size_t)clen + 4u;
    if (total > size - off) {
      return NI_PNG_ERR_TRUNCATED;
    }
    if ((bytes[off + 4u] == 0x49u) && (bytes[off + 5u] == 0x44u) &&
        (bytes[off + 6u] == 0x41u) && (bytes[off + 7u] == 0x54u)) {
      n += 1u;
    } else if ((bytes[off + 4u] == 0x49u) && (bytes[off + 5u] == 0x45u) &&
               (bytes[off + 6u] == 0x4eu) && (bytes[off + 7u] == 0x44u)) {
      break;
    }
    off += total;
  }
  *count = n;
  return NI_PNG_OK;
}

/* IDAT byte ranges relative to the input stream. */
int ni_png_collect_idat(const uint8_t *NI_COUNT(size) bytes, size_t size,
                        ni_span *NI_COUNT(span_cap) spans, size_t span_cap,
                        size_t *span_count) {
  size_t off = 8u;
  size_t n = 0u;
  while ((off <= size) && (size - off >= 12u)) {
    uint32_t clen = ni_read_u32be(&bytes[off]);
#if SIZE_MAX <= UINT32_MAX
    /* Reject before adding the framing bytes on narrow size_t targets. */
    if (clen > size - off - 12u) {
      return NI_PNG_ERR_TRUNCATED;
    }
#endif
    size_t total = 8u + (size_t)clen + 4u;
    if (total > size - off) {
      return NI_PNG_ERR_TRUNCATED;
    }
    if ((bytes[off + 4u] == 0x49u) && (bytes[off + 5u] == 0x44u) &&
        (bytes[off + 6u] == 0x41u) && (bytes[off + 7u] == 0x54u)) {
      if (n >= span_cap) {
        return NI_PNG_ERR_IDAT_SIZE;
      }
      spans[n].offset = off + 8u;
      spans[n].size = (size_t)clen;
      n += 1u;
    } else if ((bytes[off + 4u] == 0x49u) && (bytes[off + 5u] == 0x45u) &&
               (bytes[off + 6u] == 0x4eu) && (bytes[off + 7u] == 0x44u)) {
      break;
    }
    off += total;
  }
  *span_count = n;
  return NI_PNG_OK;
}
