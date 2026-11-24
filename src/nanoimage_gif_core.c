#include "nanoimage_core.h"

/* GIF header parse: signature, logical screen descriptor, global colour table,
 * then a block walk to the first image descriptor (tracking an optional
 * graphic-control-extension transparency), the (optional) local colour table,
 * and the LZW minimum code size. Records the colour table (an offset into the
 * input) and the offset of the LZW sub-block stream for the shell to collect.
 * Mirrors `NANO.gifHeader`. Sizes cannot overflow: dimensions are 16-bit and
 * colour-table counts are at most 256. */
int ni_gif_header(const uint8_t *bytes, size_t size, ni_gif_info *info) {
  size_t off = 13u;
  size_t gct_off = 0u;
  size_t gct_entries = 0u;
  uint8_t transparent_index = 0u;
  int has_transparent = 0;
  uint16_t w;
  uint16_t hgt;
  uint8_t packed;

  if ((bytes == NULL) || (info == NULL)) {
    return NI_GIF_ERR_PARAMS;
  }
  if (size < 13u) {
    return NI_GIF_ERR_SIGNATURE;
  }
  if ((bytes[0] != 0x47u) || (bytes[1] != 0x49u) || (bytes[2] != 0x46u) ||
      (bytes[3] != 0x38u)) {
    return NI_GIF_ERR_SIGNATURE;
  }
  if ((bytes[4] != 0x37u) && (bytes[4] != 0x39u)) {
    return NI_GIF_ERR_SIGNATURE;
  }
  if (bytes[5] != 0x61u) {
    return NI_GIF_ERR_SIGNATURE;
  }
  w = ni_read_u16le(&bytes[6u]);
  hgt = ni_read_u16le(&bytes[8u]);
  packed = bytes[10];
  if ((w == 0u) || (hgt == 0u)) {
    return NI_GIF_ERR_DIMENSIONS;
  }
  if ((packed & 0x80u) != 0u) {
    size_t count = (size_t)1u << ((packed & 0x07u) + 1u);
    size_t bytes_needed = count * 3u;
    if (13u + bytes_needed > size) {
      return NI_GIF_ERR_GLOBAL_TABLE;
    }
    gct_off = 13u;
    gct_entries = count;
    off = 13u + bytes_needed;
  }

  while (off < size) {
    uint8_t intro = bytes[off];
    off += 1u;
    if (intro == 0x3bu) {
      return NI_GIF_ERR_NO_IMAGE;
    }
    if (intro == 0x21u) {
      uint8_t label;
      if (off >= size) {
        return NI_GIF_ERR_EXTENSION;
      }
      label = bytes[off];
      off += 1u;
      if (label == 0xf9u) {
        if ((off + 6u > size) || (bytes[off] != 4u)) {
          return NI_GIF_ERR_GCE;
        }
        has_transparent = (bytes[off + 1u] & 0x01u) != 0u;
        transparent_index = bytes[off + 4u];
        off += 5u;
        if (bytes[off] != 0u) {
          return NI_GIF_ERR_GCE;
        }
        off += 1u;
      } else {
        int done = 0;
        while (off < size) {
          uint8_t len = bytes[off];
          off += 1u;
          if (len == 0u) {
            done = 1;
            break;
          }
          if (off + (size_t)len > size) {
            return NI_GIF_ERR_EXTENSION;
          }
          off += (size_t)len;
        }
        if (done == 0) {
          return NI_GIF_ERR_EXTENSION;
        }
      }
      continue;
    }
    if (intro == 0x2cu) {
      uint16_t iw;
      uint16_t ih;
      uint8_t ipacked;
      size_t l_entries = 0u;
      size_t c_off;
      size_t c_entries;
      size_t after;
      if (off + 9u > size) {
        return NI_GIF_ERR_IMAGE_DESC;
      }
      iw = ni_read_u16le(&bytes[off + 4u]);
      ih = ni_read_u16le(&bytes[off + 6u]);
      ipacked = bytes[off + 8u];
      off += 9u;
      if ((iw == 0u) || (ih == 0u)) {
        return NI_GIF_ERR_IMAGE_DESC;
      }
      if ((ipacked & 0x80u) != 0u) {
        l_entries = (size_t)1u << ((ipacked & 0x07u) + 1u);
      }
      if (l_entries != 0u) {
        if (off + l_entries * 3u > size) {
          return NI_GIF_ERR_LOCAL_TABLE;
        }
        c_off = off;
        c_entries = l_entries;
        after = off + l_entries * 3u;
      } else {
        c_off = gct_off;
        c_entries = gct_entries;
        after = off;
      }
      if (c_entries == 0u) {
        return NI_GIF_ERR_NO_TABLE;
      }
      if (after >= size) {
        return NI_GIF_ERR_LZW_HEADER;
      }
      info->output_size = (size_t)iw * (size_t)ih * 4u;
      info->color_offset = c_off;
      info->color_entries = c_entries;
      info->data_offset = after + 1u;
      info->width = iw;
      info->height = ih;
      info->min_code_size = bytes[after];
      info->transparent_index = transparent_index;
      info->has_transparent = (uint8_t)has_transparent;
      info->interlaced = (uint8_t)((ipacked & 0x40u) != 0u);
      return NI_GIF_OK;
    }
    return NI_GIF_ERR_INTRODUCER;
  }
  return NI_GIF_ERR_NO_IMAGE;
}
