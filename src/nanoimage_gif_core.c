#include "nanoimage_core.h"

/* GIF header parse: signature, logical screen descriptor, global colour table,
 * then a block walk to the first image descriptor (tracking an optional
 * graphic-control-extension transparency), the (optional) local colour table,
 * and the LZW minimum code size. Records the colour table (an offset into the
 * input) and the offset of the LZW sub-block stream for the shell to collect.
 * Mirrors `NANO.gifHeader`. Sizes cannot overflow: dimensions are 16-bit and
 * colour-table counts are at most 256. */
int ni_gif_header(const uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(size) bytes, size_t size,
                  ni_gif_info *NI_NULLABLE info) {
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
  w = ni_read_u16le(&bytes[6]);
  hgt = ni_read_u16le(&bytes[8]);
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

/* GIF LZW + pixel emit into a caller buffer. Reads the LZW stream from the
 * collected sub-block bytes `data`, expands palette indices to RGBA (palette at
 * `bytes + info->color_offset`), and applies origin/interlace scan order.
 * The dictionary (prefix/suffix) and the LIFO stack come from the caller
 * (`dict_prefix`/`dict_suffix`/`stack`, each 4096 entries) so the core never
 * allocates. Mirrors `NANO.gifLzw` + `NANO.gifPixels`. */
int ni_gif_decode_into(const uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(bytes_size) bytes,
                       const uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(data_size) data,
                       size_t data_size, const ni_gif_info *NI_NULLABLE info,
                       uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(out_cap) out, size_t out_cap,
                       uint16_t *NI_NULLABLE NI_COUNT_OR_NULL(4096) dict_prefix,
                       uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(4096) dict_suffix,
                       uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(4096) stack, size_t bytes_size) {
  (void)bytes_size;
  size_t out_pos = 0u;
  size_t bit_pos = 0u;
  size_t pixel_count;
  size_t color_off;
  size_t color_entries;
  uint32_t width;
  uint32_t height;
  uint32_t x = 0u;
  uint32_t y = 0u;
  uint32_t pass = 0u;
  uint8_t mcs;
  uint8_t transparent_index;
  int has_transparent;
  int interlaced;
  uint16_t clear_code;
  uint16_t end_code;
  uint16_t next_code;
  uint16_t old_code = 0u;
  uint8_t first_char = 0u;
  unsigned code_size;
  int have_old = 0;

  if ((bytes == NULL) || (data == NULL) || (info == NULL) || (out == NULL) ||
      (dict_prefix == NULL) || (dict_suffix == NULL) || (stack == NULL)) {
    return NI_GIF_ERR_PARAMS;
  }
  mcs = info->min_code_size;
  if ((mcs < 2u) || (mcs > 8u)) {
    return NI_GIF_ERR_PARAMS;
  }
  if (out_cap < info->output_size) {
    return NI_GIF_ERR_OUT_CAPACITY;
  }
  width = (uint32_t)info->width;
  height = (uint32_t)info->height;
  pixel_count = (size_t)width * (size_t)height;
  color_off = info->color_offset;
  color_entries = info->color_entries;
  transparent_index = info->transparent_index;
  has_transparent = (int)info->has_transparent;
  interlaced = (int)info->interlaced;
  clear_code = (uint16_t)(1u << mcs);
  end_code = (uint16_t)(clear_code + 1u);
  next_code = (uint16_t)(end_code + 1u);
  code_size = (unsigned)mcs + 1u;

  while (out_pos < pixel_count) {
    uint16_t code = 0u;
    uint16_t in_code;
    size_t stack_size = 0u;
    int ok = 0;
    if ((code_size != 0u) && (code_size <= 12u) &&
        (bit_pos + (size_t)code_size <= data_size * 8u)) {
      size_t byte_pos = bit_pos / 8u;
      unsigned shift = (unsigned)(bit_pos % 8u);
      uint32_t bits = 0u;
      unsigned i;
      for (i = 0u; (i < 3u) && (byte_pos + i < data_size); i++) {
        bits |= (uint32_t)data[byte_pos + i] << (unsigned)(8u * i);
      }
      code = (uint16_t)((bits >> shift) & ((1u << code_size) - 1u));
      ok = 1;
    }
    if (ok == 0) {
      return NI_GIF_ERR_TRUNCATED_STREAM;
    }
    bit_pos += (size_t)code_size;
    if (code == clear_code) {
      next_code = (uint16_t)(end_code + 1u);
      code_size = (unsigned)mcs + 1u;
      have_old = 0;
      continue;
    }
    if (code == end_code) {
      break;
    }
    if ((code > next_code) || ((code == next_code) && (have_old == 0))) {
      return NI_GIF_ERR_CODE;
    }
    in_code = code;
    if (code == next_code) {
      stack[stack_size] = first_char;
      stack_size = stack_size + 1u;
      code = old_code;
    }
    while (code >= clear_code) {
      if ((code >= next_code) || (stack_size >= 4096u)) {
        return NI_GIF_ERR_DICT;
      }
      stack[stack_size] = dict_suffix[code];
      stack_size = stack_size + 1u;
      code = dict_prefix[code];
    }
    first_char = (uint8_t)code;
    if (stack_size >= 4096u) {
      return NI_GIF_ERR_STACK;
    }
    stack[stack_size] = first_char;
    stack_size = stack_size + 1u;
    while (stack_size > 0u) {
      uint8_t idx;
      size_t o;
      stack_size = stack_size - 1u;
      idx = stack[stack_size];
      if (out_pos >= pixel_count) {
        return NI_GIF_ERR_OUTPUT_OVERFLOW;
      }
      if (y >= height) {
        return NI_GIF_ERR_OUTPUT_OVERFLOW;
      }
      if ((size_t)idx >= color_entries) {
        return NI_GIF_ERR_CODE;
      }
      o = (((size_t)y * (size_t)width + (size_t)x) * 4u);
      out[o] = bytes[color_off + (size_t)idx * 3u];
      out[o + 1u] = bytes[color_off + (size_t)idx * 3u + 1u];
      out[o + 2u] = bytes[color_off + (size_t)idx * 3u + 2u];
      out[o + 3u] = (has_transparent != 0 && idx == transparent_index) ? 0u : 255u;
      out_pos++;
      x++;
      if (x >= width) {
        x = 0u;
        if (interlaced != 0) {
          uint32_t step = (pass <= 1u) ? 8u : ((pass == 2u) ? 4u : 2u);
          y += step;
          while ((pass < 4u) && (y >= height)) {
            pass++;
            if (pass >= 4u) {
              break;
            }
            y = (pass == 1u) ? 4u : ((pass == 2u) ? 2u : 1u);
          }
        } else {
          y++;
        }
      }
    }
    if ((have_old != 0) && (next_code < 4096u)) {
      dict_prefix[next_code] = old_code;
      dict_suffix[next_code] = first_char;
      next_code++;
      if ((next_code == (1u << code_size)) && (code_size < 12u)) {
        code_size++;
      }
    }
    old_code = in_code;
    have_old = 1;
  }
  if (out_pos != pixel_count) {
    return NI_GIF_ERR_ENDED_EARLY;
  }
  return NI_GIF_OK;
}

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
    if (off + (size_t)n > size) {
      return NI_GIF_ERR_TRUNCATED_STREAM;
    }
    if (!ni_size_add(total, (size_t)n, &total)) {
      return NI_GIF_ERR_OUTPUT_OVERFLOW;
    }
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
    if (off + (size_t)n > size) {
      return NI_GIF_ERR_TRUNCATED_STREAM;
    }
    if ((out_cap - total) < (size_t)n) {
      return NI_GIF_ERR_OUTPUT_OVERFLOW;
    }
    for (i = 0u; i < (size_t)n; i++) {
      out[total + i] = bytes[off + i];
    }
    total += (size_t)n;
    off += (size_t)n;
  }
  return NI_GIF_ERR_TRUNCATED_STREAM;
}
