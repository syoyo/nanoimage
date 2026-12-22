#include "nanoimage_core.h"

/* PNG CRC-32 (bitwise, polynomial 0xedb88320), matching the shell's ni_crc32.
 * Kept allocation-free and function-pointer-free for the verified core. */
uint32_t ni_png_crc32(const uint8_t *NI_COUNT(n) data, size_t n) {
  uint32_t crc = 0xffffffffu;
  size_t i;
  for (i = 0u; i < n; i++) {
    int j;
    crc ^= (uint32_t)data[i];
    for (j = 0; j < 8; j++) {
      const uint32_t mask = (uint32_t)-(int32_t)(crc & 1u);
      crc = (crc >> 1u) ^ (0xedb88320u & mask);
    }
  }
  return crc ^ 0xffffffffu;
}

/* One Adam7 pass along an axis (matches ni_pass_size). */
static uint32_t ni_png_pass_size(uint32_t dim, uint32_t start, uint32_t step) {
  if (dim > start) {
    return (dim - start + step - 1u) / step;
  }
  return 0u;
}

/* PNG header: signature, CRC-validated chunk walk into ni_png_info, colour
 * type/depth matrix, and geometry incl. Adam7 raw size. Mirrors the shell's
 * ni_load_png_from_memory header stage, but stores offsets into the input
 * instead of allocating palette/tRNS copies. */
int ni_png_header(const uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(size) bytes, size_t size,
                  ni_png_info *NI_NULLABLE info) {
  size_t off;
  int saw_ihdr = 0;
  int saw_plte = 0;
  int saw_trns = 0;
  int saw_idat = 0;
  int saw_iend = 0;
  int is_cgbi = 0;
  uint32_t width = 0u;
  uint32_t height = 0u;
  uint32_t bit_depth = 0u;
  uint32_t color_type = 0u;
  uint32_t interlace = 0u;
  size_t pal_off = 0u;
  uint32_t pal_entries = 0u;
  size_t trns_off = 0u;
  uint32_t trns_count = 0u;
  size_t idat_size = 0u;
  uint32_t base_ch;
  uint32_t bpp;
  uint32_t bpf;
  uint32_t out_ch;
  uint32_t osb;
  size_t output_size;
  size_t row_bytes;
  size_t raw_size;

  if ((bytes == NULL) || (info == NULL)) {
    return NI_PNG_ERR_SIGNATURE;
  }
  if ((size < 8u) || (bytes[0] != 0x89u) || (bytes[1] != 0x50u) ||
      (bytes[2] != 0x4eu) || (bytes[3] != 0x47u) || (bytes[4] != 0x0du) ||
      (bytes[5] != 0x0au) || (bytes[6] != 0x1au) || (bytes[7] != 0x0au)) {
    return NI_PNG_ERR_SIGNATURE;
  }
  off = 8u;
  while (off + 12u <= size) {
    uint32_t clen = ni_read_u32be(&bytes[off]);
    size_t total = 8u + (size_t)clen + 4u;
    if (off + total > size) {
      return NI_PNG_ERR_TRUNCATED;
    }
    if (ni_png_crc32(&bytes[off + 4u], (size_t)clen + 4u) !=
        ni_read_u32be(&bytes[off + 8u + (size_t)clen])) {
      return NI_PNG_ERR_CRC;
    }
    if ((bytes[off + 4u] == 0x49u) && (bytes[off + 5u] == 0x48u) &&
        (bytes[off + 6u] == 0x44u) && (bytes[off + 7u] == 0x52u)) {
      if (saw_ihdr || (clen != 13u)) {
        return NI_PNG_ERR_IHDR;
      }
      width = ni_read_u32be(&bytes[off + 8u]);
      height = ni_read_u32be(&bytes[off + 12u]);
      bit_depth = bytes[off + 16u];
      color_type = bytes[off + 17u];
      if ((width == 0u) || (height == 0u) ||
          (width > 2147483647u) || (height > 2147483647u)) {
        return NI_PNG_ERR_DIMENSIONS;
      }
      if ((bytes[off + 18u] != 0u) || (bytes[off + 19u] != 0u)) {
        return NI_PNG_ERR_METHOD;
      }
      if ((bytes[off + 20u] != 0u) && (bytes[off + 20u] != 1u)) {
        return NI_PNG_ERR_INTERLACE;
      }
      interlace = bytes[off + 20u];
      saw_ihdr = 1;
    } else if ((bytes[off + 4u] == 0x50u) && (bytes[off + 5u] == 0x4cu) &&
               (bytes[off + 6u] == 0x54u) && (bytes[off + 7u] == 0x45u)) {
      if ((saw_ihdr == 0) || saw_plte || saw_idat || (clen == 0u) ||
          ((clen % 3u) != 0u)) {
        return NI_PNG_ERR_PLTE;
      }
      if ((color_type != 2u) && (color_type != 3u) && (color_type != 6u)) {
        return NI_PNG_ERR_PLTE_TYPE;
      }
      if ((clen / 3u) > 256u) {
        return NI_PNG_ERR_PLTE_SIZE;
      }
      pal_off = off + 8u;
      pal_entries = clen / 3u;
      saw_plte = 1;
    } else if ((bytes[off + 4u] == 0x43u) && (bytes[off + 5u] == 0x67u) &&
               (bytes[off + 6u] == 0x42u) && (bytes[off + 7u] == 0x49u)) {
      if (saw_ihdr || is_cgbi) {
        return NI_PNG_ERR_CGBI_ORDER;
      }
      is_cgbi = 1;
    } else if ((bytes[off + 4u] == 0x74u) && (bytes[off + 5u] == 0x52u) &&
               (bytes[off + 6u] == 0x4eu) && (bytes[off + 7u] == 0x53u)) {
      if ((saw_ihdr == 0) || saw_trns || saw_idat) {
        return NI_PNG_ERR_TRNS_ORDER;
      }
      if ((color_type == 3u) && ((pal_entries == 0u) || (clen > pal_entries))) {
        return NI_PNG_ERR_TRNS;
      }
      trns_off = off + 8u;
      trns_count = clen;
      saw_trns = 1;
    } else if ((bytes[off + 4u] == 0x49u) && (bytes[off + 5u] == 0x44u) &&
               (bytes[off + 6u] == 0x41u) && (bytes[off + 7u] == 0x54u)) {
      if (saw_ihdr == 0) {
        return NI_PNG_ERR_IDAT_ORDER;
      }
      idat_size += (size_t)clen;
      saw_idat = 1;
    } else if ((bytes[off + 4u] == 0x49u) && (bytes[off + 5u] == 0x45u) &&
               (bytes[off + 6u] == 0x4eu) && (bytes[off + 7u] == 0x44u)) {
      if (clen != 0u) {
        return NI_PNG_ERR_IEND;
      }
      saw_iend = 1;
      break;
    }
    off += total;
  }

  if ((saw_ihdr == 0) || (saw_iend == 0) || (idat_size == 0u)) {
    return NI_PNG_ERR_MISSING;
  }
  if (color_type == 0u) {
    base_ch = 1u;
    if (!((bit_depth == 1u) || (bit_depth == 2u) || (bit_depth == 4u) ||
          (bit_depth == 8u) || (bit_depth == 16u))) {
      return 18;
    }
  } else if (color_type == 2u) {
    base_ch = 3u;
    if (!((bit_depth == 8u) || (bit_depth == 16u))) {
      return 19;
    }
  } else if (color_type == 3u) {
    base_ch = 1u;
    if (!((bit_depth == 1u) || (bit_depth == 2u) || (bit_depth == 4u) ||
          (bit_depth == 8u))) {
      return 20;
    }
    if (pal_entries == 0u) {
      return 21;
    }
    if (pal_entries > (1u << bit_depth)) {
      return 22;
    }
  } else if (color_type == 4u) {
    base_ch = 2u;
    if (!((bit_depth == 8u) || (bit_depth == 16u))) {
      return 23;
    }
  } else if (color_type == 6u) {
    base_ch = 4u;
    if (!((bit_depth == 8u) || (bit_depth == 16u))) {
      return 24;
    }
  } else {
    return 25;
  }

  /* Bound row bit arithmetic first, then all seven filtered Adam7 passes.
   * Each pass uses at most height rows of at most 8 * width + 1 bytes. */
  if (!ni_bmp_mul_fits((size_t)width, 64u) ||
      !ni_bmp_mul_fits(7u * (8u * (size_t)width + 8u), (size_t)height)) {
    return NI_PNG_ERR_OUTPUT_OVERFLOW;
  }
  bpp = base_ch * bit_depth;
  bpf = (bpp + 7u) >> 3u;
  if (bpf == 0u) {
    bpf = 1u;
  }
  if (color_type == 3u) {
    out_ch = (trns_count > 0u) ? 4u : 3u;
    osb = 1u;
  } else {
    out_ch = base_ch;
    osb = (bit_depth == 16u) ? 2u : 1u;
  }
  output_size = (size_t)width * (size_t)out_ch * (size_t)osb * (size_t)height;
  row_bytes = ((size_t)width * (size_t)bpp + 7u) >> 3u;
  if (interlace == 0u) {
    raw_size = (row_bytes + 1u) * (size_t)height;
  } else {
    uint32_t pass;
    raw_size = 0u;
    for (pass = 0u; pass < 7u; pass++) {
      uint32_t xs = 0u;
      uint32_t ys = 0u;
      uint32_t xst = 0u;
      uint32_t yst = 0u;
      uint32_t pw;
      uint32_t ph;
      if (pass == 0u) { xs = 0u; ys = 0u; xst = 8u; yst = 8u; }
      else if (pass == 1u) { xs = 4u; ys = 0u; xst = 8u; yst = 8u; }
      else if (pass == 2u) { xs = 0u; ys = 4u; xst = 4u; yst = 8u; }
      else if (pass == 3u) { xs = 2u; ys = 0u; xst = 4u; yst = 4u; }
      else if (pass == 4u) { xs = 0u; ys = 2u; xst = 2u; yst = 4u; }
      else if (pass == 5u) { xs = 1u; ys = 0u; xst = 2u; yst = 2u; }
      else { xs = 0u; ys = 1u; xst = 1u; yst = 2u; }
      pw = ni_png_pass_size(width, xs, xst);
      ph = ni_png_pass_size(height, ys, yst);
      if ((pw != 0u) && (ph != 0u)) {
        size_t rb = ((size_t)pw * (size_t)bpp + 7u) >> 3u;
        raw_size += (rb + 1u) * (size_t)ph;
      }
    }
  }

  info->output_size = output_size;
  info->row_bytes = row_bytes;
  info->raw_size = raw_size;
  info->palette_offset = pal_off;
  info->trns_offset = trns_off;
  info->width = width;
  info->height = height;
  info->palette_entries = pal_entries;
  info->trns_entries = trns_count;
  info->bit_depth = (uint8_t)bit_depth;
  info->color_type = (uint8_t)color_type;
  info->interlace = (uint8_t)interlace;
  info->cgbi = (uint8_t)is_cgbi;
  info->out_channels = (uint8_t)out_ch;
  info->out_sample_bytes = (uint8_t)osb;
  info->bytes_per_pixel = (uint8_t)bpf;
  return NI_PNG_OK;
}

/* Reconstruct one filtered row in place in `raw` at `row_off` (data starts
 * there; `prev_off` is the previous reconstructed row, used when has_prev). */
int ni_png_unfilter_row(uint8_t *NI_COUNT(row_off + rowbytes) raw, size_t row_off,
                        size_t prev_off, int has_prev, size_t rowbytes, size_t bpp,
                        uint8_t filter) {
  size_t i;
  if (filter > 4u) {
    return 0;
  }
  if (filter == 0u) {
    return 1;
  }
  if (filter == 2u) {
    if (has_prev != 0) {
      for (i = 0u; i < rowbytes; i++) {
        raw[row_off + i] = (uint8_t)(raw[row_off + i] + raw[prev_off + i]);
      }
    }
    return 1;
  }
  for (i = 0u; i < rowbytes; i++) {
    uint8_t src = raw[row_off + i];
    uint8_t left = (i >= bpp) ? raw[row_off + i - bpp] : 0u;
    uint8_t up = (has_prev != 0) ? raw[prev_off + i] : 0u;
    uint8_t ul = ((has_prev != 0) && (i >= bpp)) ? raw[prev_off + i - bpp] : 0u;
    if (filter == 1u) {
      raw[row_off + i] = (uint8_t)(src + left);
    } else if (filter == 3u) {
      raw[row_off + i] = (uint8_t)(src + (uint8_t)(((uint16_t)left + (uint16_t)up) >> 1u));
    } else {
      raw[row_off + i] = (uint8_t)(src + ni_paeth(left, up, ul));
    }
  }
  return 1;
}

/* Decode the (already-inflated) raw stream into `out`, unfiltering `raw` in
 * place. Mirrors the C decode loop (Adam7 passes, per-type sample placement,
 * palette + tRNS alpha, CgBI shuffles). `inflate` remains in the shell. */
int ni_png_decode_raw_into(const uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(bytes_size) bytes,
                           uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(raw_len) raw, size_t raw_len,
                           const ni_png_info *NI_NULLABLE info,
                           uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(out_cap) out, size_t out_cap,
                           size_t bytes_size) {
  (void)bytes_size;
  uint32_t width;
  uint32_t height;
  uint32_t ct;
  uint32_t bd;
  uint32_t interlace;
  uint32_t cgbi;
  uint32_t out_ch;
  uint32_t osb;
  size_t bpp_filter;
  size_t pal_off;
  uint32_t pal_entries;
  size_t trns_off;
  uint32_t trns_count;
  uint32_t base_ch;
  uint32_t bits_per_pixel;
  size_t row_stride;
  size_t raw_off = 0u;
  uint32_t pass_count;
  uint32_t pass;

  if ((bytes == NULL) || (raw == NULL) || (info == NULL) || (out == NULL)) {
    return 30;
  }
  if (out_cap < info->output_size) {
    return 30;
  }
  width = info->width;
  height = info->height;
  ct = info->color_type;
  bd = info->bit_depth;
  interlace = info->interlace;
  cgbi = info->cgbi;
  out_ch = info->out_channels;
  osb = info->out_sample_bytes;
  bpp_filter = info->bytes_per_pixel;
  pal_off = info->palette_offset;
  pal_entries = info->palette_entries;
  trns_off = info->trns_offset;
  trns_count = info->trns_entries;
  base_ch = (ct == 3u) ? 1u : out_ch;
  bits_per_pixel = base_ch * bd;
  row_stride = (size_t)out_ch * (size_t)osb;
  pass_count = (interlace == 0u) ? 1u : 7u;

  for (pass = 0u; pass < pass_count; pass++) {
    uint32_t xs = 0u;
    uint32_t ys = 0u;
    uint32_t xst = 0u;
    uint32_t yst = 0u;
    uint32_t pw;
    uint32_t ph;
    size_t rowbytes;
    uint32_t y;
    if (interlace == 0u) {
      xs = 0u; ys = 0u; xst = 1u; yst = 1u;
    } else if (pass == 0u) {
      xs = 0u; ys = 0u; xst = 8u; yst = 8u;
    } else if (pass == 1u) {
      xs = 4u; ys = 0u; xst = 8u; yst = 8u;
    } else if (pass == 2u) {
      xs = 0u; ys = 4u; xst = 4u; yst = 8u;
    } else if (pass == 3u) {
      xs = 2u; ys = 0u; xst = 4u; yst = 4u;
    } else if (pass == 4u) {
      xs = 0u; ys = 2u; xst = 2u; yst = 4u;
    } else if (pass == 5u) {
      xs = 1u; ys = 0u; xst = 2u; yst = 2u;
    } else {
      xs = 0u; ys = 1u; xst = 1u; yst = 2u;
    }
    pw = (interlace == 0u) ? width : ni_png_pass_size(width, xs, xst);
    ph = (interlace == 0u) ? height : ni_png_pass_size(height, ys, yst);
    if ((pw == 0u) || (ph == 0u)) {
      continue;
    }
    rowbytes = (((size_t)pw * (size_t)bits_per_pixel) + 7u) >> 3u;
    for (y = 0u; y < ph; y++) {
      uint8_t filter = raw[raw_off];
      size_t cur_off = raw_off + 1u;
      size_t prev_off = (y == 0u) ? 0u : (raw_off - rowbytes);
      int has_prev = (y == 0u) ? 0 : 1;
      int uf;
      uint32_t dst_y = ys + y * yst;
      uint32_t x;
      uf = ni_png_unfilter_row(raw, cur_off, prev_off, has_prev, rowbytes, bpp_filter, filter);
      if (uf == 0) {
        return 28;
      }
      raw_off += 1u + rowbytes;
      for (x = 0u; x < pw; x++) {
        uint32_t dst_x = xs + x * xst;
        size_t o;
        if ((dst_x >= width) || (dst_y >= height)) {
          continue;
        }
        o = (size_t)dst_y * (size_t)width * row_stride + (size_t)dst_x * row_stride;
        if (ct == 0u) {
          if (bd < 8u) {
            int ok8;
            ok8 = ni_scale_to_8bit(ni_read_packed_bits(&raw[cur_off], (size_t)x, (uint8_t)bd),
                                   (uint8_t)bd, &out[o]);
            if (ok8 == 0) {
              return 18;
            }
          } else if (bd == 8u) {
            out[o] = raw[cur_off + x];
          } else {
            out[o] = raw[cur_off + (size_t)x * 2u];
            out[o + 1u] = raw[cur_off + (size_t)x * 2u + 1u];
          }
        } else if (ct == 2u) {
          if (bd == 8u) {
            size_t s = cur_off + (size_t)x * 3u;
            out[o] = (cgbi != 0u) ? raw[s + 2u] : raw[s];
            out[o + 1u] = raw[s + 1u];
            out[o + 2u] = (cgbi != 0u) ? raw[s] : raw[s + 2u];
          } else {
            size_t s = cur_off + (size_t)x * 6u;
            if (cgbi != 0u) {
              out[o] = raw[s + 4u]; out[o + 1u] = raw[s + 5u]; out[o + 2u] = raw[s + 2u];
              out[o + 3u] = raw[s + 3u]; out[o + 4u] = raw[s]; out[o + 5u] = raw[s + 1u];
            } else {
              out[o] = raw[s]; out[o + 1u] = raw[s + 1u]; out[o + 2u] = raw[s + 2u];
              out[o + 3u] = raw[s + 3u]; out[o + 4u] = raw[s + 4u]; out[o + 5u] = raw[s + 5u];
            }
          }
        } else if (ct == 3u) {
          uint32_t idx = (bd == 8u) ? (uint32_t)raw[cur_off + x]
                                    : ni_read_packed_bits(&raw[cur_off], (size_t)x, (uint8_t)bd);
          if (idx >= pal_entries) {
            return 29;
          }
          out[o] = bytes[pal_off + (size_t)idx * 3u];
          out[o + 1u] = bytes[pal_off + (size_t)idx * 3u + 1u];
          out[o + 2u] = bytes[pal_off + (size_t)idx * 3u + 2u];
          if (out_ch == 4u) {
            out[o + 3u] = (idx < trns_count) ? bytes[trns_off + idx] : 255u;
          }
        } else if (ct == 4u) {
          if (bd == 8u) {
            size_t s = cur_off + (size_t)x * 2u;
            out[o] = raw[s]; out[o + 1u] = raw[s + 1u];
          } else {
            size_t s = cur_off + (size_t)x * 4u;
            out[o] = raw[s]; out[o + 1u] = raw[s + 1u]; out[o + 2u] = raw[s + 2u];
            out[o + 3u] = raw[s + 3u];
          }
        } else {
          if (bd == 8u) {
            size_t s = cur_off + (size_t)x * 4u;
            if (cgbi != 0u) {
              out[o] = raw[s + 2u]; out[o + 1u] = raw[s + 1u]; out[o + 2u] = raw[s];
              out[o + 3u] = raw[s + 3u];
            } else {
              out[o] = raw[s]; out[o + 1u] = raw[s + 1u]; out[o + 2u] = raw[s + 2u];
              out[o + 3u] = raw[s + 3u];
            }
          } else {
            size_t s = cur_off + (size_t)x * 8u;
            if (cgbi != 0u) {
              out[o] = raw[s + 4u]; out[o + 1u] = raw[s + 5u]; out[o + 2u] = raw[s + 2u];
              out[o + 3u] = raw[s + 3u]; out[o + 4u] = raw[s]; out[o + 5u] = raw[s + 1u];
              out[o + 6u] = raw[s + 6u]; out[o + 7u] = raw[s + 7u];
            } else {
              out[o] = raw[s]; out[o + 1u] = raw[s + 1u]; out[o + 2u] = raw[s + 2u];
              out[o + 3u] = raw[s + 3u]; out[o + 4u] = raw[s + 4u]; out[o + 5u] = raw[s + 5u];
              out[o + 6u] = raw[s + 6u]; out[o + 7u] = raw[s + 7u];
            }
          }
        }
      }
    }
  }
  (void)raw_len;
  return 0;
}

/* Number of IDAT chunks in a PNG stream. */
int ni_png_idat_count(const uint8_t *NI_COUNT(size) bytes, size_t size,
                      size_t *count) {
  size_t n = 0u;
  size_t off = 8u;
  while (off + 12u <= size) {
    uint32_t clen = ni_read_u32be(&bytes[off]);
    size_t total = 8u + (size_t)clen + 4u;
    if (off + total > size) {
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

/* IDAT data spans, pointing into the input stream. */
int ni_png_collect_idat(const uint8_t *NI_COUNT(size) bytes, size_t size,
                        ni_span *NI_COUNT(span_cap) spans, size_t span_cap,
                        size_t *span_count) {
  size_t n = 0u;
  size_t off = 8u;
  while (off + 12u <= size) {
    uint32_t clen = ni_read_u32be(&bytes[off]);
    size_t total = 8u + (size_t)clen + 4u;
    if (off + total > size) {
      return NI_PNG_ERR_TRUNCATED;
    }
    if ((bytes[off + 4u] == 0x49u) && (bytes[off + 5u] == 0x44u) &&
        (bytes[off + 6u] == 0x41u) && (bytes[off + 7u] == 0x54u)) {
      if (n >= span_cap) {
        return NI_PNG_ERR_IDAT_SIZE;
      }
      spans[n].data = bytes + off + 8u;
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
