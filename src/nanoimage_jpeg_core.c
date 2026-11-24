#include "nanoimage_core.h"

/* Integer (fixed-point) 8x8 IDCT for the verified core. Separable two-pass with
 * a 2^12 cos table; the intermediate is caller scratch (no local arrays). The
 * float ni_idct_block in the shell is replaced by this. */

static int64_t ni_jpeg_c(int f) {
  return (f == 0) ? 2896 : 4096;
}

static int64_t ni_jpeg_cos(int f, int p) {
  switch (f * 8 + p) {
    case 0:
      return 4096;
    case 1:
      return 4096;
    case 2:
      return 4096;
    case 3:
      return 4096;
    case 4:
      return 4096;
    case 5:
      return 4096;
    case 6:
      return 4096;
    case 7:
      return 4096;
    case 8:
      return 4017;
    case 9:
      return 3406;
    case 10:
      return 2276;
    case 11:
      return 799;
    case 12:
      return -799;
    case 13:
      return -2276;
    case 14:
      return -3406;
    case 15:
      return -4017;
    case 16:
      return 3784;
    case 17:
      return 1567;
    case 18:
      return -1567;
    case 19:
      return -3784;
    case 20:
      return -3784;
    case 21:
      return -1567;
    case 22:
      return 1567;
    case 23:
      return 3784;
    case 24:
      return 3406;
    case 25:
      return -799;
    case 26:
      return -4017;
    case 27:
      return -2276;
    case 28:
      return 2276;
    case 29:
      return 4017;
    case 30:
      return 799;
    case 31:
      return -3406;
    case 32:
      return 2896;
    case 33:
      return -2896;
    case 34:
      return -2896;
    case 35:
      return 2896;
    case 36:
      return 2896;
    case 37:
      return -2896;
    case 38:
      return -2896;
    case 39:
      return 2896;
    case 40:
      return 2276;
    case 41:
      return -4017;
    case 42:
      return 799;
    case 43:
      return 3406;
    case 44:
      return -3406;
    case 45:
      return -799;
    case 46:
      return 4017;
    case 47:
      return -2276;
    case 48:
      return 1567;
    case 49:
      return -3784;
    case 50:
      return 3784;
    case 51:
      return -1567;
    case 52:
      return -1567;
    case 53:
      return 3784;
    case 54:
      return -3784;
    case 55:
      return 1567;
    case 56:
      return 799;
    case 57:
      return -2276;
    case 58:
      return 3406;
    case 59:
      return -4017;
    case 60:
      return 4017;
    case 61:
      return -3406;
    case 62:
      return 2276;
    case 63:
      return -799;
    default:
      return 4096;
  }
}

void ni_jpeg_idct_block(const int16_t *in, uint8_t *out, int64_t *tmp) {
  int u;
  int y;
  int x;
  int v;
  for (u = 0; u < 8; u++) {
    for (y = 0; y < 8; y++) {
      int64_t s = 0;
      for (v = 0; v < 8; v++) {
        s += (int64_t)ni_jpeg_c(v) * (int64_t)in[v * 8 + u] * ni_jpeg_cos(v, y);
      }
      tmp[u * 8 + y] = s >> 12;
    }
  }
  for (y = 0; y < 8; y++) {
    for (x = 0; x < 8; x++) {
      int64_t s = 0;
      int64_t smp;
      int sample;
      for (u = 0; u < 8; u++) {
        s += (int64_t)ni_jpeg_c(u) * tmp[u * 8 + y] * ni_jpeg_cos(u, x);
      }
      smp = (s + ((int64_t)1 << 37)) >> 38;
      sample = (int)smp + 128;
      if (sample < 0) {
        sample = 0;
      }
      if (sample > 255) {
        sample = 255;
      }
      out[y * 8 + x] = (uint8_t)sample;
    }
  }
}

/* JPEG sign extension (moved from the shell). */
int ni_jpeg_extend(uint32_t v, unsigned bits) {
  if ((bits == 0u) || (bits >= 31u)) {
    return (int)v;
  }
  if (v < (1u << (bits - 1u))) {
    return (int)(v + ((~0u) << bits) + 1u);
  }
  return (int)v;
}

/* Parse JPEG markers up to the SOS header, filling ni_jpeg_info (DQT/SOF0/DHT/
 * DRI/reject non-baseline), and record scan_offset = entropy data start. The
 * entropy decode (Huffman/IDCT/MCU) is a separate core function. */
int ni_jpeg_header(const uint8_t *bytes, size_t size, ni_jpeg_info *info) {
  size_t off;
  int saw_sof = 0;

  if ((bytes == NULL) || (info == NULL)) {
    return NI_JPEG_ERR_SOI;
  }
  if ((size < 4u) || (bytes[0] != 0xFFu) || (bytes[1] != 0xD8u)) {
    return NI_JPEG_ERR_SOI;
  }
  off = 2u;
  while ((off + 1u) < size) {
    uint8_t marker;
    while ((off < size) && (bytes[off] == 0xFFu)) {
      off++;
    }
    if (off >= size) {
      break;
    }
    marker = bytes[off];
    off += 1u;
    if (marker == 0xD9u) {
      break;
    }
    if (marker == 0xDAu) {
      uint16_t seg_len;
      uint8_t nscan;
      size_t sos_needed;
      uint8_t c;
      size_t spectral_off;
      if ((off + 2u) > size) {
        return NI_JPEG_ERR_TRUNCATED;
      }
      seg_len = ni_read_u16be(&bytes[off]);
      off += 2u;
      if ((seg_len < 6u) || ((off + (size_t)seg_len - 2u) > size)) {
        return NI_JPEG_ERR_SEG_LENGTH;
      }
      if ((info->width == 0u) || (info->height == 0u) ||
          !((info->channels == 1u) || (info->channels == 3u))) {
        return NI_JPEG_ERR_SOF_LAYOUT;
      }
      nscan = bytes[off];
      if ((nscan != info->channels) || ((nscan != 1u) && (nscan != 3u))) {
        return NI_JPEG_ERR_SCAN_COUNT;
      }
      sos_needed = 1u + (size_t)nscan * 2u + 3u;
      if (((size_t)seg_len - 2u) < sos_needed) {
        return NI_JPEG_ERR_SOS_HEADER;
      }
      for (c = 0u; c < nscan; c++) {
        uint8_t comp_id = bytes[off + 1u + (size_t)c * 2u];
        uint8_t selector = bytes[off + 2u + (size_t)c * 2u];
        uint8_t td = (uint8_t)(selector >> 4u);
        uint8_t ta = (uint8_t)(selector & 0x0Fu);
        uint8_t sof_idx = 255u;
        uint8_t i;
        for (i = 0u; i < info->ncomp; i++) {
          if (info->sof_id[i] == comp_id) {
            sof_idx = i;
            break;
          }
        }
        if ((sof_idx == 255u) || (td > 3u) || (ta > 3u) || (info->have_huff[td] == 0u) ||
            (info->have_huff[4u + ta] == 0u) || (info->have_quant[info->sof_q[sof_idx]] == 0u)) {
          return NI_JPEG_ERR_SELECTORS;
        }
        info->scan_comp[c] = sof_idx;
        info->scan_dc[c] = td;
        info->scan_ac[c] = ta;
      }
      spectral_off = off + 1u + (size_t)nscan * 2u;
      if ((bytes[spectral_off] != 0u) || (bytes[spectral_off + 1u] != 63u) ||
          (bytes[spectral_off + 2u] != 0u)) {
        return NI_JPEG_ERR_SPECTRAL;
      }
      off += (size_t)seg_len - 2u;
      if ((info->have_restart != 0u) && (info->restart != 0u)) {
        return NI_JPEG_ERR_RESTART;
      }
      info->nscan = nscan;
      info->channels = nscan;
      info->scan_offset = off;
      return NI_JPEG_OK;
    }

    if ((off + 2u) > size) {
      return NI_JPEG_ERR_TRUNCATED;
    }
    {
      uint16_t seg_len = ni_read_u16be(&bytes[off]);
      size_t sdl;
      off += 2u;
      if ((seg_len < 2u) || ((off + (size_t)seg_len - 2u) > size)) {
        return NI_JPEG_ERR_SEG_LENGTH;
      }
      sdl = (size_t)seg_len - 2u;

      if (marker == 0xDBu) {
        size_t p = 0u;
        while (p < sdl) {
          uint8_t info_byte;
          uint8_t precision;
          uint8_t table_id;
          size_t i;
          if ((p + 1u) > sdl) {
            return NI_JPEG_ERR_TRUNC_DQT;
          }
          info_byte = bytes[off + p];
          p++;
          precision = (uint8_t)(info_byte >> 4u);
          table_id = (uint8_t)(info_byte & 0x0Fu);
          if ((table_id > 3u) || (precision != 0u)) {
            return NI_JPEG_ERR_QUANT_PRECISION;
          }
          if ((p + 64u) > sdl) {
            return NI_JPEG_ERR_TRUNC_DQT_VALUES;
          }
          for (i = 0u; i < 64u; i++) {
            info->quant[table_id][i] = bytes[off + p + i];
          }
          info->have_quant[table_id] = 1;
          p += 64u;
        }
      } else if (marker == 0xC0u) {
        uint8_t i;
        uint8_t mh = 1u;
        uint8_t mv = 1u;
        if (sdl < 6u) {
          return NI_JPEG_ERR_TRUNC_SOF;
        }
        info->precision = bytes[off];
        info->height = ni_read_u16be(&bytes[off + 1u]);
        info->width = ni_read_u16be(&bytes[off + 3u]);
        info->ncomp = bytes[off + 5u];
        if ((info->precision != 8u) || (info->width == 0u) || (info->height == 0u)) {
          return NI_JPEG_ERR_SOF_PRECISION;
        }
        if ((info->ncomp != 1u) && (info->ncomp != 3u)) {
          return NI_JPEG_ERR_COMP_COUNT;
        }
        if (sdl < (size_t)(6u + 3u * info->ncomp)) {
          return NI_JPEG_ERR_TRUNC_SOF_COMP;
        }
        for (i = 0u; i < info->ncomp; i++) {
          info->sof_id[i] = bytes[off + 6u + i * 3u];
          info->sof_h[i] = (uint8_t)(bytes[off + 7u + i * 3u] >> 4u);
          info->sof_v[i] = (uint8_t)(bytes[off + 7u + i * 3u] & 0x0Fu);
          info->sof_q[i] = bytes[off + 8u + i * 3u];
          if ((info->sof_q[i] > 3u) || (info->sof_h[i] == 0u) || (info->sof_v[i] == 0u) ||
              (info->sof_h[i] > 2u) || (info->sof_v[i] > 2u)) {
            return NI_JPEG_ERR_SAMPLING;
          }
          if (info->sof_h[i] > mh) {
            mh = info->sof_h[i];
          }
          if (info->sof_v[i] > mv) {
            mv = info->sof_v[i];
          }
        }
        info->max_h = mh;
        info->max_v = mv;
        if (info->channels == 0u) {
          info->channels = info->ncomp;
        }
        saw_sof = 1;
      } else if (marker == 0xC4u) {
        size_t p = 0u;
        while (p < sdl) {
          uint8_t hinfo;
          uint8_t cls;
          uint8_t id;
          unsigned count = 0u;
          int i;
          uint8_t idx;
          int code = 0;
          unsigned k = 0u;
          if ((p + 17u) > sdl) {
            return NI_JPEG_ERR_TRUNC_DHT;
          }
          hinfo = bytes[off + p];
          p++;
          cls = (uint8_t)(hinfo >> 4u);
          id = (uint8_t)(hinfo & 0x0Fu);
          if ((id > 3u) || (cls > 1u)) {
            return NI_JPEG_ERR_DHT_CLASS;
          }
          idx = (uint8_t)(cls * 4u + id);
          for (i = 0; i < 16; i++) {
            info->huff_bits[idx][i] = bytes[off + p + (size_t)i];
            count += (unsigned)info->huff_bits[idx][i];
          }
          p += 16u;
          if ((count == 0u) || (count > 256u)) {
            return NI_JPEG_ERR_DHT_COUNT;
          }
          if ((p + (size_t)count) > sdl) {
            return NI_JPEG_ERR_TRUNC_DHT_VALUES;
          }
          for (i = 0; i < (int)count; i++) {
            info->huff_vals[idx][i] = bytes[off + p + (size_t)i];
          }
          p += (size_t)count;
          for (i = 1; i <= 16; i++) {
            if (info->huff_bits[idx][i - 1] == 0u) {
              info->huff_min[idx][i] = 0u;
              info->huff_max[idx][i] = 0xFFFFu;
              info->huff_ptr[idx][i] = -1;
            } else {
              info->huff_ptr[idx][i] = (int16_t)k;
              info->huff_min[idx][i] = (uint16_t)code;
              code += (int)info->huff_bits[idx][i - 1] - 1;
              info->huff_max[idx][i] = (uint16_t)code;
              code++;
              k += (unsigned)info->huff_bits[idx][i - 1];
            }
            code <<= 1;
          }
          info->huff_max[idx][17] = 0xFFFFu;
          info->have_huff[idx] = 1;
        }
      } else if (marker == 0xDDu) {
        if (sdl != 2u) {
          return NI_JPEG_ERR_DRI_LENGTH;
        }
        info->restart = ni_read_u16be(&bytes[off]);
        info->have_restart = 1;
      } else if (((marker >= 0xC1u) && (marker <= 0xCFu) && (marker != 0xC4u) &&
                  (marker != 0xC8u) && (marker != 0xCCu)) || (marker == 0xC2u)) {
        return NI_JPEG_ERR_ENCODING;
      }
      off += sdl;
    }
  }
  (void)saw_sof;
  return NI_JPEG_ERR_NO_SCAN;
}

/* Bit reader over the entropy-coded data (0xFF00 unstuffing), state in a
 * caller-owned struct so helpers need no out-params. */
int ni_jpeg_br_fill(ni_jpeg_bit_reader *br, unsigned need) {
  while (br->bitcount < need) {
    uint8_t b;
    if (br->byte_pos >= br->size) {
      return 0;
    }
    b = br->data[br->byte_pos];
    br->byte_pos += 1u;
    if (b == 0xFFu) {
      if (br->byte_pos >= br->size) {
        br->saw_marker = 1;
        return 0;
      }
      if (br->data[br->byte_pos] == 0x00u) {
        br->byte_pos += 1u;
      } else {
        br->saw_marker = 1;
        br->byte_pos -= 1u;
        return 0;
      }
    }
    br->bitbuf = (br->bitbuf << 8u) | b;
    br->bitcount += 8u;
  }
  return 1;
}

int ni_jpeg_br_get_bits(ni_jpeg_bit_reader *br, unsigned bits) {
  if ((bits == 0u) || (bits > 16u)) {
    return 0;
  }
  if (ni_jpeg_br_fill(br, bits) == 0) {
    return 0;
  }
  br->value = (br->bitbuf >> (br->bitcount - bits)) & ((1u << bits) - 1u);
  br->bitcount -= bits;
  if (br->bitcount == 0u) {
    br->bitbuf = 0u;
  } else {
    br->bitbuf &= (1u << br->bitcount) - 1u;
  }
  return 1;
}

int ni_jpeg_decode_huffman(ni_jpeg_bit_reader *br, const ni_jpeg_info *info, int tbl_idx) {
  uint32_t code = 0u;
  int i;
  if ((tbl_idx < 0) || (tbl_idx > 7) || (info->have_huff[tbl_idx] == 0u)) {
    return 0;
  }
  for (i = 1; i <= 16; i++) {
    uint32_t bit;
    int idx;
    if (ni_jpeg_br_get_bits(br, 1u) == 0) {
      return 0;
    }
    bit = br->value;
    code = (code << 1u) | bit;
    if (info->huff_ptr[tbl_idx][i] < 0) {
      continue;
    }
    if ((code >= info->huff_min[tbl_idx][i]) && (code <= info->huff_max[tbl_idx][i])) {
      idx = (int)info->huff_ptr[tbl_idx][i] + (int)(code - info->huff_min[tbl_idx][i]);
      br->sym = info->huff_vals[tbl_idx][idx];
      return 1;
    }
  }
  return 0;
}
