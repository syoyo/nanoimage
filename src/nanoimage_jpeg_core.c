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

static int64_t ni_jpeg_idct_acc_i16(const int16_t *NI_COUNT(64) in, int u, int y) {
  int v;
  int64_t s = 0;
  for (v = 0; v < 8; v++) {
    s += (int64_t)ni_jpeg_c(v) * (int64_t)in[v * 8 + u] * ni_jpeg_cos(v, y);
  }
  return s;
}

static int64_t ni_jpeg_idct_acc_i64(const int64_t *NI_COUNT(64) tmp, int y, int x) {
  int u;
  int64_t s = 0;
  for (u = 0; u < 8; u++) {
    s += (int64_t)ni_jpeg_c(u) * tmp[u * 8 + y] * ni_jpeg_cos(u, x);
  }
  return s;
}

static uint8_t ni_jpeg_idct_finish(int64_t s) {
  int64_t smp = (s + ((int64_t)1 << 37)) >> 38;
  return ni_clamp_u8((int)(smp + 128));
}

static void ni_jpeg_idct_pass1(const int16_t *NI_COUNT(64) in, int64_t *NI_COUNT(64) tmp) {
  int u;
  int y;
  for (u = 0; u < 8; u++) {
    for (y = 0; y < 8; y++) {
      int64_t s = ni_jpeg_idct_acc_i16(in, u, y);
      tmp[u * 8 + y] = s >> 12;
    }
  }
}

static void ni_jpeg_idct_pass2(const int64_t *NI_COUNT(64) tmp, uint8_t *NI_COUNT(64) out) {
  int y;
  int x;
  for (y = 0; y < 8; y++) {
    for (x = 0; x < 8; x++) {
      int64_t s = ni_jpeg_idct_acc_i64(tmp, y, x);
      out[y * 8 + x] = ni_jpeg_idct_finish(s);
    }
  }
}

void ni_jpeg_idct_block(const int16_t *NI_COUNT(64) in, uint8_t *NI_COUNT(64) out,
                        int64_t *NI_COUNT(64) tmp) {
  ni_jpeg_idct_pass1(in, tmp);
  ni_jpeg_idct_pass2(tmp, out);
}

/* JPEG sign extension (moved from the shell). */
int ni_jpeg_extend(uint32_t v, unsigned bits) {
  unsigned shift;
  if ((bits == 0u) || (bits >= 31u)) {
    return (int)v;
  }
  shift = bits - 1u;
  if (v < (1u << shift)) {
    return (int)(v + ((~0u) << bits) + 1u);
  }
  return (int)v;
}

/* JPEG marker parsers.  Split out of `ni_jpeg_header` so each segment has its
 * own small translated function (the proof then composes small refinements). */
static int ni_jpeg_header_dqt(const uint8_t *NI_COUNT(off + sdl) bytes, ni_jpeg_info *info,
                              size_t off, size_t sdl) {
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
  return NI_JPEG_OK;
}

static int ni_jpeg_header_sof(const uint8_t *NI_COUNT(off + sdl) bytes, ni_jpeg_info *info,
                              size_t off, size_t sdl) {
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
  return NI_JPEG_OK;
}

static int ni_jpeg_header_dht(const uint8_t *NI_COUNT(off + sdl) bytes, ni_jpeg_info *info,
                              size_t off, size_t sdl) {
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
  return NI_JPEG_OK;
}

static int ni_jpeg_header_sos(const uint8_t *NI_COUNT(size) bytes, size_t size,
                              ni_jpeg_info *info, size_t off) {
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

/* Walk markers up to the SOS header, filling the info struct. */
static int ni_jpeg_header_walk(const uint8_t *NI_COUNT(size) bytes, size_t size,
                               ni_jpeg_info *info) {
  size_t off;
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
      int sos_rc;
      sos_rc = ni_jpeg_header_sos(bytes, size, info, off);
      return sos_rc;
    }
    if ((off + 2u) > size) {
      return NI_JPEG_ERR_TRUNCATED;
    }
    {
      uint16_t seg_len = ni_read_u16be(&bytes[off]);
      size_t sdl;
      int rc;
      off += 2u;
      if ((seg_len < 2u) || ((off + (size_t)seg_len - 2u) > size)) {
        return NI_JPEG_ERR_SEG_LENGTH;
      }
      sdl = (size_t)seg_len - 2u;

      if (marker == 0xDBu) {
        rc = ni_jpeg_header_dqt(bytes, info, off, sdl);
        if (rc != 0) {
          return rc;
        }
      } else if (marker == 0xC0u) {
        rc = ni_jpeg_header_sof(bytes, info, off, sdl);
        if (rc != 0) {
          return rc;
        }
      } else if (marker == 0xC4u) {
        rc = ni_jpeg_header_dht(bytes, info, off, sdl);
        if (rc != 0) {
          return rc;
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
  return NI_JPEG_ERR_NO_SCAN;
}

/* Parse JPEG markers up to the SOS header, filling ni_jpeg_info (DQT/SOF0/DHT/
 * DRI/reject non-baseline), and record scan_offset = entropy data start. The
 * entropy decode (Huffman/IDCT/MCU) is a separate core function. */
int ni_jpeg_header(const uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(size) bytes, size_t size,
                   ni_jpeg_info *NI_NULLABLE info) {
  if ((bytes == NULL) || (info == NULL)) {
    return NI_JPEG_ERR_SOI;
  }
  if ((size < 4u) || (bytes[0] != 0xFFu) || (bytes[1] != 0xD8u)) {
    return NI_JPEG_ERR_SOI;
  }
  {
    int rc;
    rc = ni_jpeg_header_walk(bytes, size, info);
    return rc;
  }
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
  int ok;
  if ((bits == 0u) || (bits > 16u)) {
    return 0;
  }
  ok = ni_jpeg_br_fill(br, bits);
  if (ok == 0) {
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
  int gok;
  if ((tbl_idx < 0) || (tbl_idx > 7) || (info->have_huff[tbl_idx] == 0u)) {
    return 0;
  }
  for (i = 1; i <= 16; i++) {
    uint32_t bit;
    int idx;
    gok = ni_jpeg_br_get_bits(br, 1u);
    if (gok == 0) {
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

int ni_jpeg_zigzag(int k) {
  switch (k) {
    case 0:
      return 0;
    case 1:
      return 1;
    case 2:
      return 8;
    case 3:
      return 16;
    case 4:
      return 9;
    case 5:
      return 2;
    case 6:
      return 3;
    case 7:
      return 10;
    case 8:
      return 17;
    case 9:
      return 24;
    case 10:
      return 32;
    case 11:
      return 25;
    case 12:
      return 18;
    case 13:
      return 11;
    case 14:
      return 4;
    case 15:
      return 5;
    case 16:
      return 12;
    case 17:
      return 19;
    case 18:
      return 26;
    case 19:
      return 33;
    case 20:
      return 40;
    case 21:
      return 48;
    case 22:
      return 41;
    case 23:
      return 34;
    case 24:
      return 27;
    case 25:
      return 20;
    case 26:
      return 13;
    case 27:
      return 6;
    case 28:
      return 7;
    case 29:
      return 14;
    case 30:
      return 21;
    case 31:
      return 28;
    case 32:
      return 35;
    case 33:
      return 42;
    case 34:
      return 49;
    case 35:
      return 56;
    case 36:
      return 57;
    case 37:
      return 50;
    case 38:
      return 43;
    case 39:
      return 36;
    case 40:
      return 29;
    case 41:
      return 22;
    case 42:
      return 15;
    case 43:
      return 23;
    case 44:
      return 30;
    case 45:
      return 37;
    case 46:
      return 44;
    case 47:
      return 51;
    case 48:
      return 58;
    case 49:
      return 59;
    case 50:
      return 52;
    case 51:
      return 45;
    case 52:
      return 38;
    case 53:
      return 31;
    case 54:
      return 39;
    case 55:
      return 46;
    case 56:
      return 53;
    case 57:
      return 60;
    case 58:
      return 61;
    case 59:
      return 54;
    case 60:
      return 47;
    case 61:
      return 55;
    case 62:
      return 62;
    case 63:
      return 63;
    default:
      return 0;
  }
}

int ni_jpeg_decode_into(const uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(size) bytes, size_t size,
                        const ni_jpeg_info *NI_NULLABLE info,
                        uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(out_cap) out, size_t out_cap,
                        int16_t *NI_NULLABLE NI_COUNT_OR_NULL(768) block,
                        uint8_t *NI_NULLABLE NI_COUNT_OR_NULL(768) decoded,
                        int64_t *NI_NULLABLE NI_COUNT_OR_NULL(64) idct_tmp,
                        ni_jpeg_bit_reader *br) {
  uint32_t width;
  uint32_t height;
  uint8_t channels;
  size_t pixel_stride;
  size_t max_h;
  size_t max_v;
  size_t mcu_w;
  size_t mcu_h;
  size_t mcu_x;
  size_t mcu_y;
  size_t bx;
  size_t by;
  uint8_t c;
  int pd0 = 0;
  int pd1 = 0;
  int pd2 = 0;
  int pdc;
  unsigned k;
  uint8_t bi;
  uint8_t sym;
  uint32_t bval;
  int ext;
  int ok;

  if ((bytes == NULL) || (info == NULL) || (out == NULL) || (block == NULL) ||
      (decoded == NULL) || (idct_tmp == NULL)) {
    return 11;
  }
  width = info->width;
  height = info->height;
  channels = info->channels;
  pixel_stride = (size_t)width * (size_t)channels;
  if (pixel_stride == 0u) {
    return 11;
  }
  if ((size_t)height > (SIZE_MAX / pixel_stride)) {
    return 11;
  }
  if (out_cap < pixel_stride * (size_t)height) {
    return 11;
  }
  if ((info->have_restart != 0u) && (info->restart != 0u)) {
    return 10;
  }
  max_h = (size_t)info->max_h;
  max_v = (size_t)info->max_v;
  mcu_w = max_h * 8u;
  mcu_h = max_v * 8u;
  mcu_x = ((size_t)width + mcu_w - 1u) / mcu_w;
  mcu_y = ((size_t)height + mcu_h - 1u) / mcu_h;
  br->data = &br->data[info->scan_offset];
  br->size = size - info->scan_offset;
  br->byte_pos = 0u;
  br->bitbuf = 0u;
  br->bitcount = 0u;
  br->saw_marker = 0;

  for (by = 0u; by < mcu_y; by++) {
    for (bx = 0u; bx < mcu_x; bx++) {
      for (c = 0u; c < info->nscan; c++) {
        uint8_t sof_idx = info->scan_comp[c];
        uint8_t qtbl = info->sof_q[sof_idx];
        uint8_t comp_h = info->sof_h[sof_idx];
        uint8_t comp_v = info->sof_v[sof_idx];
        uint8_t block_count = (uint8_t)(comp_h * comp_v);
        for (bi = 0u; bi < block_count; bi++) {
          size_t base = ((size_t)c * 4u + (size_t)bi) * 64u;
          for (k = 0u; k < 64u; k++) {
            block[base + (size_t)k] = 0;
          }
          ok = ni_jpeg_decode_huffman(br, info, (int)info->scan_dc[c]);
          if (ok == 0) {
            return 12;
          }
          sym = br->sym;
          if (sym > 11u) {
            return 13;
          }
          if (sym != 0u) {
            ok = ni_jpeg_br_get_bits(br, sym);
            if (ok == 0) {
              return 14;
            }
            bval = br->value;
            ext = (int)ni_jpeg_extend(bval, sym);
            if (c == 0u) {
              pd0 += ext;
            } else if (c == 1u) {
              pd1 += ext;
            } else {
              pd2 += ext;
            }
          }
          pdc = (c == 0u) ? pd0 : ((c == 1u) ? pd1 : pd2);
          /* The next DC delta is at most 2047 in magnitude. Keeping each
           * predictor in range also bounds the product with an 8-bit quantizer. */
          if ((pdc < -32768) || (pdc > 32767)) {
            return NI_JPEG_ERR_DC_CATEGORY;
          }
          block[base] = (int16_t)(pdc * (int)info->quant[qtbl][0]);
          k = 1u;
          while (k < 64u) {
            uint8_t run;
            uint8_t sz;
            ok = ni_jpeg_decode_huffman(br, info, (int)(4u + info->scan_ac[c]));
            if (ok == 0) {
              return 15;
            }
            sym = br->sym;
            if (sym == 0x00u) {
              break;
            }
            if (sym == 0xF0u) {
              k += 16u;
              continue;
            }
            run = (uint8_t)(sym >> 4u);
            sz = (uint8_t)(sym & 0x0Fu);
            k += run;
            if ((k >= 64u) || (sz == 0u) || (sz > 10u)) {
              return 16;
            }
            ok = ni_jpeg_br_get_bits(br, sz);
            if (ok == 0) {
              return 17;
            }
            bval = br->value;
            ext = (int)ni_jpeg_extend(bval, sz);
            block[base + (size_t)ni_jpeg_zigzag((int)k)] =
                (int16_t)(ext * (int)info->quant[qtbl][k]);
            k++;
          }
          ni_jpeg_idct_block(&block[base], &decoded[base], idct_tmp);
        }
      }

      {
        size_t yy;
        for (yy = 0u; yy < mcu_h; yy++) {
          size_t xx;
          size_t py = by * mcu_h + yy;
          if (py >= (size_t)height) {
            break;
          }
          for (xx = 0u; xx < mcu_w; xx++) {
            size_t px = bx * mcu_w + xx;
            uint8_t s0 = 0u;
            uint8_t s1 = 0u;
            uint8_t s2 = 0u;
            if (px >= (size_t)width) {
              break;
            }
            for (c = 0u; c < info->nscan; c++) {
              uint8_t sof_idx = info->scan_comp[c];
              uint8_t comp_h = info->sof_h[sof_idx];
              uint8_t comp_v = info->sof_v[sof_idx];
              size_t sx = (xx * (size_t)comp_h) / max_h;
              size_t sy = (yy * (size_t)comp_v) / max_v;
              size_t block_i = (sy / 8u) * (size_t)comp_h + (sx / 8u);
              size_t in_x = sx & 7u;
              size_t in_y = sy & 7u;
              uint8_t vv = decoded[((size_t)c * 4u + block_i) * 64u + in_y * 8u + in_x];
              if (c == 0u) {
                s0 = vv;
              } else if (c == 1u) {
                s1 = vv;
              } else {
                s2 = vv;
              }
            }
            if (channels == 1u) {
              out[py * pixel_stride + px] = s0;
            } else {
              int yv = (int)s0;
              int cb = (int)s1 - 128;
              int cr = (int)s2 - 128;
              int rr = yv + ((91881 * cr) >> 16);
              int gg = yv - ((22554 * cb + 46802 * cr) >> 16);
              int bb = yv + ((116130 * cb) >> 16);
              out[py * pixel_stride + px * 3u] = ni_clamp_u8(rr);
              out[py * pixel_stride + px * 3u + 1u] = ni_clamp_u8(gg);
              out[py * pixel_stride + px * 3u + 2u] = ni_clamp_u8(bb);
            }
          }
        }
      }
    }
  }
  return 0;
}
