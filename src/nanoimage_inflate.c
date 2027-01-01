#include "nanoimage_core.h"

/* Freestanding DEFLATE inflater (RFC 1951) and zlib framing (RFC 1950).
 * Decoding follows the canonical-code walk used by puff: no lookup tables,
 * all tables in caller scratch. */

#define NI_INFLATE_MAXBITS 15u

int ni_inflate_bits(ni_inflate_scratch *s, const uint8_t *NI_COUNT(input_size) input,
                    size_t input_size, unsigned need, uint32_t *out) {
  uint32_t val = s->bitbuf;
  while (s->bitcount < need) {
    uint8_t b;
    if (s->input_pos >= input_size) {
      return 0;
    }
    b = input[s->input_pos];
    s->input_pos += 1u;
    val |= (uint32_t)b << s->bitcount;
    s->bitcount += 8u;
  }
  *out = val & ((1u << need) - 1u);
  s->bitbuf = val >> need;
  s->bitcount -= need;
  return 1;
}

/* Canonical Huffman table: `counts[len]` and symbols sorted by code. */
int ni_inflate_build(ni_inflate_scratch *s, uint16_t *NI_COUNT(16) counts,
                     uint16_t *NI_COUNT(n) symbols, size_t start, size_t n) {
  size_t i;
  unsigned len;
  unsigned left = 1u;

  for (i = 0u; i <= NI_INFLATE_MAXBITS; i++) {
    counts[i] = 0u;
  }
  for (i = 0u; i < n; i++) {
    counts[s->lengths[start + i]]++;
  }
  for (len = 1u; len <= NI_INFLATE_MAXBITS; len++) {
    left <<= 1u;
    if (left < (unsigned)counts[len]) {
      return 0;
    }
    left -= (unsigned)counts[len];
  }
  s->offsets[0] = 0u;
  s->offsets[1] = 0u;
  for (len = 1u; len < NI_INFLATE_MAXBITS; len++) {
    s->offsets[len + 1u] = (uint16_t)(s->offsets[len] + counts[len]);
  }
  for (i = 0u; i < n; i++) {
    uint8_t code_len = s->lengths[start + i];
    if (code_len != 0u) {
      symbols[s->offsets[code_len]] = (uint16_t)i;
      s->offsets[code_len]++;
    }
  }
  return 1;
}

int ni_inflate_decode(ni_inflate_scratch *s, const uint8_t *NI_COUNT(input_size) input,
                      size_t input_size, const uint16_t *NI_COUNT(16) counts,
                      const uint16_t *NI_COUNT(symbol_cap) symbols,
                      size_t symbol_cap, int *sym) {
  int ok;
  int code = 0;
  int first = 0;
  int index = 0;
  unsigned len;
  for (len = 1u; len <= NI_INFLATE_MAXBITS; len++) {
    int count;
    ok = ni_inflate_bits(s, input, input_size, 1u, &s->value);
    if (!ok) {
      return 0;
    }
    code |= (int)s->value;
    count = (int)counts[len];
    if (code - first < count) {
      int idx = index + (code - first);
      if ((size_t)idx >= symbol_cap) {
        return 0;
      }
      *sym = (int)symbols[idx];
      return 1;
    }
    index += count;
    first = (first + count) << 1;
    code <<= 1;
  }
  return 0;
}

static int ni_inflate_length_base(int sym) {
  switch (sym) {
    case 0: return 3;
    case 1: return 4;
    case 2: return 5;
    case 3: return 6;
    case 4: return 7;
    case 5: return 8;
    case 6: return 9;
    case 7: return 10;
    case 8: return 11;
    case 9: return 13;
    case 10: return 15;
    case 11: return 17;
    case 12: return 19;
    case 13: return 23;
    case 14: return 27;
    case 15: return 31;
    case 16: return 35;
    case 17: return 43;
    case 18: return 51;
    case 19: return 59;
    case 20: return 67;
    case 21: return 83;
    case 22: return 99;
    case 23: return 115;
    case 24: return 131;
    case 25: return 163;
    case 26: return 195;
    case 27: return 227;
    default: return 258;
  }
}

static int ni_inflate_length_extra(int sym) {
  if (sym < 8) {
    return 0;
  }
  if (sym < 12) {
    return 1;
  }
  if (sym < 16) {
    return 2;
  }
  if (sym < 20) {
    return 3;
  }
  if (sym < 24) {
    return 4;
  }
  if (sym < 28) {
    return 5;
  }
  return 0;
}

static int ni_inflate_dist_base(int sym) {
  switch (sym) {
    case 0: return 1;
    case 1: return 2;
    case 2: return 3;
    case 3: return 4;
    case 4: return 5;
    case 5: return 7;
    case 6: return 9;
    case 7: return 13;
    case 8: return 17;
    case 9: return 25;
    case 10: return 33;
    case 11: return 49;
    case 12: return 65;
    case 13: return 97;
    case 14: return 129;
    case 15: return 193;
    case 16: return 257;
    case 17: return 385;
    case 18: return 513;
    case 19: return 769;
    case 20: return 1025;
    case 21: return 1537;
    case 22: return 2049;
    case 23: return 3073;
    case 24: return 4097;
    case 25: return 6145;
    case 26: return 8193;
    case 27: return 12289;
    case 28: return 16385;
    default: return 24577;
  }
}

static int ni_inflate_dist_extra(int sym) {
  if (sym < 4) {
    return 0;
  }
  return (sym >> 1) - 1;
}

static int ni_inflate_stored(ni_inflate_scratch *s,
                             const uint8_t *NI_COUNT(input_size) input,
                             size_t input_size, uint8_t *NI_COUNT(out_cap) out,
                             size_t out_cap) {
  uint32_t len;
  uint32_t nlen;
  size_t i;

  s->bitbuf = 0u;
  s->bitcount = 0u;
  if (s->input_pos + 4u > input_size) {
    return 0;
  }
  len = (uint32_t)input[s->input_pos] |
        ((uint32_t)input[s->input_pos + 1u] << 8u);
  nlen = (uint32_t)input[s->input_pos + 2u] |
         ((uint32_t)input[s->input_pos + 3u] << 8u);
  s->input_pos += 4u;
  if ((len ^ 0xFFFFu) != nlen) {
    return 0;
  }
  if (s->input_pos + (size_t)len > input_size) {
    return 0;
  }
  if (s->output_pos + (size_t)len > out_cap) {
    return 0;
  }
  for (i = 0u; i < (size_t)len; i++) {
    out[s->output_pos] = input[s->input_pos];
    s->output_pos += 1u;
    s->input_pos += 1u;
  }
  return 1;
}

static int ni_inflate_fixed(ni_inflate_scratch *s) {
  int ok;
  size_t i;
  for (i = 0u; i < 144u; i++) {
    s->lengths[i] = 8u;
  }
  for (i = 144u; i < 256u; i++) {
    s->lengths[i] = 9u;
  }
  for (i = 256u; i < 280u; i++) {
    s->lengths[i] = 7u;
  }
  for (i = 280u; i < 288u; i++) {
    s->lengths[i] = 8u;
  }
  ok = ni_inflate_build(s, s->lit_counts, s->lit_symbols, 0u, 288u);
  if (!ok) {
    return 0;
  }
  for (i = 0u; i < 32u; i++) {
    s->lengths[i] = 5u;
  }
  ok = ni_inflate_build(s, s->dist_counts, s->dist_symbols, 0u, 32u);
  return ok;
}

static int ni_inflate_order(int k) {
  switch (k) {
    case 0: return 16;
    case 1: return 17;
    case 2: return 18;
    case 3: return 0;
    case 4: return 8;
    case 5: return 7;
    case 6: return 9;
    case 7: return 6;
    case 8: return 10;
    case 9: return 5;
    case 10: return 11;
    case 11: return 4;
    case 12: return 12;
    case 13: return 3;
    case 14: return 13;
    case 15: return 2;
    case 16: return 14;
    case 17: return 1;
    default: return 15;
  }
}

static int ni_inflate_dynamic(ni_inflate_scratch *s,
                              const uint8_t *NI_COUNT(input_size) input,
                              size_t input_size) {
  int ok;
  size_t nlen;
  size_t ndist;
  size_t ncode;
  size_t i;

  ok = ni_inflate_bits(s, input, input_size, 5u, &s->value);
  if (!ok) {
    return 0;
  }
  nlen = 257u + (size_t)s->value;
  ok = ni_inflate_bits(s, input, input_size, 5u, &s->value);
  if (!ok) {
    return 0;
  }
  ndist = 1u + (size_t)s->value;
  ok = ni_inflate_bits(s, input, input_size, 4u, &s->value);
  if (!ok) {
    return 0;
  }
  ncode = 4u + (size_t)s->value;
  for (i = 0u; i < 19u; i++) {
    s->lengths[i] = 0u;
  }
  for (i = 0u; i < ncode; i++) {
    ok = ni_inflate_bits(s, input, input_size, 3u, &s->value);
    if (!ok) {
      return 0;
    }
    s->lengths[ni_inflate_order((int)i)] = (uint8_t)s->value;
  }
  ok = ni_inflate_build(s, s->dist_counts, s->dist_symbols, 0u, 19u);
  if (!ok) {
    return 0;
  }
  i = 0u;
  while (i < nlen + ndist) {
    ok = ni_inflate_decode(s, input, input_size, s->dist_counts, s->dist_symbols, 32u, &s->symbol);
    if (!ok) {
      return 0;
    }
    if (s->symbol < 16) {
      s->lengths[i] = (uint8_t)s->symbol;
      i += 1u;
    } else {
      uint8_t repeat;
      uint8_t val = 0u;
      if (s->symbol == 16) {
        if (i == 0u) {
          return 0;
        }
        val = s->lengths[i - 1u];
        ok = ni_inflate_bits(s, input, input_size, 2u, &s->value);
        if (!ok) {
          return 0;
        }
        repeat = (uint8_t)(3u + s->value);
      } else if (s->symbol == 17) {
        ok = ni_inflate_bits(s, input, input_size, 3u, &s->value);
        if (!ok) {
          return 0;
        }
        repeat = (uint8_t)(3u + s->value);
      } else {
        ok = ni_inflate_bits(s, input, input_size, 7u, &s->value);
        if (!ok) {
          return 0;
        }
        repeat = (uint8_t)(11u + s->value);
      }
      if (i + (size_t)repeat > nlen + ndist) {
        return 0;
      }
      while (repeat > 0u) {
        s->lengths[i] = val;
        i += 1u;
        repeat--;
      }
    }
  }
  if (s->lengths[256] == 0u) {
    return 0;
  }
  ok = ni_inflate_build(s, s->lit_counts, s->lit_symbols, 0u, nlen);
  if (!ok) {
    return 0;
  }
  ok = ni_inflate_build(s, s->dist_counts, s->dist_symbols, nlen, ndist);
  return ok;
}

static int ni_inflate_codes(ni_inflate_scratch *s,
                            const uint8_t *NI_COUNT(input_size) input,
                            size_t input_size, uint8_t *NI_COUNT(out_cap) out,
                            size_t out_cap) {
  int ok;
  for (;;) {
    ok = ni_inflate_decode(s, input, input_size, s->lit_counts, s->lit_symbols, 288u, &s->symbol);
    if (!ok) {
      return 0;
    }
    if (s->symbol < 256) {
      if (s->output_pos >= out_cap) {
        return 0;
      }
      out[s->output_pos] = (uint8_t)s->symbol;
      s->output_pos += 1u;
    } else if (s->symbol == 256) {
      return 1;
    } else {
      int lsym = s->symbol - 257;
      int len;
      int dist;
      size_t i;
      int lext;
      int dext;
      if (lsym >= 29) {
        return 0;
      }
      len = ni_inflate_length_base(lsym);
      lext = ni_inflate_length_extra(lsym);
      if (lext != 0) {
        ok = ni_inflate_bits(s, input, input_size, (unsigned)lext, &s->value);
        if (!ok) {
          return 0;
        }
        len += (int)s->value;
      }
      ok = ni_inflate_decode(s, input, input_size, s->dist_counts, s->dist_symbols, 32u, &s->symbol);
      if (!ok) {
        return 0;
      }
      if (s->symbol >= 30) {
        return 0;
      }
      dist = ni_inflate_dist_base(s->symbol);
      dext = ni_inflate_dist_extra(s->symbol);
      if (dext != 0) {
        ok = ni_inflate_bits(s, input, input_size, (unsigned)dext, &s->value);
        if (!ok) {
          return 0;
        }
        dist += (int)s->value;
      }
      if ((size_t)dist > s->output_pos) {
        return 0;
      }
      if (s->output_pos + (size_t)len > out_cap) {
        return 0;
      }
      for (i = 0u; i < (size_t)len; i++) {
        out[s->output_pos] = out[s->output_pos - (size_t)dist];
        s->output_pos += 1u;
      }
    }
  }
}

int ni_inflate_raw(const uint8_t *NI_COUNT(input_size) input, size_t input_size,
                   uint8_t *NI_COUNT(out_cap) out, size_t out_cap,
                   size_t *out_written, ni_inflate_scratch *s) {
  int ok;
  int last = 0;

  s->bitbuf = 0u;
  s->bitcount = 0u;
  s->input_pos = 0u;
  s->output_pos = 0u;
  while (last == 0) {
    ok = ni_inflate_bits(s, input, input_size, 1u, &s->value);
    if (!ok) {
      return NI_INFLATE_ERR_TRUNCATED;
    }
    last = (int)s->value;
    ok = ni_inflate_bits(s, input, input_size, 2u, &s->value);
    if (!ok) {
      return NI_INFLATE_ERR_TRUNCATED;
    }
    if (s->value == 0u) {
      ok = ni_inflate_stored(s, input, input_size, out, out_cap);
      if (!ok) {
        return NI_INFLATE_ERR_DATA;
      }
    } else if (s->value == 1u) {
      ok = ni_inflate_fixed(s);
      if (!ok) {
        return NI_INFLATE_ERR_DATA;
      }
      ok = ni_inflate_codes(s, input, input_size, out, out_cap);
      if (!ok) {
        return NI_INFLATE_ERR_DATA;
      }
    } else if (s->value == 2u) {
      ok = ni_inflate_dynamic(s, input, input_size);
      if (!ok) {
        return NI_INFLATE_ERR_DATA;
      }
      ok = ni_inflate_codes(s, input, input_size, out, out_cap);
      if (!ok) {
        return NI_INFLATE_ERR_DATA;
      }
    } else {
      return NI_INFLATE_ERR_BLOCK_TYPE;
    }
  }
  *out_written = s->output_pos;
  return NI_INFLATE_OK;
}

uint32_t ni_adler32(const uint8_t *NI_COUNT(size) data, size_t size) {
  uint32_t a = 1u;
  uint32_t b = 0u;
  size_t i;
  for (i = 0u; i < size; i++) {
    a = (a + (uint32_t)data[i]) % 65521u;
    b = (b + a) % 65521u;
  }
  return (b << 16u) | a;
}

int ni_inflate_zlib(const uint8_t *NI_COUNT(input_size) input, size_t input_size,
                    uint8_t *NI_COUNT(out_cap) out, size_t out_cap,
                    size_t *out_written, ni_inflate_scratch *s) {
  uint8_t cmf;
  uint8_t flg;
  uint32_t expected;
  int code;

  if (input_size < 6u) {
    return NI_INFLATE_ERR_TRUNCATED;
  }
  cmf = input[0];
  flg = input[1];
  if (((cmf & 0x0Fu) != 8u) || ((cmf >> 4u) > 7u)) {
    return NI_INFLATE_ERR_DATA;
  }
  if ((((uint32_t)cmf << 8u) + (uint32_t)flg) % 31u != 0u) {
    return NI_INFLATE_ERR_DATA;
  }
  if ((flg & 0x20u) != 0u) {
    return NI_INFLATE_ERR_DATA;
  }
  code = ni_inflate_raw(&input[2], input_size - 6u, out, out_cap, out_written, s);
  if (code != NI_INFLATE_OK) {
    return code;
  }
  expected = ((uint32_t)input[input_size - 4u] << 24u) |
             ((uint32_t)input[input_size - 3u] << 16u) |
             ((uint32_t)input[input_size - 2u] << 8u) |
             (uint32_t)input[input_size - 1u];
  if (ni_adler32(out, *out_written) != expected) {
    return NI_INFLATE_ERR_ADLER;
  }
  return NI_INFLATE_OK;
}
