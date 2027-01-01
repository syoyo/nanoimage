#include "nanoimage_core.h"

/* Freestanding DEFLATE encoder (RFC 1951) with fixed Huffman codes and LZ77
 * matching, plus zlib framing (RFC 1950). All tables live in caller scratch. */

#define NI_DEFLATE_HASH_BITS 12u
#define NI_DEFLATE_HASH_SIZE (1u << NI_DEFLATE_HASH_BITS)
#define NI_DEFLATE_WINDOW 32768u
#define NI_DEFLATE_MAX_CHAIN 32u
#define NI_DEFLATE_NONE 0xFFFFFFFFu

int ni_deflate_put_bits(ni_deflate_scratch *s, uint8_t *NI_COUNT(out_cap) out,
                        size_t out_cap, uint32_t value, unsigned count) {
  s->bitbuf |= value << s->bitcount;
  s->bitcount += count;
  while (s->bitcount >= 8u) {
    if (s->out_pos >= out_cap) {
      return 0;
    }
    out[s->out_pos] = (uint8_t)(s->bitbuf & 0xFFu);
    s->out_pos += 1u;
    s->bitbuf >>= 8u;
    s->bitcount -= 8u;
  }
  return 1;
}

/* Huffman codes are packed MSB-first inside the LSB-first bit stream. */
int ni_deflate_put_code(ni_deflate_scratch *s, uint8_t *NI_COUNT(out_cap) out,
                        size_t out_cap, uint32_t code, unsigned len) {
  uint32_t rev = 0u;
  unsigned i;
  for (i = 0u; i < len; i++) {
    rev = (rev << 1u) | (code & 1u);
    code >>= 1u;
  }
  return ni_deflate_put_bits(s, out, out_cap, rev, len);
}

int ni_deflate_literal(ni_deflate_scratch *s, uint8_t *NI_COUNT(out_cap) out,
                       size_t out_cap, int sym) {
  if (sym <= 143) {
    return ni_deflate_put_code(s, out, out_cap, 0x30u + (uint32_t)sym, 8u);
  }
  if (sym <= 255) {
    return ni_deflate_put_code(s, out, out_cap,
                               0x190u + (uint32_t)(sym - 144), 9u);
  }
  if (sym <= 279) {
    return ni_deflate_put_code(s, out, out_cap, (uint32_t)(sym - 256), 7u);
  }
  return ni_deflate_put_code(s, out, out_cap, 0xC0u + (uint32_t)(sym - 280),
                             8u);
}

static int ni_deflate_len_base(int k) {
  switch (k) {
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

static int ni_deflate_len_extra(int k) {
  if (k < 8) {
    return 0;
  }
  if (k < 12) {
    return 1;
  }
  if (k < 16) {
    return 2;
  }
  if (k < 20) {
    return 3;
  }
  if (k < 24) {
    return 4;
  }
  if (k < 28) {
    return 5;
  }
  return 0;
}

static int ni_deflate_dist_base(int k) {
  switch (k) {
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

static int ni_deflate_dist_extra(int k) {
  if (k < 4) {
    return 0;
  }
  return (k >> 1) - 1;
}

int ni_deflate_match(ni_deflate_scratch *s, uint8_t *NI_COUNT(out_cap) out,
                     size_t out_cap, int len, int dist) {
  int k = 0;
  int extra;
  while (k < 28 && len >= ni_deflate_len_base(k) +
                            (1 << ni_deflate_len_extra(k))) {
    k++;
  }
  extra = ni_deflate_len_extra(k);
  if (!ni_deflate_literal(s, out, out_cap, 257 + k)) {
    return 0;
  }
  if ((extra != 0) &&
      !ni_deflate_put_bits(s, out, out_cap, (uint32_t)(len - ni_deflate_len_base(k)),
                          (unsigned)extra)) {
    return 0;
  }
  k = 0;
  while (k < 29 && dist >= ni_deflate_dist_base(k) +
                            (1 << ni_deflate_dist_extra(k))) {
    k++;
  }
  extra = ni_deflate_dist_extra(k);
  if (!ni_deflate_put_code(s, out, out_cap, (uint32_t)k, 5u)) {
    return 0;
  }
  if ((extra != 0) &&
      !ni_deflate_put_bits(s, out, out_cap, (uint32_t)(dist - ni_deflate_dist_base(k)),
                          (unsigned)extra)) {
    return 0;
  }
  return 1;
}

static size_t ni_deflate_hash(const uint8_t *NI_COUNT(n) in, size_t n,
                             size_t i) {
  (void)n;
  return (((size_t)in[i] * 251u + (size_t)in[i + 1u] * 31u +
           (size_t)in[i + 2u]) %
          NI_DEFLATE_HASH_SIZE);
}

static void ni_deflate_insert(ni_deflate_scratch *s, const uint8_t *NI_COUNT(n) in,
                              size_t n, size_t i) {
  size_t h;
  if (i + 3u > n) {
    return;
  }
  h = ni_deflate_hash(in, n, i);
  s->hash_prev[i % NI_DEFLATE_WINDOW] = s->hash_head[h];
  s->hash_head[h] = (uint32_t)i;
}

int ni_deflate_raw(const uint8_t *NI_COUNT(n) in, size_t n,
                   uint8_t *NI_COUNT(out_cap) out, size_t out_cap,
                   size_t *out_written, ni_deflate_scratch *s) {
  size_t i;
  int ok;

  s->bitbuf = 0u;
  s->bitcount = 0u;
  s->out_pos = 0u;
  for (i = 0u; i < NI_DEFLATE_HASH_SIZE; i++) {
    s->hash_head[i] = NI_DEFLATE_NONE;
  }
  ok = ni_deflate_put_bits(s, out, out_cap, 1u, 1u);
  if (ok) {
    ok = ni_deflate_put_bits(s, out, out_cap, 1u, 2u);
  }
  i = 0u;
  while (ok && i < n) {
    int best_len = 0;
    size_t best_dist = 0u;
    if (i + 3u <= n) {
      size_t h = ni_deflate_hash(in, n, i);
      uint32_t cand = s->hash_head[h];
      size_t chain = 0u;
      while ((cand != NI_DEFLATE_NONE) && (cand < i) &&
             ((i - (size_t)cand) <= NI_DEFLATE_WINDOW) &&
             (chain < NI_DEFLATE_MAX_CHAIN)) {
        size_t len = 0u;
        while ((len < 258u) && (i + len < n) &&
               (in[(size_t)cand + len] == in[i + len])) {
          len += 1u;
        }
        if (len > (size_t)best_len) {
          best_len = (int)len;
          best_dist = i - (size_t)cand;
        }
        cand = s->hash_prev[(size_t)cand % NI_DEFLATE_WINDOW];
        chain += 1u;
      }
    }
    if (best_len >= 3) {
      ok = ni_deflate_match(s, out, out_cap, best_len, (int)best_dist);
      {
        size_t end = i + (size_t)best_len;
        while (i < end) {
          ni_deflate_insert(s, in, n, i);
          i += 1u;
        }
      }
    } else {
      ok = ni_deflate_literal(s, out, out_cap, (int)in[i]);
      ni_deflate_insert(s, in, n, i);
      i += 1u;
    }
  }
  if (ok) {
    ok = ni_deflate_literal(s, out, out_cap, 256);
  }
  if (ok && (s->bitcount > 0u)) {
    ok = ni_deflate_put_bits(s, out, out_cap, 0u, 8u - s->bitcount);
  }
  *out_written = s->out_pos;
  return ok ? NI_DEFLATE_OK : NI_DEFLATE_ERR_OUTPUT;
}

int ni_deflate_zlib(const uint8_t *NI_COUNT(n) in, size_t n,
                    uint8_t *NI_COUNT(out_cap) out, size_t out_cap,
                    size_t *out_written, ni_deflate_scratch *s) {
  uint32_t adler;
  int code;

  if (out_cap < 6u) {
    return NI_DEFLATE_ERR_OUTPUT;
  }
  out[0] = 0x78u;
  out[1] = 0x01u;
  code = ni_deflate_raw(in, n, &out[2], out_cap - 6u, &s->raw_written, s);
  if (code != NI_DEFLATE_OK) {
    return code;
  }
  adler = ni_adler32(in, n);
  out[2u + s->raw_written] = (uint8_t)(adler >> 24u);
  out[3u + s->raw_written] = (uint8_t)(adler >> 16u);
  out[4u + s->raw_written] = (uint8_t)(adler >> 8u);
  out[5u + s->raw_written] = (uint8_t)adler;
  *out_written = s->raw_written + 6u;
  return NI_DEFLATE_OK;
}
