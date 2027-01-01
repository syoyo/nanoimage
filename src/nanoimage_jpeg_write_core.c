#include "nanoimage_core.h"

/* Integer 8x8 FDCT for the JPEG writer. Input samples are signed, centered
 * and scaled by 256 (Q8); coefficients come back in the same Q8 scale. The
 * separable two-pass sum mirrors the integer IDCT in the decoder core, with
 * all intermediates in caller scratch. */

static int64_t ni_fdct_round(int64_t v, unsigned shift) {
  int64_t half = (int64_t)1 << (shift - 1u);
  if (v >= 0) {
    return (v + half) >> shift;
  }
  return -(((-v) + half) >> shift);
}

void ni_fdct8x8(const int32_t *NI_COUNT(64) in, int32_t *NI_COUNT(64) out,
                int64_t *NI_COUNT(64) tmp) {
  int u;
  int v;
  int x;
  int y;

  for (u = 0; u < 8; u++) {
    for (y = 0; y < 8; y++) {
      int64_t s = 0;
      for (x = 0; x < 8; x++) {
        s += (int64_t)in[y * 8 + x] * ni_jpeg_cos(u, x);
      }
      tmp[u * 8 + y] = s;
    }
  }
  for (v = 0; v < 8; v++) {
    for (u = 0; u < 8; u++) {
      int64_t s = 0;
      int64_t scaled;
      for (y = 0; y < 8; y++) {
        s += tmp[u * 8 + y] * ni_jpeg_cos(v, y);
      }
      scaled = ni_fdct_round(s, 20u);
      scaled = scaled * ni_jpeg_c(u) * ni_jpeg_c(v);
      out[v * 8 + u] = (int32_t)ni_fdct_round(scaled, 30u);
    }
  }
}
