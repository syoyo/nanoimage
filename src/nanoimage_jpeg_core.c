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
