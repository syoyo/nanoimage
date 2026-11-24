#include "nanoimage_core.h"

/* PNG CRC-32 (bitwise, polynomial 0xedb88320), matching the shell's ni_crc32.
 * Kept allocation-free and function-pointer-free for the verified core. */
uint32_t ni_png_crc32(const uint8_t *data, size_t n) {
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
