/* Header arithmetic on ILP32 and LP64. No image allocations or system codecs. */
#include "nanoimage_load_core.h"
#include <stdio.h>

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "line %d failed: %s\n", __LINE__, #c); return 1; } } while (0)

int main(void) {
  const int narrow = SIZE_MAX == UINT32_MAX;
  ni_image_info info;
  ni_bmp_info bmp = {0};
  ni_gif_info gif = {0};
  ni_tga_info tga = {0};
  ni_jpeg_info jpeg = {0};
  ni_png_info png = {0};
  uint8_t b[54] = {'B', 'M', [10] = 54, [14] = 40, [18] = 1, [22] = 1, [26] = 1, [28] = 24};
  uint8_t t[18] = {[2] = 2, [12] = 255, 255, 255, 255, 32};
  uint8_t g[] = {'G','I','F','8','9','a',1,0,1,0,128,0,0,0,0,0,255,255,255,
                 44,0,0,0,0,255,255,255,255,0,2};
  uint8_t truncated[20] = {137,80,78,71,13,10,26,10,255,255,255,255};
  static const uint8_t j[] = {
    255, 216, 255, 219, 0, 67, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 255, 192, 0, 17, 8, 255, 255, 255, 255,
    3, 1, 17, 0, 2, 17, 0, 3, 17, 0, 255, 196, 0, 20, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    255, 196, 0, 20, 16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 255, 218, 0, 12, 3, 1, 0, 2, 0, 3,
    0, 0, 63, 0, 0, 255, 217,
  };
  static const uint8_t p[] = {
    137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82,
    0, 0, 255, 255, 0, 0, 255, 255, 8, 6, 0, 0, 1, 193, 2, 233,
    198, 0, 0, 0, 1, 73, 68, 65, 84, 0, 40, 56, 125, 232, 0, 0,
    0, 0, 73, 69, 78, 68, 174, 66, 96, 130,
  };

  CHECK(ni_bmp_info_core(b, sizeof b, &bmp, &info, 0) == NI_BMP_ERR_TRUNCATED);
  /* 178956970 * 24 fits in 32 bits, adding 31 to align the row does not. */
  b[18] = b[19] = b[20] = 170;
  b[21] = 10;
  CHECK(ni_bmp_info_core(b, sizeof b, &bmp, &info, 0) ==
        (narrow ? NI_BMP_ERR_ROW_OVERFLOW : NI_BMP_ERR_TRUNCATED));
  b[14] = b[15] = b[16] = b[17] = 255;
  CHECK(ni_bmp_info_core(b, sizeof b, &bmp, &info, 0) == NI_BMP_ERR_LAYOUT);
  CHECK(ni_tga_info_core(t, sizeof t, &tga, &info, 0) == (narrow ? NI_TGA_ERR_OUTPUT_OVERFLOW : 0));
  CHECK(ni_gif_info_core(g, sizeof g, &gif, &info, 0) == (narrow ? NI_GIF_ERR_OUTPUT_OVERFLOW : 0));
  CHECK(ni_jpeg_info_core(j, sizeof j, &jpeg, &info, 0) == (narrow ? NI_JPEG_ERR_PIXEL_OVERFLOW : 0));
  CHECK(ni_png_info_core(truncated, sizeof truncated, &png, &info, 0) == NI_PNG_ERR_TRUNCATED);
  CHECK(ni_png_info_core(p, sizeof p, &png, &info, 0) == (narrow ? NI_PNG_ERR_OUTPUT_OVERFLOW : 0));
  if (!narrow) CHECK(info.data_size == UINT64_C(65535) * 65535 * 4);
  t[13] = t[15] = g[25] = g[27] = 0;
  CHECK(ni_tga_info_core(t, sizeof t, &tga, &info, 0) == 0 && info.data_size == 255 * 255 * 4);
  CHECK(ni_gif_info_core(g, sizeof g, &gif, &info, 0) == 0 && info.data_size == 255 * 255 * 4);
  printf("Decoder arithmetic passed on %zu-bit size_t\n", 8 * sizeof(size_t));
  return 0;
}
