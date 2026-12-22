#include "nanoimage.h"
#include "nanoimage_core.h"

static const char *ni_shared_error(int code) {
  switch (code) {
    case NI_ERR_INVALID_ARGUMENT:
      return "invalid argument";
    case NI_ERR_SCRATCH_TOO_SMALL:
      return "scratch buffer too small";
    case NI_ERR_OUT_TOO_SMALL:
      return "output buffer too small";
    case NI_ERR_OUT_OF_MEMORY:
      return "out of memory";
    case NI_ERR_INFLATE:
      return "invalid or truncated compressed data";
    default:
      return "unknown error";
  }
}

static const char *ni_bmp_error(int code) {
  switch (code) {
    case NI_BMP_ERR_SIGNATURE:
      return "invalid BMP signature";
    case NI_BMP_ERR_LAYOUT:
      return "invalid BMP header layout";
    case NI_BMP_ERR_DIMENSIONS:
      return "unsupported BMP dimensions or planes";
    case NI_BMP_ERR_HEIGHT:
      return "invalid BMP height";
    case NI_BMP_ERR_COMPRESSION:
      return "unsupported BMP compression";
    case NI_BMP_ERR_BIT_DEPTH:
      return "unsupported BMP bit depth";
    case NI_BMP_ERR_ROW_OVERFLOW:
      return "BMP row size overflow";
    case NI_BMP_ERR_OUTPUT_OVERFLOW:
      return "BMP output size overflow";
    case NI_BMP_ERR_TRUNCATED:
      return "truncated BMP pixel data";
    case NI_BMP_ERR_PALETTE:
      return "invalid BMP palette";
    case NI_BMP_ERR_PALETTE_INDEX:
      return "BMP palette index out of range";
    case NI_BMP_ERR_OUT_CAPACITY:
      return "BMP output buffer too small";
    default:
      return "invalid BMP";
  }
}

static const char *ni_tga_error(int code) {
  switch (code) {
    case NI_TGA_ERR_TRUNCATED_HEADER:
      return "truncated TGA header";
    case NI_TGA_ERR_DIMENSIONS:
      return "TGA dimensions must be non-zero";
    case NI_TGA_ERR_COLOR_MAP:
      return "unsupported TGA color map";
    case NI_TGA_ERR_IMAGE_TYPE:
      return "unsupported TGA image type";
    case NI_TGA_ERR_DEPTH:
      return "unsupported TGA pixel depth";
    case NI_TGA_ERR_ID_TRUNCATED:
      return "truncated TGA image ID";
    case NI_TGA_ERR_OUTPUT_OVERFLOW:
      return "TGA output size overflow";
    case NI_TGA_ERR_TRUNCATED_RLE:
      return "truncated TGA RLE data";
    case NI_TGA_ERR_PACKET_LENGTH:
      return "invalid TGA packet length";
    case NI_TGA_ERR_TRUNCATED_PIXEL:
      return "truncated TGA pixel data";
    case NI_TGA_ERR_TRUNCATED_RAW:
      return "truncated TGA raw packet";
    case NI_TGA_ERR_CHANNELS:
      return "invalid TGA channels";
    default:
      return "invalid TGA";
  }
}

static const char *ni_gif_error(int code) {
  switch (code) {
    case NI_GIF_ERR_SIGNATURE:
      return "invalid GIF signature";
    case NI_GIF_ERR_DIMENSIONS:
      return "GIF dimensions must be non-zero";
    case NI_GIF_ERR_GLOBAL_TABLE:
      return "truncated GIF global color table";
    case NI_GIF_ERR_EXTENSION:
      return "truncated GIF extension";
    case NI_GIF_ERR_GCE:
      return "invalid GIF graphic control extension";
    case NI_GIF_ERR_IMAGE_DESC:
      return "invalid GIF image descriptor";
    case NI_GIF_ERR_LOCAL_TABLE:
      return "truncated GIF local color table";
    case NI_GIF_ERR_NO_TABLE:
      return "GIF image is missing a color table";
    case NI_GIF_ERR_LZW_HEADER:
      return "truncated GIF LZW header";
    case NI_GIF_ERR_TRUNCATED_STREAM:
      return "truncated GIF LZW stream";
    case NI_GIF_ERR_ENDED_EARLY:
      return "GIF image data ended early";
    case NI_GIF_ERR_CODE:
      return "invalid GIF LZW code";
    case NI_GIF_ERR_DICT:
      return "invalid GIF LZW dictionary chain";
    case NI_GIF_ERR_STACK:
      return "GIF LZW stack overflow";
    case NI_GIF_ERR_OUTPUT_OVERFLOW:
      return "GIF image data overflow";
    case NI_GIF_ERR_PARAMS:
      return "invalid GIF parameters";
    case NI_GIF_ERR_INTRODUCER:
      return "invalid GIF block introducer";
    case NI_GIF_ERR_NO_IMAGE:
      return "no GIF image descriptor found";
    case NI_GIF_ERR_OUT_CAPACITY:
      return "GIF output buffer too small";
    default:
      return "invalid GIF";
  }
}

static const char *ni_jpeg_error(int code) {
  switch (code) {
    case NI_JPEG_ERR_SOI:
      return "invalid JPEG SOI";
    case NI_JPEG_ERR_TRUNCATED:
      return "truncated JPEG segment";
    case NI_JPEG_ERR_SEG_LENGTH:
      return "invalid JPEG segment length";
    case NI_JPEG_ERR_SOF_LAYOUT:
      return "unsupported JPEG SOF component layout";
    case NI_JPEG_ERR_SCAN_COUNT:
      return "unsupported JPEG scan component count";
    case NI_JPEG_ERR_COMP_COUNT:
      return "unsupported JPEG component count";
    case NI_JPEG_ERR_SOS_HEADER:
      return "truncated SOS header";
    case NI_JPEG_ERR_SELECTORS:
      return "invalid SOS selectors";
    case NI_JPEG_ERR_SPECTRAL:
      return "unsupported JPEG spectral selection";
    case NI_JPEG_ERR_RESTART:
      return "unsupported JPEG restart interval";
    case NI_JPEG_ERR_PIXEL_OVERFLOW:
      return "JPEG image too large";
    case NI_JPEG_ERR_ENCODING:
      return "unsupported JPEG encoding (progressive/lossless)";
    case NI_JPEG_ERR_NO_SCAN:
      return "no JPEG scan data found";
    default:
      return "invalid JPEG data";
  }
}

static const char *ni_png_error(int code) {
  switch (code) {
    case NI_PNG_ERR_SIGNATURE:
      return "invalid PNG signature";
    case NI_PNG_ERR_TRUNCATED:
      return "truncated PNG chunk";
    case NI_PNG_ERR_CRC:
      return "PNG CRC mismatch";
    case NI_PNG_ERR_IHDR:
      return "invalid IHDR chunk";
    case NI_PNG_ERR_DIMENSIONS:
      return "PNG dimensions must be between 1 and 2147483647";
    case NI_PNG_ERR_METHOD:
      return "unsupported PNG compression/filter method";
    case NI_PNG_ERR_INTERLACE:
      return "unsupported PNG interlace method";
    case NI_PNG_ERR_PLTE:
      return "invalid PLTE chunk";
    case NI_PNG_ERR_PLTE_TYPE:
      return "PLTE is not allowed for this PNG color type";
    case NI_PNG_ERR_PLTE_SIZE:
      return "PLTE has too many entries";
    case NI_PNG_ERR_CGBI_ORDER:
      return "invalid CgBI chunk order";
    case NI_PNG_ERR_TRNS_ORDER:
      return "invalid tRNS chunk order";
    case NI_PNG_ERR_TRNS:
      return "invalid tRNS chunk";
    case NI_PNG_ERR_IDAT_ORDER:
      return "IDAT appears before IHDR";
    case NI_PNG_ERR_IEND:
      return "invalid IEND chunk";
    case NI_PNG_ERR_MISSING:
      return "missing required PNG chunks";
    case NI_PNG_ERR_FILTER:
      return "unsupported PNG filter type";
    case NI_PNG_ERR_PALETTE_INDEX:
      return "palette index out of range";
    case NI_PNG_ERR_OUT_CAPACITY:
      return "PNG output buffer too small";
    case NI_PNG_ERR_GRAY_DEPTH:
      return "unsupported grayscale PNG bit depth";
    case NI_PNG_ERR_TRUE_DEPTH:
      return "unsupported truecolor PNG bit depth";
    case NI_PNG_ERR_INDEXED_DEPTH:
      return "unsupported indexed PNG bit depth";
    case NI_PNG_ERR_INDEXED_PLTE:
      return "indexed PNG requires PLTE";
    case NI_PNG_ERR_INDEXED_EXCEED:
      return "indexed PNG palette exceeds bit depth";
    case NI_PNG_ERR_GRAYA_DEPTH:
      return "unsupported gray+alpha PNG bit depth";
    case NI_PNG_ERR_RGBA_DEPTH:
      return "unsupported RGBA PNG bit depth";
    case NI_PNG_ERR_COLOR_TYPE:
      return "unsupported PNG color type";
    case NI_PNG_ERR_PIXEL_OVERFLOW:
      return "PNG pixel size overflow";
    case NI_PNG_ERR_OUTPUT_OVERFLOW:
      return "PNG output buffer size overflow";
    default:
      return "unsupported PNG format";
  }
}

const char *ni_strerror(ni_format format, int code) {
  if (code < 0) {
    return ni_shared_error(code);
  }
  switch (format) {
    case NI_FORMAT_BMP:
      return ni_bmp_error(code);
    case NI_FORMAT_GIF:
      return ni_gif_error(code);
    case NI_FORMAT_JPEG:
      return ni_jpeg_error(code);
    case NI_FORMAT_PNG:
      return ni_png_error(code);
    case NI_FORMAT_TGA:
      return ni_tga_error(code);
    default:
      return "unknown format";
  }
}
