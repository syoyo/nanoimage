#include "nanoimage_zlib.h"
#include "nanoimage_core.h"

#include <limits.h>
#include <stdarg.h>
#include <stdio.h>

static void ni_set_error(char *err, size_t cap, const char *fmt, ...) {
  va_list args;

  if ((err == NULL) || (cap == 0)) {
    return;
  }

  va_start(args, fmt);
  (void)vsnprintf(err, cap, fmt, args);
  va_end(args);
}

static int ni_zlib_inflate_impl(const uint8_t *input, size_t input_len,
                                uint8_t *output, size_t output_len,
                                size_t *out_written, char *err,
                                size_t err_capacity, int raw_stream) {
  ni_inflate_scratch scratch;
  size_t written = 0u;
  int status;

  if ((input == NULL) || (output == NULL) || (out_written == NULL)) {
    ni_set_error(err, err_capacity, "invalid argument");
    return 0;
  }

  *out_written = 0;

  if (input_len == 0u) {
    ni_set_error(err, err_capacity, "empty deflate input");
    return 0;
  }
  if ((input_len > (size_t)UINT_MAX) || (output_len > (size_t)UINT_MAX)) {
    ni_set_error(err, err_capacity, "zlib buffer size exceeds 32-bit limit");
    return 0;
  }

  status = raw_stream
               ? ni_inflate_raw(input, input_len, output, output_len, &written,
                                &scratch)
               : ni_inflate_zlib(input, input_len, output, output_len, &written,
                                 &scratch);
  if (status != NI_INFLATE_OK) {
    ni_set_error(err, err_capacity, "inflate failed (code %d)", status);
    return 0;
  }
  *out_written = written;
  return 1;
}

int ni_zlib_inflate_stored(const uint8_t *input, size_t input_len,
                           uint8_t *output, size_t output_len,
                           size_t *out_written, char *err,
                           size_t err_capacity) {
  return ni_zlib_inflate_impl(input, input_len, output, output_len, out_written,
                              err, err_capacity, 0);
}

int ni_zlib_inflate_raw(const uint8_t *input, size_t input_len, uint8_t *output,
                        size_t output_len, size_t *out_written, char *err,
                        size_t err_capacity) {
  return ni_zlib_inflate_impl(input, input_len, output, output_len, out_written,
                              err, err_capacity, 1);
}
