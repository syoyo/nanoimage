#ifndef NANOIMAGE_INFO_H_
#define NANOIMAGE_INFO_H_

#include <stddef.h>
#include <stdint.h>

typedef struct ni_image_info {
  uint32_t width;
  uint32_t height;
  uint8_t channels;
  uint8_t bit_depth;
  size_t row_stride;
  size_t data_size;    /* bytes the decoder writes to the output buffer */
  size_t scratch_size; /* bytes of scratch the decoder needs, 0 if none */
} ni_image_info;

/* Shell-level error codes, shared by every format. Format-specific codes are
 * non-negative and documented beside each decoder. */
#define NI_ERR_INVALID_ARGUMENT (-1)
#define NI_ERR_SCRATCH_TOO_SMALL (-2)
#define NI_ERR_OUT_TOO_SMALL (-3)
#define NI_ERR_OUT_OF_MEMORY (-4)
#define NI_ERR_INFLATE (-5)

#endif
