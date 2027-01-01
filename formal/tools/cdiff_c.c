/* Differential-testing harness: runs the real compiled verified-core C
 * functions on the inputs read from stdin (same format as formal/CDiff.lean).
 * Build with ASan/UBSan (formal/tools/cdiff.py does). */
#include "../../src/nanoimage_core.c"
#include "../../src/nanoimage_inflate.c"
#include "../../src/nanoimage_load_core.c"
#include "../../src/nanoimage_bmp_core.c"
#include "../../src/nanoimage_tga_core.c"
#include "../../src/nanoimage_gif_collect.c"
#include "../../src/nanoimage_gif_core.c"
#include "../../src/nanoimage_png_collect.c"
#include "../../src/nanoimage_png_core.c"
#include "../../src/nanoimage_jpeg_core.c"
#include <stdlib.h>

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int hexval(int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return c - 'A' + 10;
}

static int parsehex(const char *hex, size_t len, uint8_t *out) {
    for (size_t i = 0; i < len; ++i)
        out[i] = (uint8_t)(hexval(hex[2 * i]) * 16 + hexval(hex[2 * i + 1]));
    return 0;
}

static void print_bytes(const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; ++i)
        printf(i ? " %u" : "%u", (unsigned)p[i]);
    putchar('\n');
}

int main(void) {
    static char line[1 << 20];
    while (fgets(line, sizeof(line), stdin)) {
        size_t n = strlen(line);
        while (n && (line[n - 1] == '\n' || line[n - 1] == '\r')) line[--n] = 0;
        char kind[32] = {0}, rest[1 << 20] = {0};
        if (sscanf(line, "%31s %[^\n]", kind, rest) == EOF) { puts("BADLINE"); continue; }
        if (strcmp(kind, "info") == 0) {
            char fmt[12];
            int start = 0;
            if (sscanf(rest, "%11s %n", fmt, &start) != 1) { puts("BADLINE"); continue; }
            size_t len = strlen(rest + start) / 2;
            uint8_t *d = calloc(len ? len : 1, 1);
            ni_image_info info = {0};
            int code = -1;
            parsehex(rest + start, len, d);
#define CHECK_INFO(name) if (!strcmp(fmt, #name)) { \
    ni_##name##_info parsed = {0}; \
    code = ni_##name##_info_core(d, len, &parsed, &info, 37); \
}
            CHECK_INFO(bmp)
            CHECK_INFO(tga)
            CHECK_INFO(gif)
            CHECK_INFO(jpeg)
            CHECK_INFO(png)
#undef CHECK_INFO
            if (code) printf("%d\n", code);
            else printf("0 %u %u %u %u %zu %zu %zu\n", info.width, info.height,
                        info.channels, info.bit_depth, info.row_stride,
                        info.data_size, info.scratch_size);
            free(d);
            continue;
        }
        if (strcmp(kind, "inflate") == 0) {
            char mode[8], hex[16385];
            size_t cap, written = 0;
            ni_inflate_scratch scratch = {0};
            if (sscanf(rest, "%7s %zu %16384s", mode, &cap, hex) != 3 || cap > 65536) {
                puts("BADLINE");
                continue;
            }
            size_t len = strlen(hex) / 2;
            uint8_t d[8192], out[65536];
            parsehex(hex, len, d);
            int status = strcmp(mode, "raw") == 0
                ? ni_inflate_raw(d, len, out, cap, &written, &scratch)
                : ni_inflate_zlib(d, len, out, cap, &written, &scratch);
            if (status != NI_INFLATE_OK) puts("1");
            else if (written > cap) puts("INVALID_SIZE");
            else if (!written) puts("0");
            else { printf("0 "); print_bytes(out, written); }
            continue;
        }
        if (strcmp(kind, "u16le") == 0 || strcmp(kind, "u32le") == 0 ||
            strcmp(kind, "i32le") == 0 || strcmp(kind, "u16be") == 0 ||
            strcmp(kind, "u32be") == 0) {
            size_t len = strlen(rest) / 2;
            uint8_t d[8192];
            if (len > sizeof(d)) { puts("BADLINE"); continue; }
            parsehex(rest, len, d);
            if (strcmp(kind, "u16le") == 0) printf("%u\n", (unsigned)ni_read_u16le(d));
            else if (strcmp(kind, "u32le") == 0) printf("%u\n", (unsigned)ni_read_u32le(d));
            else if (strcmp(kind, "i32le") == 0) printf("%u\n", (unsigned)ni_read_i32le(d));
            else if (strcmp(kind, "u16be") == 0) printf("%u\n", (unsigned)ni_read_u16be(d));
            else printf("%u\n", (unsigned)ni_read_u32be(d));
        } else if (strcmp(kind, "size_mul") == 0 || strcmp(kind, "size_add") == 0) {
            unsigned long long a = 0, b = 0;
            if (sscanf(rest, "%llu %llu", &a, &b) != 2) { puts("BADLINE"); continue; }
            size_t out = 12345;
            int r;
            if (strcmp(kind, "size_mul") == 0) r = ni_size_mul((size_t)a, (size_t)b, &out);
            else r = ni_size_add((size_t)a, (size_t)b, &out);
            if (r) printf("1 %llu\n", (unsigned long long)out);
            else printf("0\n");
        } else if (strcmp(kind, "clamp_u8") == 0) {
            int v = 0;
            if (sscanf(rest, "%d", &v) != 1) { puts("BADLINE"); continue; }
            printf("%u\n", (unsigned)ni_clamp_u8(v));
        } else if (strcmp(kind, "scale_to_8bit") == 0) {
            unsigned v = 0, depth = 0;
            if (sscanf(rest, "%u %u", &v, &depth) != 2) { puts("BADLINE"); continue; }
            uint8_t out = 0xAA;
            int r = ni_scale_to_8bit((uint32_t)v, (uint8_t)depth, &out);
            if (r) printf("1 %u\n", (unsigned)out);
            else printf("0\n");
        } else if (strcmp(kind, "packed_bits") == 0) {
            char rowhex[1 << 18] = {0};
            unsigned long long pi = 0;
            unsigned depth = 0;
            if (sscanf(rest, "%262143s %llu %u", rowhex, &pi, &depth) != 3) { puts("BADLINE"); continue; }
            size_t len = strlen(rowhex) / 2;
            uint8_t d[131072];
            if (len > sizeof(d)) { puts("BADLINE"); continue; }
            parsehex(rowhex, len, d);
            printf("%u\n", (unsigned)ni_read_packed_bits(d, (size_t)pi, (uint8_t)depth));
        } else if (strcmp(kind, "paeth") == 0) {
            unsigned a = 0, b = 0, c = 0;
            if (sscanf(rest, "%u %u %u", &a, &b, &c) != 3) { puts("BADLINE"); continue; }
            printf("%u\n", (unsigned)ni_paeth((uint8_t)a, (uint8_t)b, (uint8_t)c));
        } else if (strcmp(kind, "zero_bytes") == 0) {
            unsigned long long nn = 0;
            static char hd[4096];
            if (sscanf(rest, "%llu %4095s", &nn, hd) != 2) { puts("BADLINE"); continue; }
            size_t len = strlen(hd) / 2;
            uint8_t *dst = (uint8_t *)malloc(len ? len : 1);
            parsehex(hd, len, dst);
            ni_zero_bytes(dst, (size_t)nn);
            print_bytes(dst, len);
            free(dst);
        } else if (strcmp(kind, "copy_bytes") == 0) {
            unsigned long long nn = 0;
            static char hd[4096], hs[4096];
            if (sscanf(rest, "%llu %4095s %4095s", &nn, hd, hs) != 3) { puts("BADLINE"); continue; }
            size_t dlen = strlen(hd) / 2, slen = strlen(hs) / 2;
            uint8_t *dst = (uint8_t *)malloc(dlen ? dlen : 1);
            uint8_t *src = (uint8_t *)malloc(slen ? slen : 1);
            parsehex(hd, dlen, dst);
            parsehex(hs, slen, src);
            ni_copy_bytes(dst, src, (size_t)nn);
            print_bytes(dst, dlen);
            free(dst);
            free(src);
        } else if (strcmp(kind, "row_add") == 0) {
            unsigned long long nn = 0;
            static char hd[4096], hs[4096], hp[4096];
            if (sscanf(rest, "%llu %4095s %4095s %4095s", &nn, hd, hs, hp) != 4) { puts("BADLINE"); continue; }
            size_t dlen = strlen(hd) / 2, slen = strlen(hs) / 2, plen = strlen(hp) / 2;
            uint8_t *dst = (uint8_t *)malloc(dlen ? dlen : 1);
            uint8_t *src = (uint8_t *)malloc(slen ? slen : 1);
            uint8_t *prev = (uint8_t *)malloc(plen ? plen : 1);
            parsehex(hd, dlen, dst);
            parsehex(hs, slen, src);
            parsehex(hp, plen, prev);
            ni_row_add_u8_scalar(dst, src, prev, (size_t)nn);
            print_bytes(dst, dlen);
            free(dst);
            free(src);
            free(prev);
        } else if (strcmp(kind, "bmp_sig") == 0) {
            size_t len = strlen(rest) / 2;
            uint8_t *d = (uint8_t *)malloc(len ? len : 1);
            parsehex(rest, len, d);
            printf("%d\n", ni_bmp_sig_ok(d, len));
            free(d);
        } else if (strcmp(kind, "bmp_layout") == 0) {
            size_t len = strlen(rest) / 2;
            uint8_t *d = (uint8_t *)malloc(len ? len : 1);
            parsehex(rest, len, d);
            printf("%d\n", ni_bmp_layout_ok(d, len));
            free(d);
        } else if (strcmp(kind, "bmp_mulfits") == 0) {
            unsigned long long a = 0, b = 0;
            if (sscanf(rest, "%llu %llu", &a, &b) != 2) { puts("BADLINE"); continue; }
            printf("%d\n", ni_bmp_mul_fits((size_t)a, (size_t)b));
        } else if (strcmp(kind, "bmp_geometry") == 0) {
            size_t len = strlen(rest) / 2;
            uint8_t *d = (uint8_t *)malloc(len ? len : 1);
            ni_bmp_info info;
            int code;
            memset(&info, 0, sizeof(info));
            parsehex(rest, len, d);
            if (len < 54) { puts("SKIP"); free(d); continue; }
            code = ni_bmp_geometry(d, len, &info);
            if (code == NI_BMP_OK) {
                printf("0 %u %u %u %u %u\n", (unsigned)info.width, (unsigned)info.height,
                       (unsigned)info.bit_count, (unsigned)info.channels, (unsigned)info.top_down);
            } else {
                printf("%d\n", code);
            }
            free(d);
        } else if (strcmp(kind, "bmp_header") == 0) {
            size_t len = strlen(rest) / 2;
            uint8_t *d = (uint8_t *)malloc(len ? len : 1);
            ni_bmp_info info;
            int code;
            memset(&info, 0, sizeof(info));
            parsehex(rest, len, d);
            code = ni_bmp_header(d, len, &info);
            if (code == NI_BMP_OK) {
                printf("0 %zu %zu %zu %u %u %u %u %u %u %u\n", info.row_stride, info.output_size,
                       info.palette_offset, (unsigned)info.width, (unsigned)info.height,
                       (unsigned)info.pixel_offset, (unsigned)info.palette_entries,
                       (unsigned)info.bit_count, (unsigned)info.channels, (unsigned)info.top_down);
            } else {
                printf("%d\n", code);
            }
            free(d);
        } else if (strcmp(kind, "bmp_decode") == 0 || strcmp(kind, "bmp_short") == 0) {
            size_t len = strlen(rest) / 2;
            uint8_t *d = (uint8_t *)malloc(len ? len : 1);
            ni_bmp_info info;
            int code;
            memset(&info, 0, sizeof(info));
            parsehex(rest, len, d);
            code = ni_bmp_header(d, len, &info);
            if (code == NI_BMP_OK) {
                uint8_t *out = (uint8_t *)malloc(info.output_size ? info.output_size : 1);
                size_t cap = info.output_size;
                if (cap && strcmp(kind, "bmp_short") == 0) --cap;
                code = ni_bmp_load_core(d, len, &info, out, cap);
                if (code == NI_BMP_OK) {
                    size_t i;
                    printf("0 ");
                    for (i = 0; i < info.output_size; i++) printf("%02x", (unsigned)out[i]);
                    printf("\n");
                } else {
                    printf("%d\n", code);
                }
                free(out);
            } else {
                printf("%d\n", code);
            }
            free(d);
        } else if (strcmp(kind, "gif_collect") == 0) {
            size_t off, cap, total = 0, written = 0;
            int pos = 0;
            if (sscanf(rest, "%zu %zu %n", &off, &cap, &pos) != 2 || !pos) return 1;
            size_t len = strlen(rest + pos) / 2;
            uint8_t *d = malloc(len + 1), *out = malloc(len + 1);
            if (cap > len || !d || !out) return 1;
            parsehex(rest + pos, len, d);
            int code = ni_gif_collect_size(d, len, off, &total);
            if (!code) code = ni_gif_collect(d, len, off, out, cap, &written);
            if (code) printf("%d\n", code);
            else {
                if (written != total || written > cap) return 1;
                printf("0 %zu", written);
                for (size_t i = 0; i < written; ++i) printf(" %u", (unsigned)out[i]);
                putchar('\n');
            }
            free(out);
            free(d);
        } else if (strcmp(kind, "gif_decode") == 0) {
            size_t len = strlen(rest) / 2;
            uint8_t *d = (uint8_t *)malloc(len ? len : 1);
            ni_gif_info info;
            int code;
            memset(&info, 0, sizeof(info));
            parsehex(rest, len, d);
            code = ni_gif_header(d, len, &info);
            if (code != 0) {
                printf("%d\n", code);
                free(d);
            } else {
                size_t off = info.data_offset;
                uint8_t *data = NULL;
                size_t total = 0;
                int collect_ok = 0;
                while (off < len) {
                    uint8_t bl = d[off];
                    off++;
                    if (bl == 0) { collect_ok = 1; break; }
                    if (off + (size_t)bl > len) { break; }
                    {
                        uint8_t *nd = (uint8_t *)realloc(data, total + bl);
                        if (nd == NULL) { break; }
                        data = nd;
                    }
                    memcpy(data + total, d + off, bl);
                    total += bl;
                    off += bl;
                }
                if (!collect_ok) {
                    printf("%d\n", NI_GIF_ERR_TRUNCATED_STREAM);
                    free(data);
                    free(d);
                } else {
                    uint8_t *pixels = (uint8_t *)malloc(info.output_size ? info.output_size : 1);
                    uint16_t *dp = (uint16_t *)calloc(4096, sizeof(uint16_t));
                    uint8_t *ds = (uint8_t *)calloc(4096, 1);
                    uint8_t *stk = (uint8_t *)calloc(4096, 1);
                    if ((pixels == NULL) || (dp == NULL) || (ds == NULL) || (stk == NULL)) {
                        printf("OOM\n");
                    } else {
                        uint8_t empty = 0;
                        code = ni_gif_load_core(d, len, &info, data ? data : &empty, total, pixels, info.output_size, dp, ds, stk, &total);
                        if (code == 0) {
                            size_t i;
                            printf("0 ");
                            for (i = 0; i < info.output_size; i++) printf("%02x", (unsigned)pixels[i]);
                            printf("\n");
                        } else {
                            printf("%d\n", code);
                        }
                    }
                    free(pixels);
                    free(dp);
                    free(ds);
                    free(stk);
                    free(data);
                    free(d);
                }
            }
        } else if (strcmp(kind, "gif_decode_cap") == 0) {
            unsigned long long capArg = 0;
            char hexbuf[1 << 20];
            size_t len;
            uint8_t *d;
            ni_gif_info info;
            int code;
            if (sscanf(rest, "%llu %1048575s", &capArg, hexbuf) != 2) { puts("BADLINE"); continue; }
            len = strlen(hexbuf) / 2;
            d = (uint8_t *)malloc(len ? len : 1);
            memset(&info, 0, sizeof(info));
            parsehex(hexbuf, len, d);
            code = ni_gif_header(d, len, &info);
            if (code != 0) {
                printf("%d\n", code);
                free(d);
            } else {
                size_t off = info.data_offset;
                uint8_t *data = NULL;
                size_t total = 0;
                int collect_ok = 0;
                while (off < len) {
                    uint8_t bl = d[off];
                    off++;
                    if (bl == 0) { collect_ok = 1; break; }
                    if (off + (size_t)bl > len) { break; }
                    {
                        uint8_t *nd = (uint8_t *)realloc(data, total + bl);
                        if (nd == NULL) { break; }
                        data = nd;
                    }
                    memcpy(data + total, d + off, bl);
                    total += bl;
                    off += bl;
                }
                if (!collect_ok) {
                    printf("%d\n", NI_GIF_ERR_TRUNCATED_STREAM);
                    free(data);
                    free(d);
                } else {
                    uint8_t *pixels = (uint8_t *)malloc(info.output_size ? info.output_size : 1);
                    uint16_t *dp = (uint16_t *)calloc(4096, sizeof(uint16_t));
                    uint8_t *ds = (uint8_t *)calloc(4096, 1);
                    uint8_t *stk = (uint8_t *)calloc(4096, 1);
                    if ((pixels == NULL) || (dp == NULL) || (ds == NULL) || (stk == NULL)) {
                        printf("OOM\n");
                    } else {
                        uint8_t empty = 0;
                        code = ni_gif_load_core(d, len, &info, data ? data : &empty, total, pixels, (size_t)capArg, dp, ds, stk, &total);
                        if (code == 0) {
                            size_t i;
                            printf("0 ");
                            for (i = 0; i < info.output_size; i++) printf("%02x", (unsigned)pixels[i]);
                            printf("\n");
                        } else {
                            printf("%d\n", code);
                        }
                    }
                    free(pixels);
                    free(dp);
                    free(ds);
                    free(stk);
                    free(data);
                    free(d);
                }
            }
        } else if (strcmp(kind, "jpeg_guard") == 0) {
            ni_jpeg_info info = {0};
            uint8_t d[1] = {0}, out[1], dec[768];
            int16_t block[768];
            int64_t tmp[64];
            ni_jpeg_bit_reader br = {0};
            info.width = info.height = info.channels = 1;
            info.have_restart = info.restart = 1;
            if (!strcmp(rest, "zero")) info.width = 0;
            if (!strcmp(rest, "short")) info.width = 2;
            if (!strcmp(rest, "overflow")) {
                info.width = info.height = UINT32_MAX;
                info.channels = 3;
            }
            printf("%d\n", ni_jpeg_decode_into(d, 1, &info, out, 1, block, dec, tmp, &br));
        } else if (strcmp(kind, "jpeg_decode") == 0) {
            size_t len = strlen(rest) / 2;
            uint8_t *d = (uint8_t *)malloc(len ? len : 1);
            ni_jpeg_info *info = (ni_jpeg_info *)malloc(sizeof(ni_jpeg_info));
            int code;
            parsehex(rest, len, d);
            memset(info, 0, sizeof(*info));
            code = ni_jpeg_header(d, len, info);
            if (code != NI_JPEG_OK) {
                printf("%d\n", code);
            } else {
                size_t stride = (size_t)info->width * (size_t)info->channels;
                size_t need = stride * (size_t)info->height;
                size_t nblk = 768;
                uint8_t *out = (uint8_t *)malloc(4096);
                int16_t *block = (int16_t *)malloc(nblk * sizeof(int16_t));
                uint8_t *dec = (uint8_t *)malloc(nblk);
                int64_t *tmp = (int64_t *)malloc(64 * sizeof(int64_t));
                ni_jpeg_bit_reader *br = (ni_jpeg_bit_reader *)malloc(sizeof(*br));
                size_t i;
                memset(out, 0, 4096);
                br->data = d;
                br->size = len;
                memset(info, 0, sizeof(*info));
                code = ni_jpeg_load_core(d, len, info, out, 4096, block, dec, tmp, br);
                if (code != NI_JPEG_OK) {
                    printf("%d\n", code);
                } else {
                    printf("0 ");
                    for (i = 0; i < need; i++) printf("%02x", (unsigned)out[i]);
                    printf("\n");
                }
                free(out); free(block); free(dec); free(tmp); free(br);
            }
            free(info); free(d);
        } else if (strcmp(kind, "jpeg_idct") == 0) {
            size_t len = strlen(rest) / 2;
            uint8_t *d = (uint8_t *)malloc(len ? len : 1);
            int16_t in[64];
            int64_t tmp[64];
            uint8_t out[64];
            size_t i;
            parsehex(rest, len, d);
            for (i = 0; i < 64; i++) {
                unsigned u = (unsigned)d[2 * i] | ((unsigned)d[2 * i + 1] << 8);
                in[i] = (int16_t)u;
            }
            ni_jpeg_idct_block(in, out, tmp);
            printf("0 ");
            for (i = 0; i < 64; i++) printf("%02x", (unsigned)out[i]);
            printf("\n");
            free(d);
        } else if (strcmp(kind, "jpeg_header") == 0) {
            size_t len = strlen(rest) / 2;
            uint8_t *d = (uint8_t *)malloc(len ? len : 1);
            ni_jpeg_info info;
            int code;
            memset(&info, 0, sizeof(info));
            parsehex(rest, len, d);
            code = ni_jpeg_header(d, len, &info);
            if (code == NI_JPEG_OK) {
                printf("0 %u %u %u %u %u %zu\n", (unsigned)info.width, (unsigned)info.height,
                       (unsigned)info.channels, (unsigned)info.max_h, (unsigned)info.max_v,
                       info.scan_offset);
            } else {
                printf("%d\n", code);
            }
            free(d);
        } else if (strcmp(kind, "png_decode_raw") == 0) {
            unsigned ct = 0, bd = 0, w = 0, h = 0, il = 0;
            char rawh[1 << 20];
            if (sscanf(rest, "%u %u %u %u %u %1048575s", &ct, &bd, &w, &h, &il, rawh) != 6) { puts("BADLINE"); continue; }
            size_t rawlen = strlen(rawh) / 2;
            uint8_t *raw = (uint8_t *)malloc(rawlen ? rawlen : 1);
            uint8_t dummy[1] = {0};
            ni_png_info info;
            unsigned base = (ct == 0) ? 1u : ((ct == 2) ? 3u : ((ct == 4) ? 2u : 4u));
            unsigned osb = (bd == 16) ? 2u : 1u;
            unsigned bppf = (base * bd + 7u) / 8u;
            int code;
            if (bppf == 0u) bppf = 1u;
            parsehex(rawh, rawlen, raw);
            memset(&info, 0, sizeof(info));
            info.width = w; info.height = h; info.bit_depth = (uint8_t)bd;
            info.color_type = (uint8_t)ct; info.interlace = (uint8_t)il;
            info.out_channels = (uint8_t)base; info.out_sample_bytes = (uint8_t)osb;
            info.bytes_per_pixel = (uint8_t)bppf;
            info.output_size = (size_t)w * base * osb * h;
            info.row_bytes = ((size_t)w * base * bd + 7u) / 8u;
            info.raw_size = rawlen;
            {
                uint8_t *out = (uint8_t *)malloc(info.output_size ? info.output_size : 1);
                memset(out, 0, info.output_size);
                code = ni_png_decode_raw_into(dummy, raw, rawlen, &info, out, info.output_size, sizeof(dummy));
                if (code == 0) {
                    size_t i;
                    printf("0 ");
                    for (i = 0; i < info.output_size; i++) printf("%02x", (unsigned)out[i]);
                    printf("\n");
                } else {
                    printf("%d\n", code);
                }
                free(out);
            }
            free(raw);
        } else if (strcmp(kind, "png_load") == 0) {
            size_t len = strlen(rest) / 2, used = 0, n = 0, written = 0;
            uint8_t bytes[8192], data[8192], raw[8192], out[8192];
            ni_png_info info = {0};
            ni_inflate_scratch state = {0};
            ni_span spans[32];
            if (len > sizeof(bytes)) return 1;
            parsehex(rest, len, bytes);
            int code = ni_png_header(bytes, len, &info);
            if (!code) code = ni_png_collect_idat(bytes, len, spans, 32, &used);
            if (!code) {
                if (used > 32 || info.raw_size > sizeof(raw) || info.output_size > sizeof(out)) return 1;
                for (size_t i = 0; i < used; ++i) {
                    size_t off = spans[i].offset, size = spans[i].size;
                    if (off > len || size > len - off || size > sizeof(data) - n) return 1;
                    memcpy(data + n, bytes + off, size);
                    n += size;
                }
                code = ni_png_load_core(bytes, len, &info, data, n, raw, info.raw_size,
                                        out, info.output_size, &state, &written);
            }
            if (code) printf("%d\n", code);
            else { printf("0 "); print_bytes(out, info.output_size); }
        } else if (strcmp(kind, "png_idat") == 0) {
            size_t cap, count = 0, used = 0;
            int pos = 0;
            if (sscanf(rest, "%zu %n", &cap, &pos) != 1 || !pos) return 1;
            size_t len = strlen(rest + pos) / 2;
            if (cap > 8192) return 1;
            uint8_t *d = malloc(len + 1);
            ni_span *spans = calloc(cap ? cap : 1, sizeof(*spans));
            if (!d || !spans) return 1;
            parsehex(rest + pos, len, d);
            int count_code = ni_png_idat_count(d, len, &count);
            int code = ni_png_collect_idat(d, len, spans, cap, &used);
            printf("%d %zu %d %zu", count_code, count, code, used);
            if (used > cap) return 1;
            for (size_t i = 0; i < cap; ++i) {
                if (!spans[i].offset) continue;
                size_t off = spans[i].offset;
                if (off > len || spans[i].size > len - off) return 1;
                printf(" %zu:%zu:", off, spans[i].size);
                for (size_t j = 0; j < spans[i].size; ++j) printf("%02x", d[off + j]);
            }
            putchar('\n');
            free(spans);
            free(d);
        } else if (strcmp(kind, "png_header") == 0) {
            size_t len = strlen(rest) / 2;
            uint8_t *d = (uint8_t *)malloc(len ? len : 1);
            ni_png_info info;
            int code;
            memset(&info, 0, sizeof(info));
            parsehex(rest, len, d);
            code = ni_png_header(d, len, &info);
            if (code == NI_PNG_OK) {
                printf("0 %zu %zu %zu %zu %zu %u %u %u %u %u %u %u %u %u %u %u\n",
                       info.output_size, info.row_bytes, info.raw_size, info.palette_offset,
                       info.trns_offset, (unsigned)info.width, (unsigned)info.height,
                       (unsigned)info.palette_entries, (unsigned)info.trns_entries,
                       (unsigned)info.bit_depth, (unsigned)info.color_type, (unsigned)info.interlace,
                       (unsigned)info.cgbi, (unsigned)info.out_channels,
                       (unsigned)info.out_sample_bytes, (unsigned)info.bytes_per_pixel);
            } else {
                printf("%d\n", code);
            }
            free(d);
        } else if (strcmp(kind, "gif_header") == 0) {
            size_t len = strlen(rest) / 2;
            uint8_t *d = (uint8_t *)malloc(len ? len : 1);
            ni_gif_info info;
            int code;
            memset(&info, 0, sizeof(info));
            parsehex(rest, len, d);
            code = ni_gif_header(d, len, &info);
            if (code == NI_GIF_OK) {
                printf("0 %zu %zu %zu %zu %u %u %u %u %u %u\n",
                       info.output_size, info.color_offset, info.color_entries, info.data_offset,
                       (unsigned)info.width, (unsigned)info.height, (unsigned)info.min_code_size,
                       (unsigned)info.transparent_index, (unsigned)info.has_transparent,
                       (unsigned)info.interlaced);
            } else {
                printf("%d\n", code);
            }
            free(d);
        } else if (strcmp(kind, "tga_header") == 0) {
            size_t len = strlen(rest) / 2;
            uint8_t *d = (uint8_t *)malloc(len ? len : 1);
            ni_tga_info info;
            int code;
            memset(&info, 0, sizeof(info));
            parsehex(rest, len, d);
            code = ni_tga_header(d, len, &info);
            if (code == NI_TGA_OK) {
                printf("0 %zu %zu %u %u %u %u %u %u\n", info.output_size, info.data_offset,
                       (unsigned)info.width, (unsigned)info.height,
                       (unsigned)info.channels, (unsigned)info.rle,
                       (unsigned)info.top_origin, (unsigned)info.right_origin);
            } else {
                printf("%d\n", code);
            }
            free(d);
        } else if (strcmp(kind, "tga_decode") == 0) {
            size_t len = strlen(rest) / 2;
            uint8_t *d = (uint8_t *)malloc(len ? len : 1);
            ni_tga_info info;
            int code;
            memset(&info, 0, sizeof(info));
            parsehex(rest, len, d);
            code = ni_tga_header(d, len, &info);
            if (code == NI_TGA_OK) {
                uint8_t *out = (uint8_t *)malloc(info.output_size ? info.output_size : 1);
                code = ni_tga_load_core(d, len, &info, out, info.output_size);
                if (code == NI_TGA_OK) {
                    size_t i;
                    printf("0 ");
                    for (i = 0; i < info.output_size; i++) printf("%02x", (unsigned)out[i]);
                    printf("\n");
                } else {
                    printf("%d\n", code);
                }
                free(out);
            } else {
                printf("%d\n", code);
            }
            free(d);
        } else {
            puts("BADLINE");
        }
    }
    return 0;
}
