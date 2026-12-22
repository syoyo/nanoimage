#!/usr/bin/env python3
"""Three-way differential test of the verified core:

  real C (compiled, ASan/UBSan)  ==  MiniC semantics of the translated C  ==  Lean spec

Validates the trusted parts of the C-to-Lean pipeline (translator and MiniC
semantics) against the real compiler, and the spec against both.

Usage: python3 formal/tools/cdiff.py [--n N] [--seed S]
"""
import os
import random
import re
import struct
import subprocess
import sys
import tempfile
import zlib

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FORMAL = os.path.join(ROOT, "formal")


def u32(v):
    return struct.pack("<I", v & 0xFFFFFFFF)


def hexb(rng, n):
    return bytes(rng.randint(0, 255) for _ in range(n)).hex()


def bmp_file(rng):
    """A BMP file, mostly well formed, with header and payload mutations."""
    w = rng.choice([1, 2, 3, 4, 5, 7, 8, rng.randint(1, 12)])
    h = rng.choice([1, 2, 3, 4, 6, rng.randint(1, 10)])
    bit = rng.choice([8, 8, 24, 24, 32, 32, 1, 4, 16])
    top_down = rng.random() < 0.3
    dib = rng.choice([40, 40, 40, 52, 56, 108, 124, rng.randint(0, 60)])
    comp = rng.choice([0] * 12 + [1, 3])
    colors = rng.choice([0, 0, 0, 2, 16, 256, rng.randint(0, 300)])
    planes = 1 if rng.random() < 0.95 else rng.choice([0, 2])
    width = w
    height = -h if top_down else h
    if rng.random() < 0.03:
        height = -2147483648
    if rng.random() < 0.03:
        width = rng.choice([0, -3, 2147483647])
    entries = (colors if colors else 256) if bit == 8 else 0
    pal = bytes(rng.randint(0, 255) for _ in range(entries * 4 if bit == 8 else 0))
    pix_off = 14 + dib + len(pal)
    if rng.random() < 0.1:
        pix_off += rng.choice([-1, 1, 4, 100])
    stride = ((w * bit + 31) // 32) * 4
    body = bytes(rng.randint(0, 255) for _ in range(stride * h + 8))
    if bit == 8 and rng.random() < 0.5:
        body = bytes(rng.randint(0, min(entries, 255)) if entries else 0 for _ in range(len(body)))
    dib_hdr = (u32(dib) + struct.pack("<i", width) + struct.pack("<i", height)
               + struct.pack("<H", planes) + struct.pack("<H", bit) + u32(comp)
               + u32(0) + u32(0) + u32(0) + u32(colors) + u32(0))
    dib_hdr = (dib_hdr + b"\0" * dib)[:dib]
    if dib < 40:
        dib_hdr = dib_hdr[:dib]
    file_hdr = b"BM" + u32(0) + u32(0) + u32(max(pix_off, 0))
    data = file_hdr + dib_hdr + pal + body
    data = data[:max(0, min(len(data), pix_off + stride * h + 8))]
    if rng.random() < 0.15 and len(data) > 0:
        data = data[: rng.randint(0, len(data))]
    if rng.random() < 0.15 and len(data) > 0:
        data = bytearray(data)
        data[rng.randrange(len(data))] ^= 1 << rng.randrange(8)
        data = bytes(data)
    return data


def bmp_cases(rng, n):
    out = []
    for _ in range(n):
        d = bmp_file(rng).hex()
        out.append("bmp_geometry " + d)
        out.append("bmp_header " + d)
        out.append("bmp_decode " + d)
    return out


def tga_file(rng):
    """A TGA file, mostly well formed, with header and payload mutations."""
    w = rng.choice([1, 2, 3, 4, 5, 7, 8, rng.randint(1, 12)])
    h = rng.choice([1, 2, 3, 4, 6, rng.randint(1, 10)])
    image_type = rng.choice([2, 2, 3, 10, 10, 11, rng.choice([0, 1, 4, 32])])
    depth = rng.choice([24, 24, 32, 32, 8, 8, rng.choice([15, 16, 1])])
    descriptor = rng.choice([0, 0x20, 0x10, 0x30, rng.randint(0, 255)])
    id_len = rng.choice([0, 0, rng.randint(0, 5), rng.randint(0, 40)])
    cmap = 0 if rng.random() < 0.9 else rng.choice([1, 2])
    hdr = (bytes([id_len, cmap, image_type])
           + bytes(rng.randint(0, 255) for _ in range(9))
           + struct.pack("<HH", w, h) + bytes([depth, descriptor]))
    idb = bytes(rng.randint(0, 255) for _ in range(id_len))
    if (image_type in (3, 11)) and depth == 8:
        ch = 1
    elif depth == 24:
        ch = 3
    elif depth == 32:
        ch = 4
    else:
        ch = 1
    n = w * h
    rle = image_type in (10, 11)
    body = b""
    if rle:
        left = n
        while left > 0:
            run = rng.random() < 0.5
            cnt = rng.randint(1, min(128, left))
            if rng.random() < 0.08:
                cnt = min(128, left + rng.choice([1, 2]))  # overrun mutation
            hb = (cnt - 1) | (0x80 if run else 0)
            body += bytes([hb])
            if run:
                body += bytes(rng.randint(0, 255) for _ in range(ch))
            else:
                body += bytes(rng.randint(0, 255) for _ in range(cnt * ch))
            left -= min(cnt, left)
    else:
        body = bytes(rng.randint(0, 255) for _ in range(n * ch))
    data = hdr + idb + body
    if rng.random() < 0.15 and len(data) > 0:
        data = data[: rng.randint(0, len(data))]
    if rng.random() < 0.15 and len(data) > 0:
        data = bytearray(data)
        data[rng.randrange(len(data))] ^= 1 << rng.randrange(8)
        data = bytes(data)
    return data


def tga_cases(rng, n):
    out = []
    for _ in range(n):
        d = tga_file(rng).hex()
        out.append("tga_header " + d)
        out.append("tga_decode " + d)
    return out


def gif_file(rng):
    """A GIF header (signature/LSD/GCT/optional GCE/image descriptor/LCT/min
    code size), with header mutations. Only the header is exercised here."""
    w = rng.choice([0, 1, 2, 3, rng.randint(1, 8)])
    h = rng.choice([1, 2, 3, rng.randint(1, 8)])
    has_gct = rng.random() < 0.8
    gct_bits = rng.randint(0, 7)
    gct_entries = (1 << (gct_bits + 1)) if has_gct else 0
    packed = (0x80 | gct_bits) if has_gct else 0
    sig = rng.choice([b"GIF89a", b"GIF87a", b"GIF88a",
                      bytes(rng.randint(0, 255) for _ in range(6))])
    hdr = sig + struct.pack("<HH", w, h) + bytes([packed, rng.randint(0, 255), rng.randint(0, 255)])
    gctb = bytes(rng.randint(0, 255) for _ in range(gct_entries * 3))
    ext = b""
    if rng.random() < 0.3:
        ext = b"\x21\xf9\x04" + bytes([rng.randint(0, 7), 0, 0, rng.randint(0, 255)]) + b"\x00"
    iw = rng.choice([0, 1, 2, rng.randint(1, 8)])
    ih = rng.choice([1, 2, rng.randint(1, 8)])
    ipacked = rng.choice([0, 0x40, 0x80 | rng.randint(0, 7), rng.randint(0, 255)])
    desc = b"\x2c" + struct.pack("<HHHH", rng.randint(0, 4), rng.randint(0, 4), iw, ih) + bytes([ipacked])
    lct = b""
    if ipacked & 0x80:
        le = 1 << ((ipacked & 7) + 1)
        lct = bytes(rng.randint(0, 255) for _ in range(le * 3))
    mcs = rng.choice([2, 3, 4, 8, rng.randint(0, 255)])
    tail = bytes(rng.randint(0, 255) for _ in range(rng.randint(0, 8)))
    data = hdr + gctb + ext + desc + lct + bytes([mcs]) + tail
    if rng.random() < 0.15 and len(data) > 0:
        data = data[: rng.randint(0, len(data))]
    if rng.random() < 0.15 and len(data) > 0:
        b = bytearray(data)
        b[rng.randrange(len(b))] ^= 1 << rng.randrange(8)
        data = bytes(b)
    return data


def gif_cases(rng, n):
    out = []
    for _ in range(n):
        d = gif_file(rng).hex()
        out.append("gif_header " + d)
        out.append("gif_decode " + d)
    return out


def _gif_pack_codes(codes, mcs=2):
    """Pack LZW codes with the decoder's dynamic code-size schedule."""
    cle = 1 << mcs
    end = cle + 1
    nxt = end + 1
    cs = mcs + 1
    have_old = False
    bits = 0
    nbits = 0
    for code in codes:
        bits |= (code & ((1 << cs) - 1)) << nbits
        nbits += cs
        if code == cle:
            nxt = end + 1
            cs = mcs + 1
            have_old = False
            continue
        if code == end:
            break
        if have_old and nxt < 4096:
            nxt += 1
            if nxt == (1 << cs) and cs < 12:
                cs += 1
        have_old = True
    return bits.to_bytes((nbits + 7) // 8, "little")


def _gif_subblocks(data):
    out = b""
    i = 0
    while i < len(data):
        chunk = data[i:i + 255]
        out += bytes([len(chunk)]) + chunk
        i += 255
    return out + b"\x00"


def _gif_minimal(w, h, codes, colors, *, interlaced=False,
                 transparent=None, mcs=2):
    n = 1
    while n < len(colors):
        n *= 2
    cols = list(colors) + [(0, 0, 0)] * (n - len(colors))
    size_bits = n.bit_length() - 2
    hdr = b"GIF89a" + struct.pack("<HH", w, h) + bytes([0x80 | size_bits, 0, 0])
    gct = b"".join(bytes(c) for c in cols)
    gce = b""
    if transparent is not None:
        gce = b"\x21\xf9\x04\x01\x00\x00" + bytes([transparent]) + b"\x00"
    desc = b"\x2c" + struct.pack("<HHHH", 0, 0, w, h) + bytes([0x40 if interlaced else 0])
    pcodes = [1 << mcs] + codes
    data = _gif_pack_codes(pcodes, mcs)
    return hdr + gct + gce + desc + bytes([mcs]) + _gif_subblocks(data) + b"\x3b"


def gif_deterministic_cases():
    """Fixed GIF decode cases covering success, interlace, transparency
    (hit and miss), code-size growth, a mid-stream clear, a long dictionary
    chain, an invalid minimum code size, and LZW error gates 12 (truncated
    stream), 13 (early end), 14 (bad code) and 17 (output overflow)."""
    cols2 = [(10, 20, 30), (200, 100, 50)]
    cols4 = [(10, 20, 30), (200, 100, 50), (60, 70, 80), (240, 230, 220)]
    cases = {
        "1x1": _gif_minimal(1, 1, [0], cols2),
        "2x2": _gif_minimal(2, 2, [0, 1, 2, 3], cols4),
        "interlaced": _gif_minimal(1, 5, [4, 0, 1, 0, 1, 0], cols2,
                                   interlaced=True),
        "transparent": _gif_minimal(1, 1, [0], cols2, transparent=0),
        "growth": _gif_minimal(2, 2, [4, 0, 1, 6], cols2),
        "truncated": (b"GIF89a" + struct.pack("<HH", 1, 1) +
                      bytes([0x80, 0, 0]) + bytes(6) + b"\x2c" +
                      struct.pack("<HHHH", 0, 0, 1, 1) + b"\x00\x02"),
        "early": _gif_minimal(2, 2, [5], cols2),
        "invalid": _gif_minimal(2, 2, [6], cols2),
        "overflow": _gif_minimal(1, 3, [4, 0, 1, 6], cols2),
        "transparent_miss": _gif_minimal(1, 1, [1], cols2, transparent=0),
        "clear": _gif_minimal(2, 2, [0, 1, 4, 2, 3], cols4),
        "invalid_mcs": _gif_minimal(1, 1, [0], cols2, mcs=1),
        "long_chain": _gif_minimal(8, 8, [0] + list(range(1, 66)),
                                   [(i, 0, 0) for i in range(256)], mcs=8),
    }
    lines = ["gif_decode " + d.hex() for d in cases.values()]
    lines.append("gif_decode_cap 0 " + cases["1x1"].hex())
    return lines


def _pchunk(t, data):
    return struct.pack(">I", len(data)) + t + data + struct.pack(">I", zlib.crc32(t + data) & 0xFFFFFFFF)


def png_file(rng):
    """A PNG with valid CRCs, adversarial header/palette/type mutations."""
    w = rng.choice([1, 2, 3, rng.randint(1, 8)])
    h = rng.choice([1, 2, rng.randint(1, 8)])
    bd = rng.choice([8, 8, 16, 1, 2, 4])
    ct = rng.choice([0, 2, 3, 4, 6])
    il = rng.choice([0, 0, 1])
    data = b"\x89PNG\r\n\x1a\n" + _pchunk(b"IHDR", struct.pack(">IIBBBBB", w, h, bd, ct, 0, 0, il))
    if ct in (2, 3, 6) and rng.random() < 0.6:
        n = rng.choice([1, 2, 4, 256, rng.randint(1, 257)])
        data += _pchunk(b"PLTE", bytes(rng.randint(0, 255) for _ in range(n * 3)))
    if ct == 3 and rng.random() < 0.4:
        data += _pchunk(b"tRNS", bytes(rng.randint(0, 255) for _ in range(rng.randint(0, 4))))
    data += _pchunk(b"IDAT", bytes(rng.randint(0, 255) for _ in range(rng.randint(1, 20))))
    data += _pchunk(b"IEND", b"")
    if rng.random() < 0.15 and len(data) > 0:
        data = data[: rng.randint(0, len(data))]
    if rng.random() < 0.15 and len(data) > 0:
        b = bytearray(data)
        b[rng.randrange(len(b))] ^= 1 << rng.randrange(8)
        data = bytes(b)
    return data


def png_cases(rng, n):
    return ["png_header " + png_file(rng).hex() for _ in range(n)]


def png_raw_cases(rng, n):
    out = []
    for _ in range(n):
        ct = rng.choice([0, 2, 4, 6])
        bd = rng.choice([8, 16]) if ct != 0 else rng.choice([1, 2, 4, 8, 16])
        w = rng.randint(1, 5); h = rng.randint(1, 4); il = rng.choice([0, 0, 1])
        base = 1 if ct == 0 else (3 if ct == 2 else (2 if ct == 4 else 4))
        if il == 0:
            ps = [(0, 0, 1, 1)]
        else:
            ps = [(0, 0, 8, 8), (4, 0, 8, 8), (0, 4, 4, 8), (2, 0, 4, 4),
                  (0, 2, 2, 4), (1, 0, 2, 2), (0, 1, 1, 2)]
        raw = bytearray()
        for (xs, ys, xst, yst) in ps:
            pw = 0 if w <= xs else (w - xs + xst - 1) // xst
            ph = 0 if h <= ys else (h - ys + yst - 1) // yst
            if pw == 0 or ph == 0:
                continue
            rb = (pw * base * bd + 7) // 8
            for _y in range(ph):
                f = rng.choice([0, 0, 1, 2, 3, 4] + ([5] if rng.random() < 0.05 else []))
                raw.append(f)
                raw += bytes(rng.randint(0, 255) for _ in range(rb))
        out.append(f"png_decode_raw {ct} {bd} {w} {h} {il} {bytes(raw).hex()}")
    return out


def _jseg(m, data):
    return bytes([0xFF, m]) + struct.pack(">H", len(data) + 2) + data


def _jpeg_minimal(ac_counts, ac_vals, entropy):
    """Minimal 1x1 grayscale JPEG with controlled DC/AC tables and entropy."""
    dqt = bytes([0]) + bytes([1] * 64)
    sof = bytes([8]) + struct.pack(">HH", 1, 1) + bytes([1, 1, 0x11, 0])
    sos = bytes([1, 1, 0, 0, 0x3F, 0])
    dht_dc = bytes([0]) + bytes([1] + [0] * 15) + bytes([0])
    dht_ac = bytes([0x10]) + bytes(ac_counts) + bytes(ac_vals)
    return (b"\xff\xd8" + _jseg(0xDB, dqt) + _jseg(0xC0, sof) +
            _jseg(0xC4, dht_dc) + _jseg(0xC4, dht_ac) +
            _jseg(0xDA, sos) + entropy + b"\xff\xd9")


def jpeg_deterministic_cases():
    """Fixed JPEG decode cases: EOB-only, ZRL+EOB, and truncated entropy."""
    eob = _jpeg_minimal([1] + [0] * 15, [0], bytes([0x00]))
    zrl_eob = _jpeg_minimal([2] + [0] * 15, [0x00, 0xF0], bytes([0x40]))
    trunc = _jpeg_minimal([1] + [0] * 15, [0], b"")
    return ["jpeg_decode " + d.hex() for d in (eob, zrl_eob, trunc)]


def jpeg_file(rng):
    """A synthetic JPEG header (SOI/DQT/SOF0/DHT/SOS) with mutations."""
    gray = rng.random() < 0.5
    n = 1 if gray else 3
    # DQT tables
    qtabs = [0] if gray else [0, 1]
    dqt = b""
    for t in qtabs:
        dqt += bytes([t]) + bytes(rng.randint(1, 30) for _ in range(64))
    # DHT: dc and ac for tables used (0 or 0,1)
    ids = [0] if gray else [0, 1]
    dht = b""
    for t in ids:
        dht += bytes([t]) + bytes([1] + [0] * 15) + bytes([0])      # DC
        dht += bytes([0x10 | t]) + bytes([1] + [0] * 15) + bytes([0])  # AC
    w = rng.randint(1, 8)
    h = rng.randint(1, 8)
    if gray:
        sof = bytes([8]) + struct.pack(">HH", h, w) + bytes([1, 1, 0x11, 0])
        sos = bytes([1, 1, 0x00, 0x00, 0x3F, 0])
    else:
        sof = bytes([8]) + struct.pack(">HH", h, w) + bytes([3, 1, 0x22, 0, 2, 0x11, 1, 3, 0x11, 1])
        sos = bytes([3, 1, 0x00, 2, 0x11, 3, 0x11, 0x00, 0x3F, 0])
    ent = bytes(rng.randint(0, 255) for _ in range(rng.randint(0, 8)))
    data = b"\xff\xd8" + _jseg(0xDB, dqt) + _jseg(0xC0, sof) + _jseg(0xC4, dht) + _jseg(0xDA, sos) + ent + b"\xff\xd9"
    if rng.random() < 0.15 and len(data) > 0:
        data = data[: rng.randint(0, len(data))]
    if rng.random() < 0.20 and len(data) > 0:
        b = bytearray(data)
        b[rng.randrange(len(b))] ^= 1 << rng.randrange(8)
        data = bytes(b)
    return data


def jpeg_cases(rng, n):
    return ["jpeg_header " + jpeg_file(rng).hex() for _ in range(n)]


def jpeg_idct_cases(rng, n):
    out = []
    for _ in range(n):
        bs = bytes(rng.randint(0, 255) for _ in range(128))
        out.append("jpeg_idct " + bs.hex())
    return out


def _jpeg_fixtures():
    """Extract the JPEG byte arrays from the C test file."""
    import os, re
    path = os.path.join(os.path.dirname(__file__), "..", "..", "tests", "test_nanoimage.c")
    src = open(path, "r", encoding="utf-8").read()
    out = []
    for name in ("test_jpeg_grayscale", "test_jpeg_color_420", "test_jpeg_rejects_oversized_dht"):
        i = src.find(name)
        a = src.find("{", src.find("unsigned char jpeg[]", i))
        b = src.find("};", a)
        body = src[a:b]
        vals = [int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]{2})", body)]
        out.append(bytes(vals))
    return out


def _mutate_jpeg(rng, base):
    data = base
    if rng.random() < 0.35 and len(data) > 0:
        data = data[: rng.randint(0, len(data))]
    if rng.random() < 0.30 and len(data) > 0:
        b = bytearray(data)
        b[rng.randrange(len(b))] ^= 1 << rng.randrange(8)
        data = bytes(b)
    return data


def jpeg_decode_cases(rng, n):
    fx = _jpeg_fixtures()
    out = []
    for _ in range(n):
        base = fx[rng.randrange(len(fx))]
        out.append("jpeg_decode " + _mutate_jpeg(rng, base).hex())
    return out


def jpeg_fixture_header_cases(rng, n):
    fx = _jpeg_fixtures()
    out = []
    for _ in range(n):
        base = fx[rng.randrange(len(fx))]
        out.append("jpeg_header " + _mutate_jpeg(rng, base).hex())
    return out


def cases(rng, n):
    out = []
    # Big-endian readers: exact reads + trailing bytes.
    for _ in range(n):
        out.append("u16le " + hexb(rng, 2) + (hexb(rng, rng.randint(0, 4)) if rng.random() < 0.3 else ""))
        out.append("u32le " + hexb(rng, 4) + (hexb(rng, rng.randint(0, 4)) if rng.random() < 0.3 else ""))
        out.append("i32le " + hexb(rng, 4))
        out.append("u16be " + hexb(rng, 2) + (hexb(rng, rng.randint(0, 4)) if rng.random() < 0.3 else ""))
        out.append("u32be " + hexb(rng, 4) + (hexb(rng, rng.randint(0, 4)) if rng.random() < 0.3 else ""))
    # Boundary-focused size arithmetic.
    edge = [0, 1, 2, 0xFFFFFFFF, 0x100000000, 2**32 - 1, 2**32, 2**63 - 1, 2**63, 2**64 - 1, 2**64 - 2]
    for _ in range(n):
        out.append(f"size_mul {edge[rng.randrange(len(edge))]} {edge[rng.randrange(len(edge))]}")
        out.append(f"size_add {edge[rng.randrange(len(edge))]} {edge[rng.randrange(len(edge))]}")
    # Clamp.
    for _ in range(n):
        out.append(f"clamp_u8 {rng.choice([rng.randint(-5, 300), 0, -2147483648, 2147483647, 254, 255, 256])}")
    # Scale to 8-bit.
    for _ in range(n):
        out.append(f"scale_to_8bit {rng.choice([rng.randint(0, 65535), 0xFFFFFFFF, rng.randint(0, 2**32 - 1)])} {rng.choice([1, 2, 4, 8, 0, 9, 16])}")
    # Packed bits: random row, depth in {1,2,4,8}, in-range pixel index.
    for _ in range(n):
        depth = rng.choice([1, 2, 4, 8])
        rowlen = rng.choice([1, 2, 4, 8, 16])
        maxpix = rowlen * 8 // depth
        out.append(f"packed_bits {hexb(rng, rowlen)} {rng.randrange(max(maxpix, 1))} {depth}")
    # Paeth.
    for _ in range(n):
        out.append(f"paeth {rng.randint(0, 255)} {rng.randint(0, 255)} {rng.randint(0, 255)}")
    return out


def core_buffer_cases(rng, n):
    """Whole-buffer helpers: zero/copy/row-add over independent blocks."""
    out = []
    for _ in range(n):
        dlen = rng.choice([1, 2, 3, 4, 5, 8, 12, 16, 24, 32])
        dst = hexb(rng, dlen)
        out.append(f"zero_bytes {rng.randint(0, dlen)} {dst}")
        slen = rng.choice([1, 2, 3, 4, 5, 8, 12, 16, 24, 32])
        src = hexb(rng, slen)
        out.append(f"copy_bytes {rng.randint(0, min(dlen, slen))} {dst} {src}")
        plen = rng.choice([1, 2, 3, 4, 5, 8, 12, 16, 24, 32])
        prev = hexb(rng, plen)
        out.append(f"row_add {rng.randint(0, min(dlen, slen, plen))} {dst} {src} {prev}")
    return out


def geometry_cases():
    """Read the exact same boundary inputs and expected codes as the C suite."""
    path = os.path.join(ROOT, "tests", "geometry_cases.inc")
    with open(path, encoding="ascii") as f:
        source = f.read()
    cases = {}
    for kind, code, data in re.findall(r"NI_CASE\((\w+), (\d+),([\s,0-9]+)\)", source):
        cases[kind + " " + bytes(map(int, data.split(","))).hex()] = code
    if not cases or len(cases) != source.count("NI_CASE("):
        raise ValueError("malformed or duplicate geometry fixture")
    return cases


def main():
    n = 300
    seed = 1
    args = sys.argv[1:]
    if "--n" in args:
        n = int(args[args.index("--n") + 1])
    if "--seed" in args:
        seed = int(args[args.index("--seed") + 1])
    rng = random.Random(seed)
    lines = cases(rng, n) + core_buffer_cases(rng, n) + bmp_cases(rng, n) + tga_cases(rng, n) + gif_cases(rng, n) + gif_deterministic_cases() + png_cases(rng, n) + png_raw_cases(rng, n) + jpeg_cases(rng, n) + jpeg_fixture_header_cases(rng, n) + jpeg_idct_cases(rng, n) + jpeg_decode_cases(rng, n) + jpeg_deterministic_cases()
    expected = geometry_cases()
    lines.extend(expected)
    inp = "\n".join(lines) + "\n"
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, "cdiff_c")
        subprocess.check_call([os.environ.get("CC", "cc"), "-std=c11", "-O1", "-w",
                               "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                               "-I" + ROOT, "-o", exe, os.path.join(FORMAL, "tools", "cdiff_c.c")])
        c_run = subprocess.run([exe], input=inp.encode(), capture_output=True)
        if c_run.returncode:
            sys.stderr.write(c_run.stderr.decode(errors="replace"))
            raise subprocess.CalledProcessError(c_run.returncode, [exe])
        c_out = c_run.stdout.decode().splitlines()
    subprocess.check_call(["lake", "build", "cdiff"], cwd=FORMAL, stdout=subprocess.DEVNULL)
    lean_out = subprocess.run([os.path.join(FORMAL, ".lake", "build", "bin", "cdiff")], input=inp.encode(),
                              capture_output=True, check=True).stdout.decode().splitlines()
    bad = 0
    for line, c, l in zip(lines, c_out, lean_out):
        minic, spec = [x.strip() for x in l.split("|")]
        if not (c == minic == spec) or (line in expected and c.split()[0] != expected[line]):
            bad += 1
            if bad <= 10:
                print(f"MISMATCH (case is reproducible with --n and --seed) {line[:120]}...\n  C:     {c}\n  MiniC: {minic}\n  spec:  {spec}")
    if len(c_out) != len(lines) or len(lean_out) != len(lines):
        print(f"output length mismatch (c: {len(c_out)}, lean: {len(lean_out)}, expected {len(lines)})")
        return 1
    print(f"cdiff: {len(lines)} cases, {bad} mismatches")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
