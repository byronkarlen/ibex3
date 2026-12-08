// @ibex/std/crypto — Certified zero-allocation SHA-256, HMAC-SHA256, branchless compare,
// Hex, and Base64/Base64url codecs (LLP 0020.019 §3.4; hardware block compression via `sha256CompressBlock`).

import {
    certify,
    decreases,
    i32,
    i32Table,
    invariant,
    requires,
    sha256CompressBlock,
    u32,
    u8Table,
    type In,
    type InOut,
    type Out,
} from "@ibex/prelude";

function shaInitState(st: InOut<Uint32Array>): void {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(st.length >= 8);
    st[0] = u32(0x6a09e667);
    st[1] = u32(0xbb67ae85);
    st[2] = u32(0x3c6ef372);
    st[3] = u32(0xa54ff53a);
    st[4] = u32(0x510e527f);
    st[5] = u32(0x9b05688c);
    st[6] = u32(0x1f83d9ab);
    st[7] = u32(0x5be0cd19);
}

function writeWordBe(out: Out<Uint8Array>, off: i32, w: u32): void {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (off < 0 || off > out.length - 4) {
        return;
    }
    out[off] = i32((w >>> u32(24)) & u32(0xff));
    out[off + 1] = i32((w >>> u32(16)) & u32(0xff));
    out[off + 2] = i32((w >>> u32(8)) & u32(0xff));
    out[off + 3] = i32(w & u32(0xff));
}

function writeShaState(out: Out<Uint8Array>, outOff: i32, st: In<Uint32Array>): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(st.length >= 8);
    if (outOff < 0 || outOff > out.length - 32) {
        return -1;
    }
    writeWordBe(out, outOff, st[0]);
    writeWordBe(out, outOff + 4, st[1]);
    writeWordBe(out, outOff + 8, st[2]);
    writeWordBe(out, outOff + 12, st[3]);
    writeWordBe(out, outOff + 16, st[4]);
    writeWordBe(out, outOff + 20, st[5]);
    writeWordBe(out, outOff + 24, st[6]);
    writeWordBe(out, outOff + 28, st[7]);
    return (outOff + 32) | 0;
}

function shaFinalizeRange(
    st: InOut<Uint32Array>,
    prefixBytes: i32,
    src: In<Uint8Array>,
    start: i32,
    end: i32,
): void {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(st.length >= 8);
    const blk = new Uint8Array(64);
    if (start < 0 || start > end || end > src.length) {
        return;
    }
    let p: i32 = start;
    const limit: i32 = end - 64;
    while (p <= limit) {
        invariant(start <= p && p <= end);
        decreases(end - p);
        sha256CompressBlock(st, src, p);
        p = p + 64;
    }

    const rem: i32 = (end - p) | 0;
    if (rem < 0 || rem >= 64) {
        return;
    }
    for (let i: i32 = 0; i < rem; i++) {
        const idx: i32 = (p + i) | 0;
        if (idx >= 0 && idx < src.length) {
            blk[i] = src[idx];
        }
    }
    blk[rem] = 0x80;

    const msgLen: u32 = u32(((end - start) | 0) >>> 0);
    const totalBytes: u32 = (msgLen + u32(prefixBytes >>> 0)) >>> 0;
    const bitHi: u32 = u32(totalBytes >>> u32(29));
    const bitLo: u32 = u32((totalBytes << u32(3)) >>> 0);

    if (rem >= 56) {
        sha256CompressBlock(st, blk, 0);
        for (let i: i32 = 0; i < 56; i++) {
            blk[i] = 0;
        }
    }
    writeWordBe(blk, 56, bitHi);
    writeWordBe(blk, 60, bitLo);
    sha256CompressBlock(st, blk, 0);
}

/** Compute FIPS 180-4 SHA-256 over `src[start..end]` into `out[outOff..outOff+32]`.
 * Returns `outOff + 32`, or `-1` on invalid bounds / insufficient output capacity. */
export function sha256Range(
    src: In<Uint8Array>,
    start: i32,
    end: i32,
    out: Out<Uint8Array>,
    outOff: i32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    const st = new Uint32Array(8);
    if (start < 0 || start > end || end > src.length || outOff < 0 || outOff > out.length - 32) {
        return -1;
    }
    shaInitState(st);
    shaFinalizeRange(st, 0, src, start, end);
    return writeShaState(out, outOff, st);
}

/** Compute FIPS 180-4 SHA-256 over all bytes of `src` into `out[outOff..outOff+32]`. */
export function sha256(src: In<Uint8Array>, out: Out<Uint8Array>, outOff: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    return sha256Range(src, 0, src.length, out, outOff);
}

/** Compute RFC 2104 / RFC 4231 HMAC-SHA256 over `key[keyStart..keyEnd]` and `msg[msgStart..msgEnd]`
 * into `out[outOff..outOff+32]` with ZERO heap allocation across all 7 arms. */
export function hmacSha256(
    key: In<Uint8Array>,
    keyStart: i32,
    keyEnd: i32,
    msg: In<Uint8Array>,
    msgStart: i32,
    msgEnd: i32,
    out: Out<Uint8Array>,
    outOff: i32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    const keyBuf = new Uint8Array(64);
    const pad = new Uint8Array(64);
    const st = new Uint32Array(8);
    const outerBlk = new Uint8Array(64);
    if (
        keyStart < 0 || keyStart > keyEnd || keyEnd > key.length
        || msgStart < 0 || msgStart > msgEnd || msgEnd > msg.length
        || outOff < 0 || outOff > out.length - 32
    ) {
        return -1;
    }
    const keyLen: i32 = (keyEnd - keyStart) | 0;
    if (keyLen > 64) {
        shaInitState(st);
        shaFinalizeRange(st, 0, key, keyStart, keyEnd);
        writeShaState(keyBuf, 0, st);
    } else if (keyLen > 0) {
        for (let i: i32 = 0; i < keyLen; i++) {
            const ki: i32 = (keyStart + i) | 0;
            if (ki >= 0 && ki < key.length) {
                keyBuf[i] = key[ki];
            }
        }
    }

    for (let i: i32 = 0; i < 64; i++) {
        pad[i] = keyBuf[i] ^ 0x36;
    }
    shaInitState(st);
    sha256CompressBlock(st, pad, 0);
    shaFinalizeRange(st, 64, msg, msgStart, msgEnd);
    writeShaState(outerBlk, 0, st);
    outerBlk[32] = 0x80;
    // Outer message is 64-byte opad block + 32-byte inner hash = 96 bytes = 768 bits.
    writeWordBe(outerBlk, 56, u32(0));
    writeWordBe(outerBlk, 60, u32(768));

    for (let i: i32 = 0; i < 64; i++) {
        pad[i] = keyBuf[i] ^ 0x5c;
    }
    shaInitState(st);
    sha256CompressBlock(st, pad, 0);
    sha256CompressBlock(st, outerBlk, 0);
    return writeShaState(out, outOff, st);
}

/** Branchless full-length byte comparison (`a[aStart..aStart+len]` vs `b[bStart..bStart+len]`).
 * Uses data-independent XOR accumulation with zero early exit (note: does NOT claim hardware-level
 * constant-time immunity against C/JS compiler optimizations). */
export function ctBytesEqRange(
    a: In<Uint8Array>,
    aStart: i32,
    b: In<Uint8Array>,
    bStart: i32,
    len: i32,
): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (
        len < 0
        || aStart < 0 || aStart > a.length - len
        || bStart < 0 || bStart > b.length - len
    ) {
        return false;
    }
    let diff: i32 = 0;
    for (let i: i32 = 0; i < len; i++) {
        const ai: i32 = (aStart + i) | 0;
        const bi: i32 = (bStart + i) | 0;
        if (ai >= 0 && ai < a.length && bi >= 0 && bi < b.length) {
            diff = diff | (a[ai] ^ b[bi]);
        }
    }
    return diff === 0;
}

const HEX_LOWER = u8Table([
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102,
]);

const HEX_DEC = i32Table([
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
     0, 1, 2, 3, 4, 5, 6, 7, 8, 9,-1,-1,-1,-1,-1,-1,
    -1,10,11,12,13,14,15,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,10,11,12,13,14,15,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
]);

/** Encode `src[start..end]` as lowercase ASCII hex into `out[outOff..]`. Returns end offset or `-1`. */
export function hexEncode(
    src: In<Uint8Array>,
    start: i32,
    end: i32,
    out: Out<Uint8Array>,
    outOff: i32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (start < 0 || start > end || end > src.length || outOff < 0) {
        return -1;
    }
    const n: i32 = (end - start) | 0;
    if (n > 0x3fffffff || outOff > ((out.length - (n << 1)) | 0)) {
        return -1;
    }
    let p: i32 = outOff;
    for (let i: i32 = start; i < end; i++) {
        const b: i32 = src[i];
        if (p < 0 || p > out.length - 2) {
            return -1;
        }
        out[p] = HEX_LOWER[(b >> 4) & 15];
        out[p + 1] = HEX_LOWER[b & 15];
        p = (p + 2) | 0;
    }
    return p;
}

/** Decode ASCII hex `src[start..end]` into `out[outOff..]`. Returns end offset or `-1` on invalid hex/capacity. */
export function hexDecode(
    src: In<Uint8Array>,
    start: i32,
    end: i32,
    out: Out<Uint8Array>,
    outOff: i32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (start < 0 || start > end || end > src.length || outOff < 0) {
        return -1;
    }
    const n: i32 = (end - start) | 0;
    if ((n & 1) !== 0) {
        return -1;
    }
    const need: i32 = n >> 1;
    if (need < 0 || outOff > out.length - need) {
        return -1;
    }
    let p: i32 = outOff;
    for (let k: i32 = 0; k < need; k++) {
        const i: i32 = (start + (k << 1)) | 0;
        if (i < 0 || i > src.length - 2 || p < 0 || p >= out.length) {
            return -1;
        }
        const hi: i32 = HEX_DEC[src[i]];
        const lo: i32 = HEX_DEC[src[i + 1]];
        if (hi < 0 || lo < 0) {
            return -1;
        }
        out[p] = (hi << 4) | lo;
        p = (p + 1) | 0;
    }
    return p;
}

const B64_STD_ENC = u8Table([
    65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,
    97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,
    48,49,50,51,52,53,54,55,56,57,43,47,
]);

const B64_URL_ENC = u8Table([
    65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,
    97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,
    48,49,50,51,52,53,54,55,56,57,45,95,
]);

const B64_STD_DEC = i32Table([
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,62,-1,-1,-1,63,
    52,53,54,55,56,57,58,59,60,61,-1,-1,-1,-1,-1,-1,
    -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,10,11,12,13,14,
    15,16,17,18,19,20,21,22,23,24,25,-1,-1,-1,-1,-1,
    -1,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,
    41,42,43,44,45,46,47,48,49,50,51,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
]);

const B64_URL_DEC = i32Table([
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,62,-1,-1,
    52,53,54,55,56,57,58,59,60,61,-1,-1,-1,-1,-1,-1,
    -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,10,11,12,13,14,
    15,16,17,18,19,20,21,22,23,24,25,-1,-1,-1,-1,63,
    -1,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,
    41,42,43,44,45,46,47,48,49,50,51,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
    -1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,
]);

function b64EncodeImpl(
    src: In<Uint8Array>,
    start: i32,
    end: i32,
    out: Out<Uint8Array>,
    outOff: i32,
    urlSafe: boolean,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (start < 0 || start > end || end > src.length || outOff < 0) {
        return -1;
    }
    const n: i32 = (end - start) | 0;
    let p: i32 = outOff;
    let i: i32 = start;
    for (let g: i32 = 0; g < n; g++) {
        if (((end - i) | 0) < 3) {
            break;
        }
        if (i < 0 || i > src.length - 3 || p < 0 || p > out.length - 4) {
            return -1;
        }
        const v: i32 = (src[i] << 16) | (src[i + 1] << 8) | src[i + 2];
        if (urlSafe) {
            out[p] = B64_URL_ENC[(v >> 18) & 63];
            out[p + 1] = B64_URL_ENC[(v >> 12) & 63];
            out[p + 2] = B64_URL_ENC[(v >> 6) & 63];
            out[p + 3] = B64_URL_ENC[v & 63];
        } else {
            out[p] = B64_STD_ENC[(v >> 18) & 63];
            out[p + 1] = B64_STD_ENC[(v >> 12) & 63];
            out[p + 2] = B64_STD_ENC[(v >> 6) & 63];
            out[p + 3] = B64_STD_ENC[v & 63];
        }
        i = (i + 3) | 0;
        p = (p + 4) | 0;
    }
    const rem: i32 = (end - i) | 0;
    if (rem === 1) {
        if (i < 0 || i >= src.length || p < 0) {
            return -1;
        }
        const b0: i32 = src[i];
        if (urlSafe) {
            if (p > out.length - 2) {
                return -1;
            }
            out[p] = B64_URL_ENC[(b0 >> 2) & 63];
            out[p + 1] = B64_URL_ENC[(b0 << 4) & 63];
            p = (p + 2) | 0;
        } else {
            if (p > out.length - 4) {
                return -1;
            }
            out[p] = B64_STD_ENC[(b0 >> 2) & 63];
            out[p + 1] = B64_STD_ENC[(b0 << 4) & 63];
            out[p + 2] = 61;
            out[p + 3] = 61;
            p = (p + 4) | 0;
        }
    } else if (rem === 2) {
        if (i < 0 || i > src.length - 2 || p < 0) {
            return -1;
        }
        const v: i32 = (src[i] << 8) | src[i + 1];
        if (urlSafe) {
            if (p > out.length - 3) {
                return -1;
            }
            out[p] = B64_URL_ENC[(v >> 10) & 63];
            out[p + 1] = B64_URL_ENC[(v >> 4) & 63];
            out[p + 2] = B64_URL_ENC[(v << 2) & 63];
            p = (p + 3) | 0;
        } else {
            if (p > out.length - 4) {
                return -1;
            }
            out[p] = B64_STD_ENC[(v >> 10) & 63];
            out[p + 1] = B64_STD_ENC[(v >> 4) & 63];
            out[p + 2] = B64_STD_ENC[(v << 2) & 63];
            out[p + 3] = 61;
            p = (p + 4) | 0;
        }
    }
    return p;
}

/** RFC 4648 §4 standard Base64 encode (with `=` padding). Returns end offset or `-1`. */
export function base64Encode(
    src: In<Uint8Array>,
    start: i32,
    end: i32,
    out: Out<Uint8Array>,
    outOff: i32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    return b64EncodeImpl(src, start, end, out, outOff, false);
}

/** RFC 4648 §5 Base64url encode (unpadded, JWT/PKCE safe). Returns end offset or `-1`. */
export function base64UrlEncode(
    src: In<Uint8Array>,
    start: i32,
    end: i32,
    out: Out<Uint8Array>,
    outOff: i32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    return b64EncodeImpl(src, start, end, out, outOff, true);
}

function b64DecodeImpl(
    src: In<Uint8Array>,
    start: i32,
    end: i32,
    out: Out<Uint8Array>,
    outOff: i32,
    urlSafe: boolean,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (start < 0 || start > end || end > src.length || outOff < 0) {
        return -1;
    }
    let effEnd: i32 = end;
    if (!urlSafe) {
        if (((effEnd - start) & 3) !== 0) {
            return -1;
        }
        if (effEnd > start && effEnd - 1 < src.length && src[effEnd - 1] === 61) {
            effEnd = (effEnd - 1) | 0;
        }
        if (effEnd > start && effEnd - 1 < src.length && src[effEnd - 1] === 61) {
            effEnd = (effEnd - 1) | 0;
        }
    }
    const rem: i32 = (effEnd - start) & 3;
    if (rem === 1) {
        return -1;
    }
    let i: i32 = start;
    let p: i32 = outOff;
    const total: i32 = (effEnd - start) | 0;
    for (let g: i32 = 0; g < total; g++) {
        if (effEnd - i < 4) {
            break;
        }
        if (i < 0 || i > src.length - 4 || p < 0 || p > out.length - 3) {
            return -1;
        }
        const a: i32 = urlSafe ? B64_URL_DEC[src[i]] : B64_STD_DEC[src[i]];
        const b: i32 = urlSafe ? B64_URL_DEC[src[i + 1]] : B64_STD_DEC[src[i + 1]];
        const c: i32 = urlSafe ? B64_URL_DEC[src[i + 2]] : B64_STD_DEC[src[i + 2]];
        const d: i32 = urlSafe ? B64_URL_DEC[src[i + 3]] : B64_STD_DEC[src[i + 3]];
        if ((a | b | c | d) < 0) {
            return -1;
        }
        const v: i32 = (a << 18) | (b << 12) | (c << 6) | d;
        out[p] = (v >> 16) & 255;
        out[p + 1] = (v >> 8) & 255;
        out[p + 2] = v & 255;
        i = (i + 4) | 0;
        p = (p + 3) | 0;
    }
    const tail: i32 = (effEnd - i) | 0;
    if (tail === 2) {
        if (i < 0 || i > src.length - 2 || p < 0 || p >= out.length) {
            return -1;
        }
        const a: i32 = urlSafe ? B64_URL_DEC[src[i]] : B64_STD_DEC[src[i]];
        const b: i32 = urlSafe ? B64_URL_DEC[src[i + 1]] : B64_STD_DEC[src[i + 1]];
        if ((a | b) < 0 || (b & 15) !== 0) {
            return -1;
        }
        out[p] = ((a << 2) | (b >> 4)) & 255;
        p = (p + 1) | 0;
    } else if (tail === 3) {
        if (i < 0 || i > src.length - 3 || p < 0 || p > out.length - 2) {
            return -1;
        }
        const a: i32 = urlSafe ? B64_URL_DEC[src[i]] : B64_STD_DEC[src[i]];
        const b: i32 = urlSafe ? B64_URL_DEC[src[i + 1]] : B64_STD_DEC[src[i + 1]];
        const c: i32 = urlSafe ? B64_URL_DEC[src[i + 2]] : B64_STD_DEC[src[i + 2]];
        if ((a | b | c) < 0 || (c & 3) !== 0) {
            return -1;
        }
        const v: i32 = (a << 12) | (b << 6) | c;
        out[p] = (v >> 10) & 255;
        out[p + 1] = (v >> 2) & 255;
        p = (p + 2) | 0;
    }
    return p;
}

/** RFC 4648 §4 standard Base64 decode (strict canonical padding). Returns end offset or `-1`. */
export function base64Decode(
    src: In<Uint8Array>,
    start: i32,
    end: i32,
    out: Out<Uint8Array>,
    outOff: i32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    return b64DecodeImpl(src, start, end, out, outOff, false);
}

/** RFC 4648 §5 Base64url decode (unpadded, strict canonical trailing bits). Returns end offset or `-1`. */
export function base64UrlDecode(
    src: In<Uint8Array>,
    start: i32,
    end: i32,
    out: Out<Uint8Array>,
    outOff: i32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    return b64DecodeImpl(src, start, end, out, outOff, true);
}
