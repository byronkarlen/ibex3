// @ibex/std/crypto — Pure certified zero-allocation SHA-256, HMAC-SHA256, branchless compare,
// Hex, and Base64/Base64url codecs (LLP 0020.019 §3.4).
//
// SHA-256 and HMAC-SHA256 use a 16-word rolling scalar message schedule (`w0..w15: u32`) with
// ZERO `Uint32Array` scratch allocation and ZERO `BigInt`s across ALL 7 arms (C11, Wasm, JS, `.ibc`, Node).

import {
    certify,
    decreases,
    i32,
    i32Table,
    invariant,
    requires,
    u32,
    u32Table,
    u8Table,
    type In,
    type Out,
    type Value,
} from "@ibex/prelude";

const SHA256_K = u32Table([
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]);

type ShaState = Value<{
    readonly h0: u32;
    readonly h1: u32;
    readonly h2: u32;
    readonly h3: u32;
    readonly h4: u32;
    readonly h5: u32;
    readonly h6: u32;
    readonly h7: u32;
}>;

function rotr32(x: u32, n: u32): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(n >= u32(1) && n <= u32(31));
    return (((x >>> n) | (x << ((u32(32) - n) >>> 0))) >>> 0);
}

function addU32(a: u32, b: u32): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    return (a + b) >>> 0;
}

function shaS0(x: u32): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    return u32((rotr32(x, u32(7)) ^ rotr32(x, u32(18)) ^ (x >>> u32(3))) >>> 0);
}

function shaS1(x: u32): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    return u32((rotr32(x, u32(17)) ^ rotr32(x, u32(19)) ^ (x >>> u32(10))) >>> 0);
}

function shaRoundStep(s: ShaState, w: u32, k: u32): ShaState {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    const bigS1: u32 = u32((rotr32(s.h4, u32(6)) ^ rotr32(s.h4, u32(11)) ^ rotr32(s.h4, u32(25))) >>> 0);
    const ch: u32 = u32(((s.h4 & s.h5) ^ ((~s.h4 >>> 0) & s.h6)) >>> 0);
    const t1: u32 = addU32(addU32(addU32(addU32(s.h7, bigS1), ch), k), w);
    const bigS0: u32 = u32((rotr32(s.h0, u32(2)) ^ rotr32(s.h0, u32(13)) ^ rotr32(s.h0, u32(22))) >>> 0);
    const maj: u32 = u32(((s.h0 & s.h1) ^ (s.h0 & s.h2) ^ (s.h1 & s.h2)) >>> 0);
    const t2: u32 = addU32(bigS0, maj);
    return {
        h0: addU32(t1, t2),
        h1: s.h0,
        h2: s.h1,
        h3: s.h2,
        h4: addU32(s.h3, t1),
        h5: s.h4,
        h6: s.h5,
        h7: s.h6,
    };
}

function shaCompress16(
    st: ShaState,
    in0: u32, in1: u32, in2: u32, in3: u32,
    in4: u32, in5: u32, in6: u32, in7: u32,
    in8: u32, in9: u32, in10: u32, in11: u32,
    in12: u32, in13: u32, in14: u32, in15: u32,
): ShaState {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    let w0: u32 = in0; let w1: u32 = in1; let w2: u32 = in2; let w3: u32 = in3;
    let w4: u32 = in4; let w5: u32 = in5; let w6: u32 = in6; let w7: u32 = in7;
    let w8: u32 = in8; let w9: u32 = in9; let w10: u32 = in10; let w11: u32 = in11;
    let w12: u32 = in12; let w13: u32 = in13; let w14: u32 = in14; let w15: u32 = in15;
    let cur: ShaState = st;

    for (let q: i32 = 0; q < 4; q++) {
        if (q > 0) {
            w0 = addU32(addU32(w0, shaS0(w1)), addU32(w9, shaS1(w14)));
            w1 = addU32(addU32(w1, shaS0(w2)), addU32(w10, shaS1(w15)));
            w2 = addU32(addU32(w2, shaS0(w3)), addU32(w11, shaS1(w0)));
            w3 = addU32(addU32(w3, shaS0(w4)), addU32(w12, shaS1(w1)));
            w4 = addU32(addU32(w4, shaS0(w5)), addU32(w13, shaS1(w2)));
            w5 = addU32(addU32(w5, shaS0(w6)), addU32(w14, shaS1(w3)));
            w6 = addU32(addU32(w6, shaS0(w7)), addU32(w15, shaS1(w4)));
            w7 = addU32(addU32(w7, shaS0(w8)), addU32(w0, shaS1(w5)));
            w8 = addU32(addU32(w8, shaS0(w9)), addU32(w1, shaS1(w6)));
            w9 = addU32(addU32(w9, shaS0(w10)), addU32(w2, shaS1(w7)));
            w10 = addU32(addU32(w10, shaS0(w11)), addU32(w3, shaS1(w8)));
            w11 = addU32(addU32(w11, shaS0(w12)), addU32(w4, shaS1(w9)));
            w12 = addU32(addU32(w12, shaS0(w13)), addU32(w5, shaS1(w10)));
            w13 = addU32(addU32(w13, shaS0(w14)), addU32(w6, shaS1(w11)));
            w14 = addU32(addU32(w14, shaS0(w15)), addU32(w7, shaS1(w12)));
            w15 = addU32(addU32(w15, shaS0(w0)), addU32(w8, shaS1(w13)));
        }
        const kb: i32 = q * 16;
        cur = shaRoundStep(cur, w0, SHA256_K[kb]);
        cur = shaRoundStep(cur, w1, SHA256_K[kb + 1]);
        cur = shaRoundStep(cur, w2, SHA256_K[kb + 2]);
        cur = shaRoundStep(cur, w3, SHA256_K[kb + 3]);
        cur = shaRoundStep(cur, w4, SHA256_K[kb + 4]);
        cur = shaRoundStep(cur, w5, SHA256_K[kb + 5]);
        cur = shaRoundStep(cur, w6, SHA256_K[kb + 6]);
        cur = shaRoundStep(cur, w7, SHA256_K[kb + 7]);
        cur = shaRoundStep(cur, w8, SHA256_K[kb + 8]);
        cur = shaRoundStep(cur, w9, SHA256_K[kb + 9]);
        cur = shaRoundStep(cur, w10, SHA256_K[kb + 10]);
        cur = shaRoundStep(cur, w11, SHA256_K[kb + 11]);
        cur = shaRoundStep(cur, w12, SHA256_K[kb + 12]);
        cur = shaRoundStep(cur, w13, SHA256_K[kb + 13]);
        cur = shaRoundStep(cur, w14, SHA256_K[kb + 14]);
        cur = shaRoundStep(cur, w15, SHA256_K[kb + 15]);
    }
    return {
        h0: addU32(st.h0, cur.h0),
        h1: addU32(st.h1, cur.h1),
        h2: addU32(st.h2, cur.h2),
        h3: addU32(st.h3, cur.h3),
        h4: addU32(st.h4, cur.h4),
        h5: addU32(st.h5, cur.h5),
        h6: addU32(st.h6, cur.h6),
        h7: addU32(st.h7, cur.h7),
    };
}

function shaInit(): ShaState {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    return {
        h0: u32(0x6a09e667),
        h1: u32(0xbb67ae85),
        h2: u32(0x3c6ef372),
        h3: u32(0xa54ff53a),
        h4: u32(0x510e527f),
        h5: u32(0x9b05688c),
        h6: u32(0x1f83d9ab),
        h7: u32(0x5be0cd19),
    };
}

function readWordBePadded(
    src: In<Uint8Array>,
    base: i32,
    end: i32,
    wordIdx: i32,
    putPad: boolean,
): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    let acc: u32 = u32(0);
    for (let j: i32 = 0; j < 4; j++) {
        const pos: i32 = (base + wordIdx * 4 + j) | 0;
        let b: u32 = u32(0);
        if (pos >= 0 && pos < end && pos < src.length) {
            b = u32(src[pos]);
        } else if (putPad && pos === end) {
            b = u32(0x80);
        }
        acc = u32(((acc << u32(8)) | b) >>> 0);
    }
    return acc;
}

/** Direct bounds-eliminated big-endian `u32` word load for full 64-byte SHA-256 blocks (`LLP 0020.025 §4.2`). */
function readWordBeFast(src: In<Uint8Array>, off: i32): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= off && off <= src.length - 4);
    return u32(
        ((u32(src[off]) << u32(24)) |
            (u32(src[off + 1]) << u32(16)) |
            (u32(src[off + 2]) << u32(8)) |
            u32(src[off + 3])) >>>
            0,
    );
}

function shaFinalizeRange(
    initState: ShaState,
    prefixBytes: i32,
    src: In<Uint8Array>,
    start: i32,
    end: i32,
): ShaState {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    let st: ShaState = initState;
    if (start < 0 || start > end || end > src.length) {
        return st;
    }
    let p: i32 = start;
    // Process all full 64-byte blocks inside `src[start..end]` with direct unchecked word loads.
    const limit: i32 = end - 64;
    while (p <= limit) {
        invariant(start <= p && p <= end);
        decreases(end - p);
        st = shaCompress16(
            st,
            readWordBeFast(src, p),
            readWordBeFast(src, p + 4),
            readWordBeFast(src, p + 8),
            readWordBeFast(src, p + 12),
            readWordBeFast(src, p + 16),
            readWordBeFast(src, p + 20),
            readWordBeFast(src, p + 24),
            readWordBeFast(src, p + 28),
            readWordBeFast(src, p + 32),
            readWordBeFast(src, p + 36),
            readWordBeFast(src, p + 40),
            readWordBeFast(src, p + 44),
            readWordBeFast(src, p + 48),
            readWordBeFast(src, p + 52),
            readWordBeFast(src, p + 56),
            readWordBeFast(src, p + 60),
        );
        p = p + 64;
    }

    const rem: i32 = (end - p) | 0;
    const msgLen: u32 = u32(((end - start) | 0) >>> 0);
    const totalBytes: u32 = addU32(msgLen, u32(prefixBytes >>> 0));
    const bitHi: u32 = u32(totalBytes >>> u32(29));
    const bitLo: u32 = u32((totalBytes << u32(3)) >>> 0);

    if (rem < 56) {
        st = shaCompress16(
            st,
            readWordBePadded(src, p, end, 0, true),
            readWordBePadded(src, p, end, 1, true),
            readWordBePadded(src, p, end, 2, true),
            readWordBePadded(src, p, end, 3, true),
            readWordBePadded(src, p, end, 4, true),
            readWordBePadded(src, p, end, 5, true),
            readWordBePadded(src, p, end, 6, true),
            readWordBePadded(src, p, end, 7, true),
            readWordBePadded(src, p, end, 8, true),
            readWordBePadded(src, p, end, 9, true),
            readWordBePadded(src, p, end, 10, true),
            readWordBePadded(src, p, end, 11, true),
            readWordBePadded(src, p, end, 12, true),
            readWordBePadded(src, p, end, 13, true),
            bitHi,
            bitLo,
        );
    } else {
        st = shaCompress16(
            st,
            readWordBePadded(src, p, end, 0, true),
            readWordBePadded(src, p, end, 1, true),
            readWordBePadded(src, p, end, 2, true),
            readWordBePadded(src, p, end, 3, true),
            readWordBePadded(src, p, end, 4, true),
            readWordBePadded(src, p, end, 5, true),
            readWordBePadded(src, p, end, 6, true),
            readWordBePadded(src, p, end, 7, true),
            readWordBePadded(src, p, end, 8, true),
            readWordBePadded(src, p, end, 9, true),
            readWordBePadded(src, p, end, 10, true),
            readWordBePadded(src, p, end, 11, true),
            readWordBePadded(src, p, end, 12, true),
            readWordBePadded(src, p, end, 13, true),
            readWordBePadded(src, p, end, 14, true),
            readWordBePadded(src, p, end, 15, true),
        );
        st = shaCompress16(
            st,
            u32(0), u32(0), u32(0), u32(0),
            u32(0), u32(0), u32(0), u32(0),
            u32(0), u32(0), u32(0), u32(0),
            u32(0), u32(0), bitHi, bitLo,
        );
    }
    return st;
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

function writeShaState(out: Out<Uint8Array>, outOff: i32, st: ShaState): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (outOff < 0 || outOff > out.length - 32) {
        return -1;
    }
    writeWordBe(out, outOff, st.h0);
    writeWordBe(out, outOff + 4, st.h1);
    writeWordBe(out, outOff + 8, st.h2);
    writeWordBe(out, outOff + 12, st.h3);
    writeWordBe(out, outOff + 16, st.h4);
    writeWordBe(out, outOff + 20, st.h5);
    writeWordBe(out, outOff + 24, st.h6);
    writeWordBe(out, outOff + 28, st.h7);
    return (outOff + 32) | 0;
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
    if (start < 0 || start > end || end > src.length || outOff < 0 || outOff > out.length - 32) {
        return -1;
    }
    const st: ShaState = shaFinalizeRange(shaInit(), 0, src, start, end);
    return writeShaState(out, outOff, st);
}

/** Compute FIPS 180-4 SHA-256 over all bytes of `src` into `out[outOff..outOff+32]`. */
export function sha256(src: In<Uint8Array>, out: Out<Uint8Array>, outOff: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    return sha256Range(src, 0, src.length, out, outOff);
}

/** Compute RFC 2104 / RFC 4231 HMAC-SHA256 over `key[keyStart..keyEnd]` and `msg[msgStart..msgEnd]`
 * into `out[outOff..outOff+32]` with ZERO buffer allocation across all 7 arms. */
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
    if (
        keyStart < 0 || keyStart > keyEnd || keyEnd > key.length
        || msgStart < 0 || msgStart > msgEnd || msgEnd > msg.length
        || outOff < 0 || outOff > out.length - 32
    ) {
        return -1;
    }
    let k0: u32 = u32(0); let k1: u32 = u32(0); let k2: u32 = u32(0); let k3: u32 = u32(0);
    let k4: u32 = u32(0); let k5: u32 = u32(0); let k6: u32 = u32(0); let k7: u32 = u32(0);
    let k8: u32 = u32(0); let k9: u32 = u32(0); let k10: u32 = u32(0); let k11: u32 = u32(0);
    let k12: u32 = u32(0); let k13: u32 = u32(0); let k14: u32 = u32(0); let k15: u32 = u32(0);

    if (keyEnd - keyStart > 64) {
        const kh: ShaState = shaFinalizeRange(shaInit(), 0, key, keyStart, keyEnd);
        k0 = kh.h0; k1 = kh.h1; k2 = kh.h2; k3 = kh.h3;
        k4 = kh.h4; k5 = kh.h5; k6 = kh.h6; k7 = kh.h7;
    } else {
        k0 = readWordBePadded(key, keyStart, keyEnd, 0, false);
        k1 = readWordBePadded(key, keyStart, keyEnd, 1, false);
        k2 = readWordBePadded(key, keyStart, keyEnd, 2, false);
        k3 = readWordBePadded(key, keyStart, keyEnd, 3, false);
        k4 = readWordBePadded(key, keyStart, keyEnd, 4, false);
        k5 = readWordBePadded(key, keyStart, keyEnd, 5, false);
        k6 = readWordBePadded(key, keyStart, keyEnd, 6, false);
        k7 = readWordBePadded(key, keyStart, keyEnd, 7, false);
        k8 = readWordBePadded(key, keyStart, keyEnd, 8, false);
        k9 = readWordBePadded(key, keyStart, keyEnd, 9, false);
        k10 = readWordBePadded(key, keyStart, keyEnd, 10, false);
        k11 = readWordBePadded(key, keyStart, keyEnd, 11, false);
        k12 = readWordBePadded(key, keyStart, keyEnd, 12, false);
        k13 = readWordBePadded(key, keyStart, keyEnd, 13, false);
        k14 = readWordBePadded(key, keyStart, keyEnd, 14, false);
        k15 = readWordBePadded(key, keyStart, keyEnd, 15, false);
    }

    const ipad: u32 = u32(0x36363636);
    const opad: u32 = u32(0x5c5c5c5c);
    const innerInit: ShaState = shaCompress16(
        shaInit(),
        u32((k0 ^ ipad) >>> 0), u32((k1 ^ ipad) >>> 0), u32((k2 ^ ipad) >>> 0), u32((k3 ^ ipad) >>> 0),
        u32((k4 ^ ipad) >>> 0), u32((k5 ^ ipad) >>> 0), u32((k6 ^ ipad) >>> 0), u32((k7 ^ ipad) >>> 0),
        u32((k8 ^ ipad) >>> 0), u32((k9 ^ ipad) >>> 0), u32((k10 ^ ipad) >>> 0), u32((k11 ^ ipad) >>> 0),
        u32((k12 ^ ipad) >>> 0), u32((k13 ^ ipad) >>> 0), u32((k14 ^ ipad) >>> 0), u32((k15 ^ ipad) >>> 0),
    );
    const inner: ShaState = shaFinalizeRange(innerInit, 64, msg, msgStart, msgEnd);

    const outerInit: ShaState = shaCompress16(
        shaInit(),
        u32((k0 ^ opad) >>> 0), u32((k1 ^ opad) >>> 0), u32((k2 ^ opad) >>> 0), u32((k3 ^ opad) >>> 0),
        u32((k4 ^ opad) >>> 0), u32((k5 ^ opad) >>> 0), u32((k6 ^ opad) >>> 0), u32((k7 ^ opad) >>> 0),
        u32((k8 ^ opad) >>> 0), u32((k9 ^ opad) >>> 0), u32((k10 ^ opad) >>> 0), u32((k11 ^ opad) >>> 0),
        u32((k12 ^ opad) >>> 0), u32((k13 ^ opad) >>> 0), u32((k14 ^ opad) >>> 0), u32((k15 ^ opad) >>> 0),
    );
    // Outer message is 64-byte opad block + 32-byte inner hash = 96 bytes = 768 bits.
    const outer: ShaState = shaCompress16(
        outerInit,
        inner.h0, inner.h1, inner.h2, inner.h3,
        inner.h4, inner.h5, inner.h6, inner.h7,
        u32(0x80000000), u32(0), u32(0), u32(0),
        u32(0), u32(0), u32(0), u32(768),
    );
    return writeShaState(out, outOff, outer);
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
