// @ibex/std/text — Zero-TCB UTF-8 decoding/validation & ASCII integer parsing (LLP 0020.010).

import {
    certify,
    decreases,
    i32,
    invariant,
    requires,
    u32,
    type In,
    type Value,
} from "@ibex/prelude";

export type Utf8DecodeResult = Value<{
    readonly ok: boolean;
    readonly cp: u32;
    readonly next: i32;
}>;

export type ParseI32Result = Value<{
    readonly ok: boolean;
    readonly value: i32;
    readonly next: i32;
}>;

export type ParseU32Result = Value<{
    readonly ok: boolean;
    readonly value: u32;
    readonly next: i32;
}>;

export type ByteRange = Value<{
    readonly start: i32;
    readonly end: i32;
}>;

function isAsciiWs(c: i32): boolean {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    return c === 32 || c === 9 || c === 10 || c === 13;
}

export function utf8NextCodePoint(buf: In<Uint8Array>, pos: i32, end: i32): Utf8DecodeResult {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= pos && pos <= end && end <= buf.length);
    if (pos >= end) {
        return { ok: false, cp: u32(0), next: pos };
    }
    const b0: i32 = buf[pos];
    if (b0 < 0x80) {
        return { ok: true, cp: u32(b0), next: pos + 1 };
    }
    if (b0 >= 0xc2 && b0 <= 0xdf) {
        if (end - pos < 2) {
            return { ok: false, cp: u32(0), next: pos };
        }
        const b1: i32 = buf[pos + 1];
        if ((b1 & 0xc0) !== 0x80) {
            return { ok: false, cp: u32(0), next: pos };
        }
        const cp: u32 = (((u32(b0 & 0x1f) << u32(6)) | u32(b1 & 0x3f)) >>> 0);
        return { ok: true, cp: cp, next: pos + 2 };
    }
    if (b0 >= 0xe0 && b0 <= 0xef) {
        if (end - pos < 3) {
            return { ok: false, cp: u32(0), next: pos };
        }
        const b1: i32 = buf[pos + 1];
        const b2: i32 = buf[pos + 2];
        if ((b1 & 0xc0) !== 0x80 || (b2 & 0xc0) !== 0x80) {
            return { ok: false, cp: u32(0), next: pos };
        }
        if (b0 === 0xe0 && b1 < 0xa0) {
            return { ok: false, cp: u32(0), next: pos };
        }
        if (b0 === 0xed && b1 >= 0xa0) {
            return { ok: false, cp: u32(0), next: pos };
        }
        const cp: u32 =
            (((u32(b0 & 0x0f) << u32(12)) | (u32(b1 & 0x3f) << u32(6)) | u32(b2 & 0x3f)) >>> 0);
        return { ok: true, cp: cp, next: pos + 3 };
    }
    if (b0 >= 0xf0 && b0 <= 0xf4) {
        if (end - pos < 4) {
            return { ok: false, cp: u32(0), next: pos };
        }
        const b1: i32 = buf[pos + 1];
        const b2: i32 = buf[pos + 2];
        const b3: i32 = buf[pos + 3];
        if ((b1 & 0xc0) !== 0x80 || (b2 & 0xc0) !== 0x80 || (b3 & 0xc0) !== 0x80) {
            return { ok: false, cp: u32(0), next: pos };
        }
        if (b0 === 0xf0 && b1 < 0x90) {
            return { ok: false, cp: u32(0), next: pos };
        }
        if (b0 === 0xf4 && b1 > 0x8f) {
            return { ok: false, cp: u32(0), next: pos };
        }
        const cp: u32 =
            (((u32(b0 & 0x07) << u32(18)) |
                (u32(b1 & 0x3f) << u32(12)) |
                (u32(b2 & 0x3f) << u32(6)) |
                u32(b3 & 0x3f)) >>>
                0);
        return { ok: true, cp: cp, next: pos + 4 };
    }
    return { ok: false, cp: u32(0), next: pos };
}

export function isValidUtf8(buf: In<Uint8Array>): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    let pos: i32 = 0;
    const end: i32 = buf.length;
    while (pos < end) {
        invariant(0 <= pos && pos <= end);
        decreases(end - pos);
        const r: Utf8DecodeResult = utf8NextCodePoint(buf, pos, end);
        if (!r.ok || r.next <= pos || r.next > end) {
            return false;
        }
        pos = r.next;
    }
    return true;
}

export function parseU32Dec(buf: In<Uint8Array>, start: i32, end: i32): ParseU32Result {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= start && start <= end && end <= buf.length);
    let p: i32 = start;
    if (p >= end) {
        return { ok: false, value: u32(0), next: start };
    }
    const d0: i32 = buf[p];
    if (d0 < 48 || d0 > 57) {
        return { ok: false, value: u32(0), next: start };
    }
    let acc: u32 = u32(0);
    while (p < end) {
        invariant(start <= p && p <= end);
        decreases(end - p);
        const c: i32 = buf[p];
        if (c < 48 || c > 57) {
            break;
        }
        const digit: u32 = u32(c - 48);
        if (acc > u32(429496729) || (acc === u32(429496729) && digit > u32(5))) {
            return { ok: false, value: u32(0), next: start };
        }
        acc = (((Math.imul(acc | 0, 10) >>> 0) + digit) >>> 0);
        p = p + 1;
    }
    return { ok: true, value: acc, next: p };
}

export function parseI32Dec(buf: In<Uint8Array>, start: i32, end: i32): ParseI32Result {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= start && start <= end && end <= buf.length);
    let p: i32 = start;
    if (p >= end) {
        return { ok: false, value: i32(0), next: start };
    }
    let neg: boolean = false;
    const first: i32 = buf[p];
    if (first === 45) {
        neg = true;
        p = p + 1;
    } else if (first === 43) {
        p = p + 1;
    }
    if (p >= end) {
        return { ok: false, value: i32(0), next: start };
    }
    const r: ParseU32Result = parseU32Dec(buf, p, end);
    if (!r.ok) {
        return { ok: false, value: i32(0), next: start };
    }
    if (neg) {
        if (r.value > u32(2147483648)) {
            return { ok: false, value: i32(0), next: start };
        }
        const signed: i32 = (0 - (r.value | 0)) | 0;
        return { ok: true, value: signed, next: r.next };
    }
    if (r.value > u32(2147483647)) {
        return { ok: false, value: i32(0), next: start };
    }
    return { ok: true, value: r.value | 0, next: r.next };
}

export function trimAsciiRange(buf: In<Uint8Array>, start: i32, end: i32): ByteRange {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= start && start <= end && end <= buf.length);
    let s: i32 = start;
    let e: i32 = end;
    while (s < e && isAsciiWs(buf[s])) {
        invariant(start <= s && s <= e && e <= end);
        decreases(e - s);
        s = s + 1;
    }
    while (e > s && isAsciiWs(buf[e - 1])) {
        invariant(start <= s && s <= e && e <= end);
        decreases(e - s);
        e = e - 1;
    }
    return { start: s, end: e };
}
