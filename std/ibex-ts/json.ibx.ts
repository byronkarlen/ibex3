// @ibex/std/json — Zero-TCB streaming RFC 8259 JSON lexical scanner (LLP 0020.010).

import {
    certify,
    decreases,
    invariant,
    likely,
    requires,
    unlikely,
    type In,
    type InOut,
    type Value,
    type i32,
} from "@ibex/prelude";

export const JsonTokenKind = {
    Eof: 0,
    Error: 1,
    LBrace: 2,
    RBrace: 3,
    LBracket: 4,
    RBracket: 5,
    Colon: 6,
    Comma: 7,
    String: 8,
    Number: 9,
    True: 10,
    False: 11,
    Null: 12,
} as const;

/** Token returned by `jsonNextToken`/`jsonScan*`. For `JsonTokenKind.String`, `buf[start..end)` is already the unquoted string contents (excluding surrounding `"` quotes) and `next` is the byte offset just past the closing `"`. */
export type JsonToken = Value<{
    readonly kind: i32;
    readonly start: i32;
    readonly end: i32;
    readonly next: i32;
}>;

function isHexDigit(c: i32): boolean {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    return (c >= 48 && c <= 57) || (c >= 65 && c <= 70) || (c >= 97 && c <= 102);
}

export function jsonSkipWs(buf: In<Uint8Array>, pos: i32, end: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= pos && pos <= end && end <= buf.length);
    let p: i32 = pos;
    while (p < end) {
        invariant(pos <= p && p <= end);
        decreases(end - p);
        const c: i32 = buf[p];
        if (c === 32 || c === 9 || c === 10 || c === 13) {
            p = p + 1;
        } else {
            break;
        }
    }
    return p;
}

/** Scan a JSON string starting at `buf[pos] === 34` (`"`). On success returns `kind = JsonTokenKind.String` with `start..end` as the unquoted interior slice (`pos + 1 .. closingQuote`) and `next = closingQuote + 1`. */
export function jsonScanString(buf: In<Uint8Array>, pos: i32, end: i32): JsonToken {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= pos && pos <= end && end <= buf.length);
    if (unlikely(pos >= end || buf[pos] !== 34)) {
        return { kind: JsonTokenKind.Error, start: pos, end: pos, next: pos };
    }
    let p: i32 = pos + 1;
    while (p < end) {
        invariant(pos < p && p <= end);
        decreases(end - p);
        const c: i32 = buf[p];
        if (likely(c > 34 && c !== 92)) {
            p = p + 1;
            continue;
        }
        if (c === 34) {
            return { kind: JsonTokenKind.String, start: pos + 1, end: p, next: p + 1 };
        }
        if (unlikely(c < 0x20)) {
            return { kind: JsonTokenKind.Error, start: pos, end: p, next: pos };
        }
        if (unlikely(c === 92)) {
            if (end - p < 2) {
                return { kind: JsonTokenKind.Error, start: pos, end: end, next: pos };
            }
            const esc: i32 = buf[p + 1];
            if (
                esc === 34 ||
                esc === 92 ||
                esc === 47 ||
                esc === 98 ||
                esc === 102 ||
                esc === 110 ||
                esc === 114 ||
                esc === 116
            ) {
                p = p + 2;
            } else if (esc === 117) {
                if (unlikely(end - p < 6)) {
                    return { kind: JsonTokenKind.Error, start: pos, end: p, next: pos };
                }
                if (
                    unlikely(
                        !isHexDigit(buf[p + 2]) ||
                        !isHexDigit(buf[p + 3]) ||
                        !isHexDigit(buf[p + 4]) ||
                        !isHexDigit(buf[p + 5]),
                    )
                ) {
                    return { kind: JsonTokenKind.Error, start: pos, end: p, next: pos };
                }
                p = p + 6;
            } else {
                return { kind: JsonTokenKind.Error, start: pos, end: p, next: pos };
            }
        } else {
            p = p + 1;
        }
    }
    return { kind: JsonTokenKind.Error, start: pos, end: end, next: pos };
}

function scanDigits(buf: In<Uint8Array>, pos: i32, end: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= pos && pos <= end && end <= buf.length);
    let p: i32 = pos;
    while (p < end) {
        invariant(pos <= p && p <= end);
        decreases(end - p);
        const c: i32 = buf[p];
        if (c >= 48 && c <= 57) {
            p = p + 1;
        } else {
            break;
        }
    }
    return p;
}

export function jsonScanNumber(buf: In<Uint8Array>, pos: i32, end: i32): JsonToken {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= pos && pos <= end && end <= buf.length);
    let p: i32 = pos;
    if (p < end && buf[p] === 45) {
        p = p + 1;
    }
    if (p >= end) {
        return { kind: JsonTokenKind.Error, start: pos, end: pos, next: pos };
    }
    const c0: i32 = buf[p];
    if (c0 === 48) {
        p = p + 1;
    } else if (c0 >= 49 && c0 <= 57) {
        p = scanDigits(buf, p + 1, end);
        if (p < pos || p > end) {
            return { kind: JsonTokenKind.Error, start: pos, end: pos, next: pos };
        }
    } else {
        return { kind: JsonTokenKind.Error, start: pos, end: pos, next: pos };
    }
    if (p < end && buf[p] === 46) {
        const fStart: i32 = p + 1;
        const fEnd: i32 = scanDigits(buf, fStart, end);
        if (fEnd <= fStart || fEnd > end) {
            return { kind: JsonTokenKind.Error, start: pos, end: pos, next: pos };
        }
        p = fEnd;
    }
    if (p < end && (buf[p] === 101 || buf[p] === 69)) {
        p = p + 1;
        if (p < end && (buf[p] === 43 || buf[p] === 45)) {
            p = p + 1;
        }
        const eStart: i32 = p;
        const eEnd: i32 = scanDigits(buf, eStart, end);
        if (eEnd <= eStart || eEnd > end) {
            return { kind: JsonTokenKind.Error, start: pos, end: pos, next: pos };
        }
        p = eEnd;
    }
    return { kind: JsonTokenKind.Number, start: pos, end: p, next: p };
}

export function jsonScanKeyword(buf: In<Uint8Array>, pos: i32, end: i32): JsonToken {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= pos && pos <= end && end <= buf.length);
    if (pos >= end) {
        return { kind: JsonTokenKind.Error, start: pos, end: pos, next: pos };
    }
    const c0: i32 = buf[pos];
    if (c0 === 116 && end - pos >= 4) {
        if (buf[pos + 1] === 114 && buf[pos + 2] === 117 && buf[pos + 3] === 101) {
            return { kind: JsonTokenKind.True, start: pos, end: pos + 4, next: pos + 4 };
        }
    } else if (c0 === 102 && end - pos >= 5) {
        if (
            buf[pos + 1] === 97 &&
            buf[pos + 2] === 108 &&
            buf[pos + 3] === 115 &&
            buf[pos + 4] === 101
        ) {
            return { kind: JsonTokenKind.False, start: pos, end: pos + 5, next: pos + 5 };
        }
    } else if (c0 === 110 && end - pos >= 4) {
        if (buf[pos + 1] === 117 && buf[pos + 2] === 108 && buf[pos + 3] === 108) {
            return { kind: JsonTokenKind.Null, start: pos, end: pos + 4, next: pos + 4 };
        }
    }
    return { kind: JsonTokenKind.Error, start: pos, end: pos, next: pos };
}

/** Skip ASCII whitespace and scan the next RFC 8259 JSON token in `buf[pos..end)`. For `JsonTokenKind.String`, `start..end` is already unquoted (excluding `"` quotes) and `next` advances past the closing `"`. */
export function jsonNextToken(buf: In<Uint8Array>, pos: i32, end: i32): JsonToken {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= pos && pos <= end && end <= buf.length);
    if (unlikely(pos >= end)) {
        return { kind: JsonTokenKind.Eof, start: end, end: end, next: end };
    }
    let p: i32 = pos;
    let c: i32 = buf[p];
    if (unlikely(c <= 32)) {
        p = jsonSkipWs(buf, p, end);
        if (p < pos || p >= end) {
            return { kind: JsonTokenKind.Eof, start: end, end: end, next: end };
        }
        c = buf[p];
    }
    if (c === 34) {
        return jsonScanString(buf, p, end);
    }
    if (c === 58) {
        return { kind: JsonTokenKind.Colon, start: p, end: p + 1, next: p + 1 };
    }
    if (c === 44) {
        return { kind: JsonTokenKind.Comma, start: p, end: p + 1, next: p + 1 };
    }
    if (c === 123) {
        return { kind: JsonTokenKind.LBrace, start: p, end: p + 1, next: p + 1 };
    }
    if (c === 125) {
        return { kind: JsonTokenKind.RBrace, start: p, end: p + 1, next: p + 1 };
    }
    if ((c >= 48 && c <= 57) || c === 45) {
        return jsonScanNumber(buf, p, end);
    }
    if (c === 91) {
        return { kind: JsonTokenKind.LBracket, start: p, end: p + 1, next: p + 1 };
    }
    if (c === 93) {
        return { kind: JsonTokenKind.RBracket, start: p, end: p + 1, next: p + 1 };
    }
    if (c === 116 || c === 102 || c === 110) {
        return jsonScanKeyword(buf, p, end);
    }
    return { kind: JsonTokenKind.Error, start: p, end: p, next: p };
}

/** Result of non-trapping all-or-nothing RFC 8259 JSON string writing (`LLP 0020.018 §3.4`). */
export type JsonWriteResult = Value<{
    readonly ok: boolean;
    readonly next: i32;
}>;

/**
 * Exact RFC 8259 + WHATWG UTF-8 U+FFFD replacement quoted JSON string byte length
 * for `src[start..end)`. Returns `-1` if range is invalid or would overflow `i32`.
 * Matches `writeJsonStr` / `jsonFmt` byte-for-byte across all 7 arms.
 */
export function jsonEscapedByteLen(src: In<Uint8Array>, start: i32, end: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (start < 0 || start > end || end > src.length) {
        return -1;
    }
    if (end - start > 357913940) {
        return -1;
    }
    let need: i32 = 2;
    let i: i32 = start;
    while (i < end) {
        invariant(start <= i && i <= end && 2 <= need && need <= 2147483641);
        decreases(end - i);
        if (need > 2147483635) {
            return -1;
        }
        const b0: i32 = src[i];
        if (b0 < 0x80) {
            if (
                b0 === 0x22 ||
                b0 === 0x5c ||
                b0 === 0x08 ||
                b0 === 0x0c ||
                b0 === 0x0a ||
                b0 === 0x0d ||
                b0 === 0x09
            ) {
                need = need + 2;
            } else if (b0 < 0x20) {
                need = need + 6;
            } else {
                need = need + 1;
            }
            i = i + 1;
        } else if (b0 >= 0xc2 && b0 <= 0xdf) {
            if (end - i >= 2 && (src[i + 1] & 0xc0) === 0x80) {
                need = need + 2;
                i = i + 2;
            } else {
                need = need + 3;
                i = i + 1;
            }
        } else if (b0 >= 0xe0 && b0 <= 0xef) {
            const lo: i32 = b0 === 0xe0 ? 0xa0 : 0x80;
            const hi: i32 = b0 === 0xed ? 0x9f : 0xbf;
            if (
                end - i >= 3 &&
                src[i + 1] >= lo &&
                src[i + 1] <= hi &&
                (src[i + 2] & 0xc0) === 0x80
            ) {
                need = need + 3;
                i = i + 3;
            } else if (end - i >= 2 && src[i + 1] >= lo && src[i + 1] <= hi) {
                need = need + 3;
                i = i + 2;
            } else {
                need = need + 3;
                i = i + 1;
            }
        } else if (b0 >= 0xf0 && b0 <= 0xf4) {
            const lo: i32 = b0 === 0xf0 ? 0x90 : 0x80;
            const hi: i32 = b0 === 0xf4 ? 0x8f : 0xbf;
            if (
                end - i >= 4 &&
                src[i + 1] >= lo &&
                src[i + 1] <= hi &&
                (src[i + 2] & 0xc0) === 0x80 &&
                (src[i + 3] & 0xc0) === 0x80
            ) {
                need = need + 4;
                i = i + 4;
            } else if (
                end - i >= 3 &&
                src[i + 1] >= lo &&
                src[i + 1] <= hi &&
                (src[i + 2] & 0xc0) === 0x80
            ) {
                need = need + 3;
                i = i + 3;
            } else if (end - i >= 2 && src[i + 1] >= lo && src[i + 1] <= hi) {
                need = need + 3;
                i = i + 2;
            } else {
                need = need + 3;
                i = i + 1;
            }
        } else {
            need = need + 3;
            i = i + 1;
        }
    }
    return need;
}

/**
 * All-or-nothing non-trapping RFC 8259 quoted+escaped JSON string writer.
 * Pre-checks exact byte length before mutating `out`; returns `{ ok: false, next: pos }` on overflow.
 */
export function writeJsonString(
    out: InOut<Uint8Array>,
    pos: i32,
    src: In<Uint8Array>,
    start: i32,
    end: i32,
): JsonWriteResult {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    const need: i32 = jsonEscapedByteLen(src, start, end);
    if (need < 2 || start < 0 || start > end || end > src.length) {
        return { ok: false, next: pos };
    }
    if (pos < 0 || pos > out.length || need > out.length - pos) {
        return { ok: false, next: pos };
    }
    let p: i32 = pos;
    if (p < out.length) {
        out[p] = 0x22;
        p = p + 1;
    }
    let i: i32 = start;
    while (i < end) {
        invariant(start <= i && i <= end && pos <= p && p <= out.length);
        decreases(end - i);
        const b0: i32 = src[i];
        if (b0 < 0x80) {
            if (b0 === 0x22) {
                if (p <= out.length - 2) {
                    out[p] = 0x5c;
                    out[p + 1] = 0x22;
                    p = p + 2;
                }
            } else if (b0 === 0x5c) {
                if (p <= out.length - 2) {
                    out[p] = 0x5c;
                    out[p + 1] = 0x5c;
                    p = p + 2;
                }
            } else if (b0 === 0x08) {
                if (p <= out.length - 2) {
                    out[p] = 0x5c;
                    out[p + 1] = 98;
                    p = p + 2;
                }
            } else if (b0 === 0x0c) {
                if (p <= out.length - 2) {
                    out[p] = 0x5c;
                    out[p + 1] = 102;
                    p = p + 2;
                }
            } else if (b0 === 0x0a) {
                if (p <= out.length - 2) {
                    out[p] = 0x5c;
                    out[p + 1] = 110;
                    p = p + 2;
                }
            } else if (b0 === 0x0d) {
                if (p <= out.length - 2) {
                    out[p] = 0x5c;
                    out[p + 1] = 114;
                    p = p + 2;
                }
            } else if (b0 === 0x09) {
                if (p <= out.length - 2) {
                    out[p] = 0x5c;
                    out[p + 1] = 116;
                    p = p + 2;
                }
            } else if (b0 < 0x20) {
                if (p <= out.length - 6) {
                    out[p] = 0x5c;
                    out[p + 1] = 117;
                    out[p + 2] = 48;
                    out[p + 3] = 48;
                    const hi: i32 = (b0 >> 4) & 0xf;
                    const lo: i32 = b0 & 0xf;
                    out[p + 4] = hi < 10 ? (48 + hi) | 0 : (87 + hi) | 0;
                    out[p + 5] = lo < 10 ? (48 + lo) | 0 : (87 + lo) | 0;
                    p = p + 6;
                }
            } else if (p < out.length) {
                out[p] = b0;
                p = p + 1;
            }
            i = i + 1;
        } else if (b0 >= 0xc2 && b0 <= 0xdf) {
            if (end - i >= 2 && (src[i + 1] & 0xc0) === 0x80) {
                if (p <= out.length - 2) {
                    out[p] = b0;
                    out[p + 1] = src[i + 1];
                    p = p + 2;
                }
                i = i + 2;
            } else {
                if (p <= out.length - 3) {
                    out[p] = 0xef;
                    out[p + 1] = 0xbf;
                    out[p + 2] = 0xbd;
                    p = p + 3;
                }
                i = i + 1;
            }
        } else if (b0 >= 0xe0 && b0 <= 0xef) {
            const lo: i32 = b0 === 0xe0 ? 0xa0 : 0x80;
            const hi: i32 = b0 === 0xed ? 0x9f : 0xbf;
            if (
                end - i >= 3 &&
                src[i + 1] >= lo &&
                src[i + 1] <= hi &&
                (src[i + 2] & 0xc0) === 0x80
            ) {
                if (p <= out.length - 3) {
                    out[p] = b0;
                    out[p + 1] = src[i + 1];
                    out[p + 2] = src[i + 2];
                    p = p + 3;
                }
                i = i + 3;
            } else if (end - i >= 2 && src[i + 1] >= lo && src[i + 1] <= hi) {
                if (p <= out.length - 3) {
                    out[p] = 0xef;
                    out[p + 1] = 0xbf;
                    out[p + 2] = 0xbd;
                    p = p + 3;
                }
                i = i + 2;
            } else {
                if (p <= out.length - 3) {
                    out[p] = 0xef;
                    out[p + 1] = 0xbf;
                    out[p + 2] = 0xbd;
                    p = p + 3;
                }
                i = i + 1;
            }
        } else if (b0 >= 0xf0 && b0 <= 0xf4) {
            const lo: i32 = b0 === 0xf0 ? 0x90 : 0x80;
            const hi: i32 = b0 === 0xf4 ? 0x8f : 0xbf;
            if (
                end - i >= 4 &&
                src[i + 1] >= lo &&
                src[i + 1] <= hi &&
                (src[i + 2] & 0xc0) === 0x80 &&
                (src[i + 3] & 0xc0) === 0x80
            ) {
                if (p <= out.length - 4) {
                    out[p] = b0;
                    out[p + 1] = src[i + 1];
                    out[p + 2] = src[i + 2];
                    out[p + 3] = src[i + 3];
                    p = p + 4;
                }
                i = i + 4;
            } else if (
                end - i >= 3 &&
                src[i + 1] >= lo &&
                src[i + 1] <= hi &&
                (src[i + 2] & 0xc0) === 0x80
            ) {
                if (p <= out.length - 3) {
                    out[p] = 0xef;
                    out[p + 1] = 0xbf;
                    out[p + 2] = 0xbd;
                    p = p + 3;
                }
                i = i + 3;
            } else if (end - i >= 2 && src[i + 1] >= lo && src[i + 1] <= hi) {
                if (p <= out.length - 3) {
                    out[p] = 0xef;
                    out[p + 1] = 0xbf;
                    out[p + 2] = 0xbd;
                    p = p + 3;
                }
                i = i + 2;
            } else {
                if (p <= out.length - 3) {
                    out[p] = 0xef;
                    out[p + 1] = 0xbf;
                    out[p + 2] = 0xbd;
                    p = p + 3;
                }
                i = i + 1;
            }
        } else {
            if (p <= out.length - 3) {
                out[p] = 0xef;
                out[p + 1] = 0xbf;
                out[p + 2] = 0xbd;
                p = p + 3;
            }
            i = i + 1;
        }
    }
    if (p < out.length) {
        out[p] = 0x22;
        p = p + 1;
    }
    return { ok: true, next: p };
}
