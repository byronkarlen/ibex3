// @ibex/std/json — Zero-TCB streaming RFC 8259 JSON lexical scanner (LLP 0020.010).

import {
    certify,
    decreases,
    invariant,
    requires,
    type In,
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

export function jsonScanString(buf: In<Uint8Array>, pos: i32, end: i32): JsonToken {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= pos && pos <= end && end <= buf.length);
    if (pos >= end || buf[pos] !== 34) {
        return { kind: JsonTokenKind.Error, start: pos, end: pos, next: pos };
    }
    let p: i32 = pos + 1;
    while (p < end) {
        invariant(pos < p && p <= end);
        decreases(end - p);
        const c: i32 = buf[p];
        if (c === 34) {
            return { kind: JsonTokenKind.String, start: pos + 1, end: p, next: p + 1 };
        }
        if (c < 0x20) {
            return { kind: JsonTokenKind.Error, start: pos, end: p, next: pos };
        }
        if (c === 92) {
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
                if (end - p < 6) {
                    return { kind: JsonTokenKind.Error, start: pos, end: p, next: pos };
                }
                if (
                    !isHexDigit(buf[p + 2]) ||
                    !isHexDigit(buf[p + 3]) ||
                    !isHexDigit(buf[p + 4]) ||
                    !isHexDigit(buf[p + 5])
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

export function jsonNextToken(buf: In<Uint8Array>, pos: i32, end: i32): JsonToken {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= pos && pos <= end && end <= buf.length);
    const p: i32 = jsonSkipWs(buf, pos, end);
    if (p < pos || p >= end) {
        return { kind: JsonTokenKind.Eof, start: end, end: end, next: end };
    }
    const c: i32 = buf[p];
    if (c === 123) {
        return { kind: JsonTokenKind.LBrace, start: p, end: p + 1, next: p + 1 };
    }
    if (c === 125) {
        return { kind: JsonTokenKind.RBrace, start: p, end: p + 1, next: p + 1 };
    }
    if (c === 91) {
        return { kind: JsonTokenKind.LBracket, start: p, end: p + 1, next: p + 1 };
    }
    if (c === 93) {
        return { kind: JsonTokenKind.RBracket, start: p, end: p + 1, next: p + 1 };
    }
    if (c === 58) {
        return { kind: JsonTokenKind.Colon, start: p, end: p + 1, next: p + 1 };
    }
    if (c === 44) {
        return { kind: JsonTokenKind.Comma, start: p, end: p + 1, next: p + 1 };
    }
    if (c === 34) {
        return jsonScanString(buf, p, end);
    }
    if (c === 45 || (c >= 48 && c <= 57)) {
        return jsonScanNumber(buf, p, end);
    }
    if (c === 116 || c === 102 || c === 110) {
        return jsonScanKeyword(buf, p, end);
    }
    return { kind: JsonTokenKind.Error, start: p, end: p, next: p };
}
