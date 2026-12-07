// Real-world kernel 3: Streaming zero-allocation UTF-8 JSON / NDJSON structural scanner.
// Scans raw UTF-8 bytes without decoding UTF-16 strings and writes (kind, start, len) token spans.

const TOK_LBRACE: i32 = 1;
const TOK_RBRACE: i32 = 2;
const TOK_LBRACK: i32 = 3;
const TOK_RBRACK: i32 = 4;
const TOK_COLON: i32 = 5;
const TOK_COMMA: i32 = 6;
const TOK_STRING: i32 = 7;
const TOK_NUMBER: i32 = 8;
const TOK_LIT: i32 = 9;

export function scanJsonTokens(
    src: BytesView,
    outKind: Uint8Array,
    outStart: Uint32Array,
    outLen: Uint32Array,
): i32 {
    const n: i32 = i32(src.length);
    const cap: i32 = i32(outKind.length);
    let i: i32 = 0;
    let count: i32 = 0;

    while (i < n && count < cap) {
        const c: i32 = i32(src[i]);
        switch (c) {
            case 32: // ' '
            case 9:  // '\t'
            case 10: // '\n'
            case 13: // '\r'
                i = (i + 1) | 0;
                break;
            case 123: // '{'
                outKind[count] = u32(TOK_LBRACE);
                outStart[count] = u32(i);
                outLen[count] = u32(1);
                count = (count + 1) | 0;
                i = (i + 1) | 0;
                break;
            case 125: // '}'
                outKind[count] = u32(TOK_RBRACE);
                outStart[count] = u32(i);
                outLen[count] = u32(1);
                count = (count + 1) | 0;
                i = (i + 1) | 0;
                break;
            case 91: // '['
                outKind[count] = u32(TOK_LBRACK);
                outStart[count] = u32(i);
                outLen[count] = u32(1);
                count = (count + 1) | 0;
                i = (i + 1) | 0;
                break;
            case 93: // ']'
                outKind[count] = u32(TOK_RBRACK);
                outStart[count] = u32(i);
                outLen[count] = u32(1);
                count = (count + 1) | 0;
                i = (i + 1) | 0;
                break;
            case 58: // ':'
                outKind[count] = u32(TOK_COLON);
                outStart[count] = u32(i);
                outLen[count] = u32(1);
                count = (count + 1) | 0;
                i = (i + 1) | 0;
                break;
            case 44: // ','
                outKind[count] = u32(TOK_COMMA);
                outStart[count] = u32(i);
                outLen[count] = u32(1);
                count = (count + 1) | 0;
                i = (i + 1) | 0;
                break;
            case 34: { // '"'
                const start: i32 = i;
                i = (i + 1) | 0;
                while (i < n) {
                    const b: i32 = i32(src[i]);
                    if (b === 92) { // '\\'
                        i = (i + 2) | 0;
                    } else if (b === 34) {
                        i = (i + 1) | 0;
                        break;
                    } else {
                        i = (i + 1) | 0;
                    }
                }
                const endPos: i32 = i <= n ? i : n;
                outKind[count] = u32(TOK_STRING);
                outStart[count] = u32(start);
                outLen[count] = u32((endPos - start) | 0);
                count = (count + 1) | 0;
                break;
            }
            default: {
                const start: i32 = i;
                const isNum: boolean = (c >= 48 && c <= 57) || c === 45;
                i = (i + 1) | 0;
                while (i < n) {
                    const b: i32 = i32(src[i]);
                    if (
                        b === 32 || b === 9 || b === 10 || b === 13 ||
                        b === 44 || b === 125 || b === 93 || b === 58
                    ) {
                        break;
                    }
                    i = (i + 1) | 0;
                }
                outKind[count] = u32(isNum ? TOK_NUMBER : TOK_LIT);
                outStart[count] = u32(start);
                outLen[count] = u32((i - start) | 0);
                count = (count + 1) | 0;
                break;
            }
        }
    }
    return count;
}
