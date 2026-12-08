// Real-world kernel 3: Streaming zero-allocation UTF-8 JSON / NDJSON structural scanner.

const TOK_LBRACE: i32 = 1;
const TOK_RBRACE: i32 = 2;
const TOK_LBRACK: i32 = 3;
const TOK_RBRACK: i32 = 4;
const TOK_COLON: i32 = 5;
const TOK_COMMA: i32 = 6;
const TOK_STRING: i32 = 7;
const TOK_NUMBER: i32 = 8;
const TOK_LIT: i32 = 9;

type JsonScanOut = ViewBundle<{
  readonly kind: Out<Uint8Array>;
  readonly start: Out<Uint32Array>;
  readonly len: Out<Uint32Array>;
}>;

export function scanJsonTokens(src: BytesView, out: JsonScanOut): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "bit-exact");
  requires(
    src.length <= 0x3fffffff &&
      out.kind.length === out.start.length &&
      out.kind.length === out.len.length,
  );
  const n: i32 = src.length;
  const cap: i32 = out.kind.length;
  let i: i32 = 0;
  let count: i32 = 0;

  while (i < n && count < cap) {
    invariant(i >= 0 && i <= n && count >= 0 && count <= cap);
    const c: i32 = src[i];
    switch (c) {
      case 32:
      case 9:
      case 10:
      case 13:
        i = (i + 1) | 0;
        break;
      case 123:
        out.kind[count] = TOK_LBRACE;
        out.start[count] = u32Wrap(i);
        out.len[count] = u32(1);
        count = (count + 1) | 0;
        i = (i + 1) | 0;
        break;
      case 125:
        out.kind[count] = TOK_RBRACE;
        out.start[count] = u32Wrap(i);
        out.len[count] = u32(1);
        count = (count + 1) | 0;
        i = (i + 1) | 0;
        break;
      case 91:
        out.kind[count] = TOK_LBRACK;
        out.start[count] = u32Wrap(i);
        out.len[count] = u32(1);
        count = (count + 1) | 0;
        i = (i + 1) | 0;
        break;
      case 93:
        out.kind[count] = TOK_RBRACK;
        out.start[count] = u32Wrap(i);
        out.len[count] = u32(1);
        count = (count + 1) | 0;
        i = (i + 1) | 0;
        break;
      case 58:
        out.kind[count] = TOK_COLON;
        out.start[count] = u32Wrap(i);
        out.len[count] = u32(1);
        count = (count + 1) | 0;
        i = (i + 1) | 0;
        break;
      case 44:
        out.kind[count] = TOK_COMMA;
        out.start[count] = u32Wrap(i);
        out.len[count] = u32(1);
        count = (count + 1) | 0;
        i = (i + 1) | 0;
        break;
      case 34: {
        const start: i32 = i;
        i = (i + 1) | 0;
        while (i < n) {
          invariant(i >= 0 && i <= n);
          const b: i32 = src[i];
          if (b === 92) {
            i = (i + 1) | 0;
            if (i < n) {
              i = (i + 1) | 0;
            }
          } else if (b === 34) {
            i = (i + 1) | 0;
            break;
          } else {
            i = (i + 1) | 0;
          }
        }
        const endPos: i32 = i <= n ? i : n;
        out.kind[count] = TOK_STRING;
        out.start[count] = u32Wrap(start);
        out.len[count] = u32Wrap((endPos - start) | 0);
        count = (count + 1) | 0;
        break;
      }
      default: {
        const start: i32 = i;
        const isNum: boolean = (c >= 48 && c <= 57) || c === 45;
        i = (i + 1) | 0;
        while (i < n) {
          invariant(i >= 0 && i <= n);
          const b: i32 = src[i];
          if (
            b === 32 || b === 9 || b === 10 || b === 13 ||
            b === 44 || b === 125 || b === 93 || b === 58
          ) {
            break;
          }
          i = (i + 1) | 0;
        }
        out.kind[count] = isNum ? TOK_NUMBER : TOK_LIT;
        out.start[count] = u32Wrap(start);
        out.len[count] = u32Wrap((i - start) | 0);
        count = (count + 1) | 0;
        break;
      }
    }
  }
  return count;
}
