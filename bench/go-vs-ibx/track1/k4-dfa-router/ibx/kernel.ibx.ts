import {
  certify,
  requires,
  matchBytesRange,
  comptimeI32Table,
  u8Table,
  type In,
  type InOut,
  type i32,
} from "@ibex/prelude";
import {
  dfaRunRange,
  dfaInitDead,
  dfaSetByte,
  dfaSetRange,
} from "@ibex/std/dfa";

const EXACT_ROUTES = [
  "/health",
  "/v1/events",
  "/v1/metrics",
  "/v1/auth/login",
] as const;

// Combined byte-DFA states for:
//   4: ^/v[0-9]+/users/[a-z0-9_-]+$
//   5: ^/v[0-9]+/orders/[0-9]+$
//   6: ^/static/[a-z0-9._/-]+\.(js|css|png)$
//
// State map:
//   0: start
//   1: "/"
//   2: "/v"
//   3: "/v[0-9]+"
//   4: "/v[0-9]+/"
//   5..10: "/v[0-9]+/u" .. "/v[0-9]+/users/"
//   11: "/v[0-9]+/users/[a-z0-9_-]+"             (accept 4)
//   12..18: "/v[0-9]+/o" .. "/v[0-9]+/orders/"
//   19: "/v[0-9]+/orders/[0-9]+"                 (accept 5)
//   20..26: "/s" .. "/static/"                   (D0: need >= 1 char in C before '.')
//   27: "/static/" + C+                          (D1)
//   28: "/static/" + C+ "."                      (D_dot)
//   29: "/static/" + C+ ".j"                     (D_j)
//   30: "/static/" + C+ ".c"                     (D_c)
//   31: "/static/" + C+ ".cs"                    (D_cs)
//   32: "/static/" + C+ ".p"                     (D_p)
//   33: "/static/" + C+ ".pn"                    (D_pn)
//   34: "/static/" + C+ "." (js|css|png)         (D_acc, accept 6)
const NUM_STATES: i32 = 35;

const DFA_TRANS = comptimeI32Table(NUM_STATES * 256, (out) => {
  dfaInitDead(out);

  // State 0 -> 1 on '/'
  dfaSetByte(out, 0, 47, 1);

  // State 1 ('/') -> 2 on 'v', -> 20 on 's'
  dfaSetByte(out, 1, 118, 2);
  dfaSetByte(out, 1, 115, 20);

  // State 2 ('/v') -> 3 on '0'..'9'
  dfaSetRange(out, 2, 48, 57, 3);

  // State 3 ('/v[0-9]+') -> 3 on '0'..'9', -> 4 on '/'
  dfaSetRange(out, 3, 48, 57, 3);
  dfaSetByte(out, 3, 47, 4);

  // State 4 ('/v[0-9]+/') -> 5 on 'u', -> 12 on 'o'
  dfaSetByte(out, 4, 117, 5);
  dfaSetByte(out, 4, 111, 12);

  // Route 4: "users/" (states 5..10) + [a-z0-9_-]+ (state 11)
  dfaSetByte(out, 5, 115, 6); // 's'
  dfaSetByte(out, 6, 101, 7); // 'e'
  dfaSetByte(out, 7, 114, 8); // 'r'
  dfaSetByte(out, 8, 115, 9); // 's'
  dfaSetByte(out, 9, 47, 10); // '/'

  for (let st: i32 = 10; st < 12; st++) {
    dfaSetRange(out, st, 97, 122, 11); // 'a'..'z'
    dfaSetRange(out, st, 48, 57, 11); // '0'..'9'
    dfaSetByte(out, st, 95, 11); // '_'
    dfaSetByte(out, st, 45, 11); // '-'
  }

  // Route 5: "orders/" (states 12..18) + [0-9]+ (state 19)
  dfaSetByte(out, 12, 114, 13); // 'r'
  dfaSetByte(out, 13, 100, 14); // 'd'
  dfaSetByte(out, 14, 101, 15); // 'e'
  dfaSetByte(out, 15, 114, 16); // 'r'
  dfaSetByte(out, 16, 115, 17); // 's'
  dfaSetByte(out, 17, 47, 18); // '/'

  dfaSetRange(out, 18, 48, 57, 19); // '0'..'9'
  dfaSetRange(out, 19, 48, 57, 19); // '0'..'9'

  // Route 6: "static/" (states 20..26)
  dfaSetByte(out, 20, 116, 21); // 't'
  dfaSetByte(out, 21, 97, 22); // 'a'
  dfaSetByte(out, 22, 116, 23); // 't'
  dfaSetByte(out, 23, 105, 24); // 'i'
  dfaSetByte(out, 24, 99, 25); // 'c'
  dfaSetByte(out, 25, 47, 26); // '/'

  // State 26 (D0: "/static/"): consume first char of [a-z0-9._/-]+ -> 27 (D1)
  dfaSetRange(out, 26, 97, 122, 27); // 'a'..'z'
  dfaSetRange(out, 26, 48, 57, 27); // '0'..'9'
  dfaSetByte(out, 26, 46, 27); // '.'
  dfaSetByte(out, 26, 95, 27); // '_'
  dfaSetByte(out, 26, 47, 27); // '/'
  dfaSetByte(out, 26, 45, 27); // '-'

  // States 27..34: default transitions for C = [a-z0-9._/-] -> 27 (D1), '.' -> 28 (D_dot)
  for (let st: i32 = 27; st < 35; st++) {
    dfaSetRange(out, st, 97, 122, 27); // 'a'..'z'
    dfaSetRange(out, st, 48, 57, 27); // '0'..'9'
    dfaSetByte(out, st, 95, 27); // '_'
    dfaSetByte(out, st, 47, 27); // '/'
    dfaSetByte(out, st, 45, 27); // '-'
    dfaSetByte(out, st, 46, 28); // '.' -> D_dot
  }

  // Extension suffix overrides: ".js", ".css", ".png"
  // State 28 (D_dot)
  dfaSetByte(out, 28, 106, 29); // 'j' -> D_j
  dfaSetByte(out, 28, 99, 30); // 'c' -> D_c
  dfaSetByte(out, 28, 112, 32); // 'p' -> D_p

  // State 29 (D_j)
  dfaSetByte(out, 29, 115, 34); // 's' -> D_acc

  // State 30 (D_c) -> 31 (D_cs) -> 34 (D_acc)
  dfaSetByte(out, 30, 115, 31); // 's' -> D_cs
  dfaSetByte(out, 31, 115, 34); // 's' -> D_acc

  // State 32 (D_p) -> 33 (D_pn) -> 34 (D_acc)
  dfaSetByte(out, 32, 110, 33); // 'n' -> D_pn
  dfaSetByte(out, 33, 103, 34); // 'g' -> D_acc
});

const DFA_ACCEPT = u8Table([
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, // 0..9
  0, 4, 0, 0, 0, 0, 0, 0, 0, 5, // 10..19
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, // 20..29
  0, 0, 0, 0, 6, // 30..34
]);

export function classifyPaths(
  paths: In<Uint8Array>,
  starts: In<Int32Array>,
  ends: In<Int32Array>,
  numPaths: i32,
  countsOut: InOut<Int32Array>,
): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(
    numPaths >= 0 &&
      numPaths <= starts.length &&
      numPaths <= ends.length &&
      countsOut.length >= 8,
  );

  for (let b: i32 = 0; b < 8; b++) {
    countsOut[b] = 0;
  }

  let checksum: i32 = 0;
  for (let i: i32 = 0; i < numPaths; i++) {
    const start: i32 = starts[i];
    const end: i32 = ends[i];
    let bucket: i32 = 7;
    if (0 <= start && start < end && end <= paths.length) {
      const exact: i32 = matchBytesRange(paths, start, end, EXACT_ROUTES);
      if (exact >= 0 && exact < 4) {
        bucket = exact;
      } else {
        const tag: i32 = dfaRunRange(
          DFA_TRANS,
          DFA_ACCEPT,
          NUM_STATES,
          paths,
          start,
          end,
        );
        if (tag >= 4 && tag <= 6) {
          bucket = tag;
        }
      }
    }
    countsOut[bucket] = (countsOut[bucket] + 1) | 0;
    const term: i32 = Math.imul((i + 1) | 0, (bucket + 1) | 0);
    checksum = (checksum + term) | 0;
  }

  return checksum;
}
