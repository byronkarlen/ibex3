# k4-dfa-router: Byte-DFA Route & URL Pattern Classifier

Given a byte buffer `paths` containing `numPaths` URL paths at `paths[starts[i]..ends[i])` for `0 <= i < numPaths`,
classify each path into one of 8 buckets (`0 .. 7`):
- Exact matches:
  - `"/health"` -> `0`
  - `"/v1/events"` -> `1`
  - `"/v1/metrics"` -> `2`
  - `"/v1/auth/login"` -> `3`
- Otherwise pattern matches (full string match):
  - `^/v[0-9]+/users/[a-z0-9_-]+$` -> `4`
  - `^/v[0-9]+/orders/[0-9]+$` -> `5`
  - `^/static/[a-z0-9._/-]+\.(js|css|png)$` -> `6`  (note: at least 1 char before `.js`/`.css`/`.png`)
  - Everything else -> `7`
- Zero `countsOut[0..8)`, increment `countsOut[bucket]` for each path (wrapping i32),
  and return the wrapping 32-bit checksum `sum_{i=0..numPaths-1} ((i + 1) * (bucket + 1))` (using wrapping 32-bit mul & add).

## Ibex TS Target (`kernel.ibx.ts`)
Export:
```ts
export function classifyPaths(
  paths: In<Uint8Array>,
  starts: In<Int32Array>,
  ends: In<Int32Array>,
  numPaths: i32,
  countsOut: InOut<Int32Array>,
): i32
```
Requirements:
- Must include `certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact")`.
- Allowed preconditions: `numPaths >= 0 && numPaths <= starts.length && numPaths <= ends.length && countsOut.length >= 8`.
- Use `matchBytesRange` for exact routes and `comptimeI32Table` + `@ibex/std/dfa` (`dfaRunRange`) for the regex patterns!
- Run `node smoke.mjs` to verify certification and exact bucket/checksum parity.
