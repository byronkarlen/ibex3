# k1-json-scan-fmt: Streaming JSON Log Line Filter & RFC-8259 Formatter

Given a flat UTF-8 byte buffer `input` containing `numLines` JSON object lines, with byte ranges
`starts[i] .. ends[i]` for `0 <= i < numLines`:
- Each line is a single flat JSON object with fields `"lvl"` (integer), `"svc"` (string, ASCII, no escapes),
  `"ms"` (integer), and `"msg"` (string, may contain spaces or escaped quotes). Field order may vary.
- For each line `i` in `0 .. numLines`:
  1. Parse the JSON object tokens in `input[starts[i]..ends[i])` to extract `lvl` (i32), `svc` (unquoted byte range), and `ms` (i32).
  2. Skip the line if any of the 3 fields is missing or malformed, or if `lvl < 2` or `ms < minMs`.
  3. Otherwise append one RFC-8259 JSON line followed by `\n` (`0x0A`) to `out` at the current write offset:
     `{"svc":"<svc>","ms":<ms>,"lvl":<lvl>}\n`
     (with proper RFC-8259 JSON string escaping on `svc`).
  4. Before writing a line, ensure at least `64 + 6 * svcLen` bytes remain in `out` (stop and return bytes written so far if insufficient space, or if `svcLen > 4096`).
- Return the total number of bytes written to `out`.

## Ibex TS Target (`kernel.ibx.ts`)
Export:
```ts
export function filterJsonLogs(
  input: In<Uint8Array>,
  starts: In<Int32Array>,
  ends: In<Int32Array>,
  numLines: i32,
  minMs: i32,
  out: Out<Uint8Array>,
): i32
```
Requirements:
- Must include `certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact")`.
- Allowed preconditions: `numLines >= 0 && numLines <= starts.length && numLines <= ends.length`.
- Use `@ibex/std/json` (`jsonNextToken`, `JsonTokenKind`), `@ibex/std/text` (`parseI32Dec`), and `jsonFmt` / `writeBytes`.
- Run `node smoke.mjs` to verify certification and exact output bytes.
