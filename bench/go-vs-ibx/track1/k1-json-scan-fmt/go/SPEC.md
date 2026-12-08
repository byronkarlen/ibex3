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

## Go Target (`kernel.go`)
Write idiomatic Go in `kernel.go` (package `main`, e.g. using `encoding/json` or standard library).
Implement in `package main`:
```go
func filterJsonLogs(input []byte, starts []int32, ends []int32, numLines int32, minMs int32, out []byte) int32
```
Run `go test -v ./...` to verify exact output parity.
