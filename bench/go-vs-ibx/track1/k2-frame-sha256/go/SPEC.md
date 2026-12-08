# k2-frame-sha256: Binary Telemetry Frame Decode + SHA-256 Digest + Hex Encode

Given `frames` containing `numFrames` fixed 256-byte frames (`len(frames) >= numFrames * 256`):
- Frame `i` occupies `frames[base .. base + 256)` where `base = i * 256`.
- Header (8 bytes, big-endian):
  - `magic: u16` at `base + 0` (must equal `0xCAFE`)
  - `flags: u16` at `base + 2`
  - `seq: u32` at `base + 4`
- Payload: 248 bytes at `frames[base + 8 .. base + 256)`.
- For each frame `i` in `0 .. numFrames`:
  1. Read `magic`, `flags`, `seq` (big-endian). If `magic != 0xCAFE`, skip the frame.
  2. Compute SHA-256 (32 bytes) over `frames[base + 8 .. base + 256)`.
  3. Encode the 32-byte digest into 64 lowercase ASCII hex bytes (`0-9a-f`) written into `hexOut[validCount*64 .. validCount*64 + 64)`.
  4. Write `seq` into `seqOut[validCount]`.
  5. Update `xorCheck = xorCheck ^ (readU32BE(digest, 0) ^ seq ^ (u32(flags) << 16))` (initially `0`).
  6. Increment `validCount`.
- Store `xorCheck` in `metaOut[0]` and return `validCount`.

## Go Target (`kernel.go`)
Write clean idiomatic Go in `package main` (using `crypto/sha256`, `encoding/binary`, `encoding/hex`):
```go
func processFrames(frames []byte, numFrames int32, hexOut []byte, seqOut []uint32, metaOut []uint32) int32
```
Run `go test -v ./...` to verify exact output parity.
