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

## Ibex TS Target (`kernel.ibx.ts`)
Export:
```ts
export function processFrames(
  frames: In<Uint8Array>,
  numFrames: i32,
  hexOut: Out<Uint8Array>,
  seqOut: Out<Uint32Array>,
  metaOut: Out<Uint32Array>,
  scratchDigest: InOut<Uint8Array>,
  scratchHex: InOut<Uint8Array>,
): i32
```
Requirements:
- Must include `certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact")`.
- Allowed preconditions: `numFrames >= 0 && numFrames <= 100000 && frames.length >= numFrames * 256 && hexOut.length >= numFrames * 64 && seqOut.length >= numFrames && metaOut.length >= 1 && scratchDigest.length >= 32 && scratchHex.length >= 64`.
- Use `@ibex/std/crypto` (`sha256Range`, `hexEncode`) and prelude `readU16BE`/`readU32BE`.
- Run `node smoke.mjs` to verify certification and exact digest parity.
