import {
  certify,
  requires,
  invariant,
  decreases,
  readU16BE,
  readU32BE,
  u32Wrap,
  type In,
  type Out,
  type InOut,
  type i32,
  type u32,
} from "@ibex/prelude";
import { sha256Range, hexEncode } from "@ibex/std/crypto";

export function processFrames(
  frames: In<Uint8Array>,
  numFrames: i32,
  hexOut: Out<Uint8Array>,
  seqOut: Out<Uint32Array>,
  metaOut: Out<Uint32Array>,
  scratchDigest: InOut<Uint8Array>,
  scratchHex: InOut<Uint8Array>,
): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(
    numFrames >= 0 &&
      numFrames <= 100000 &&
      frames.length >= numFrames * 256 &&
      hexOut.length >= numFrames * 64 &&
      seqOut.length >= numFrames &&
      metaOut.length >= 1 &&
      scratchDigest.length >= 32 &&
      scratchHex.length >= 64,
  );

  let i: i32 = 0;
  let base: i32 = 0;
  let validCount: i32 = 0;
  let xorCheck: u32 = 0;

  while (i < numFrames && base <= frames.length - 256) {
    invariant(
      0 <= i &&
        i <= numFrames &&
        0 <= validCount &&
        validCount <= i &&
        0 <= base &&
        base <= frames.length,
    );
    decreases(numFrames - i);
    const magic: i32 = readU16BE(frames, base);
    if (magic === 0xcafe) {
      const flags: i32 = readU16BE(frames, base + 2);
      const seq: u32 = readU32BE(frames, base + 4);
      sha256Range(frames, base + 8, base + 256, scratchDigest, 0);
      hexEncode(scratchDigest, 0, 32, hexOut, validCount * 64);
      seqOut[validCount] = seq;
      const d0: u32 = readU32BE(scratchDigest, 0);
      const fShift: u32 = (u32Wrap(flags) << 16) >>> 0;
      xorCheck = (xorCheck ^ (d0 ^ seq ^ fShift)) >>> 0;
      validCount = validCount + 1;
    }
    base = base + 256;
    i = i + 1;
  }

  metaOut[0] = xorCheck;
  return validCount;
}
