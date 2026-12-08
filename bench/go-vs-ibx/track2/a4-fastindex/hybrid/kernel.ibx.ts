import {
  certify,
  requires,
  invariant,
  decreases,
  comptimeU8Table,
  i32Wrap,
  u32Wrap,
  type In,
  type InOut,
  type i32,
  type u32,
} from "@ibex/prelude";
import { murmur3Mix32 } from "@ibex/std/hash";

const START_LOWER = comptimeU8Table(256, (out) => {
  for (let b: i32 = 0; b < 256; b++) {
    if (b >= 65 && b <= 90) {
      out[b] = b + 32;
    } else if ((b >= 97 && b <= 122) || b === 95) {
      out[b] = b;
    } else {
      out[b] = 0;
    }
  }
});

const CONT_LOWER = comptimeU8Table(256, (out) => {
  for (let b: i32 = 0; b < 256; b++) {
    if (b >= 65 && b <= 90) {
      out[b] = b + 32;
    } else if ((b >= 97 && b <= 122) || (b >= 48 && b <= 57) || b === 95) {
      out[b] = b;
    } else {
      out[b] = 0;
    }
  }
});

function fnvStep(h: u32, b: u32): u32 {
  const xored: u32 = (h ^ b) >>> 0;
  return (Math.imul(i32Wrap(xored), 16777619) >>> 0);
}

/**
 * Hot-path ASCII identifier tokenizer + FNV-1a 32-bit hasher + per-doc query term counter
 * + open-addressed unique-hash set inserter.
 *
 * `stats` layout (length >= 3):
 * - stats[0]: docTokens (accumulated kept tokens for current file)
 * - stats[1]: uniqueCount (corpus-wide unique 32-bit hashes)
 * - stats[2]: hasZero (0 or 1: whether hash 0 has been observed)
 *
 * Returns next byte offset to scan:
 * - `buf.length` if the entire file has been scanned.
 * - `< buf.length` if `setKeys` reached its 50% load factor and must be resized/rehashed before resuming.
 */
export function indexFileChunk(
  buf: In<Uint8Array>,
  startPos: i32,
  queryHashes: In<Uint32Array>,
  docTf: InOut<Int32Array>,
  setKeys: InOut<Uint32Array>,
  stats: InOut<Int32Array>,
): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(startPos >= 0 && startPos <= buf.length);
  requires(queryHashes.length === docTf.length);
  requires(setKeys.length >= 16);
  requires(stats.length >= 3);

  const n: i32 = buf.length;
  if (startPos >= n) {
    return n;
  }

  const cap: i32 = setKeys.length;
  const mask: i32 = cap - 1;
  const maxLoad: i32 = cap >> 1;

  let docTokens: i32 = stats[0];
  let uniqueCount: i32 = stats[1];
  let hasZero: i32 = stats[2];

  if (uniqueCount >= maxLoad) {
    return startPos;
  }

  const qLen: i32 = queryHashes.length;
  let qMask0: u32 = 0;
  let qMask1: u32 = 0;
  const oneU32: u32 = 1;
  for (let q: i32 = 0; q < qLen; q++) {
    const qh: u32 = queryHashes[q];
    const s0: u32 = (qh & 31) >>> 0;
    const s1: u32 = ((qh >>> 5) & 31) >>> 0;
    qMask0 = (qMask0 | (oneU32 << s0)) >>> 0;
    qMask1 = (qMask1 | (oneU32 << s1)) >>> 0;
  }

  let i: i32 = startPos;
  while (i < n) {
    invariant(0 <= i && i <= n);
    decreases(n - i);

    const b0: i32 = buf[i] & 255;
    const c0: i32 = START_LOWER[b0];
    if (c0 === 0) {
      i = i + 1;
      continue;
    }

    let h: u32 = fnvStep(2166136261, u32Wrap(c0));
    let tokLen: i32 = 1;
    i = i + 1;
    const iAfterFirst: i32 = i;

    while (i < n) {
      invariant(iAfterFirst <= i && i <= n);
      decreases(n - i);

      const bi: i32 = buf[i] & 255;
      const ci: i32 = CONT_LOWER[bi];
      if (ci === 0) {
        break;
      }
      if (tokLen <= 32) {
        if (tokLen < 32) {
          h = fnvStep(h, u32Wrap(ci));
        }
        tokLen = tokLen + 1;
      }
      i = i + 1;
    }

    if (tokLen >= 2 && tokLen <= 32) {
      docTokens = ((docTokens + 1) | 0);

      if (qLen > 0) {
        const b0Shift: u32 = (h & 31) >>> 0;
        const b1Shift: u32 = ((h >>> 5) & 31) >>> 0;
        if (((qMask0 >>> b0Shift) & 1) !== 0 && ((qMask1 >>> b1Shift) & 1) !== 0) {
          for (let q: i32 = 0; q < qLen; q++) {
            if (queryHashes[q] === h) {
              docTf[q] = ((docTf[q] + 1) | 0);
            }
          }
        }
      }

      if (h === 0) {
        if (hasZero === 0) {
          hasZero = 1;
          uniqueCount = ((uniqueCount + 1) | 0);
        }
      } else {
        let slot: i32 = i32Wrap(murmur3Mix32(h)) & mask;
        if (slot < 0 || slot >= cap) {
          slot = 0;
        }
        for (let probe: i32 = 0; probe < cap; probe++) {
          const cur: u32 = setKeys[slot];
          if (cur === h) {
            break;
          }
          if (cur === 0) {
            setKeys[slot] = h;
            uniqueCount = ((uniqueCount + 1) | 0);
            break;
          }
          slot = slot + 1;
          if (slot >= cap) {
            slot = 0;
          }
        }
      }

      if (uniqueCount >= maxLoad) {
        stats[0] = docTokens;
        stats[1] = uniqueCount;
        stats[2] = hasZero;
        return i;
      }
    }
  }

  stats[0] = docTokens;
  stats[1] = uniqueCount;
  stats[2] = hasZero;
  return n;
}

/**
 * Rehashes non-zero keys from `oldKeys` into a larger power-of-2 zeroed `newKeys` table.
 */
export function rehashU32Set(
  oldKeys: In<Uint32Array>,
  newKeys: InOut<Uint32Array>,
): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(newKeys.length >= 16);

  const oldLen: i32 = oldKeys.length;
  const newCap: i32 = newKeys.length;
  const newMask: i32 = newCap - 1;
  let moved: i32 = 0;

  for (let i: i32 = 0; i < oldLen; i++) {
    const h: u32 = oldKeys[i];
    if (h === 0) {
      continue;
    }
    let slot: i32 = i32Wrap(murmur3Mix32(h)) & newMask;
    if (slot < 0 || slot >= newCap) {
      slot = 0;
    }
    for (let probe: i32 = 0; probe < newCap; probe++) {
      if (newKeys[slot] === 0) {
        newKeys[slot] = h;
        moved = ((moved + 1) | 0);
        break;
      }
      slot = slot + 1;
      if (slot >= newCap) {
        slot = 0;
      }
    }
  }

  return moved;
}
