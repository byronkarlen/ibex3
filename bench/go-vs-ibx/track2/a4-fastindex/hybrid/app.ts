interface RankInput {
  paths: string[];
  tf_flat: number[];
  num_terms: number;
}

function fnv1a32Step(h: number, b: number): number {
  return Math.imul((h ^ b) >>> 0, 16777619) >>> 0;
}

function fnv1a32Range(
  s: string,
  lo: number,
  hi: number,
  foldAsciiUpper: boolean,
): number {
  let h = 2166136261;
  for (let i = lo; i < hi; i++) {
    let c = s.charCodeAt(i);
    if (foldAsciiUpper && c >= 65 && c <= 90) {
      c += 32;
    }
    if (c < 0x80) {
      h = fnv1a32Step(h, c);
    } else if (c < 0x800) {
      h = fnv1a32Step(h, 0xc0 | (c >> 6));
      h = fnv1a32Step(h, 0x80 | (c & 0x3f));
    } else if (c >= 0xd800 && c <= 0xdbff && i + 1 < hi) {
      const next = s.charCodeAt(i + 1);
      if (next >= 0xdc00 && next <= 0xdfff) {
        i++;
        const cp = 0x10000 + (((c - 0xd800) << 10) | (next - 0xdc00));
        h = fnv1a32Step(h, 0xf0 | (cp >> 18));
        h = fnv1a32Step(h, 0x80 | ((cp >> 12) & 0x3f));
        h = fnv1a32Step(h, 0x80 | ((cp >> 6) & 0x3f));
        h = fnv1a32Step(h, 0x80 | (cp & 0x3f));
        continue;
      }
      h = fnv1a32Step(h, 0xe0 | (c >> 12));
      h = fnv1a32Step(h, 0x80 | ((c >> 6) & 0x3f));
      h = fnv1a32Step(h, 0x80 | (c & 0x3f));
    } else {
      h = fnv1a32Step(h, 0xe0 | (c >> 12));
      h = fnv1a32Step(h, 0x80 | ((c >> 6) & 0x3f));
      h = fnv1a32Step(h, 0x80 | (c & 0x3f));
    }
  }
  return h >>> 0;
}

function toHex8(h: number): string {
  const hex = "0123456789abcdef";
  const u = h >>> 0;
  let out = "";
  for (let shift = 28; shift >= 0; shift -= 4) {
    out += hex.charAt((u >>> shift) & 0xf);
  }
  return out;
}

function isAsciiSpace(c: number): boolean {
  return c === 32 || c === 9 || c === 10 || c === 13;
}

function parseQuery(raw: string): number[] {
  const hashes: number[] = [];
  const n = raw.length;
  let start = 0;

  for (let i = 0; i <= n; i++) {
    if (i === n || raw.charCodeAt(i) === 44) {
      let lo = start;
      let hi = i;
      while (lo < hi && isAsciiSpace(raw.charCodeAt(lo))) {
        lo++;
      }
      while (hi > lo && isAsciiSpace(raw.charCodeAt(hi - 1))) {
        hi--;
      }
      if (hi > lo) {
        hashes.push(fnv1a32Range(raw, lo, hi, true));
      }
      start = i + 1;
    }
  }

  return hashes;
}

function rankDocuments(input: RankInput): string {
  const paths = input.paths;
  const tfFlat = input.tf_flat;
  const numTerms = input.num_terms;
  const numDocs = paths.length;

  if (numDocs === 0 || numTerms === 0) {
    return toHex8(fnv1a32Range("", 0, 0, false));
  }

  const df: number[] = [];
  for (let q = 0; q < numTerms; q++) {
    df.push(0);
  }

  for (let d = 0; d < numDocs; d++) {
    const base = d * numTerms;
    for (let q = 0; q < numTerms; q++) {
      if (tfFlat[base + q] > 0) {
        df[q] = df[q] + 1;
      }
    }
  }

  const weights: number[] = [];
  for (let q = 0; q < numTerms; q++) {
    if (df[q] > 0) {
      weights.push(1000 + Math.floor(10000 / df[q]));
    } else {
      weights.push(0);
    }
  }

  const topScores: number[] = [];
  const topPaths: string[] = [];
  let topLen = 0;

  for (let d = 0; d < numDocs; d++) {
    const base = d * numTerms;
    let score = 0;
    for (let q = 0; q < numTerms; q++) {
      const tf = tfFlat[base + q];
      if (tf > 0) {
        score += tf * weights[q];
      }
    }
    if (score <= 0) {
      continue;
    }

    const p = paths[d];
    if (topLen === 5) {
      const lastScore = topScores[4];
      if (score < lastScore || (score === lastScore && p >= topPaths[4])) {
        continue;
      }
    }

    let ins = topLen;
    while (ins > 0) {
      const prevScore = topScores[ins - 1];
      if (score > prevScore || (score === prevScore && p < topPaths[ins - 1])) {
        ins--;
      } else {
        break;
      }
    }

    if (topLen < 5) {
      topScores.push(0);
      topPaths.push("");
      topLen++;
    }
    for (let k = topLen - 1; k > ins; k--) {
      topScores[k] = topScores[k - 1];
      topPaths[k] = topPaths[k - 1];
    }
    topScores[ins] = score;
    topPaths[ins] = p;
  }

  let summary = "";
  for (let k = 0; k < topLen; k++) {
    if (k > 0) {
      summary += ",";
    }
    summary += topPaths[k] + ":" + topScores[k];
  }

  return toHex8(fnv1a32Range(summary, 0, summary.length, false));
}
