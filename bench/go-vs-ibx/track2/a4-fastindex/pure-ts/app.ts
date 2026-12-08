import * as fs from "node:fs";
import * as path from "node:path";
import * as process from "node:process";

const FNV_OFFSET = 2166136261;
const FNV_PRIME = 16777619;

interface FileEntry {
  relPath: string;
  fullPath: string;
}

interface ScoredDoc {
  relPath: string;
  score: number;
}

function fnv1aUtf8(str: string): number {
  let h = FNV_OFFSET;
  const len = str.length;
  for (let i = 0; i < len; i++) {
    const c = str.charCodeAt(i);
    if (c < 0x80) {
      h = Math.imul(h ^ c, FNV_PRIME);
    } else if (c < 0x800) {
      h = Math.imul(h ^ (0xc0 | (c >> 6)), FNV_PRIME);
      h = Math.imul(h ^ (0x80 | (c & 0x3f)), FNV_PRIME);
    } else if (c >= 0xd800 && c <= 0xdbff && i + 1 < len) {
      const lo = str.charCodeAt(++i);
      const cp = 0x10000 + (((c - 0xd800) << 10) | (lo - 0xdc00));
      h = Math.imul(h ^ (0xf0 | (cp >> 18)), FNV_PRIME);
      h = Math.imul(h ^ (0x80 | ((cp >> 12) & 0x3f)), FNV_PRIME);
      h = Math.imul(h ^ (0x80 | ((cp >> 6) & 0x3f)), FNV_PRIME);
      h = Math.imul(h ^ (0x80 | (cp & 0x3f)), FNV_PRIME);
    } else {
      h = Math.imul(h ^ (0xe0 | (c >> 12)), FNV_PRIME);
      h = Math.imul(h ^ (0x80 | ((c >> 6) & 0x3f)), FNV_PRIME);
      h = Math.imul(h ^ (0x80 | (c & 0x3f)), FNV_PRIME);
    }
  }
  return h >>> 0;
}

function toHex8(u: number): string {
  let s = (u >>> 0).toString(16);
  while (s.length < 8) {
    s = "0" + s;
  }
  return s;
}

function hasAllowedExt(name: string): boolean {
  const len = name.length;
  if (len < 3) return false;
  if (name.charCodeAt(len - 3) !== 46) return false; // '.'
  const c1 = name.charCodeAt(len - 2);
  const c2 = name.charCodeAt(len - 1);
  // .ts (116, 115), .rs (114, 115), .go (103, 111), .md (109, 100)
  return (
    (c1 === 116 && c2 === 115) ||
    (c1 === 114 && c2 === 115) ||
    (c1 === 103 && c2 === 111) ||
    (c1 === 109 && c2 === 100)
  );
}

function buildLowerContTable(): Uint8Array {
  const tbl = new Uint8Array(256);
  const digits = "0123456789";
  for (let i = 0; i < digits.length; i++) {
    const code = digits.charCodeAt(i);
    tbl[code] = code;
  }
  const letters = "abcdefghijklmnopqrstuvwxyz";
  for (let i = 0; i < letters.length; i++) {
    const lower = letters.charCodeAt(i);
    tbl[lower] = lower;
    tbl[lower - 32] = lower;
  }
  tbl[95] = 95;
  return tbl;
}

function collectFiles(corpusDir: string): FileEntry[] {
  const files: FileEntry[] = [];
  const stack: { abs: string; rel: string }[] = [{ abs: corpusDir, rel: "" }];
  while (stack.length > 0) {
    const cur = stack.pop()!;
    const entries = fs.readdirSync(cur.abs, { withFileTypes: true });
    for (let i = 0; i < entries.length; i++) {
      const ent = entries[i];
      const name = ent.name;
      const relPath = cur.rel.length === 0 ? name : cur.rel + "/" + name;
      const fullPath = path.join(cur.abs, name);
      if (ent.isDirectory()) {
        stack.push({ abs: fullPath, rel: relPath });
      } else if (ent.isFile()) {
        if (hasAllowedExt(name)) {
          files.push({ relPath, fullPath });
        }
      }
    }
  }
  files.sort((a, b) => (a.relPath < b.relPath ? -1 : a.relPath > b.relPath ? 1 : 0));
  return files;
}

function parseCliArgs(argv: string[]): { corpusDir: string; termsArg: string } {
  const raw = argv.slice(2);
  const positional: string[] = [];
  for (let i = 0; i < raw.length; i++) {
    const arg = raw[i];
    if (arg === "--mode") {
      i++;
    } else if (arg.startsWith("--mode=")) {
      // skip
    } else {
      positional.push(arg);
    }
  }
  if (positional.length < 2) {
    process.stderr.write("Usage: <bin> [--mode interp|aot] <corpus-dir> <term1,term2,...>\n");
    process.exit(1);
  }
  return { corpusDir: positional[0], termsArg: positional[1] };
}

function main(): void {
  const startMs = performance.now();
  const { corpusDir, termsArg } = parseCliArgs(process.argv);

  // Parse query terms: lowercased, comma-separated, FNV-1a 32-bit hashed
  const rawTerms = termsArg.split(",");
  const qHashList: number[] = [];
  for (let i = 0; i < rawTerms.length; i++) {
    const t = rawTerms[i].trim().toLowerCase();
    if (t.length > 0) {
      qHashList.push(fnv1aUtf8(t));
    }
  }
  const numQ = qHashList.length;
  const queryHashes = new Uint32Array(numQ);
  const qFilter = new Uint8Array(1024);
  for (let q = 0; q < numQ; q++) {
    const h = qHashList[q];
    queryHashes[q] = h;
    qFilter[h & 1023] = 1;
  }

  const files = collectFiles(corpusDir);
  const lowerCont = buildLowerContTable();

  // Open-addressed uint32 hash set for unique token hashes across corpus
  let setCap = 16384;
  let setMask = setCap - 1;
  let setSlots = new Uint32Array(setCap);
  let setNonZeroCount = 0;
  let hasZeroHash = false;

  const df = new Uint32Array(numQ);
  const docTf = new Uint32Array(numQ);
  const matchedDocIds: number[] = [];
  const matchedTfs: number[] = [];

  const fnvOffset = FNV_OFFSET | 0;
  const fnvPrime = FNV_PRIME;
  const imul = Math.imul;
  let totalTokens = 0;

  for (let docIdx = 0; docIdx < files.length; docIdx++) {
    const buf = fs.readFileSync(files[docIdx].fullPath);
    const n = buf.length;
    let i = 0;

    while (i < n) {
      let c = lowerCont[buf[i]];
      if (c < 95) {
        i++;
        continue;
      }

      let h = imul(fnvOffset ^ c, fnvPrime);
      let tlen = 1;
      i++;

      while (i < n) {
        c = lowerCont[buf[i]];
        if (c === 0) {
          i++;
          break;
        }
        if (tlen < 32) {
          h = imul(h ^ c, fnvPrime);
        }
        tlen++;
        i++;
      }

      if (tlen >= 2 && tlen <= 32) {
        const u = h >>> 0;
        totalTokens++;

        if (u === 0) {
          hasZeroHash = true;
        } else {
          let idx = u & setMask;
          while (true) {
            const slot = setSlots[idx];
            if (slot === u) break;
            if (slot === 0) {
              setSlots[idx] = u;
              setNonZeroCount++;
              if (setNonZeroCount >= (setCap >>> 1)) {
                const newCap = setCap << 1;
                const newMask = newCap - 1;
                const newSlots = new Uint32Array(newCap);
                for (let k = 0; k < setCap; k++) {
                  const v = setSlots[k];
                  if (v !== 0) {
                    let ni = v & newMask;
                    while (newSlots[ni] !== 0) {
                      ni = (ni + 1) & newMask;
                    }
                    newSlots[ni] = v;
                  }
                }
                setSlots = newSlots;
                setCap = newCap;
                setMask = newMask;
              }
              break;
            }
            idx = (idx + 1) & setMask;
          }
        }

        if (qFilter[u & 1023] !== 0) {
          for (let q = 0; q < numQ; q++) {
            if (queryHashes[q] === u) {
              docTf[q]++;
            }
          }
        }
      }
    }

    if (numQ > 0) {
      let docMatched = false;
      for (let q = 0; q < numQ; q++) {
        if (docTf[q] > 0) {
          df[q]++;
          docMatched = true;
        }
      }
      if (docMatched) {
        matchedDocIds.push(docIdx);
        for (let q = 0; q < numQ; q++) {
          matchedTfs.push(docTf[q]);
          docTf[q] = 0;
        }
      }
    }
  }

  const uniqueHashes = setNonZeroCount + (hasZeroHash ? 1 : 0);

  const weights = new Float64Array(numQ);
  for (let q = 0; q < numQ; q++) {
    if (df[q] > 0) {
      weights[q] = 1000 + Math.floor(10000 / df[q]);
    }
  }

  const scored: ScoredDoc[] = [];
  for (let m = 0; m < matchedDocIds.length; m++) {
    const base = m * numQ;
    let score = 0;
    for (let q = 0; q < numQ; q++) {
      const tf = matchedTfs[base + q];
      if (tf > 0) {
        score += tf * weights[q];
      }
    }
    if (score > 0) {
      scored.push({ relPath: files[matchedDocIds[m]].relPath, score });
    }
  }

  scored.sort((a, b) => {
    if (b.score !== a.score) return b.score - a.score;
    return a.relPath < b.relPath ? -1 : a.relPath > b.relPath ? 1 : 0;
  });

  const topCount = scored.length < 5 ? scored.length : 5;
  const parts: string[] = [];
  for (let k = 0; k < topCount; k++) {
    parts.push(scored[k].relPath + ":" + scored[k].score);
  }
  const topHashHex8 = toHex8(fnv1aUtf8(parts.join(",")));
  const execMs = Math.round(performance.now() - startMs);

  console.log(
    `OK ${files.length} ${totalTokens} ${uniqueHashes} ${topHashHex8} ${execMs}`
  );
}

main();
