#!/usr/bin/env node
/**
 * Separate minor & major GC pause histogram benchmark across 1–64 MiB live heaps.
 *
 * Uses `ibex3c` + `ibex3 --stats --max-heap-mb` to measure real stop-the-world minor
 * and major collection pause durations (`count`, `p50`, `p95`, `p99`, `max` in µs / ms).
 *
 * @ref LLP 0005.005#3-deterministic-weakref--always-on-minormajor-gc-pause-telemetry — GC pause histogram benchmark
 */

import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = resolve(fileURLToPath(new URL('..', import.meta.url)));

function findBin(name) {
  for (const profile of ['release', 'debug']) {
    const p = join(ROOT, 'target', profile, name);
    if (existsSync(p)) return p;
  }
  throw new Error(`Binary ${name} not found in target/{release,debug}; build first with cargo build --release -p ibex-cli -p ibex-compiler-cli`);
}

function parseStats(stderr) {
  const m = stderr.match(
    /minor_gcs=(\d+)\s+minor_gc_total_us=(\d+)\s+minor_gc_max_us=(\d+)\s+minor_gc_buckets=([0-9,]+)\s+major_gcs=(\d+)\s+major_gc_total_us=(\d+)\s+major_gc_max_us=(\d+)\s+major_gc_buckets=([0-9,]+)/,
  );
  if (!m) {
    throw new Error(`Could not parse --stats output from stderr:\n${stderr}`);
  }
  return {
    minorCount: Number(m[1]),
    minorTotalUs: Number(m[2]),
    minorMaxUs: Number(m[3]),
    minorBuckets: m[4].split(',').map(Number),
    majorCount: Number(m[5]),
    majorTotalUs: Number(m[6]),
    majorMaxUs: Number(m[7]),
    majorBuckets: m[8].split(',').map(Number),
  };
}

// Fixed log2 microsecond histogram buckets:
// bucket 0: <1us; bucket k (1..22): [2^(k-1), 2^k) us; bucket 23: >=2^22 us.
function bucketUpperUs(idx, observedMaxUs) {
  if (idx === 0) return Math.min(1, observedMaxUs);
  const upper = 2 ** idx;
  return Math.min(upper, observedMaxUs);
}

function summarizeHistogram(buckets, totalUs, maxUs) {
  const total = buckets.reduce((a, b) => a + b, 0);
  if (total === 0) {
    return { n: 0, avg: 0, p50: 0, p95: 0, p99: 0, max: 0 };
  }
  const pct = (p) => {
    const target = Math.ceil((p / 100) * total);
    let acc = 0;
    for (let i = 0; i < buckets.length; i++) {
      acc += buckets[i];
      if (acc >= target) return bucketUpperUs(i, maxUs);
    }
    return maxUs;
  };
  return {
    n: total,
    avg: Math.round(totalUs / total),
    p50: pct(50),
    p95: pct(95),
    p99: pct(99),
    max: maxUs,
  };
}

function makeWorkloadSource(liveMiB, churnIters) {
  // Each 4-slot ObjectCell is 32 bytes + 4-byte array slot ≈ 36 bytes in old-gen.
  // 256 objects + batch ArrayCell + SmallValueArrayCell ≈ 10 KiB -> ~102 chunks/MiB.
  const chunks = Math.max(1, Math.round(liveMiB * 102));
  return `
const live = [];
for (let c = 0; c < ${chunks}; c++) {
  const batch = [];
  for (let i = 0; i < 256; i++) {
    batch.push({ a: c, b: i, c: c + i, d: i * 2 });
  }
  live.push(batch);
}
let sink = 0;
for (let j = 0; j < ${churnIters}; j++) {
  const g = { x: j, y: j + 1, z: [j, j + 2, j + 3, j + 4] };
  sink += g.z[2];
}
if (live.length === 0 || sink === -1) console.log("unreachable");
`;
}

const ibex3 = findBin('ibex3');
const ibex3c = findBin('ibex3c');
const tmp = mkdtempSync(join(tmpdir(), 'ibex-gc-bench-'));

try {
  const sizesMiB = [1, 4, 16, 64];
  const trials = Number(process.env.IBEX_GC_TRIALS || 5);
  console.log(`ibex3 GC Pause Histogram Benchmark (${ibex3})`);
  console.log(`Trials per heap size: ${trials}`);
  console.log('');

  const results = [];
  for (const liveMiB of sizesMiB) {
    // Minor-heavy workload: generous max-heap-mb so old-gen stays comfortably below cap.
    const minorSrcPath = join(tmp, `minor_${liveMiB}.js`);
    const minorIbcPath = join(tmp, `minor_${liveMiB}.ibc`);
    writeFileSync(minorSrcPath, makeWorkloadSource(liveMiB, 160_000));
    const c1 = spawnSync(ibex3c, [minorSrcPath, '-o', minorIbcPath], { encoding: 'utf8' });
    if (c1.status !== 0) throw new Error(`ibex3c failed: ${c1.stderr}`);

    // Major-triggering workload: retain liveMiB, then allocate and drop old-gen-promoted
    // batches across multiple nursery cycles to reliably trigger old-gen major compactions!
    const majorSrcPath = join(tmp, `major_${liveMiB}.js`);
    const majorIbcPath = join(tmp, `major_${liveMiB}.ibc`);
    const tightCapMb = Math.max(8, Math.ceil(liveMiB * 2.2) + 8);
    // Ring buffer holds ~4 MiB (400 chunks) so batches promote to old-gen before eviction,
    // and total promoted volume exceeds tightCapMb by ~2x to force multiple major GCs.
    const totalRounds = Math.max(1200, Math.round(tightCapMb * 180));
    const ringSize = Math.min(400, Math.max(220, Math.round(tightCapMb * 20)));
    writeFileSync(
      majorSrcPath,
      makeWorkloadSource(liveMiB, 20_000) +
        `\nconst ring = [];\nfor (let k = 0; k < ${totalRounds}; k++) {\n  const b = [];\n  for (let i = 0; i < 256; i++) b.push({ a: k, b: i, c: k + i, d: i });\n  ring.push(b);\n  if (ring.length > ${ringSize}) ring.shift();\n}\n`,
    );
    const c2 = spawnSync(ibex3c, [majorSrcPath, '-o', majorIbcPath], { encoding: 'utf8' });
    if (c2.status !== 0) throw new Error(`ibex3c failed: ${c2.stderr}`);

    const minorBuckets = new Array(24).fill(0);
    const majorBuckets = new Array(24).fill(0);
    let totalMinorUs = 0;
    let totalMajorUs = 0;
    let maxMinorUs = 0;
    let maxMajorUs = 0;

    const generousCapMb = Math.max(64, liveMiB * 4);
    for (let t = 0; t < trials; t++) {
      const r1 = spawnSync(
        ibex3,
        ['--stats', `--max-heap-mb=${generousCapMb}`, minorIbcPath],
        { encoding: 'utf8' },
      );
      if (r1.status !== 0) throw new Error(`ibex3 minor run (${liveMiB} MiB) failed: ${r1.stderr}`);
      const s1 = parseStats(r1.stderr);
      for (let i = 0; i < minorBuckets.length; i++) {
        minorBuckets[i] += s1.minorBuckets[i] || 0;
      }
      totalMinorUs += s1.minorTotalUs;
      if (s1.minorMaxUs > maxMinorUs) maxMinorUs = s1.minorMaxUs;

      const r2 = spawnSync(
        ibex3,
        ['--stats', `--max-heap-mb=${tightCapMb}`, majorIbcPath],
        { encoding: 'utf8' },
      );
      if (r2.status !== 0) throw new Error(`ibex3 major run (${liveMiB} MiB) failed: ${r2.stderr}`);
      const s2 = parseStats(r2.stderr);
      for (let i = 0; i < majorBuckets.length; i++) {
        majorBuckets[i] += s2.majorBuckets[i] || 0;
      }
      totalMajorUs += s2.majorTotalUs;
      if (s2.majorMaxUs > maxMajorUs) maxMajorUs = s2.majorMaxUs;
    }

    const minorHist = summarizeHistogram(minorBuckets, totalMinorUs, maxMinorUs);
    const majorHist = summarizeHistogram(majorBuckets, totalMajorUs, maxMajorUs);

    results.push({ liveMiB, minorHist, majorHist });
    console.log(
      `[live=${String(liveMiB).padStart(2)} MiB] MINOR (n=${String(minorHist.n).padStart(4)}): avg=${minorHist.avg}us p50<=${minorHist.p50}us p95<=${minorHist.p95}us p99<=${minorHist.p99}us max=${minorHist.max}us`,
    );
    console.log(
      `[live=${String(liveMiB).padStart(2)} MiB] MAJOR (n=${String(majorHist.n).padStart(4)}): avg=${majorHist.avg}us p50<=${majorHist.p50}us p95<=${majorHist.p95}us p99<=${majorHist.p99}us max=${majorHist.max}us`,
    );
  }
} finally {
  rmSync(tmp, { recursive: true, force: true });
}
