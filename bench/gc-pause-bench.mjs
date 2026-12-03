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
    /minor_gcs=(\d+)\s+minor_gc_total_us=(\d+)\s+minor_gc_max_us=(\d+)\s+major_gcs=(\d+)\s+major_gc_total_us=(\d+)\s+major_gc_max_us=(\d+)/,
  );
  if (!m) {
    throw new Error(`Could not parse --stats output from stderr:\n${stderr}`);
  }
  return {
    minorCount: Number(m[1]),
    minorTotalUs: Number(m[2]),
    minorMaxUs: Number(m[3]),
    majorCount: Number(m[4]),
    majorTotalUs: Number(m[5]),
    majorMaxUs: Number(m[6]),
  };
}

function percentile(sorted, p) {
  if (sorted.length === 0) return 0;
  const idx = Math.min(sorted.length - 1, Math.floor((p / 100) * sorted.length));
  return sorted[idx];
}

function summarize(samples) {
  const sorted = [...samples].sort((a, b) => a - b);
  return {
    n: sorted.length,
    p50: percentile(sorted, 50),
    p95: percentile(sorted, 95),
    p99: percentile(sorted, 99),
    max: sorted.length ? sorted[sorted.length - 1] : 0,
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

    const minorAvgSamples = [];
    const minorMaxSamples = [];
    const majorAvgSamples = [];
    const majorMaxSamples = [];
    let totalMinorCount = 0;
    let totalMajorCount = 0;

    const generousCapMb = Math.max(64, liveMiB * 4);
    for (let t = 0; t < trials; t++) {
      const r1 = spawnSync(
        ibex3,
        ['--stats', `--max-heap-mb=${generousCapMb}`, minorIbcPath],
        { encoding: 'utf8' },
      );
      if (r1.status !== 0) throw new Error(`ibex3 minor run (${liveMiB} MiB) failed: ${r1.stderr}`);
      const s1 = parseStats(r1.stderr);
      if (s1.minorCount > 0) {
        totalMinorCount += s1.minorCount;
        minorAvgSamples.push(Math.round(s1.minorTotalUs / s1.minorCount));
        minorMaxSamples.push(s1.minorMaxUs);
      }

      const r2 = spawnSync(
        ibex3,
        ['--stats', `--max-heap-mb=${tightCapMb}`, majorIbcPath],
        { encoding: 'utf8' },
      );
      if (r2.status !== 0) throw new Error(`ibex3 major run (${liveMiB} MiB) failed: ${r2.stderr}`);
      const s2 = parseStats(r2.stderr);
      if (s2.majorCount > 0) {
        totalMajorCount += s2.majorCount;
        majorAvgSamples.push(Math.round(s2.majorTotalUs / s2.majorCount));
        majorMaxSamples.push(s2.majorMaxUs);
      }
    }

    const minorHist = summarize(minorMaxSamples);
    const majorHist = summarize(majorMaxSamples);
    const minorAvg = summarize(minorAvgSamples);
    const majorAvg = summarize(majorAvgSamples);

    results.push({ liveMiB, totalMinorCount, minorAvg, minorHist, totalMajorCount, majorAvg, majorHist });
    console.log(
      `[live=${String(liveMiB).padStart(2)} MiB] MINOR (n=${String(totalMinorCount).padStart(4)}): avg_p50=${minorAvg.p50}us max_p50=${minorHist.p50}us max_p95=${minorHist.p95}us max_p99=${minorHist.p99}us max=${minorHist.max}us`,
    );
    console.log(
      `[live=${String(liveMiB).padStart(2)} MiB] MAJOR (n=${String(totalMajorCount).padStart(4)}): avg_p50=${majorAvg.p50}us max_p50=${majorHist.p50}us max_p95=${majorHist.p95}us max_p99=${majorHist.p99}us max=${majorHist.max}us`,
    );
  }
} finally {
  rmSync(tmp, { recursive: true, force: true });
}
