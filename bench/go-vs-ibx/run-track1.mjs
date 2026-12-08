#!/usr/bin/env node
/**
 * Track 1 benchmark runner: direct head-to-head .ibx.ts (native C11) vs Go.
 * Measures: warm mean ms, p50/p99/max us, cold wall ms, peak RSS KiB,
 * binary size, and build times (ibex3c verify+emit, clang -O3/-O1, go clean/cached).
 */
import { spawnSync } from 'node:child_process';
import { copyFileSync, existsSync, mkdirSync, rmSync, statSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import {
  makeK1Drivers, makeK2Drivers, makeK3Drivers,
  makeK4Drivers, makeK5Drivers, makeK6Drivers,
} from './track1-drivers.mjs';

const ROOT = resolve(import.meta.dirname, '../..');
const T1_DIR = resolve(import.meta.dirname, 'track1');
const IBEX3C = resolve(ROOT, 'target/release/ibex3c');

function timed(cmd, args, opts = {}) {
  const t0 = process.hrtime.bigint();
  const r = spawnSync(cmd, args, { encoding: 'utf8', maxBuffer: 32 * 1024 * 1024, ...opts });
  const t1 = process.hrtime.bigint();
  if (r.status !== 0) {
    throw new Error(`Command failed (${r.status}): ${cmd} ${args.join(' ')}\n${r.stderr}\n${r.stdout}`);
  }
  return { ms: Number(t1 - t0) / 1e6, stdout: r.stdout, stderr: r.stderr };
}

function runMeasured(bin, args = []) {
  const t0 = process.hrtime.bigint();
  const r = spawnSync('/usr/bin/time', ['-l', bin, ...args], {
    encoding: 'utf8',
    maxBuffer: 16 * 1024 * 1024,
  });
  const t1 = process.hrtime.bigint();
  if (r.status !== 0) {
    throw new Error(`Run failed (${r.status}): ${bin}\n${r.stderr}\n${r.stdout}`);
  }
  let rssKib = 0;
  for (const line of r.stderr.split('\n')) {
    const m = /^\s*(\d+)\s+maximum resident set size/.exec(line);
    if (m) rssKib = Math.round(Number(m[1]) / 1024);
  }
  const last = r.stdout.trim().split('\n').pop() || '';
  const parts = last.split(/\s+/);
  if (parts[0] !== 'OK' || parts.length < 6) {
    throw new Error(`Unexpected output from ${bin}: ${last}`);
  }
  return {
    checksum: parts[1],
    mean_ms: Number(parts[2]),
    p50_us: Number(parts[3]),
    p99_us: Number(parts[4]),
    max_us: Number(parts[5]),
    wall_ms: Number(t1 - t0) / 1e6,
    rss_kib: rssKib,
  };
}

function checksumsCompatible(a, b) {
  if (a === b) return true;
  // Allow tiny FP formatting rounding (<= 1e-2 on large sums) for k3/k6
  const pa = a.split(':'), pb = b.split(':');
  if (pa.length !== pb.length) return false;
  for (let i = 0; i < pa.length; i++) {
    if (pa[i] === pb[i]) continue;
    const na = Number(pa[i]), nb = Number(pb[i]);
    if (!Number.isFinite(na) || !Number.isFinite(nb)) return false;
    if (Math.abs(na - nb) > Math.max(0.05, Math.abs(na) * 1e-5)) return false;
  }
  return true;
}

const KERNELS = [
  { id: 'k1-json-scan-fmt', make: makeK1Drivers, hasStdlib: true, hasTuned: false },
  { id: 'k2-frame-sha256', make: makeK2Drivers, hasStdlib: false, hasTuned: false },
  { id: 'k3-physics-aos', make: makeK3Drivers, hasStdlib: false, hasTuned: false },
  { id: 'k4-dfa-router', make: makeK4Drivers, hasStdlib: true, hasTuned: false },
  { id: 'k5-pool-map-churn', make: makeK5Drivers, hasStdlib: false, hasTuned: true },
  { id: 'k6-stencil-dsp', make: makeK6Drivers, hasStdlib: false, hasTuned: false },
];

function main() {
  const work = join(tmpdir(), `go-vs-ibx-t1-${process.pid}`);
  mkdirSync(work, { recursive: true });
  const results = { meta: { date: new Date().toISOString(), arch: process.arch }, kernels: {} };

  try {
    for (const k of KERNELS) {
      const drv = k.make();
      const kWork = join(work, k.id);
      mkdirSync(kWork, { recursive: true });
      const res = { arms: {} };
      let expectedChk = null;

      // 1. .ibx.ts arms: --contracts=erase (-O3), --contracts=boundary (-O3), plus -O1 build timing
      for (const cmode of ['erase', 'boundary']) {
        const arm = cmode === 'erase' ? 'ibx-erase' : 'ibx-boundary';
        const d = join(kWork, arm);
        mkdirSync(d, { recursive: true });
        const src = join(T1_DIR, k.id, 'ibx/kernel.ibx.ts');
        const cPath = join(d, 'kernel.c');
        const hPath = join(d, 'kernel.h');
        const drvPath = join(d, 'driver.c');
        const binPath = join(d, 'bench.bin');
        writeFileSync(drvPath, drv.c);

        const tIbx = timed(IBEX3C, ['--ibx', '--no-main', '--verify', `--contracts=${cmode}`, '--emit-c', cPath, '--emit-h', hPath, src]);
        const tClang = timed('clang', ['-std=gnu11', '-O3', '-ffp-contract=off', '-fno-fast-math', '-I', d, drvPath, cPath, '-lm', '-o', binPath]);
        let tClangO1 = null;
        if (cmode === 'erase') {
          const fastBin = join(d, 'bench_o1.bin');
          tClangO1 = timed('clang', ['-std=gnu11', '-O1', '-ffp-contract=off', '-fno-fast-math', '-I', d, drvPath, cPath, '-lm', '-o', fastBin]).ms;
        }
        const warm = runMeasured(binPath);
        const cold = runMeasured(binPath, ['--warmup', '0', '--runs', '1']);
        if (expectedChk === null) expectedChk = warm.checksum;
        else if (!checksumsCompatible(expectedChk, warm.checksum)) {
          throw new Error(`${k.id} ${arm} checksum mismatch: ${warm.checksum} vs ${expectedChk}`);
        }
        res.arms[arm] = {
          ...warm,
          cold_wall_ms: Number(cold.wall_ms.toFixed(2)),
          binary_bytes: statSync(binPath).size,
          ibx_verify_emit_ms: Number(tIbx.ms.toFixed(1)),
          clang_o3_ms: Number(tClang.ms.toFixed(1)),
          compile_total_ms: Number((tIbx.ms + tClang.ms).toFixed(1)),
          ...(tClangO1 !== null ? { compile_o1_total_ms: Number((tIbx.ms + tClangO1).toFixed(1)) } : {}),
        };
      }

      // Optional trusted-key `.ibx.ts` variant (e.g. `k5` using `bsMapI32Fast*`, apples-to-apples vs `go-tuned`)
      const ibxFastSrc = join(T1_DIR, k.id, 'ibx-fast/kernel.ibx.ts');
      if (existsSync(ibxFastSrc)) {
        const d = join(kWork, 'ibx-fast');
        mkdirSync(d, { recursive: true });
        const cPath = join(d, 'kernel.c');
        const hPath = join(d, 'kernel.h');
        const drvPath = join(d, 'driver.c');
        const binPath = join(d, 'bench.bin');
        writeFileSync(drvPath, drv.c);
        const tIbx = timed(IBEX3C, ['--ibx', '--no-main', '--verify', '--contracts=boundary', '--emit-c', cPath, '--emit-h', hPath, ibxFastSrc]);
        const tClang = timed('clang', ['-std=gnu11', '-O3', '-ffp-contract=off', '-fno-fast-math', '-I', d, drvPath, cPath, '-lm', '-o', binPath]);
        const warm = runMeasured(binPath);
        const cold = runMeasured(binPath, ['--warmup', '0', '--runs', '1']);
        if (!checksumsCompatible(expectedChk, warm.checksum)) {
          throw new Error(`${k.id} ibx-fast checksum mismatch: ${warm.checksum} vs ${expectedChk}`);
        }
        res.arms['ibx-fast'] = {
          ...warm,
          cold_wall_ms: Number(cold.wall_ms.toFixed(2)),
          binary_bytes: statSync(binPath).size,
          ibx_verify_emit_ms: Number(tIbx.ms.toFixed(1)),
          clang_o3_ms: Number(tClang.ms.toFixed(1)),
          compile_total_ms: Number((tIbx.ms + tClang.ms).toFixed(1)),
        };
      }

      // 2. Go arms (primary authored `go`, plus optional `go-tuned` and `go-stdlib`)
      const goArms = [{ name: 'go', src: join(T1_DIR, k.id, 'go/kernel.go') }];
      if (k.hasTuned && existsSync(join(T1_DIR, k.id, 'go-tuned/kernel.go'))) {
        goArms.push({ name: 'go-tuned', src: join(T1_DIR, k.id, 'go-tuned/kernel.go') });
      }
      if (k.hasStdlib && drv.goStdlib) {
        goArms.push({ name: 'go-stdlib', inline: drv.goStdlib });
      }

      for (const ga of goArms) {
        const d = join(kWork, ga.name);
        mkdirSync(d, { recursive: true });
        writeFileSync(join(d, 'go.mod'), 'module benchrun\n\ngo 1.27\n');
        writeFileSync(join(d, 'main.go'), drv.go);
        if (ga.inline) writeFileSync(join(d, 'kernel.go'), ga.inline);
        else copyFileSync(ga.src, join(d, 'kernel.go'));
        const binPath = join(d, 'bench.bin');
        // Clean build (fresh GOCACHE) vs cached incremental build
        const freshCache = join(d, 'gocache');
        mkdirSync(freshCache, { recursive: true });
        const tClean = timed('go', ['build', '-o', binPath, '.'], {
          cwd: d,
          env: { ...process.env, GOCACHE: freshCache },
        });
        // Incremental edit rebuild (modify 1 comment line in kernel.go, keeping warm GOCACHE)
        const kGoPath = join(d, 'kernel.go');
        const origKGo = ga.inline ? ga.inline : spawnSync('cat', [ga.src], { encoding: 'utf8' }).stdout;
        writeFileSync(kGoPath, origKGo + '\n// incr edit\n');
        const tIncr = timed('go', ['build', '-o', binPath, '.'], {
          cwd: d,
          env: { ...process.env, GOCACHE: freshCache },
        });
        const warm = runMeasured(binPath);
        const cold = runMeasured(binPath, ['--warmup', '0', '--runs', '1']);
        if (!checksumsCompatible(expectedChk, warm.checksum)) {
          throw new Error(`${k.id} ${ga.name} checksum mismatch: ${warm.checksum} vs ${expectedChk}`);
        }
        res.arms[ga.name] = {
          ...warm,
          cold_wall_ms: Number(cold.wall_ms.toFixed(2)),
          binary_bytes: statSync(binPath).size,
          compile_clean_ms: Number(tClean.ms.toFixed(1)),
          compile_cached_ms: Number(tIncr.ms.toFixed(1)),
        };
      }

      results.kernels[k.id] = res;
      const ibx = res.arms['ibx-erase'];
      const g = res.arms['go'];
      console.log(
        `${k.id.padEnd(20)} | ibx=${ibx.mean_ms.toFixed(2)}ms (p99=${ibx.p99_us.toFixed(0)}us, build=${ibx.compile_total_ms.toFixed(0)}ms, ${(ibx.binary_bytes/1024).toFixed(0)}KiB)` +
        ` | go=${g.mean_ms.toFixed(2)}ms (p99=${g.p99_us.toFixed(0)}us, build=${g.compile_cached_ms.toFixed(0)}ms/${g.compile_clean_ms.toFixed(0)}ms, ${(g.binary_bytes/1024).toFixed(0)}KiB)` +
        ` | speedup=${(g.mean_ms / ibx.mean_ms).toFixed(2)}x`
      );
      if (res.arms['go-stdlib']) {
        const gs = res.arms['go-stdlib'];
        console.log(`  go-stdlib          | ${gs.mean_ms.toFixed(2)}ms (p99=${gs.p99_us.toFixed(0)}us) | vs ibx: ${(gs.mean_ms / ibx.mean_ms).toFixed(2)}x`);
      }
      if (res.arms['go-tuned']) {
        const gt = res.arms['go-tuned'];
        console.log(`  go-tuned           | ${gt.mean_ms.toFixed(2)}ms (p99=${gt.p99_us.toFixed(0)}us) | vs ibx: ${(gt.mean_ms / ibx.mean_ms).toFixed(2)}x`);
      }
      if (res.arms['ibx-fast']) {
        const ifast = res.arms['ibx-fast'];
        const gt = res.arms['go-tuned'];
        console.log(`  ibx-fast           | ${ifast.mean_ms.toFixed(2)}ms (p99=${ifast.p99_us.toFixed(0)}us, build=${ifast.compile_total_ms.toFixed(0)}ms)${gt ? ` | vs go-tuned: ${(gt.mean_ms / ifast.mean_ms).toFixed(2)}x` : ''}`);
      }
    }

    const outPath = resolve(import.meta.dirname, 'results-track1.json');
    writeFileSync(outPath, JSON.stringify(results, null, 2) + '\n');
    console.log('\nSaved Track 1 results to', outPath);
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
}

main();
