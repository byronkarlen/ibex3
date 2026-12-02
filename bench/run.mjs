#!/usr/bin/env node
/**
 * ibex3 Phase 0 multi-engine benchmark harness.
 *
 * Compares pinned Hermes (HBC), QuickJS-ng (if present), Bun (JSC), Node (V8),
 * and ibex3 (once built) on identical workloads, measuring:
 *   - Cold boot time (process launch + load bytecode + first checked answer)
 *   - Warm execution time (median of timed iterations inside process)
 *   - Peak RSS (VmHWM / maxrss in KiB)
 *   - Binary sizes (bytes)
 *
 * Usage:
 *   node bench/run.mjs [--cpu 2] [--samples 5] [--engines hermes,bun,node] [--out bench/baseline.json]
 *
 * @ref LLP 0001#reference-benchmarks-and-bars — Hermes <= 1.0x boot/exec/RSS bars
 */

import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { homedir, tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { allWorkloads } from './workloads.mjs';

function parseArgs(argv) {
  const opts = {
    cpu: null,
    samples: 5,
    engines: null,
    filter: null,
    out: null,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--cpu') opts.cpu = argv[++i];
    else if (a === '--samples') opts.samples = Number(argv[++i]);
    else if (a === '--engines') opts.engines = argv[++i].split(',').filter(Boolean);
    else if (a === '--filter') opts.filter = argv[++i];
    else if (a === '--out') opts.out = argv[++i];
  }
  return opts;
}

function which(cmd) {
  const r = spawnSync('which', [cmd], { encoding: 'utf8' });
  return r.status === 0 ? r.stdout.trim() : null;
}

function detectEngines() {
  const home = homedir();
  const hermesBin = process.env.HERMES_BIN || join(home, '.cache/exact/hermes-linux/install/bin/hermes');
  const hermescBin = process.env.HERMESC_BIN || join(home, '.cache/exact/hermes-linux/install/bin/hermesc');
  const qjsBin = process.env.QJS_BIN || which('qjs');
  const bunBin = process.env.BUN_BIN || which('bun');
  const nodeBin = process.env.NODE_BIN || which('node');
  const ibexBin = process.env.IBEX3_BIN || resolve('target/release/ibex3');

  const engines = {};
  if (existsSync(hermesBin) && existsSync(hermescBin)) {
    engines.hermes = { bin: hermesBin, compiler: hermescBin };
  }
  if (qjsBin && existsSync(qjsBin)) {
    engines.quickjs = { bin: qjsBin };
  }
  if (bunBin && existsSync(bunBin)) {
    engines.bun = { bin: bunBin };
  }
  if (nodeBin && existsSync(nodeBin)) {
    engines.node = { bin: nodeBin };
  }
  if (existsSync(ibexBin)) {
    engines.ibex3 = { bin: ibexBin };
  }
  return engines;
}

function wrapBoot(src, engine) {
  const emit = engine === 'hermes' || engine === 'quickjs'
    ? 'print("OK " + benchMain());'
    : 'console.log("OK " + benchMain());';
  return `${src}\n${emit}\n`;
}

function wrapWarm(src, engine, warmup, runs) {
  const now = engine === 'hermes'
    ? 'Date.now()'
    : engine === 'quickjs'
      ? 'Date.now()'
      : '(typeof performance !== "undefined" ? performance.now() : Date.now())';
  const emit = engine === 'hermes' || engine === 'quickjs'
    ? 'print'
    : 'console.log';
  return `${src}
for (let _w = 0; _w < ${warmup}; _w++) benchMain();
const _t0 = ${now};
let _ans = 0;
for (let _r = 0; _r < ${runs}; _r++) _ans = benchMain();
const _t1 = ${now};
${emit}("OK " + _ans + " " + ((_t1 - _t0) / ${runs}));
`;
}

function runTimed(cmd, args, cpu) {
  // Use /usr/bin/time -f "%M" via python3 resource.getrusage for accurate wall ns + peak RSS KiB.
  const py = `
import json, resource, subprocess, sys, time
cmd = json.loads(sys.argv[1])
t0 = time.perf_counter_ns()
p = subprocess.run(cmd, capture_output=True, text=True)
t1 = time.perf_counter_ns()
ru = resource.getrusage(resource.RUSAGE_CHILDREN)
print(json.dumps({
  "code": p.returncode,
  "stdout": p.stdout,
  "stderr": p.stderr,
  "wall_ms": (t1 - t0) / 1e6,
  "rss_kib": ru.ru_maxrss
}))
`;
  const fullCmd = cpu !== null ? ['taskset', '-c', String(cpu), cmd, ...args] : [cmd, ...args];
  const r = spawnSync('python3', ['-c', py, JSON.stringify(fullCmd)], { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 });
  if (r.status !== 0) throw new Error(`runner failed: ${r.stderr}`);
  return JSON.parse(r.stdout);
}

function median(vals) {
  const s = [...vals].sort((a, b) => a - b);
  return s[Math.floor(s.length / 2)];
}

function main() {
  const opts = parseArgs(process.argv.slice(2));
  const detected = detectEngines();
  const names = opts.engines ? opts.engines.filter((e) => detected[e]) : Object.keys(detected);
  if (names.length === 0) {
    console.error('No engines found.');
    process.exit(1);
  }

  const workDir = join(tmpdir(), `ibex3-bench-${process.pid}`);
  mkdirSync(workDir, { recursive: true });

  const workloads = allWorkloads().filter((w) => !opts.filter || w.id.includes(opts.filter));
  const results = {
    meta: {
      date: new Date().toISOString(),
      cpu: opts.cpu,
      samples: opts.samples,
      engines: Object.fromEntries(names.map((n) => [n, {
        bin: detected[n].bin,
        bin_bytes: statSync(detected[n].bin).size,
      }])),
    },
    workloads: {},
  };

  console.log(`ibex3 benchmark harness — engines: ${names.join(', ')} (samples=${opts.samples}, cpu=${opts.cpu ?? 'any'})\n`);
  for (const n of names) {
    const mb = (results.meta.engines[n].bin_bytes / (1024 * 1024)).toFixed(2);
    console.log(`  binary ${n.padEnd(8)} ${mb} MiB (${detected[n].bin})`);
  }
  console.log('');

  for (const w of workloads) {
    results.workloads[w.id] = { kind: w.kind, expected: w.expected, engines: {} };
    const rowParts = [w.id.padEnd(16)];

    for (const eng of names) {
      const e = detected[eng];
      const isBoot = w.kind === 'boot';
      const warmup = isBoot ? 0 : (w.id === 'j3-json-1m' || w.id === 'j7-u8-16m' ? 1 : 2);
      const innerRuns = isBoot ? 1 : (w.id.startsWith('m-') ? 3 : (w.id === 'j1-1shape' || w.id === 'j1-2shape' || w.id === 'j1-4shape' ? 5 : 3));

      const jsFile = join(workDir, `${w.id}.${eng}.js`);
      const body = isBoot ? wrapBoot(w.src, eng) : wrapWarm(w.src, eng, warmup, innerRuns);
      writeFileSync(jsFile, body);

      let runCmd = e.bin;
      let runArgs = [jsFile];
      let artifactBytes = statSync(jsFile).size;

      if (eng === 'hermes') {
        const hbcFile = join(workDir, `${w.id}.hbc`);
        const c = spawnSync(e.compiler, ['-O', '-emit-binary', '-out', hbcFile, jsFile], { encoding: 'utf8' });
        if (c.status !== 0) throw new Error(`hermesc failed on ${w.id}: ${c.stderr}`);
        runArgs = [hbcFile];
        artifactBytes = statSync(hbcFile).size;
      } else if (eng === 'ibex3') {
        const ibcFile = join(workDir, `${w.id}.ibc`);
        const c = spawnSync(e.bin, ['compile', jsFile, '-o', ibcFile], { encoding: 'utf8' });
        if (c.status !== 0) throw new Error(`ibex3 compile failed on ${w.id}: ${c.stderr}`);
        runArgs = ['run', ibcFile];
        artifactBytes = statSync(ibcFile).size;
      }

      const wallSamples = [];
      const execSamples = [];
      const rssSamples = [];

      for (let s = 0; s < opts.samples; s++) {
        const r = runTimed(runCmd, runArgs, opts.cpu);
        if (r.code !== 0) {
          throw new Error(`${eng} failed on ${w.id} (exit ${r.code}): ${r.stderr}\n${r.stdout}`);
        }
        const okLine = r.stdout.trim().split('\n').pop() ?? '';
        const parts = okLine.split(/\s+/);
        if (parts[0] !== 'OK' || parts[1] !== w.expected) {
          throw new Error(`${eng} wrong answer on ${w.id}: got "${okLine}", expected "OK ${w.expected}"`);
        }
        wallSamples.push(r.wall_ms);
        rssSamples.push(r.rss_kib);
        if (!isBoot) execSamples.push(Number(parts[2]));
      }

      const metricMs = isBoot ? median(wallSamples) : median(execSamples);
      const rssKib = median(rssSamples);
      results.workloads[w.id].engines[eng] = {
        ms: Number(metricMs.toFixed(3)),
        wall_ms: Number(median(wallSamples).toFixed(3)),
        rss_kib: rssKib,
        artifact_bytes: artifactBytes,
      };
      rowParts.push(`${eng}=${metricMs.toFixed(2)}ms (${(rssKib / 1024).toFixed(1)}M)`.padEnd(28));
    }
    console.log('  ' + rowParts.join(' '));
  }

  if (opts.out) {
    writeFileSync(opts.out, JSON.stringify(results, null, 2) + '\n');
    console.log(`\nWrote ${opts.out}`);
  }
}

main();
