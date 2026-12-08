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
    else if (a === '--engines') opts.engines = (argv[++i] ?? '').split(',').filter(Boolean);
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
  const shermesBin = process.env.SHERMES_BIN
    || (existsSync(join(home, '.cache/ibex3-bench/shermes-build/bin/shermes'))
      ? join(home, '.cache/ibex3-bench/shermes-build/bin/shermes')
      : join(home, '.cache/exact/hermes-linux/build/bin/shermes'));
  const qjsBin = process.env.QJS_BIN || which('qjs');
  const bunBin = process.env.BUN_BIN || which('bun');
  const nodeBin = process.env.NODE_BIN || which('node');
  const ibexBin = process.env.IBEX3_BIN || resolve('target/release/ibex3');
  const ibexCompiler = process.env.IBEX3C_BIN || resolve('target/release/ibex3c');
  const ibexAotRt = process.env.IBEX_AOT_RT_LIB || resolve('target/release/libibex_aot_rt.a');

  const engines = {};
  if (existsSync(hermesBin) && existsSync(hermescBin)) {
    engines.hermes = { bin: hermesBin, compiler: hermescBin };
  }
  if (existsSync(shermesBin)) {
    engines['static-hermes'] = { bin: shermesBin, compiler: shermesBin };
  }
  if (qjsBin && existsSync(qjsBin)) {
    engines.quickjs = { bin: qjsBin };
  }
  if (bunBin && existsSync(bunBin)) {
    engines.bun = { bin: bunBin };
    // @ref LLP 0018.004#23-benchmark-hygiene-benchrunmjs — separate bun-compile vs feature-probed bun-aot
    engines['bun-compile'] = { bin: bunBin, compiler: bunBin };
    const bunHelp = spawnSync(bunBin, ['build', '--help'], { encoding: 'utf8' });
    if (bunHelp.status === 0 && /(^|\s)--aot(\s|$)/.test(bunHelp.stdout + bunHelp.stderr)) {
      engines['bun-aot'] = { bin: bunBin, compiler: bunBin };
    }
  }
  if (nodeBin && existsSync(nodeBin)) {
    engines.node = { bin: nodeBin };
  }
  if (existsSync(ibexBin) && existsSync(ibexCompiler)) {
    engines.ibex3 = { bin: ibexBin, compiler: ibexCompiler };
  }
  if (existsSync(ibexCompiler) && existsSync(ibexAotRt)) {
    engines['ibex3-aot'] = { bin: ibexBin, compiler: ibexCompiler };
  }
  return engines;
}

function wrapBoot(src, engine) {
  const emit = engine === 'hermes' || engine === 'static-hermes' || engine === 'quickjs' || engine === 'ibex3' || engine === 'ibex3-aot'
    ? 'print("OK " + benchMain());'
    : 'console.log("OK " + benchMain());';
  return `${src}\n${emit}\n`;
}

function wrapWarm(src, engine, warmup, runs) {
  const now = engine === 'hermes' || engine === 'static-hermes' || engine === 'quickjs'
    ? 'Date.now()'
    : (engine === 'ibex3' || engine === 'ibex3-aot')
      ? '(typeof __ibex_now_ms === "function" ? __ibex_now_ms() : Date.now())'
      : '(typeof performance !== "undefined" ? performance.now() : Date.now())';
  const emit = engine === 'hermes' || engine === 'static-hermes' || engine === 'quickjs' || engine === 'ibex3' || engine === 'ibex3-aot'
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
  const isDarwin = process.platform === 'darwin';
  // /usr/bin/time has ~1.5 MiB RSS so fork() doesn't impose a high maxrss floor.
  const baseArgs = (!isDarwin && cpu !== null) ? ['taskset', '-c', String(cpu), cmd, ...args] : [cmd, ...args];
  const timeArgs = isDarwin ? ['-l', ...baseArgs] : ['-f', '__IBEX_RSS__ %M', ...baseArgs];
  const t0 = process.hrtime.bigint();
  const r = spawnSync('/usr/bin/time', timeArgs, {
    encoding: 'utf8',
    maxBuffer: 16 * 1024 * 1024,
  });
  const t1 = process.hrtime.bigint();
  let rssKib = 0;
  const errLines = [];
  for (const line of (r.stderr || '').split('\n')) {
    if (isDarwin) {
      const m = /^\s*(\d+)\s+maximum resident set size/.exec(line);
      if (m) rssKib = Math.round(Number(m[1]) / 1024);
      else if (line && !/^\s*[\d.]+\s+(real|user|sys)\b/.test(line) && !/^\s*\d+\s+(average|peak|page|swap|block|messages|signals|voluntary|involuntary|instructions|cycles)/.test(line)) {
        errLines.push(line);
      }
    } else {
      const m = /^__IBEX_RSS__\s+(\d+)/.exec(line);
      if (m) rssKib = Number(m[1]);
      else if (line) errLines.push(line);
    }
  }
  return {
    code: r.status ?? 1,
    stdout: r.stdout || '',
    stderr: errLines.join('\n'),
    wall_ms: Number(t1 - t0) / 1e6,
    rss_kib: rssKib,
  };
}

function median(vals) {
  const s = [...vals].sort((a, b) => a - b);
  return s[Math.floor(s.length / 2)];
}

function main() {
  const opts = parseArgs(process.argv.slice(2));
  const detected = detectEngines();
  const errors = [];
  let names = [];
  if (opts.engines !== null) {
    if (opts.engines.length === 0) {
      errors.push('--engines requires at least one engine name.');
    } else {
      const missing = opts.engines.filter((e) => !detected[e]);
      if (missing.length > 0) {
        const available = Object.keys(detected).join(', ') || 'none';
        errors.push(`Requested engine(s) not available: ${missing.join(', ')} (available: ${available})`);
      }
      names = opts.engines;
    }
  } else {
    names = Object.keys(detected);
    if (names.length === 0) {
      errors.push('No engines found.');
    }
  }

  const workloads = allWorkloads().filter((w) => !opts.filter || w.id.includes(opts.filter));
  if (workloads.length === 0) {
    errors.push(
      opts.filter
        ? `No workloads matched filter "${opts.filter}".`
        : 'No workloads selected.',
    );
  }

  if (errors.length > 0) {
    for (const err of errors) console.error(err);
    process.exit(1);
  }

  const workDir = join(tmpdir(), `ibex3-bench-${process.pid}`);
  mkdirSync(workDir, { recursive: true });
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
        const c = spawnSync(e.compiler, [jsFile, '-o', ibcFile], { encoding: 'utf8' });
        if (c.status !== 0) throw new Error(`ibex3c compile failed on ${w.id}: ${c.stderr}`);
        runArgs = [ibcFile];
        artifactBytes = statSync(ibcFile).size;
      } else if (eng === 'ibex3-aot') {
        const aotBin = join(workDir, `${w.id}.ibex3-aot`);
        const c = spawnSync(e.compiler, ['--aot', jsFile, '-o', aotBin], {
          encoding: 'utf8',
          env: { ...process.env, IBEX_AOT_RT_LIB: process.env.IBEX_AOT_RT_LIB || resolve('target/release/libibex_aot_rt.a') },
        });
        if (c.status !== 0) throw new Error(`ibex3c --aot failed on ${w.id}: ${c.stderr}`);
        runCmd = aotBin;
        runArgs = [];
        artifactBytes = statSync(aotBin).size;
      } else if (eng === 'static-hermes') {
        const shBin = join(workDir, `${w.id}.shermes`);
        const c = spawnSync(e.compiler, ['-O', '-o', shBin, jsFile], { encoding: 'utf8' });
        if (c.status !== 0) throw new Error(`shermes failed on ${w.id}: ${c.stderr}`);
        runCmd = shBin;
        runArgs = [];
        artifactBytes = statSync(shBin).size;
      } else if (eng === 'bun-compile') {
        const bunOut = join(workDir, `${w.id}.bun-compile`);
        const c = spawnSync(e.compiler, ['build', '--compile', jsFile, '--outfile', bunOut], { encoding: 'utf8' });
        if (c.status !== 0) throw new Error(`bun build --compile failed on ${w.id}: ${c.stderr}`);
        runCmd = bunOut;
        runArgs = [];
        artifactBytes = statSync(bunOut).size;
      } else if (eng === 'bun-aot') {
        const bunOut = join(workDir, `${w.id}.bun-aot`);
        const c = spawnSync(e.compiler, ['build', '--compile', '--aot', jsFile, '--outfile', bunOut], { encoding: 'utf8' });
        if (c.status !== 0) throw new Error(`bun build --compile --aot failed on ${w.id}: ${c.stderr}`);
        runCmd = bunOut;
        runArgs = [];
        artifactBytes = statSync(bunOut).size;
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
