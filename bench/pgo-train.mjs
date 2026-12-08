#!/usr/bin/env node
/**
 * Representative PGO training runner for `ibex3`.
 *
 * Compiles and executes the 21 canonical JS workloads (boot, monomorphic/polymorphic
 * shapes, JSON, schema validation, generators, RegExp/marked, TypedArray, tight loops,
 * calls, allocations) plus a compact ES2024 + TypeScript feature mix against an
 * instrumented `ibex3` binary.
 *
 * Usage:
 *   node bench/pgo-train.mjs --bin <ibex3> [--compiler <ibex3c>] [--cache-dir <dir>]
 */

import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { homedir, tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { allWorkloads } from './workloads.mjs';

function parseArgs(argv) {
  const opts = {
    bin: process.env.IBEX3_BIN || resolve('target/release/ibex3'),
    compiler: process.env.IBEX3C_BIN || resolve('target/release/ibex3c'),
    cacheDir: null,
    realAppsDir: null,
    quiet: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--bin') opts.bin = resolve(argv[++i]);
    else if (a === '--compiler') opts.compiler = resolve(argv[++i]);
    else if (a === '--cache-dir') opts.cacheDir = resolve(argv[++i]);
    else if (a === '--real-apps') opts.realAppsDir = join(homedir(), '.cache', 'ibex3-real-apps', 'work');
    else if (a === '--real-apps-dir') opts.realAppsDir = resolve(argv[++i]);
    else if (a === '--quiet') opts.quiet = true;
  }
  return opts;
}

function tsFeatureMixWorkload() {
  const src = `"use strict";
interface Entry<T> { id: number; label: string; value: T; }
enum Kind { A = 1, B = 2, C = 3 }
class Accum {
  #total: number = 0;
  add(x: number): number { this.#total += x; return this.#total; }
  value(): number { return this.#total; }
}
function benchMain(): number {
  const acc = new Accum();
  const map = new Map<string, number>();
  const set = new Set<number>();
  const re = /([a-z]+)=(\\d+)/g;
  const u16 = new Uint16Array(64);
  for (let i = 0; i < 250; i++) {
    const k = "k" + (i & 15);
    const prev = map.get(k) ?? 0;
    map.set(k, prev + i);
    set.add(i & 31);
    u16[i & 63] = (i * 7) & 0xffff;
    const item: Entry<number> = { id: i, label: k, value: (i & 7) + Kind.B };
    const { id, value } = item;
    acc.add(id + value);
    if ((i & 31) === 0) {
      const s = "foo=" + i + " bar=" + (i + 1);
      const replaced = s.replace(re, "$2:$1");
      acc.add(replaced.length);
      const parsed = JSON.parse(JSON.stringify({ id, tags: [k, "ok"] }));
      acc.add(parsed.tags.length);
    }
    try {
      if ((i & 63) === 63) throw new Error("e");
    } catch (e) {
      acc.add(1);
    }
  }
  let uSum = 0;
  for (let i = 0; i < u16.length; i++) uSum += u16[i];
  return acc.value() + map.size + set.size + uSum;
}
`;
  // Compute deterministic expected value matching the TS workload above.
  let total = 0;
  const map = new Map();
  const set = new Set();
  const re = /([a-z]+)=(\d+)/g;
  const u16 = new Uint16Array(64);
  for (let i = 0; i < 250; i++) {
    const k = 'k' + (i & 15);
    map.set(k, (map.get(k) ?? 0) + i);
    set.add(i & 31);
    u16[i & 63] = (i * 7) & 0xffff;
    total += i + ((i & 7) + 2);
    if ((i & 31) === 0) {
      const s = 'foo=' + i + ' bar=' + (i + 1);
      total += s.replace(re, '$2:$1').length + 2;
    }
    if ((i & 63) === 63) total += 1;
  }
  let uSum = 0;
  for (let i = 0; i < u16.length; i++) uSum += u16[i];
  return {
    id: 'ts-es2024-mix',
    kind: 'exec',
    ts: true,
    src,
    expected: String(total + map.size + set.size + uSum),
  };
}

export function wrapTraining(w) {
  if (w.kind === 'boot') {
    return `${w.src}\nprint("OK " + benchMain());\n`;
  }
  const runs = w.id === 'j3-json-1m' || w.id === 'j7-u8-16m' ? 1 : 2;
  return `${w.src}
let _ans = 0;
for (let _r = 0; _r < ${runs}; _r++) _ans = benchMain();
print("OK " + _ans);
`;
}

export function hashFile(filePath) {
  return createHash('sha256').update(readFileSync(filePath)).digest('hex');
}

export function computeArtifactKey({ compilerHash, id, ext, flags, wrappedSource }) {
  return createHash('sha256')
    .update(JSON.stringify({ v: 1, compilerHash, id, ext, flags, wrappedSource }))
    .digest('hex');
}

export function ensureTrainingArtifact({ workDir, workload, compiler, compilerHash }) {
  const ext = workload.ts ? '.ts' : '.js';
  const srcPath = join(workDir, `${workload.id}${ext}`);
  const ibcPath = join(workDir, `${workload.id}.ibc`);
  const keyPath = join(workDir, `${workload.id}.key`);
  const wrappedSource = wrapTraining(workload);
  const flags = workload.ts ? ['--typescript'] : [];
  const expectedKey = computeArtifactKey({
    compilerHash,
    id: workload.id,
    ext,
    flags,
    wrappedSource,
  });

  if (
    existsSync(ibcPath) &&
    existsSync(keyPath) &&
    readFileSync(keyPath, 'utf8').trim() === expectedKey
  ) {
    return { ibcPath, key: expectedKey, cached: true };
  }

  rmSync(keyPath, { force: true });
  writeFileSync(srcPath, wrappedSource);
  const cArgs = [srcPath, '-o', ibcPath, ...flags];
  const c = spawnSync(compiler, cArgs, { encoding: 'utf8' });
  if (c.status !== 0) {
    rmSync(ibcPath, { force: true });
    throw new Error(`ibex3c failed on ${workload.id}: ${c.stderr || c.stdout}`);
  }
  writeFileSync(keyPath, `${expectedKey}\n`);
  return { ibcPath, key: expectedKey, cached: false };
}

export function runTraining({ bin, compiler, cacheDir = null, realAppsDir = null, workloads = null, quiet = false }) {
  if (!existsSync(bin)) {
    throw new Error(`pgo-train: ibex3 binary not found: ${bin}`);
  }
  if (!existsSync(compiler)) {
    throw new Error(`pgo-train: ibex3c binary not found: ${compiler}`);
  }

  const ownsCache = !cacheDir;
  const workDir = cacheDir || mkdtempSync(join(tmpdir(), 'ibex3-pgo-train-'));
  mkdirSync(workDir, { recursive: true });

  const selected = workloads ?? [...allWorkloads(), tsFeatureMixWorkload()];
  const compilerHash = hashFile(compiler);
  const t0 = Date.now();
  let runsExecuted = 0;
  let cacheHits = 0;
  let compiled = 0;

  try {
    for (const w of selected) {
      const { ibcPath, cached } = ensureTrainingArtifact({
        workDir,
        workload: w,
        compiler,
        compilerHash,
      });
      if (cached) cacheHits++;
      else compiled++;

      const procs = w.kind === 'boot' ? 3 : 1;
      for (let p = 0; p < procs; p++) {
        const r = spawnSync(bin, [ibcPath], {
          encoding: 'utf8',
          maxBuffer: 16 * 1024 * 1024,
        });
        if (r.status !== 0) {
          throw new Error(`ibex3 failed on ${w.id} (exit ${r.status}): ${r.stderr}\n${r.stdout}`);
        }
        const okLine = (r.stdout || '').trim().split('\n').pop() ?? '';
        if (okLine !== `OK ${w.expected}`) {
          throw new Error(`wrong answer on ${w.id}: got "${okLine}", expected "OK ${w.expected}"`);
        }
        runsExecuted++;
      }
    }
    if (realAppsDir && existsSync(realAppsDir)) {
      const realAppNames = [
        'react-tsx-native',
        'react-dom-ssr',
        'edge-api-hono',
        'graphql-engine',
        'search-etl-minisearch',
        'css-linter-postcss',
        'prettier-format-js',
        'async-sse-pipeline',
        'protocols-msgpack-xml-csv',
        'spatial-delaunay-rbush',
      ];
      for (const appName of realAppNames) {
        const appIbc = join(realAppsDir, `${appName}.ibc`);
        if (!existsSync(appIbc)) continue;
        const r = spawnSync(bin, [appIbc], {
          encoding: 'utf8',
          maxBuffer: 16 * 1024 * 1024,
        });
        if (r.status !== 0) {
          throw new Error(`ibex3 failed on real-app ${appName} (exit ${r.status}): ${r.stderr}`);
        }
        runsExecuted++;
      }
    }
  } finally {
    if (ownsCache) {
      rmSync(workDir, { recursive: true, force: true });
    }
  }

  const elapsedSec = ((Date.now() - t0) / 1000).toFixed(2);
  if (!quiet) {
    console.log(
      `pgo-train: completed ${selected.length} workloads (${runsExecuted} runs, ${compiled} compiled, ${cacheHits} cached) in ${elapsedSec}s`,
    );
  }
  return { workloads: selected.length, runsExecuted, compiled, cacheHits };
}

function main() {
  const opts = parseArgs(process.argv.slice(2));
  try {
    runTraining(opts);
  } catch (err) {
    console.error(err.message);
    process.exit(1);
  }
}

if (import.meta.main) {
  main();
}
