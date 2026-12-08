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
 *   node bench/pgo-train.mjs --bin <ibex3> [--compiler <ibex3c>] [--cache-dir <dir>] [--real-apps] [--real-apps-dir <dir>]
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
    realAppsDir: process.env.IBEX_PGO_REAL_APPS_DIR
      ? resolve(process.env.IBEX_PGO_REAL_APPS_DIR)
      : null,
    quiet: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--bin') opts.bin = resolve(argv[++i]);
    else if (a === '--compiler') opts.compiler = resolve(argv[++i]);
    else if (a === '--cache-dir') opts.cacheDir = resolve(argv[++i]);
    else if (a === '--real-apps') {
      opts.realAppsDir = opts.realAppsDir || join(homedir(), '.cache', 'ibex3-real-apps', 'work');
    } else if (a === '--real-apps-dir') {
      opts.realAppsDir = resolve(argv[++i]);
    } else if (a === '--quiet') opts.quiet = true;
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

function realWorldHotPathsWorkload() {
  const src = `"use strict";
function benchMain() {
  let acc = 0;
  // 1. Recursive-descent style switch + charCodeAt + polymorphic shapes
  const text = "function foo(a, b) { return a + b * 2; } const x = 'hello world'; ";
  const shapes = [
    { a: 1, b: 2 },
    { b: 3, a: 4, c: 5 },
    { c: 6, b: 7, a: 8, d: 9 },
    { d: 1, c: 2, b: 3, a: 4, e: 5 },
    { e: 2, d: 3, c: 4, b: 5, a: 6, f: 7 },
    { f: 1, e: 2, d: 3, c: 4, b: 5, a: 6, g: 7 },
  ];
  for (let round = 0; round < 30; round++) {
    for (let i = 0; i < text.length; i++) {
      const ch = text.charCodeAt(i);
      switch (ch) {
        case 32: case 9: acc += 1; break;
        case 40: case 41: case 123: case 125: acc += 2; break;
        case 43: case 42: case 61: acc += 3; break;
        default: acc += (ch >= 97 && ch <= 122) ? 4 : 5; break;
      }
    }
    for (let s = 0; s < shapes.length; s++) acc += shapes[s].a + shapes[s].b;
  }
  // 2. Bound getters + Function.prototype.call.bind(hasOwnProperty)
  function accessProp(k) { return this[k]; }
  const mod = { x: 11, y: 22, z: 33 };
  const ns = {};
  for (const k of ["x", "y", "z"]) {
    Object.defineProperty(ns, k, { get: accessProp.bind(mod, k), enumerable: true });
  }
  const hasOwn = Function.prototype.bind.call(Function.prototype.call, Object.prototype.hasOwnProperty);
  for (let i = 0; i < 400; i++) {
    acc += ns.x + ns.y + ns.z + (hasOwn(mod, "x") ? 1 : 0);
  }
  // 3. RegExp test/match + split(/\\s+/) + split('||') + Array map/filter/reduce
  const reWs = /\\s+/;
  const reTag = /[<>\"'&]/;
  const reDig = /^\\d+$/;
  const lines = "1.2.3 || 4.5.6 || 7.8.9".split("||");
  for (let i = 0; i < 150; i++) {
    const parts = "  alpha   beta   gamma  ".trim().split(reWs);
    const mapped = parts.map((p) => p.length).filter((n) => n > 4);
    acc += mapped.reduce((a, b) => a + b, 0) + lines.length;
    if (reTag.test("plain_text_no_html")) acc += 1;
    if ("abc".match(reDig) === null) acc += 1;
  }
  // 4. ES6 class inheritance (super() + super.method()) + Map/Set
  class Base {
    constructor(v) { this.v = v; }
    calc(x) { return this.v + x; }
  }
  class Sub extends Base {
    constructor(v, k) { super(v); this.k = k; }
    calc(x) { return super.calc(x) + this.k; }
  }
  const m = new Map();
  const st = new Set();
  for (let i = 0; i < 200; i++) {
    const obj = new Sub(i, i & 7);
    acc += obj.calc(3);
    const k = "key_" + (i & 31);
    m.set(k, i);
    acc += m.get(k);
    if ((i & 3) === 0) m.delete(k);
    st.add(i & 63);
    if ((i & 7) === 0) st.delete(i & 63);
  }
  return acc + m.size + st.size;
}
`;
  return {
    id: 'realworld-hotpaths',
    kind: 'exec',
    src,
    expected: '78030',
  };
}

function wave19CodecRegexKeysWorkload() {
  const src = `"use strict";
function benchMain() {
  let acc = 0;
  // 1. Bitstream codec / SHA-style shift-mask + TypedArray + var loops
  const u8 = new Uint8Array(512);
  const u16 = new Uint16Array(512);
  for (var i = 0; i < 512; ++i) {
    u8[i] = (i * 37 + 13) & 255;
    u16[i] = ((i << 5) ^ (i >> 2) ^ (i * 257)) & 0x7fff;
  }
  let bits = 0x12345678;
  for (var round = 0; round < 20; ++round) {
    for (var i = 0; i < 512; ++i) {
      bits = ((bits << 3) | (bits >>> 29)) ^ u16[i];
      const sym = (bits & 0x1ff) + (u8[i] >> 1);
      acc = (acc + (sym & 0x3ff)) | 0;
    }
  }
  // 2. Anchored capture-group regex matching + replace(re, fn)
  const reComp = /^([<>]?=?)\\s*(?:v)?(\\d+)\\.(\\d+)\\.(\\d+)(?:-([0-9a-z.-]+))?$/;
  const reCaret = /^\\^\\s*(\\d+)\\.(\\d+)\\.(\\d+)$/;
  const samples = [">= 1.2.3", "<= 2.10.4-alpha.1", "^ 3.4.5", "not-a-semver", "v0.9.12"];
  for (let r = 0; r < 120; r++) {
    for (let i = 0; i < samples.length; i++) {
      const s = samples[i];
      const m = s.match(reComp);
      if (m !== null) acc += m[2].length + m[3].length + m[4].length;
      const rep = s.replace(reCaret, (_, a, b, c) => a + ":" + b + ":" + c);
      acc += rep.length;
    }
  }
  // 3. Object.keys (12-key object + dense arrays) + hasOwnProperty + CallProp1 + JStrictEqI8
  const o12 = {};
  for (let i = 0; i < 12; i++) o12["k" + i] = i + 1;
  const arr = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  const empty = {};
  const has = Object.prototype.hasOwnProperty;
  const dict = {
    get(k) { return k === 0 ? 1 : (k !== 5 ? k + 2 : 99); }
  };
  for (let r = 0; r < 200; r++) {
    const ks = Object.keys(o12);
    const aks = Object.keys(arr);
    acc += ks.length + aks.length;
    acc += has.call(empty, "k0") ? 1 : 0;
    acc += has.call(o12, "k5") ? 1 : 0;
    for (let j = 0; j < 8; j++) acc += dict.get(j);
  }
  return acc;
}
`;
  return {
    id: 'wave19-codec-regex-keys',
    kind: 'exec',
    src,
    expected: '3330920',
  };
}

function wave21HotPathsWorkload() {
  const src = `
class SubMap extends Map {
  bump(k, v) { const prev = this.get(k) || 0; this.set(k, prev + v); return prev + v; }
}
function benchMain() {
  let acc = 0;
  // 1. OP_CALL_PROP1/2 (charCodeAt, slice, Map subclass, TypedArray.fill(byte))
  const text = "function return const class import export default switch while break continue ";
  const kw = /^(?:break|case|catch|continue|default|do|else|export|finally|for|function|if|import|in|new|return|switch|this|throw|try|typeof|var|void|while|const|class|extends|super)$/;
  const words = ["break", "foo", "return", "bar", "const", "baz", "function", "qux", "class", "alpha"];
  const sm = new SubMap();
  const u8 = new Uint8Array(64);
  for (let r = 0; r < 200; r++) {
    u8.fill((r & 31) + 1);
    acc += u8[0] + u8[63];
    for (let i = 0; i < text.length; i++) acc += text.charCodeAt(i);
    for (let i = 0; i < words.length; i++) {
      const w = words[i];
      if (kw.test(w)) acc += sm.bump(w, w.length);
    }
    acc += text.slice(0, 8).length;
  }

  // 2. Proxy get/set trampoline (inline & overflow handler slots)
  const target = { a: 1, b: 2, c: 3 };
  const handler = {
    h0: 0, h1: 1, h2: 2, h3: 3, h4: 4,
    get(t, p) { return t[p]; },
    set(t, p, v) { t[p] = v; return true; },
  };
  const px = new Proxy(target, handler);
  for (let i = 0; i < 400; i++) {
    px.a = px.a + 1;
    px.b = px.b + (i & 3);
    acc += px.a + px.b;
  }

  // 3. C Array HOF trampoline + Array.prototype.sort (comparator & default ASCII)
  const items = [];
  for (let i = 0; i < 64; i++) items.push({ id: i, score: ((i * 37) % 61) + 1 });
  const cmp = (a, b) => b.score - a.score;
  const mul = (o) => o.score * 2;
  const filt = (o) => o.score > 20;
  const sum = (a, x) => a + x;
  for (let r = 0; r < 40; r++) {
    const copy = items.slice();
    copy.sort(cmp);
    acc += copy[0].score + copy[63].score;
    acc += copy.filter(filt).map(mul).reduce(sum, 0);
    const strs = ["delta", "alpha", "charlie", "bravo", "echo", "foxtrot"];
    strs.sort();
    acc += strs[0].charCodeAt(0);
  }
  return acc;
}
`;
  return {
    id: 'wave21-hot-paths',
    kind: 'exec',
    src,
    expected: '2464388',
  };
}

function wave22HotPathsWorkload() {
  const src = `
class AccMap22 extends Map {
  add(k, v) { this.set(k, (this.get(k) || 0) + v); }
}
function* genPairs(n) {
  yield n;
  yield n + 1;
}
function benchMain() {
  let acc = 0;

  // 1. MiniSearch-style bool ToNumber (+diff), 3-arg Math.min/max, str[i] indexing
  const qa = "javascript_engine_fuzzy";
  const qb = "typescript_engine_fast";
  const row = new Int32Array(qb.length + 1);
  for (let round = 0; round < 30; round++) {
    for (let j = 0; j <= qb.length; j++) row[j] = j;
    for (let i = 0; i < qa.length; i++) {
      let prev = row[0];
      row[0] = i + 1;
      const ca = qa[i];
      for (let j = 0; j < qb.length; j++) {
        const diff = ca !== qb[j];
        const next = Math.min(prev + +diff, row[j + 1] + 1, row[j] + 1);
        prev = row[j + 1];
        row[j + 1] = next;
      }
    }
    acc += Math.max(row[qb.length], 1, 2);
  }

  // 2. DataView FLAG_DATAVIEW ArrayBuffer.isView + DataView reads/writes + plain objects
  const ab = new ArrayBuffer(256);
  const dv = new DataView(ab);
  const u8 = new Uint8Array(ab);
  const plainObj = { a: 1, b: 2, c: 3 };
  for (let i = 0; i < 64; i++) {
    dv.setFloat64((i & 31) * 8, i * 1.25, true);
    if (ArrayBuffer.isView(dv) && ArrayBuffer.isView(u8) && !ArrayBuffer.isView(plainObj)) {
      acc += dv.getUint32((i & 31) * 8, true) & 255;
    }
  }

  // 3. C ObjectRest(407) + guarded Array.reduce/map/filter inlining
  const propsList = [];
  for (let i = 0; i < 16; i++) propsList.push({ id: i, key: "k" + i, a: i + 1, b: i + 2, c: i + 3 });
  for (let r = 0; r < 60; r++) {
    for (let i = 0; i < propsList.length; i++) {
      const { id, key, ...rest } = propsList[i];
      acc += id + key.length + rest.a + rest.b + rest.c;
    }
  }
  const nums = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
  for (let r = 0; r < 80; r++) {
    acc += nums.reduce((s, x) => s + x, 0);
  }

  // 4. Extensible-dict PIC_ABSENT + Map subclass [Symbol.iterator] mega_get
  const dict = Object.create(null);
  dict.alpha = 10;
  dict.beta = 20;
  const am = new AccMap22();
  am.add("x", 3);
  am.add("y", 7);
  const probes = ["alpha", "gamma", "beta", "delta", "epsilon"];
  for (let r = 0; r < 80; r++) {
    for (let i = 0; i < probes.length; i++) {
      const v = dict[probes[i]];
      if (v !== undefined) acc += v;
    }
    for (const [, v] of am) acc += v;
  }

  // 5. Pure-C SetGeneratorProto(503) + i16 PutByVal/GetByVal on plain Object
  const idxObj = {};
  for (let i = 0; i < 60; i++) {
    for (const v of genPairs(i)) acc += v;
    idxObj[i] = i * 3;
    acc += idxObj[i];
  }

  // 6. Float64Array / Int32Array geometry kernel (Delaunay/RBush style)
  const coords = new Float64Array(256);
  for (let i = 0; i < 256; i++) coords[i] = (i * 17.25) % 100.0;
  let gSum = 0.0;
  for (let r = 0; r < 30; r++) {
    for (let i = 0; i < 252; i += 2) {
      const ax = coords[i], ay = coords[i + 1];
      const bx = coords[i + 2], by = coords[i + 3];
      const dx = bx - ax, dy = by - ay;
      gSum += dx * dx + dy * dy;
    }
  }
  acc += Math.floor(gSum) & 0xffff;

  // 7. Pure-C PromiseResolve (BoundCallback tag=4) + AwaitPromiseThen plain-object staging
  let pCount = 0;
  for (let i = 0; i < 120; i++) {
    const p = new Promise((resolve) => resolve({ v: i }));
    p.then((o) => { pCount += o.v; });
  }
  acc += pCount; // synchronous check; microtasks drain cleanly on module completion

  // 8. Wave 24: CopyDataProperties(574) + Object.assign overflow + Boolean/Symbol/Closure PICs + Map.entries()
  const w24Eight = { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8 };
  const w24Sym = Symbol.for("pgo.w24");
  const w24Map = new Map([["a", 1], ["b", 2], ["c", 3]]);
  for (let i = 0; i < 300; i++) {
    const o1 = Object.assign({}, w24Eight, { h: i & 7 });
    const o2 = { ...w24Eight, ...(i % 2 === 0 && { z: 1 }), ...false };
    acc += o1.a + o1.h + o2.e + (o2.z || 0);
    if ((i % 2 === 0).then === undefined) acc += 1;
    if (w24Sym.defaultProps === undefined) acc += 1;
  }
  for (let i = 0; i < 100; i++) {
    for (const [k, v] of w24Map.entries()) acc += k.length + Math.abs(v + 1);
  }

  return acc;
}
`;
  return {
    id: 'wave22-hot-paths',
    kind: 'exec',
    src,
    expected: '82688',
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

export function runTraining({
  bin,
  compiler,
  cacheDir = null,
  realAppsDir = null,
  workloads = null,
  quiet = false,
}) {
  if (!existsSync(bin)) {
    throw new Error(`pgo-train: ibex3 binary not found: ${bin}`);
  }
  if (!existsSync(compiler)) {
    throw new Error(`pgo-train: ibex3c binary not found: ${compiler}`);
  }

  const ownsCache = !cacheDir;
  const workDir = cacheDir || mkdtempSync(join(tmpdir(), 'ibex3-pgo-train-'));
  mkdirSync(workDir, { recursive: true });

  const selected = workloads ?? [
    ...allWorkloads(),
    tsFeatureMixWorkload(),
    realWorldHotPathsWorkload(),
    wave19CodecRegexKeysWorkload(),
    wave21HotPathsWorkload(),
    wave22HotPathsWorkload(),
  ];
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
