#!/usr/bin/env node
// Track 1: 4-Oracle Differential JS Grammar Fuzzer for ibex3
// Oracles:
//   1. Node.js (V8, ES2024 ground truth)
//   2. ibex3 interpreter
//   3. ibex3 interpreter + IBEX_GC_STRESS=1 (detects missing GC roots)
//   4. ibex3 AOT + UBSan (sampled; detects AOT miscompilation & C UB)
//
// Usage:
//   node scripts/fuzz-diff.mjs --iters 2000 --workers 32 --aot-every 10 --seed 1 --out-dir /tmp/fuzz-diff-out

import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';

const ROOT = resolve(import.meta.dirname, '..');
const IBEX3_BIN = join(ROOT, 'target/release/ibex3');
const IBEX3C_BIN = join(ROOT, 'target/release/ibex3c');

function parseArgs(argv) {
  const opts = {
    iters: 500,
    workers: 8,
    seed: 0x5eed1234,
    aotEvery: 10,
    timeoutMs: 3000,
    outDir: join(tmpdir(), 'ibex3-fuzz-diff'),
  };
  for (let i = 2; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--iters') opts.iters = Number(argv[++i]);
    else if (a === '--workers') opts.workers = Number(argv[++i]);
    else if (a === '--seed') opts.seed = Number(argv[++i]) >>> 0;
    else if (a === '--aot-every') opts.aotEvery = Number(argv[++i]);
    else if (a === '--timeout') opts.timeoutMs = Number(argv[++i]);
    else if (a === '--out-dir') opts.outDir = resolve(argv[++i]);
  }
  return opts;
}

class Rng {
  constructor(seed) {
    this.s = (seed >>> 0) || 0x9e3779b9;
  }
  u32() {
    let x = this.s;
    x ^= x << 13;
    x ^= x >>> 17;
    x ^= x << 5;
    this.s = x >>> 0;
    return this.s;
  }
  int(n) {
    return n <= 0 ? 0 : this.u32() % n;
  }
  bool(p = 0.5) {
    return (this.u32() / 0x100000000) < p;
  }
  pick(arr) {
    return arr[this.int(arr.length)];
  }
}

// ---------- Structured Adversarial ES2024 Program Generator ----------

const HARNESS_PRELUDE = `"use strict";
const __log = [];
function __rec(tag, v) {
  try {
    if (v === undefined) __log.push(tag + ":undef");
    else if (v === null) __log.push(tag + ":null");
    else if (typeof v === "number") __log.push(tag + ":" + (Object.is(v, -0) ? "-0" : String(v)));
    else if (typeof v === "bigint") __log.push(tag + ":" + v.toString() + "n");
    else if (typeof v === "symbol") __log.push(tag + ":" + String(v));
    else if (typeof v === "string") __log.push(tag + ":" + JSON.stringify(v));
    else if (typeof v === "boolean") __log.push(tag + ":" + v);
    else if (Array.isArray(v)) __log.push(tag + ":A" + v.length + ":" + v.map(x => typeof x === "bigint" ? x + "n" : String(x)).join(","));
    else __log.push(tag + ":" + typeof v + ":" + Object.prototype.toString.call(v));
  } catch (e) {
    __log.push(tag + ":REC_ERR:" + (e && e.name ? e.name : typeof e));
  }
}
function __try(tag, fn) {
  try { __rec(tag, fn()); }
  catch (e) { __log.push(tag + ":THROW:" + (e && e.name ? e.name : typeof e)); }
}
function __gcNoise(n) {
  let a = [];
  for (let i = 0; i < n; i++) a.push({ i, s: "x" + i });
  return a.length;
}
`;

function genHostileCoerce(rng, kind) {
  const act = rng.int(5);
  const side =
    act === 0 ? '__gcNoise(12);' :
    act === 1 ? 'throw new RangeError("h");' :
    act === 2 ? 'throw new TypeError("t");' :
    act === 3 ? '__gcNoise(4);' :
    '';
  if (kind === 'num') {
    const val = rng.pick(['0', '1', '2', '-1', '3', 'NaN', 'Infinity', '"2"']);
    return `{ valueOf() { ${side} return ${val}; } }`;
  }
  const str = rng.pick(['"0"', '"1"', '"a"', '"b"', '"length"', '"lastIndex"', '"k"']);
  return `{ toString() { ${side} return ${str}; } }`;
}

function genArrayScenario(rng, id) {
  const recvKind = rng.int(6);
  const setup =
    recvKind === 0 ? `const a${id} = [1, 2, 3, 4];` :
    recvKind === 1 ? `const a${id} = [1, , 3, , 5];` :
    recvKind === 2 ? `const a${id} = [10, 20, 30]; Object.defineProperty(a${id}, 1, { get() { __gcNoise(6); return 99; }, set(v) { __rec("s${id}", v); }, configurable: true });` :
    recvKind === 3 ? `const a${id} = Object.freeze([7, 8, 9]);` :
    recvKind === 4 ? `const a${id} = { length: 4, 0: "a", 1: "b", 3: "d" };` :
    `const a${id} = ${rng.pick(['"abcd"', '42', 'true'])};`;

  const meth = rng.pick([
    'push', 'pop', 'shift', 'unshift', 'slice', 'splice', 'concat', 'flat',
    'flatMap', 'indexOf', 'lastIndexOf', 'includes', 'at', 'copyWithin',
    'fill', 'sort', 'toSorted', 'toReversed', 'join', 'some', 'every', 'filter', 'map', 'reduce',
  ]);
  const hNum = genHostileCoerce(rng, 'num');
  const hNum2 = genHostileCoerce(rng, 'num');
  let call;
  if (['push', 'unshift'].includes(meth)) call = `Array.prototype.${meth}.call(a${id}, "x", ${hNum})`;
  else if (['pop', 'shift', 'toReversed'].includes(meth)) call = `Array.prototype.${meth}.call(a${id})`;
  else if (['slice', 'splice', 'copyWithin'].includes(meth)) call = `Array.prototype.${meth}.call(a${id}, ${hNum}, ${hNum2})`;
  else if (meth === 'fill') call = `Array.prototype.fill.call(a${id}, "z", ${hNum}, ${hNum2})`;
  else if (['indexOf', 'lastIndexOf', 'includes'].includes(meth)) call = `Array.prototype.${meth}.call(a${id}, ${rng.pick(['2', '"b"', '99', 'undefined'])}, ${hNum})`;
  else if (meth === 'at') call = `Array.prototype.at.call(a${id}, ${hNum})`;
  else if (meth === 'flat') call = `Array.prototype.flat.call(a${id}, ${hNum})`;
  else if (meth === 'concat') call = `Array.prototype.concat.call(a${id}, [100, 200])`;
  else if (meth === 'join') call = `Array.prototype.join.call(a${id}, ${genHostileCoerce(rng, 'str')})`;
  else if (['sort', 'toSorted'].includes(meth)) call = `Array.prototype.${meth}.call(a${id}, (x, y) => { __gcNoise(3); return String(x) < String(y) ? -1 : String(x) > String(y) ? 1 : 0; })`;
  else if (meth === 'flatMap') call = `Array.prototype.flatMap.call(a${id}, (v, i) => { __gcNoise(3); return [v, i]; })`;
  else if (meth === 'reduce') call = `Array.prototype.reduce.call(a${id}, (acc, v) => { __gcNoise(2); return String(acc) + ":" + String(v); }, "0")`;
  else call = `Array.prototype.${meth}.call(a${id}, (v, i) => { __gcNoise(2); return i % 2 === 0; })`;

  return `${setup}
__try("arr${id}", () => ${call});
__try("arr${id}_set", () => { a${id}[${rng.pick(['0', '1', '2'])}] = 77; return a${id}[1]; });
__try("arr${id}_len", () => a${id}.length);`;
}

function genArrayFromGroupBy(rng, id) {
  const customCtor = rng.bool(0.5);
  const throwInMap = rng.bool(0.2);
  return `__try("af${id}", () => {
  let n = 0;
  const it = { [Symbol.iterator]() {
    let i = 0;
    const xs = ["p", "q", "r", "s"];
    return {
      next() { __gcNoise(4); return i < xs.length ? { value: xs[i++], done: false } : { value: undefined, done: true }; },
      return() { n++; return { done: true }; }
    };
  }};
  function C${id}() { this.k = "c"; }
  const out = ${customCtor ? `Array.from.call(C${id}, it,` : 'Array.from(it,'} (v, i) => {
    __gcNoise(4);
    ${throwInMap ? 'if (i === 2) throw new TypeError("map");' : ''}
    return v + i;
  });
  return [n, out.length, out[0], out[1], out.k || ""];
});
__try("gb${id}", () => {
  const m = Map.groupBy("abcde", (c, i) => { __gcNoise(3); return i % 2; });
  const o = Object.groupBy([1, 2, 3, 4], (x) => { __gcNoise(3); return x % 2 === 0 ? "e" : "o"; });
  return [m.get(0).join(""), m.get(1).join(""), o.e.join(""), o.o.join("")];
});`;
}

function genDescriptorAndByVal(rng, id) {
  const hKey1 = genHostileCoerce(rng, 'str');
  const hKey2 = genHostileCoerce(rng, 'str');
  return `__try("desc${id}", () => {
  const o = { a: 1, b: 2 };
  const arr = [10, 20, 30];
  Object.defineProperty(arr, 0, { value: 10, writable: ${rng.bool()}, configurable: true });
  const d1 = Object.getOwnPropertyDescriptor(o, ${hKey1});
  const d2 = Object.getOwnPropertyDescriptor(arr, ${hKey2});
  const d3 = Object.getOwnPropertyDescriptor(/abc/g, ${genHostileCoerce(rng, 'str')});
  return [d1 ? d1.value : -1, d2 ? d2.value : -1, d3 ? d3.value : -1];
});
__try("bv${id}", () => {
  const o = { a: 11, b: 22, "0": 33, "1": 44 };
  const v1 = o[${genHostileCoerce(rng, 'str')}];
  o[${genHostileCoerce(rng, 'str')}] = 55;
  return [v1, o.a, o.b, o[0], o[1]];
});`;
}

function genGeneratorScenario(rng, id) {
  const isAsync = rng.bool(0.5);
  const badProto = rng.bool(0.4);
  if (!isAsync) {
    return `__try("gen${id}", () => {
  function* g(x) {
    try {
      __gcNoise(5);
      const a = yield x + 1;
      yield* [a || 10, x + 2];
      return 99;
    } finally {
      __rec("gf${id}", 1);
    }
  }
  ${badProto ? 'g.prototype = 123;' : ''}
  const it = g(5);
  const pOk = Object.getPrototypeOf(it) === (${badProto ? 'Object.getPrototypeOf((function*(){})())' : 'g.prototype'});
  const r1 = it.next();
  const r2 = it.next(42);
  const r3 = ${rng.bool(0.5) ? 'it.return(7)' : 'it.next()'};
  return [pOk, r1.value, r2.value, r3.value, r3.done];
});`;
  }
  return `__try("agen${id}", () => {
  async function* ag() { __gcNoise(5); yield 1; yield 2; }
  ${badProto ? 'ag.prototype = null;' : ''}
  const it = ag();
  return Object.getPrototypeOf(it) === (${badProto ? 'Object.getPrototypeOf((async function*(){})())' : 'ag.prototype'});
});`;
}

function genClassAndShapeScenario(rng, id) {
  const hKey = genHostileCoerce(rng, 'str');
  const propCount = 4 + rng.int(12);
  let adds = '';
  for (let i = 0; i < propCount; i++) adds += `o.p${i} = ${i}; `;
  return `__try("cls${id}", () => {
  class Base {
    #secret = 10;
    constructor(v) { this.v = v; this.nt = new.target === Sub; }
    read() { return this.#secret + this.v; }
  }
  class Sub extends Base {
    [${hKey}]() { __gcNoise(4); return super.read() * 2; }
  }
  const s = new Sub(5);
  const o = {};
  ${adds}
  delete o.p1;
  o.p1 = 999;
  const ks = [];
  for (const k in o) ks.push(k);
  return [s.nt, s.read(), typeof s.a, ks.length, o.p1];
});`;
}

function genProxyScenario(rng, id) {
  const revokeMid = rng.bool(0.4);
  const trapThrows = rng.bool(0.25);
  return `__try("prx${id}", () => {
  const target = { a: 1, b: 2 };
  const log = [];
  const { proxy, revoke } = Proxy.revocable(target, {
    get(t, p, r) {
      __gcNoise(4);
      log.push("g:" + String(p));
      ${trapThrows ? 'if (p === "b") throw new RangeError("tr");' : ''}
      return Reflect.get(t, p, r);
    },
    set(t, p, v, r) {
      __gcNoise(4);
      log.push("s:" + String(p));
      return Reflect.set(t, p, v, r);
    },
    has(t, p) { log.push("h:" + String(p)); return p in t; },
    ownKeys(t) { log.push("k"); return Reflect.ownKeys(t); }
  });
  const a = proxy.a;
  proxy.c = 3;
  ${revokeMid ? 'revoke();' : ''}
  const b = proxy.b;
  const hasC = "c" in proxy;
  const ks = Object.keys(proxy);
  return [a, b, hasC, ks.join(","), log.join("|")];
});`;
}

function genTypedArrayScenario(rng, id) {
  const isBig = rng.bool(0.5);
  if (isBig) {
    return `__try("ta${id}", () => {
  const a = new BigInt64Array([1n, -2n, 3n, 4n, 0n]);
  const b = new BigUint64Array([0n, 5n, 10n]);
  a.sort();
  const s = a.subarray(1, 4).join(":");
  return [s, b.join(${genHostileCoerce(rng, 'str')})];
});`;
  }
  return `__try("ta${id}", () => {
  const buf = new ArrayBuffer(16);
  const dv = new DataView(buf);
  dv.setInt32(0, 0x12345678, false);
  dv.setFloat64(8, -3.5, true);
  const u = new Uint8ClampedArray([255, 300, -5, 2.5, 3.5]);
  const f = new Float64Array([NaN, -0, 0, 5, -2]);
  f.sort();
  return [dv.getInt32(0, false), dv.getFloat64(8, true), u.join(","), f.subarray(0, 4).join(",")];
});`;
}

function genRegExpScenario(rng, id) {
  const pat = rng.pick([
    '/(?:a|ab)(c)?/g',
    '/([a-z]+)-(\\d+)/gi',
    '/(?<=\\w)\\d+/g',
    '/(?!\\db)/gm',
    '/^foo$/gm',
    '/[\\u{1F600}-\\u{1F64F}]/gu',
    '/a+/y',
    '/(a*)b\\1/',
  ]);
  const inp = rng.pick([
    '"abc-12 def-34"',
    '"foo\\nbar\\nfoo"',
    '"1_0caZ02\\nX"',
    '"😀a😃b"',
    '"aaabaaa"',
  ]);
  return `__try("re${id}", () => {
  const r = ${pat};
  const m1 = r.exec(${inp});
  const m2 = r.exec(${inp});
  const t = /[a-z]/.test(${rng.bool(0.4) ? genHostileCoerce(rng, 'str') : inp});
  const rep = ${inp}.replace(${pat}, (m) => { __gcNoise(3); return "[" + m + "]"; });
  return [m1 ? m1[0] + "@" + m1.index : "null", m2 ? m2[0] + "@" + m2.index : "null", r.lastIndex, t, rep];
});`;
}

function genJsonScenario(rng, id) {
  const useReviver = rng.bool(0.6);
  return `__try("json${id}", () => {
  const raw = '{"a":[1,2,{"b":"hi\\u0021","c":true,"d":null}],"e":-0,"f":3.5}';
  const parsed = JSON.parse(raw${useReviver ? ', function(k, v) { __gcNoise(3); if (k === "b") return v + "!"; if (k === "c") return undefined; return v; }' : ''});
  const obj = { x: parsed, toJSON() { __gcNoise(3); return { ok: this.x.a.length, e: this.x.e }; } };
  const s = JSON.stringify(obj, (k, v) => { __gcNoise(2); return typeof v === "number" ? v + 1 : v; }, 1);
  return [s.length, s];
});`;
}

function genTryFinallyAndClosures(rng, id) {
  const throwInFinally = rng.bool(0.4);
  return `__try("tf${id}", () => {
  const fns = [];
  for (let i = 0; i < 6; i++) {
    fns.push(() => { __gcNoise(2); return i * i; });
  }
  let state = "";
  try {
    state += "T";
    throw new TypeError("inner");
  } catch (e) {
    state += "C:" + e.name;
    if (${rng.bool(0.5)}) throw new RangeError("rethrow");
  } finally {
    __gcNoise(6);
    state += "F";
    ${throwInFinally ? 'throw new URIError("fin");' : ''}
  }
  return [state, fns.map(f => f()).join(",")];
});`;
}

function genCollectionsAndStrings(rng, id) {
  return `__try("col${id}", () => {
  const m = new Map();
  const s = new Set();
  const wm = new WeakMap();
  const k1 = { id: 1 }, k2 = { id: 2 };
  m.set(-0, "zero"); m.set(NaN, "nan"); m.set(k1, "k1");
  s.add(-0); s.add(+0); s.add(NaN); s.add(NaN);
  wm.set(k1, [1, 2, 3]); wm.set(k2, "val2");
  __gcNoise(20);
  const str = ("  hello-😀-world  ").slice(1, 16).trim().replaceAll("-", "_");
  return [m.get(0), m.get(NaN), m.get(k1), s.size, wm.get(k1).length, wm.get(k2), str, str.length];
});`;
}

const GENERATORS = [
  genArrayScenario,
  genArrayFromGroupBy,
  genDescriptorAndByVal,
  genGeneratorScenario,
  genClassAndShapeScenario,
  genProxyScenario,
  genTypedArrayScenario,
  genRegExpScenario,
  genJsonScenario,
  genTryFinallyAndClosures,
  genCollectionsAndStrings,
];

function generateProgram(seed) {
  const rng = new Rng(seed);
  const count = 3 + rng.int(4); // 3..6 composed scenarios per program
  const parts = [HARNESS_PRELUDE];
  for (let i = 0; i < count; i++) {
    const gen = rng.pick(GENERATORS);
    parts.push(gen(rng, i));
  }
  parts.push('console.log(__log.join("\\n"));');
  return parts.join('\n');
}

// ---------- Oracle Execution ----------

function runCmd(cmd, args, env, timeoutMs) {
  const res = spawnSync(cmd, args, {
    env: { ...process.env, ...env },
    timeout: timeoutMs,
    encoding: 'utf8',
    maxBuffer: 2 * 1024 * 1024,
  });
  if (res.error && res.error.code === 'ETIMEDOUT') {
    return { status: 'timeout', stdout: '', stderr: 'timeout', code: -1, signal: null };
  }
  if (res.signal) {
    return { status: 'crash', stdout: res.stdout || '', stderr: res.stderr || '', code: -1, signal: res.signal };
  }
  if (res.status !== 0) {
    return { status: 'error', stdout: res.stdout || '', stderr: res.stderr || '', code: res.status, signal: null };
  }
  return { status: 'ok', stdout: (res.stdout || '').trim(), stderr: (res.stderr || '').trim(), code: 0, signal: null };
}

function runAotUbsan(jsPath, workDir, timeoutMs) {
  const binPath = join(workDir, 'prog_aot');
  const comp = runCmd(IBEX3C_BIN, ['--aot', '--ubsan', jsPath, '-o', binPath], {}, 20000);
  if (comp.status !== 'ok') {
    return { status: comp.status === 'crash' ? 'crash' : 'compile_error', stdout: '', stderr: comp.stderr, code: comp.code, signal: comp.signal };
  }
  return runCmd(binPath, [], { UBSAN_OPTIONS: 'print_stacktrace=1:halt_on_error=1' }, timeoutMs);
}

// ---------- Worker Loop ----------

if (!isMainThread) {
  const { workerId, startIter, endIter, baseSeed, aotEvery, timeoutMs, outDir, hasAotLib } = workerData;
  const workDir = mkdtempSync(join(tmpdir(), `ibex3-fdiff-w${workerId}-`));
  const jsPath = join(workDir, 'prog.js');
  const ibcPath = join(workDir, 'prog.ibc');
  const stats = { ran: 0, aotRan: 0, crashes: 0, gcDiverge: 0, aotDiverge: 0, v8Diverge: 0, findings: [] };

  try {
    for (let iter = startIter; iter < endIter; iter++) {
      const seed = (baseSeed ^ Math.imul(iter + 1, 2654435761)) >>> 0;
      const src = generateProgram(seed);
      writeFileSync(jsPath, src);

      // 1. Node 24 oracle
      const nodeRes = runCmd(process.execPath, [jsPath], {}, timeoutMs);
      if (nodeRes.status !== 'ok') continue; // skip programs where V8 itself errored/timed out

      // Compile once to .ibc for Interp + GC_STRESS
      const compRes = runCmd(IBEX3C_BIN, [jsPath, '-o', ibcPath], {}, timeoutMs);
      if (compRes.status !== 'ok') {
        stats.crashes++;
        const f = { kind: 'compile_fail', seed, iter, compRes, src };
        stats.findings.push(f);
        writeFileSync(join(outDir, `compile_fail_${seed}.js`), src);
        writeFileSync(join(outDir, `compile_fail_${seed}.json`), JSON.stringify(f, null, 2));
        continue;
      }

      // 2. ibex3 Interp
      const interpRes = runCmd(IBEX3_BIN, [ibcPath], {}, timeoutMs);
      stats.ran++;

      if (interpRes.status === 'crash' || interpRes.status === 'timeout' || interpRes.status === 'error') {
        stats.crashes++;
        const f = { kind: `interp_${interpRes.status}`, seed, iter, nodeRes, interpRes };
        stats.findings.push(f);
        writeFileSync(join(outDir, `interp_${interpRes.status}_${seed}.js`), src);
        writeFileSync(join(outDir, `interp_${interpRes.status}_${seed}.json`), JSON.stringify(f, null, 2));
        continue;
      }

      // 3. ibex3 Interp + IBEX_GC_STRESS=1
      const gcRes = runCmd(IBEX3_BIN, [ibcPath], { IBEX_GC_STRESS: '1' }, timeoutMs * 2);
      if (gcRes.status !== 'ok' || gcRes.stdout !== interpRes.stdout) {
        stats.gcDiverge++;
        const f = { kind: `gc_stress_${gcRes.status}`, seed, iter, interpRes, gcRes };
        stats.findings.push(f);
        writeFileSync(join(outDir, `gc_stress_${seed}.js`), src);
        writeFileSync(join(outDir, `gc_stress_${seed}.json`), JSON.stringify(f, null, 2));
      }

      // Check V8 vs Interp
      if (interpRes.stdout !== nodeRes.stdout) {
        stats.v8Diverge++;
        const f = { kind: 'v8_diverge', seed, iter, nodeOut: nodeRes.stdout, interpOut: interpRes.stdout };
        stats.findings.push(f);
        writeFileSync(join(outDir, `v8_diverge_${seed}.js`), src);
        writeFileSync(join(outDir, `v8_diverge_${seed}.json`), JSON.stringify(f, null, 2));
      }

      // 4. ibex3 AOT + UBSan (sampled)
      if (hasAotLib && aotEvery > 0 && iter % aotEvery === 0) {
        stats.aotRan++;
        const aotRes = runAotUbsan(jsPath, workDir, timeoutMs);
        if (aotRes.status !== 'ok' || aotRes.stdout !== interpRes.stdout) {
          stats.aotDiverge++;
          const f = { kind: `aot_${aotRes.status}`, seed, iter, interpRes, aotRes };
          stats.findings.push(f);
          writeFileSync(join(outDir, `aot_${aotRes.status}_${seed}.js`), src);
          writeFileSync(join(outDir, `aot_${aotRes.status}_${seed}.json`), JSON.stringify(f, null, 2));
        }
      }
    }
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
  parentPort.postMessage(stats);
} else {
  const opts = parseArgs(process.argv);
  if (!existsSync(IBEX3_BIN) || !existsSync(IBEX3C_BIN)) {
    console.error('Build release binaries first: cargo build --release --bin ibex3 --bin ibex3c');
    process.exit(2);
  }
  const hasAotLib = true;
  mkdirSync(opts.outDir, { recursive: true });

  console.log(`fuzz-diff: iters=${opts.iters} workers=${opts.workers} seed=${opts.seed} aotEvery=${opts.aotEvery} hasAotLib=${hasAotLib} outDir=${opts.outDir}`);
  const t0 = Date.now();
  const chunk = Math.ceil(opts.iters / opts.workers);
  let done = 0;
  const agg = { ran: 0, aotRan: 0, crashes: 0, gcDiverge: 0, aotDiverge: 0, v8Diverge: 0, findings: [] };

  const promises = [];
  for (let w = 0; w < opts.workers; w++) {
    const startIter = w * chunk;
    const endIter = Math.min(opts.iters, startIter + chunk);
    if (startIter >= endIter) break;
    promises.push(new Promise((res, rej) => {
      const worker = new Worker(new URL(import.meta.url), {
        workerData: {
          workerId: w,
          startIter,
          endIter,
          baseSeed: opts.seed,
          aotEvery: opts.aotEvery,
          timeoutMs: opts.timeoutMs,
          outDir: opts.outDir,
          hasAotLib,
        },
      });
      worker.on('message', (st) => {
        agg.ran += st.ran;
        agg.aotRan += st.aotRan;
        agg.crashes += st.crashes;
        agg.gcDiverge += st.gcDiverge;
        agg.aotDiverge += st.aotDiverge;
        agg.v8Diverge += st.v8Diverge;
        agg.findings.push(...st.findings);
        done++;
        res();
      });
      worker.on('error', rej);
    }));
  }

  await Promise.all(promises);
  const dt = ((Date.now() - t0) / 1000).toFixed(1);
  console.log(`\n=== FUZZ-DIFF SUMMARY (${dt}s) ===`);
  console.log(`ran=${agg.ran} aotRan=${agg.aotRan} crashes=${agg.crashes} gcDiverge=${agg.gcDiverge} aotDiverge=${agg.aotDiverge} v8Diverge=${agg.v8Diverge}`);
  if (agg.findings.length > 0) {
    const byKind = new Map();
    for (const f of agg.findings) byKind.set(f.kind, (byKind.get(f.kind) || 0) + 1);
    console.log('Findings by kind:', Object.fromEntries(byKind));
    console.log(`Reproducers written to: ${opts.outDir}`);
    process.exit(1);
  }
}
